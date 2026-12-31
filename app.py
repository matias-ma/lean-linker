"""Local manuscript reader. Run python3 app.py --help for options."""

import argparse
import json
import os
import re
import subprocess
import sys
import webbrowser
from functools import lru_cache
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from threading import Lock, Thread
from urllib.parse import unquote


def options():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "port", nargs="?", type=int, default=8719, help="HTTP port (0 picks a free port)"
    )
    parser.add_argument("--profile", help="folder containing paper.json and links.json")
    parser.add_argument("--open", action="store_true", help="open a browser tab")
    parser.add_argument(
        "--check", action="store_true", help="check the links and print reading hashes"
    )
    parser.add_argument(
        "--reindex", action="store_true", help="run the indexed profile's Lean exporter"
    )
    args = parser.parse_args()
    if args.profile:
        os.environ["LEAN_LINKER_PROFILE"] = args.profile
    return args


if __name__ == "__main__":
    args = options()

# Read the selected profile only after parsing --profile.
try:
    from checks import APP, CONFIG, JOBS, ROOT, TICKETS, fingerprint, replay_group, run
    from library import fragments, load_export
    from reader import collect
except (OSError, KeyError, TypeError, ValueError) as error:
    sys.exit(f"Cannot load Lean Linker profile: {error}")

pdf = ROOT / CONFIG["pdf"]
jobs = set()
lock = Lock()


@lru_cache(maxsize=24)
def render_page(number, revision):
    """Cache by PDF revision. The browser draws the vector glyphs at the current zoom."""
    selection = ["-f", str(number), "-l", str(number)]
    try:
        data = subprocess.check_output(
            ["pdftocairo", "-svg", *selection, pdf, "-"], stderr=subprocess.PIPE
        )
        if data:
            return data, "image/svg+xml"
    except (FileNotFoundError, subprocess.CalledProcessError):
        pass
    # Some Poppler installations lack the Cairo SVG backend.
    data = subprocess.check_output(
        ["pdftoppm", *selection, "-singlefile", "-r", "300", "-png", pdf], stderr=subprocess.PIPE
    )
    return data, "image/png"


def ticket(key, project):
    with lock:
        running = key in jobs
    path = TICKETS / (key + ".json")
    if not path.exists():
        return {"state": "running" if running else "unrun"}
    try:
        record = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {"state": "unreadable"}
    if record["state"] == "running" and record.get("pid"):
        try:
            os.kill(record["pid"], 0)
        except ProcessLookupError:
            record["state"] = "interrupted"
    if record["digest"] != fingerprint(key, project=project) or record["command"] != " ".join(
        JOBS[key][1]
    ):
        record["state"] = "stale"
    if running and record["state"] != "running":
        return {"state": "running"}
    return record


def model_data():
    project = fingerprint("lean")
    model = collect()
    model["leanDigest"] = project
    for link in model["links"]:
        link["digest"] = fingerprint("result-" + link["name"], project=project)
    if project != fingerprint("lean"):
        raise ValueError("Lean files changed while loading. Reload the reader.")
    return model


def check_profile():
    model = model_data()
    catalog = model["catalog"]
    items = catalog or {link["name"]: link for link in model["links"]}
    problems = [f"Unknown reading: {name}" for name in fragments().keys() - items.keys()]
    problems.extend(f"Stale reading: {name}" for name, item in items.items() if item["stale"])
    for link in model["links"]:
        item = items[link["name"]]
        custom = item.get("custom", bool(item.get("tex")))
        status = "written" if custom else "generated" if item.get("tex") else "missing"
        print(
            f"{link['caption']} (p. {link['page']}, {link['label']}) -> "
            f"{link['source']}:{link['line']} | {status} | %% {link['name']} {link['digestSource']}"
        )
    if problems:
        raise ValueError("\n".join(problems))
    print(
        f"Located {len(model['links'])} results on a {model['pages']}-page manuscript. "
        "This checks links, not proofs or translations."
    )


class Reader(SimpleHTTPRequestHandler):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, directory=APP / "web", **kwargs)

    def send_data(self, data, kind="application/json"):
        if kind == "application/json":
            data = json.dumps(data).encode()
        self.send_response(200)
        self.send_header("Content-Type", kind)
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(data)

    def do_HEAD(self):
        self.send_error(405)

    def do_GET(self):
        if self.headers.get("Host") != host:
            return self.send_error(403)
        try:
            self.serve()
        except (BrokenPipeError, ConnectionResetError):
            pass
        except (OSError, KeyError, ValueError, subprocess.SubprocessError) as error:
            self.send_data({"error": str(error)})

    def serve(self):
        if self.path == "/health":
            self.send_data({"app": "lean linker"})
        elif self.path == "/model":
            self.send_data(model_data())
        elif self.path == "/tickets":
            project = fingerprint("lean")
            self.send_data({k: ticket(k, project) for k in JOBS})
        elif page := re.fullmatch(r"/pages/([1-9][0-9]{0,4})", self.path):
            try:
                stat = pdf.stat()
                data, mime = render_page(
                    int(page[1]), (stat.st_ino, stat.st_mtime_ns, stat.st_size)
                )
            except (OSError, subprocess.CalledProcessError):
                return self.send_error(404, "Cannot render manuscript page")
            self.send_data(data, mime)
        elif self.path == "/paper.pdf":
            self.send_data((ROOT / CONFIG["pdf"]).read_bytes(), "application/pdf")
        elif re.fullmatch(
            r"/(?:index\.html|(?:math|reader)\.js|(?:style|math)\.css|katex/(?:katex\.min\.(?:css|js)|fonts/[\w.-]+\.woff2))?",
            self.path,
        ):
            super().do_GET()
        else:
            self.send_error(404)

    def do_POST(self):
        if self.headers.get("Host") != host or self.headers.get("Origin") != "http://" + host:
            return self.send_error(403)
        key = unquote(self.path.removeprefix("/replay/"))
        if not self.path.startswith("/replay/") or key not in JOBS:
            return self.send_error(404)
        group = replay_group(key)
        with lock:
            if jobs.intersection(group):
                return self.send_error(409)
            jobs.update(group)

        def work():
            try:
                run(key)
            finally:
                with lock:
                    jobs.difference_update(group)

        Thread(target=work, daemon=True).start()
        self.send_data({"queued": True})


def main(args):
    global host
    if args.reindex:
        if not CONFIG.get("index"):
            raise ValueError("This profile has no Lean exporter. Use --check instead.")
        load_export(rebuild=True)
    if args.check or args.reindex:
        return check_profile()
    with ThreadingHTTPServer(("127.0.0.1", args.port), Reader) as server:
        host = f"127.0.0.1:{server.server_port}"
        print("lean linker   http://" + host, flush=True)
        if args.open:
            webbrowser.open("http://" + host)
        server.serve_forever()


if __name__ == "__main__":
    try:
        main(args)
    except KeyboardInterrupt:
        pass
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as error:
        sys.exit(f"Lean Linker: {error}")
