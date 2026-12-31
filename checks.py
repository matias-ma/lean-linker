import fcntl
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from functools import lru_cache
from pathlib import Path

APP = Path(__file__).resolve().parent
PROFILE = Path(os.environ.get("LEAN_LINKER_PROFILE", APP / "examples/hadamard")).resolve()
CONFIG = json.loads((PROFILE / "paper.json").read_text(encoding="utf-8"))
CONFIG.setdefault("checks", {})
CONFIG.setdefault("namespace", "")
CONFIG.setdefault("root", ".")
CONFIG.setdefault("slug", PROFILE.name)
for field in ("project", "pdf", "aux", "kinds"):
    if not CONFIG.get(field):
        raise ValueError(f"Missing {field!r} in {PROFILE / 'paper.json'}")
ROOT = (PROFILE / CONFIG["root"]).resolve()
LEAN = ROOT / CONFIG["project"]
if not LEAN.is_dir():
    raise ValueError(f"Lean project folder does not exist: {LEAN}")
TICKETS = PROFILE / "tickets"
TICKETS.mkdir(exist_ok=True)


def project_inputs():
    # Prune .lake before descending. A mathlib checkout can contain thousands of files.
    names = []
    for directory, dirs, files in os.walk(LEAN):
        dirs[:] = [d for d in dirs if d not in (".lake", ".git")]
        names.extend(
            (Path(directory) / f).relative_to(LEAN).as_posix() for f in files if f.endswith(".lean")
        )
    return sorted(names) + [
        f for f in ("lean-toolchain", "lake-manifest.json", "lakefile.toml") if (LEAN / f).is_file()
    ]


for key in CONFIG["checks"]:
    if not re.fullmatch(r"[\w.-]+", key) or key == "lean" or key.startswith("result-"):
        raise ValueError(f"Invalid check name: {key}")
JOBS = {
    key: (ROOT / check["cwd"], [sys.executable, "-E", *check["args"]], check["inputs"])
    for key, check in CONFIG["checks"].items()
}
JOBS["lean"] = (LEAN, ["lake", "build"], [])

LINKS = {}
labels = set()
for link in json.loads((PROFILE / "links.json").read_text(encoding="utf-8")):
    name = link["name"]
    key = "result-" + name
    if not re.fullmatch(r"[\w']+(?:\.[\w']+)*", name) or key in LINKS:
        raise ValueError(f"Invalid or duplicate Lean declaration: {name}")
    if link["label"] in labels:
        raise ValueError(f"Duplicate paper label: {link['label']}")
    labels.add(link["label"])
    link.setdefault("title", name)
    link.setdefault("note", "")
    link.setdefault("checks", [])
    if set(link["checks"]) - CONFIG["checks"].keys():
        raise ValueError(f"Unknown check for {name}")
    link.setdefault("source", CONFIG.get("source"))
    if not link["source"] or not (LEAN / link["source"]).is_file():
        raise ValueError(f"Missing Lean source for {name}: {link['source']} in {LEAN}")
    LINKS[key] = link
    JOBS[key] = (LEAN, ["lake", "env", "lean", "--stdin"], [])
if not LINKS:
    raise ValueError("Add at least one link to links.json")


def qualified(key):
    return ".".join(filter(None, [CONFIG["namespace"], LINKS[key]["name"]]))


def replay_group(key):
    if key not in LINKS:
        return [key]
    return [k for k, link in LINKS.items() if link["source"] == LINKS[key]["source"]]


def selected_source(key):
    # Preserve previous lemmas, local notation, imports and section parameters.
    text = (LEAN / LINKS[key]["source"]).read_text(encoding="utf-8")
    return text + "".join(f"\n#print axioms {qualified(k)}\n" for k in replay_group(key))


@lru_cache(maxsize=512)
def file_digest(path, identity):
    return hashlib.sha256(path.read_bytes()).digest()


def fingerprint(key, source=None, project=None):
    directory, _, files = JOBS[key]
    digest = hashlib.sha256()
    if key in LINKS:
        digest.update((source if source is not None else selected_source(key)).encode())
        digest.update((project or fingerprint("lean")).encode())
    if key == "lean":
        files = project_inputs()
        digest.update(CONFIG.get("audit", "").encode() + b"\0")
    for name in files:
        path = directory / name
        stat = path.stat()
        digest.update(
            name.encode() + b"\0" + file_digest(path, (stat.st_ino, stat.st_ctime_ns, stat.st_size))
        )
    return digest.hexdigest()


def run(key):
    with (TICKETS / (replay_group(key)[0] + ".lock")).open("a") as guard:
        try:
            fcntl.flock(guard, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            return
        _record_run(key)


def _record_run(key):
    directory, command, _ = JOBS[key]
    start = time.time()
    source = selected_source(key) if key in LINKS else None
    signature = fingerprint(key, source)
    group = replay_group(key)
    axioms = {}

    def save(state, output):
        data = json.dumps(
            dict(
                state=state,
                axioms=axioms,
                pid=os.getpid(),
                output=output[-10000:],
                started=start,
                seconds=round(time.time() - start, 1),
                command=" ".join(command),
                digest=signature,
            )
        )
        for member in group:
            target = TICKETS / (member + ".json")
            temp = target.with_suffix(".tmp")
            temp.write_text(data, encoding="utf-8")
            temp.replace(target)

    save("running", "")
    try:
        if key in LINKS:
            build = subprocess.run(
                ["lake", "build"],
                cwd=directory,
                capture_output=True,
                text=True,
                env={**os.environ, "LEAN_NUM_THREADS": "1"},
            )
            if build.returncode:
                save("failed", build.stdout + build.stderr)
                return
        result = subprocess.run(
            command,
            input=source,
            cwd=directory,
            capture_output=True,
            text=True,
            env={**os.environ, "LEAN_NUM_THREADS": "1"},
        )
        output = result.stdout + result.stderr
        if key == "lean" and result.returncode == 0 and CONFIG.get("audit"):
            audit_cmd = ["lake", "env", "lean", CONFIG["audit"]]
            result = subprocess.run(
                audit_cmd,
                cwd=directory,
                capture_output=True,
                text=True,
                env={**os.environ, "LEAN_NUM_THREADS": "1"},
            )
            audit_log = result.stdout + result.stderr
            output += "\n$ " + " ".join(audit_cmd) + "\n" + audit_log
        if key in LINKS or key == "lean":
            for name, ax in re.findall(r"'([\w.']+)' depends on axioms:\s*\[([^\]]*)\]", output):
                axioms[name] = [entry.strip() for entry in ax.split(",") if entry.strip()]
            for name in re.findall(r"'([\w.']+)' does not depend on any axioms", output):
                axioms[name] = []
        if key in LINKS and result.returncode == 0:
            for member in group:
                name = qualified(member)
                if name not in axioms or "sorryAx" in axioms[name]:
                    raise ValueError(f"Declaration audit failed for {name}.\n" + output)
        if signature != fingerprint(key):
            save("stale", output + "\nInputs changed. Reload the reader and run again.")
        else:
            save("passed" if result.returncode == 0 else "failed", output)
    except Exception as error:
        save("failed", str(error))


if __name__ == "__main__":
    run(sys.argv[1])
