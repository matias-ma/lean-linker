"""An optional project-wide Lean index, isolated from legacy single-file profiles."""

import fcntl
import hashlib
import json
import os
import re
import subprocess
from collections import Counter, defaultdict
from pathlib import Path

from checks import CONFIG, LEAN, PROFILE, fingerprint
from formulas import Formula, inline

HEAD = re.compile(
    r"^(?:@\[[^\]]+\]\s+)?(?:(?:private|protected|scoped|noncomputable) )*"
    r"(def|abbrev|lemma|theorem|instance|structure) ([\w.']+)"
)
MATH_COMMENT = re.compile(
    r"/-\s*linker:latex\s*\n((?:(?!-/).)*)-/\s*(?:/--(?:(?!-/).)*-/\s*)?\Z", re.S
)
REF = re.compile(r"\\(?:(?:texttt|operatorname|mathit)\{([^{}]+)\}|([A-Za-z]+)(?=\())")


def short_operators(text, targets):
    """Shorten names only after linking, and keep distinct operators distinct."""
    labels = {label for label, _ in REF.findall(text) if label}
    counts = Counter(label.rsplit(".", 1)[-1] for label in labels)
    for label in labels:
        short = label.rsplit(".", 1)[-1]
        if label == short or counts[short] > 1:
            continue
        text = text.replace(r"\operatorname{" + label + "}", r"\operatorname{" + short + "}")
        key = label.replace(r"\_", "_")
        if key in targets:
            targets[short.replace(r"\_", "_")] = targets.pop(key)
    return text


def annotation(before):
    match = MATH_COMMENT.search(before)
    return match[1].strip() if match else ""


def fragments():
    path = PROFILE / "readings.tex"
    if not path.is_file():
        return {}
    text = path.read_text(encoding="utf-8")
    parts = re.split(r"^%% ([\w.'@]+)(?: ([0-9a-f]{16}))?[ \t]*$", text, flags=re.M)
    result = {}
    for key, digest, body in zip(parts[1::3], parts[2::3], parts[3::3]):
        if key in result or not body.strip():
            raise ValueError(f"Duplicate or empty reading for {key} in readings.tex")
        result[key] = (digest, body.strip())
    if not result or len(result) != len(re.findall(r"^%%", text, re.M)):
        raise ValueError("Use %% name and an optional 16-digit source hash in readings.tex")
    return result


def reading(name, before, code, overrides):
    direct = annotation(before)
    if direct:
        return direct, False
    digest, tex = overrides.get(name, (None, ""))
    if digest and digest != source_digest(code):
        return "", True
    return tex, False


def source_digest(code):
    return hashlib.sha256(code.encode()).hexdigest()[:16]


def load_export(rebuild=False):
    """Keep Lean's type data tied to its input files, even across launches."""
    target = PROFILE / CONFIG["index"]
    script = PROFILE / "Export.lean"

    def digest():
        return hashlib.sha256(script.read_bytes() + fingerprint("lean").encode()).hexdigest()

    with (PROFILE / "tickets" / "index.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        stamp = digest()
        if target.exists() and not rebuild:
            cache = json.loads(target.read_text(encoding="utf-8"))
            if cache["digest"] == stamp:
                return cache["rows"]
        if not rebuild:
            raise ValueError(
                "The Lean index needs updating. Run app.py --reindex with this profile."
            )
        env = dict(os.environ, LEAN_NUM_THREADS="1")
        for cmd in (["lake", "build"], ["lake", "env", "lean", str(script)]):
            res = subprocess.run(cmd, cwd=LEAN, text=True, capture_output=True, env=env)
            if res.returncode:
                raise ValueError((res.stdout + res.stderr)[-2000:])
        tmp = PROFILE / "index.tmp"
        rows = list(map(json.loads, tmp.read_text(encoding="utf-8").splitlines()))
        if stamp != digest() or not rows:
            raise ValueError("Lean sources changed during export. Reload the reader.")
        tmp.write_text(
            json.dumps(dict(digest=stamp, rows=rows), ensure_ascii=False, separators=(",", ":")),
            encoding="utf-8",
        )
        tmp.replace(target)
        return rows


def declarations(rows):
    sources = {}
    entries = []
    seen = set()
    for d in rows:
        path = d["mod"].replace(".", "/") + ".lean"
        if path not in sources:
            sources[path] = (LEAN / path).read_text(encoding="utf-8").splitlines()
        lines = sources[path]
        number = d["line"]
        head = HEAD.match(lines[number - 1])
        name = d["name"].removeprefix(CONFIG["namespace"] + ".")
        if not head or not ("." + name).endswith("." + head[2]):
            continue
        if (path, number) in seen:
            raise ValueError(f"Duplicate range in {path} at {number}")
        seen.add((path, number))
        entries.append((name, path, head[1], d))
    for path, lines in sources.items():
        for i, line in enumerate(lines, 1):
            if HEAD.match(line) and (path, i) not in seen:
                raise ValueError(f"Missing declaration at {path}:{i}")
    counts = Counter(e[0] for e in entries)
    names = set(counts)
    overrides = fragments()
    result = {}
    for name, path, kind, d in entries:
        line = d["line"]
        lines = sources[path]
        key = name if counts[name] == 1 else name + "@" + Path(path).stem
        code = "\n".join(lines[line - 1 : d["end"]]).rstrip()
        refs = [n.removeprefix(CONFIG["namespace"] + ".") for n in d["refs"]]
        # Projected fields lead back to their parent structure.
        candidates = defaultdict(set)
        for ref in refs:
            parent = ref.rsplit(".", 1)[0]
            if ref not in names and parent in names:
                candidates[ref.split(".")[-1]].add(parent)
                candidates[ref].add(parent)
            elif ref in names:
                candidates[ref.split(".")[-1]].add(ref)
        aliases = {
            n: next(iter(v)) for n, v in candidates.items() if len(v) == 1 and n not in names
        }
        fmt = Formula(
            names, {k: v for k, v in aliases.items() if v.endswith("." + k)}, CONFIG["namespace"]
        )
        custom, stale = reading(key, "\n".join(lines[: line - 1]), code, overrides)
        text = custom
        if not text:
            if kind == "structure":
                text = fmt.structure(name, d)
            elif kind in ("def", "abbrev"):
                text = fmt.definition(name, d)
            elif kind == "instance":
                text = "An instance of " + inline(fmt.math(d["signature"])) + "."
            else:
                text = fmt.statement(d["signature"])

        def resolve(ref):
            ref = CONFIG.get("aliases", {}).get(ref, ref)
            if ref not in names and ref not in aliases:
                stem = name.split(".")[:-1]
                while stem:
                    maybe = ".".join(stem + [ref])
                    if maybe in names:
                        ref = maybe
                        break
                    stem.pop()
            n = aliases.get(ref, ref)
            if n not in names:
                return None
            return n if counts[n] == 1 else n + "@" + Path(path).stem

        dep = set(filter(None, (resolve(r) for r in refs)))
        words = [(label or symbol).replace(r"\_", "_") for label, symbol in REF.findall(text)]
        targets = {t: resolve(t) for t in words if resolve(t) and resolve(t) != key}
        if not custom:
            text = short_operators(text, targets)

        dep.discard(key)
        result[key] = dict(
            name=name,
            kind=kind,
            file=path,
            line=line,
            code=code,
            tex=text,
            targets=targets,
            refs=sorted(dep),
            custom=bool(custom),
            stale=stale,
        )
    for key, item in result.items():
        item["refs"] = [n for n in item["refs"] if n in result]
        item["targets"] = {k: v for k, v in item["targets"].items() if v in result}
    return result


def attach(link, catalog):
    if link["name"] not in catalog:
        raise ValueError(f"Missing indexed declaration {link['name']}")
    item = catalog[link["name"]]
    if item["file"] != link["source"]:
        raise ValueError("Source mismatch for " + link["name"])
    if link.get("construction") and link["construction"] not in item["refs"]:
        raise ValueError("Missing construction for " + link["name"])
    fields = re.split(r" :=(?= by\b|\n)", item["code"], maxsplit=1)
    link.update(
        line=item["line"],
        digestSource=source_digest(item["code"]),
        statement=fields[0],
        proof=fields[1].strip() if len(fields) > 1 else "",
        definitions=[
            n for n in item["refs"] if catalog[n]["kind"] in ("def", "abbrev", "structure")
        ],
        steps=[n for n in item["refs"] if catalog[n]["kind"] in ("theorem", "lemma")],
    )


if __name__ == "__main__":
    data = declarations(load_export())
    print("Indexed", len(data), "declarations.", Counter(d["kind"] for d in data.values()))
