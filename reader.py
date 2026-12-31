import re
import shutil
import subprocess
import xml.etree.ElementTree as ET

from checks import CONFIG, LEAN, LINKS, ROOT, replay_group
from declarations import declaration as find_declaration
from declarations import split_proof
from library import (
    annotation,
    attach,
    declarations,
    fragments,
    load_export,
    reading,
    source_digest,
)


def pdf_pages():
    if not shutil.which("pdftotext") or not (
        shutil.which("pdftocairo") or shutil.which("pdftoppm")
    ):
        raise ValueError("Install Poppler (brew install poppler or apt install poppler-utils).")
    output = subprocess.check_output(["pdftotext", "-bbox-layout", ROOT / CONFIG["pdf"], "-"])
    # Some embedded math fonts emit control characters which XML cannot represent.
    cleaned = re.sub(rb"[\x00-\x08\x0b\x0c\x0e-\x1f]", b"", output)
    return ET.fromstring(cleaned).findall(".//{*}page")


def paper_location(page, kind, number):
    matches = []
    margin = CONFIG.get("margin")
    for line in page.findall(".//{*}line"):
        words = line.findall("{*}word")
        if len(words) < 2 or words[0].text != kind:
            continue
        if (words[1].text or "").rstrip(".:") != number:
            continue
        x, y = float(words[0].get("xMin")), float(words[0].get("yMin"))
        if margin is None or abs(x - margin) <= 2:
            matches.append(y / float(page.get("height")))
    if len(matches) != 1:
        raise ValueError(
            f"Found {len(matches)} headings for {kind} {number}. "
            "Check PDF/AUX versions, page numbers and margin in paper.json."
        )
    return matches[0]


def locate(link, aux, pages):
    label = link["label"]
    entries = re.findall(
        r"\\newlabel\{" + re.escape(label) + r"\}\{\{(\d+(?:\.\d+)*)\}\{(\d+)\}", aux
    )
    if len(entries) != 1:
        raise ValueError(f"Expected one numeric label for {label} in {CONFIG['aux']}")
    number, page = entries[0]
    page = int(page)
    kind = CONFIG["kinds"].get(label.split(":")[0])
    if not kind:
        raise ValueError(f"Add a heading in paper.json kinds for {label}")
    if not 1 <= page <= len(pages):
        raise ValueError(f"Page {page} for {label} is outside the PDF")
    link.update(
        caption=f"{kind} {number}", page=page, y=paper_location(pages[page - 1], kind, number)
    )


def lean_index(source):
    definitions, proofs = {}, {}
    for path in sorted(source.parent.glob("*.lean")):
        text = path.read_text(encoding="utf-8")
        for match in re.finditer(
            r"^(?:noncomputable )?(?:private )?(?:def|abbrev) ([\w']+)\b", text, re.M
        ):
            body = re.split(r"\n\s*\n|\n(?=[^ \t\n])", text[match.start() :], maxsplit=1)[0]
            definitions[match[1]] = {
                "code": body,
                "file": path.name,
                "tex": annotation(text[: match.start()]),
            }
        if path == source:
            continue
        for match in re.finditer(r"^(?:private )?(?:theorem|lemma) ([\w']+)\b", text, re.M):
            boundary = (
                r"\n(?=/[-*]|(?:private |noncomputable )?(?:theorem|lemma|def|abbrev|end|section|"
                r"namespace|variable|omit|include|open|attribute|set_option)\b|@\[)"
            )
            body = re.split(boundary, text[match.start() :], maxsplit=1)[0].strip()
            proofs[match[1]] = {
                "code": body,
                "file": path.name,
                "tex": annotation(text[: match.start()]),
            }
    return definitions, proofs


def text_layer(page):
    width, height = float(page.get("width")), float(page.get("height"))
    lines = []
    for line in page.findall(".//{*}line"):
        x, y, right, bottom = (float(line.get(a)) for a in ("xMin", "yMin", "xMax", "yMax"))
        text = " ".join(w.text or "" for w in line.findall("{*}word")).strip()
        if text:
            lines.append([x / width, y / height, (right - x) / width, (bottom - y) / height, text])
    return {"aspect": width / height, "lines": lines}


def collect():
    pages = pdf_pages()
    aux = (ROOT / CONFIG["aux"]).read_text(encoding="utf-8")
    catalog = declarations(load_export()) if CONFIG.get("index") else {}
    overrides = fragments()
    definitions, proofs = {}, {}
    links = []
    sources = {}
    for key, record in LINKS.items():
        link = dict(record, groupSize=len(replay_group(key)))
        links.append(link)
        locate(link, aux, pages)
        if catalog:
            attach(link, catalog)
            continue
        path = LEAN / link["source"]
        if path not in sources:
            sources[path] = path.read_text(encoding="utf-8")
            defs, lemmas = lean_index(path)
            definitions.update(defs)
            proofs.update(lemmas)
        paper = sources[path]
        start, code = find_declaration(paper, link["name"], CONFIG["namespace"])
        link["digestSource"] = source_digest(code)
        link["tex"], link["stale"] = reading(link["name"], paper[:start], code, overrides)
        statement, proof = split_proof(code)
        symbols = dict.fromkeys(re.findall(r"\b\w+\b", statement))
        link.update(
            line=paper.count("\n", 0, start) + 1,
            statement=statement,
            proof=proof.strip(),
            definitions=[d for d in symbols if d in definitions and d != link["name"]],
            steps=[n for n in dict.fromkeys(re.findall(r"\b\w+\b", proof)) if n in proofs],
        )
    return dict(
        namespace=CONFIG["namespace"],
        slug=CONFIG["slug"],
        audit=CONFIG.get("audit"),
        checks=CONFIG["checks"],
        links=links,
        toolchain=(LEAN / "lean-toolchain").read_text().strip(),
        catalog=catalog,
        definitions=definitions,
        layers=[text_layer(p) for p in pages],
        proofs={n: proofs[n] for link in links for n in link["steps"] if n in proofs},
        pages=len(pages),
    )
