"""Locate conventional, top-level Lean declarations for source-only profiles."""

import re

HEAD = re.compile(
    r"^(?:@\[[^\n]*\]\s*)?(?:(?:noncomputable|protected) )*"
    r"(?:theorem|lemma|abbrev|def)\s+([\w.']+)",
    re.M,
)
BOUNDARY = re.compile(
    r"^(?:/[-*]|--|@\[|(?:(?:private|protected|noncomputable|local|unsafe) )*"
    r"(?:theorem|lemma|abbrev|def|instance|structure|class|inductive|example|axiom|"
    r"variable|open|namespace|section|end|set_option|attribute|include|omit)\b|#)",
    re.M,
)
SCOPE = re.compile(r"^(?:noncomputable )?(namespace|section|end)\b(?:[ \t]+([\w.']+))?", re.M)


def namespace_at(text):
    stack = []
    for match in SCOPE.finditer(text):
        command, name = match.groups()
        if command == "end":
            if stack:
                stack.pop()
        else:
            stack.append(name if command == "namespace" else "")
    return ".".join(filter(None, stack))


def declaration(text, name, namespace=""):
    full = ".".join(filter(None, (namespace, name)))
    # Keep character positions intact when ignoring examples in doc comments.
    masked = re.sub(r"/-.*?-/|--[^\n]*", lambda m: re.sub(r"[^\n]", " ", m[0]), text, flags=re.S)
    matches = []
    for head in HEAD.finditer(masked):
        if head[1].split(".")[-1] != full.split(".")[-1]:
            continue
        qualified = ".".join(filter(None, (namespace_at(masked[: head.start()]), head[1])))
        if qualified == full:
            matches.append(head)
    if len(matches) != 1:
        problem = "Ambiguous" if matches else "Missing"
        raise ValueError(
            f"{problem} Lean declaration {full}. Check the namespace, name and source file."
        )
    head = matches[0]
    end = BOUNDARY.search(text, head.end())
    return head.start(), text[head.start() : end.start() if end else None].rstrip()


def split_proof(code):
    # A statement can contain its own "let x := …" clauses.
    splits = list(re.finditer(r"[ \t]+:=(?=\s*by\b|[ \t]*\n)", code))
    if not splits and code.count(":=") == 1:
        parts = code.split(":=")
        return parts[0].rstrip(), parts[1].strip()
    if not splits:
        return code, ""
    cut = splits[0]
    return code[: cut.start()], code[cut.end() :].strip()
