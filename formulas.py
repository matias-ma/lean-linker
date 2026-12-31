"""Translate Lean's parenthesized syntax trees to small, copyable LaTeX fragments.

Keep applications as applications, preserve the order and scope of binders,
and use the spelling of project names so the reader can link them directly.
"""

import re

LETTERS = dict(
    zip(
        "ιερδκτξηΩαβγλψχπσεθφμ",
        "iota varepsilon rho delta kappa tau xi eta Omega alpha beta gamma lambda psi chi pi sigma varepsilon theta phi mu".split(),
    )
)
SUB = str.maketrans("₀₁₂₃₄₅₆₇₈₉", "0123456789")
SYMBOLS = {
    "⟪": r"\langle",
    "⟫": r"\rangle",
    "*ᵥ": r"\cdot",
    "⊕ᵥ": r"\oplus",
    "ℕ": r"\mathbb{N}",
    "ℤ": r"\mathbb{Z}",
    "ℝ": r"\mathbb{R}",
    "ℂ": r"\mathbb{C}",
    "→": r"\to",
    "↔": r"\iff",
    "∈": r"\in",
    "∉": r"\notin",
    "↪": r"\hookrightarrow",
    "≤": r"\le",
    "≥": r"\ge",
    "≠": r"\ne",
    "∅": r"\varnothing",
    "⊆": r"\subseteq",
    "≃": r"\simeq",
    "•": r"\cdot",
    "⬝ᵥ": r"\cdot",
    "∪": r"\cup",
    "∘": r"\circ",
    "×": r"\times",
    "⊕": r"\oplus",
    "*": r"\cdot",
    "%": r"\bmod",
    "∑": r"\sum",
    "∏": r"\prod",
    "∀": r"\forall",
    "∃": r"\exists",
    "¬": r"\neg",
    "√": r"\sqrt{}",
    "∧": r"\land",
    "∨": r"\lor",
    "&&": r"\mathbin{\&\&}",
    "⟨": r"\langle",
    "⟩": r"\rangle",
    "=>": r"\mapsto",
    ":=": "=",
    "⁻¹": r"^{-1}",
    "ᶜ": r"^{\mathrm{c}}",
    "ˣ": r"^{\times}",
    "⋯": r"\text{proof}",
    "↑": r"\uparrow",
    "↥": r"\uparrow",
    "⇑": r"\Uparrow",
    "{": r"\{",
    "}": r"\}",
    "Type": r"\mathrm{Type}",
    "Prop": r"\{\text{true},\text{false}\}",
    "Bool": r"\{0,1\}",
    "true": "1",
    "false": "0",
    "if": r"\text{if}",
    "then": r"\text{then}",
    "else": r"\text{else}",
    "let": r"\text{let}",
    "Equiv.Perm": r"\operatorname{Sym}",
    "Set": r"\mathcal{P}",
    "Finset": r"\mathcal{P}_{\mathrm{fin}}",
    "Subtype.val": r"\iota",
    "Function.Injective": r"\operatorname{injective}",
    "Matrix.trace": r"\operatorname{tr}",
    "finProdFinEquiv": r"\operatorname{index}_{\times}",
    "finSumFinEquiv": r"\operatorname{index}_{+}",
    "Real.log": r"\log",
    "Real.exp": r"\exp",
    "Real.sqrt": r"\sqrt",
    "max": r"\max",
    "min": r"\min",
    "Filter.atTop": r"\mathrm{atTop}",
    "Filter.Tendsto": r"\mathrm{Tendsto}",
    "Set.univ": r"\mathrm{univ}",
    "Finset.univ": r"\mathrm{univ}",
    "_": r"\_",
    "": "",
    "‖": r"\Vert",
    "⅟": r"1/",
    "⌈": r"\lceil",
    "⌉": r"\rceil",
    "⌉₊": r"\rceil_{+}",
    "ᵀ": r"^{\mathsf{T}}",
    "![": r"![",
}


def kind(x):
    return x[0].removeprefix("Lean.Parser.Term.") if isinstance(x, list) else ""


def join(items, sep=" "):
    return sep.join(filter(None, items))


def tex_name(name):
    return "\\operatorname{" + name.replace("_", r"\_").translate(SUB) + "}"


def inline(s):
    return r"\(" + s + r"\)"


class Formula:
    def __init__(self, names, aliases, namespace):
        self.prefix = namespace + "." if namespace else ""
        self.names = names
        self.aliases = aliases

    def atom(self, s):
        s = s.strip().split("._@.")[0].removeprefix(self.prefix)
        if s in SYMBOLS:
            return SYMBOLS[s]
        if s in self.names or s in self.aliases:
            return tex_name(self.aliases.get(s, s))
        if s.isdecimal():
            return s
        m = re.fullmatch(r"([a-zA-Zα-ωΩ])(?:_?([0-9₀-₉]+))?('*)", s)
        if m:
            sym = "\\" + LETTERS[m[1]] if m[1] in LETTERS else m[1]
            return sym + ("_{" + m[2].translate(SUB) + "}" if m[2] else "") + m[3]
        if len(s) == 1 and not s.isascii():
            return r"\mathrm{" + str(ord(s)) + "}"
        if re.fullmatch(r"[^\w]+", s):
            return s.replace("&", r"\&")
        return tex_name(s) if s.isascii() else "".join(self.atom(t) for t in s)

    def variables(self, names, domain):
        """Keep domains on quantified variables, never on uses of those variables."""
        if not domain:
            return names
        if kind(domain) == "type":
            return names + r"\text{ a set}"
        if kind(domain) in ("arrow", "Function.«term_↪_»", "«term_≃_»", "«term_≃ₗᵢ[_]_»", "«term_→ₗ[_]_»"):
            return names + r" \colon " + self.math(domain)
        return names + r" \in " + self.math(domain)

    def binding(self, x):
        if kind(x) in ("explicitBinder", "implicitBinder", "strictImplicitBinder"):
            domain = x[3][2] if len(x[3]) > 2 else None
            return self.variables(join(map(self.math, x[2][1:]), ", "), domain)
        if kind(x) == "typeAscription":
            ids = x[2]
            terms = [ids[1], *ids[2][1:]] if kind(ids) == "app" else [ids]
            return self.variables(join(map(self.math, terms), ", "), x[4][1])
        if kind(x) == "instBinder":
            constraint = x[3]
            if kind(constraint) == "app":
                cls = constraint[1]
                args = constraint[2][1:]
                descriptions = {
                    "Fintype": "finite",
                    "DecidableEq": "with decidable equality",
                    "Nonempty": "nonempty",
                    "NormedAddCommGroup": "a normed abelian group",
                    "InnerProductSpace": "an inner product space over",
                    "NormedRing": "a normed ring",
                    "Nontrivial": "nontrivial",
                    "CompleteSpace": "complete",
                    "NormOneClass": "with identity of norm one",
                    "Invertible": "invertible",
                }
                if cls in descriptions:
                    desc = self.math(args[-1]) + r"\text{ " + descriptions[cls] + "}"
                    if cls == "InnerProductSpace":
                        desc += " " + self.math(args[0])
                    return desc
            return self.math(constraint)
        return self.math(x)

    def math(self, x):
        if not x:
            return ""
        if isinstance(x, str):
            return self.atom(x)
        k = kind(x)
        f = self.math
        if k in ("explicitBinder", "implicitBinder", "instBinder", "strictImplicitBinder"):
            return "(" + self.binding(x) + ")"
        if k == "typeAscription":
            # A type ascription in an expression is a cast, not a declaration.
            value = f(x[2])
            return "(" + value + ")" if isinstance(x[2], list) else value
        if k == "Lean.bracketedExplicitBinders":
            return self.variables(join(map(f, x[2][1:]), ", "), x[4])
        if k == "Lean.unbracketedExplicitBinders":
            return self.variables(join(map(f, x[1][1:]), ", "), x[2][2] if len(x[2]) > 2 else None)
        if (
            k in ("Batteries.ExtendedBinder.extBinder", "BigOperators.bigOpBinder")
            and len(x) > 2
            and len(x[2]) == 2
            and kind(x[2][1]) == "group"
            and x[2][1][1] == ":"
        ):
            return self.variables(f(x[1]), x[2][1][2])
        if k == "Lean.explicitBinders" and kind(x[1]) == "null":
            return join(map(f, x[1][1:]), ", ")
        if k in ("Nat.div", "Nat.div.paren"):
            d = x if k == "Nat.div" else x[2]
            return "(" + f(d[1]) + r" \mathbin{\mathrm{div}} " + f(d[3]) + ")"
        if k == "match":
            return r"\text{match }" + f(x[4]) + r"\text{ with }" + f(x[-1])
        if k == "matchAlts":
            return (
                r"\begin{aligned}"
                + join((f(a[2]) + r"&\mapsto " + f(a[-1]) for a in x[1][1:]), r"\\")
                + r"\end{aligned}"
            )
        if k == "app":
            fn = f(x[1])
            args = x[2][1:]
            if x[1] in ("Fin.last", "Equiv.toEmbedding") and len(args) == 1:
                return f(args[0])
            if x[1] == "Fin.castAdd" and len(args) == 2:
                return f(args[1])
            if x[1] == "Fin.natAdd" and len(args) == 2:
                return "(" + f(args[0]) + " + " + f(args[1]) + ")"
            if x[1] == "Ring.inverse" and len(args) == 1:
                return "{" + f(args[0]) + "}^{-1}"
            if x[1] in ("Equiv.refl", "Function.Embedding.refl") and len(args) == 1:
                return r"\mathrm{id}_{" + f(args[0]) + "}"
            if x[1] == "Matrix" and len(args) == 3:
                rows, cols, ring = args

                def size(index):
                    while kind(index) == "paren":
                        index = index[2]
                    if kind(index) == "app" and index[1] == "Fin":
                        return f(index[2][1])
                    return f(index)

                return "{" + f(ring) + "}^{" + size(rows) + r"\times " + size(cols) + "}"
            if x[1] in ("Fin", "Finset.range") and len(args) == 1:
                return r"\{0,\ldots," + f(args[0]) + r"-1\}"
            if x[1] in ("Fintype.card", "Finset.card") and len(args) == 1:
                return r"\lvert " + f(args[0]) + r"\rvert"
            if x[1] == "Real.logb" and len(args) == 2:
                return r"\log_{" + f(args[0]) + "}(" + f(args[1]) + ")"
            if x[1] == "Matrix.transpose" and len(args) == 1:
                return "{" + f(args[0]) + r"}^{\mathsf{T}}"
            if x[1] == "Real.sqrt" and len(args) == 1:
                return r"\sqrt{" + f(args[0]) + "}"
            return (
                fn + "(" + join((f(y[2]) if kind(y) == "paren" else f(y) for y in args), ", ") + ")"
            )
        if k == "paren":
            return "(" + f(x[2]) + ")"
        if k in ("Matrix.«term_ᵀ»", "«term_⁻¹»", "«term_ᶜ»", "«term_ˣ»"):
            return "{" + f(x[1]) + "}" + f(x[2])
        if k == "proj":
            if x[3] == "castSucc":
                return f(x[1])
            if x[3] == "card":
                return r"\lvert " + f(x[1]) + r"\rvert"
            return (
                f(x[1])
                + "."
                + (tex_name(x[3]) if isinstance(x[3], str) and x[3] in self.aliases else f(x[3]))
            )
        if k in ("coeNotation", "coeFunNotation", "coeSortNotation"):
            return f(x[-1])
        if k == "«term_/_»":
            return r"\frac{" + f(x[1]) + "}{" + f(x[3]) + "}"
        if k == "«term_^_»":
            return "{" + f(x[1]) + "}^{" + f(x[3]) + "}"
        if k == "«term|___|»":
            return r"\lvert " + f(x[2]) + r"\rvert"
        if k == "«term‖_‖»":
            return r"\lVert " + f(x[2]) + r"\rVert"
        if k == "Real.«term√_»":
            return r"\sqrt{" + f(x[2]) + "}"
        if k == "«term_→ₗ[_]_»" or k == "«term_≃ₗᵢ[_]_»":
            return (
                f(x[1]) + (" \\to" if "→" in k else " \\simeq") + "_{" + f(x[3]) + "} " + f(x[-1])
            )
        if k == "Asymptotics.«term_=o[_]_»":
            return f(x[1]) + " = o_{" + f(x[3]) + "}(" + f(x[-1]) + ")"
        if k == "Filter.«term∀ᶠ_In_,_»":
            return (
                r"\forall^{\mathrm{eventually}} "
                + f(x[2])
                + r"\text{ in }"
                + f(x[4])
                + ", "
                + f(x[-1])
            )
        if k in ("BigOperators.bigsum", "BigOperators.bigprod", "Set.«term⋃_,_»"):
            return (
                ("\\bigcup" if "⋃" in k else f(x[1]))
                + "_{"
                + join(f(z) for z in x[2:-2])
                + "} "
                + f(x[-1])
            )
        if k == "fun":
            return f(x[2])
        if k == "basicFun":
            return join(map(self.binding, x[1][1:]), ", ") + r" \mapsto " + f(x[-1])
        if k == "depArrow":
            return self.math(x[1]) + r"\to " + f(x[3])
        if k in ("type", "sort"):
            return f(x[1]) + ("_{" + f(x[2]) + "}" if f(x[2]) else "")
        if k == "«term{_:_//_}»":
            domain = x[3][2] if len(x[3]) > 2 else None
            return r"\{" + self.variables(f(x[2]), domain) + r"\mid " + f(x[5]) + r"\}"
        if k == "Mathlib.Meta.setBuilder":
            return r"\{" + f(x[2]) + r"\mid " + f(x[4]) + r"\}"
        if k in ("termIfThenElse", "termDepIfThenElse"):
            return (
                r"\begin{cases}"
                + f(x[-3])
                + r" &\text{if } "
                + f(x[-5])
                + r"\\"
                + f(x[-1])
                + r" &\text{otherwise}\end{cases}"
            )
        if k == "byTactic":
            return r"\text{proof}"
        if k == "omission":
            return r"\text{proof}"
        return join(f(y) for y in x[1:])

    def prose(self, x):
        """Only peel outer quantifiers and implications. Leave grouped logic intact."""
        k = kind(x)
        f = self.math
        if k == "forall":
            if len(x[3]) > 2:
                binders = inline(self.variables(join(map(f, x[2][1:]), ", "), x[3][2]))
            else:
                binders = ", ".join(inline(self.binding(b)) for b in x[2][1:])
            return "for all " + binders + ", " + self.prose(x[-1])
        if k == "Filter.«term∀ᶠ_In_,_»" and x[4] == "Filter.atTop":
            return "for all sufficiently large " + inline(f(x[2])) + ", " + self.prose(x[-1])
        if k in ("Lean.«term∀__,_»", "Lean.«term∃__,_»", "«term∃_,_»"):
            args = join(f(v) for v in x[2:-2])
            if "∃" in k:
                plural = False
                if kind(x[2]) == "Lean.explicitBinders":
                    group = x[2][1]
                    plural = len(group if kind(group) == "null" else group[1]) > 2
                return (
                    ("there exist " if plural else "there exists ")
                    + inline(args)
                    + " such that "
                    + self.prose(x[-1])
                )
            return "for every " + inline(args) + ", " + self.prose(x[-1])
        if k == "arrow":
            cond = []
            while kind(x) == "arrow":
                cond.append(inline(f(x[1])))
                x = x[3]
            return "if " + " and ".join(cond) + ", then " + self.prose(x)
        if k == "let":
            return "letting " + inline(f(x[2])) + ", " + self.prose(x[-1])
        if k == "«term_=_»" and kind(x[3]) in ("termIfThenElse", "termDepIfThenElse"):
            return inline(f(x[1])) + " equals " + self.conditional(x[3])
        if k == "«term_∧_»":
            return inline(f(x[1])) + " and " + self.prose(x[3])
        return inline(f(x))

    def conditional(self, x):
        """Separate case branches so a wide two-column array never obscures a condition."""
        f = self.math
        condition = f(x[-5])
        if kind(x) == "termDepIfThenElse":
            condition = f(x[2]) + " : " + condition
        return (
            inline(f(x[-3]))
            + " if "
            + inline(condition)
            + ", and "
            + inline(f(x[-1]))
            + " otherwise"
        )

    def statement(self, x):
        text = self.prose(x)
        return text[:1].upper() + text[1:] + "."

    def header(self, binders):
        return ", ".join(inline(self.binding(b)) for b in binders)

    def structure(self, name, d):
        cmd = d["syntax"][2]
        base = cmd[3][1:]
        sig = d["signature"]
        inherited = []
        while kind(sig) == "depArrow":
            b = sig[1]
            if kind(b) == "implicitBinder" and b not in base:
                inherited.append(b)
            sig = sig[-1]
        out = ["For " + self.header(inherited + base) + ", " + inline(tex_name(name))]
        if len(cmd[5]) > 1:
            out[0] += " extends " + inline(self.math(cmd[5][1][2])) + " and"
        out[0] += " has the following fields."
        for field in cmd[6][3][1][1:]:
            key, decl = field[2:4]
            assert kind(decl).endswith("optDeclSig") and len(decl[1]) == 1, field
            expr = decl[2][1][2]
            description = inline(self.math(expr)) if kind(expr) == "arrow" else self.prose(expr)
            out.append(inline(tex_name(key)) + r" \(\colon\) " + description + ".")
        return "\n\n".join(out)

    def definition(self, name, d):
        cmd = d["syntax"][2]
        f = self.math
        head = tex_name(name)
        sig = d["signature"]
        if kind(cmd[4]).endswith("declValEqns"):
            args = cmd[3][1][1:]
            names = [f(y) for b in args for y in b[2][1:]]
            intro = ("For " + self.header(args) + ", define " if args else "Define ") + inline(head)
            out = [intro + " by the following cases, in order."]
            for alt in cmd[4][1][1][1][1:]:
                for pattern in alt[2][1::2]:
                    arg = join(names + [f(pattern)], ", ")
                    out.append(inline(head + "(" + arg + ")=" + f(alt[-1])) + ".")
            return "\n\n".join(out)
        rhs = d["rhs"]
        if kind(rhs) != "fun":
            return "Define " + inline(head + " = " + f(rhs)) + "."
        args = rhs[2][1][1:]
        names = []
        for b in args:
            if kind(b) == "typeAscription":
                y = b[2]
                names.extend([y[1], *y[2][1:]] if kind(y) == "app" else [y])
            elif kind(b) == "explicitBinder":
                names.extend(b[2][1:])
            elif isinstance(b, str):
                names.append(b)
        lhs = head + ("(" + join(map(f, names), ", ") + ")" if names else "")
        body = rhs[2][-1]
        intro = "For " + self.header(args) + ", "
        while kind(sig) in ("arrow", "depArrow"):
            sig = sig[-1]
        if kind(sig) == "prop":
            return intro + inline(lhs) + " means that " + self.prose(body) + "."
        while kind(body) == "let":
            intro += ("Let " if intro.endswith("\n\n") else "let ") + inline(f(body[2])) + ".\n\n"
            body = body[-1]
        verb = "Define " if intro.endswith("\n\n") else "define "
        if kind(body) in ("termIfThenElse", "termDepIfThenElse"):
            return intro + verb + inline(lhs) + " to be " + self.conditional(body) + "."
        return intro + verb + inline(lhs + " = " + f(body)) + "."
