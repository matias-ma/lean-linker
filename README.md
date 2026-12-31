# Lean Linker

Click a theorem in a PDF and see the Lean statement that goes with it. You can read the proof, look up a definition, or open **In plain English** to compare the formal statement with a written explanation.

I built this to read a paper and its formalization side by side. If you already have both, the only new work is to match the labels to the declarations and write the explanations.

![Theorem 1 in the Hadamard paper, with the Lean statement and its English reading on the left](docs/reader.png)

## Try it

You need Python 3.10 or newer and Poppler. On macOS you can install both with `brew install python poppler`. On Ubuntu or Debian, use `sudo apt install python3 poppler-utils`. On Windows, run the Linux instructions in WSL and open the printed address in your browser.

From the folder containing `app.py`, run

```sh
python3 app.py
```

Open [127.0.0.1:8719](http://127.0.0.1:8719) and keep the terminal open. Press Ctrl+C to stop. If the port is busy, use `python3 app.py 0` and follow the address it prints.

The included [paper](examples/hadamard/paper/main.pdf) is *Growth Factor of Completely Pivoted Hadamard Matrices* by Matias Andia. Try **Lemma 3** in the dropdown. Expand **In plain English** and compare the two ranges for the pivot and inverse bounds. Click **Construction** to see the underlying rounding theorem. It also handles the empty leading block. Escape takes you back.

- Pinch over the page to zoom, or click the percentage. Drag the divider to resize the panes. Double-click it to reset.
- Use ⌘K or Ctrl+K to search the example's Lean index. **Original PDF** opens the full paper for printing or text search.
- On a Mac, you can also double-click **Open lean linker.command**. If you prefer a native window and have the Xcode command line tools, run `sh desktop/build.sh` once. Keep the app next to `app.py`.

Reading the example works offline once Python and Poppler are installed. The [Lean project](examples/hadamard/lean), [index](examples/hadamard/statements.json), PDF, LaTeX labels and math fonts are included. You only need Lean to run checks or rebuild the index.

## Link your own paper

Start with one result you know well. The following files make a working one-theorem reader using the included proof. Replace the paths and names with yours when you're ready. You can keep your paper and Lean project where they are.

### 1. Point to the paper and proof

Make a folder called `profiles/mine` inside Lean Linker. Save this as `profiles/mine/paper.json`.

```json
{
  "slug": "My paper",
  "root": "../../examples/hadamard",
  "pdf": "paper/main.pdf",
  "aux": "paper/main.aux",
  "project": "lean",
  "namespace": "HadamardQuasipoly.Paper",
  "source": "HadamardQuasipoly/Paper.lean",
  "kinds": {"thm": "Theorem", "lem": "Lemma", "prop": "Proposition"}
}
```

`root` is relative to the folder containing `paper.json`, or you can use an absolute path. The PDF, AUX file and Lake project folder are relative to `root`. The Lean source is relative to the Lake project, where `lean-toolchain` lives. Use `""` for the namespace if the declarations are at the top level.

Compile your LaTeX paper until its references settle. Use the PDF and AUX from the same build. Here's the part that matters in the [example source](examples/hadamard/paper/main.tex#L62).

```tex
\begin{theorem}\label{thm:main}
    ...
\end{theorem}
```

The AUX gives the number and page for `thm:main`. The `kinds` entry for `thm` tells the reader to look for “Theorem 1” there. The label stays the same even if you add a theorem earlier.

### 2. Match the label to a declaration

Save this as `profiles/mine/links.json`.

```json
[
  {
    "label": "thm:main",
    "name": "main",
    "title": "Growth at a prescribed order"
  }
]
```

Here `main` means [`HadamardQuasipoly.Paper.main`](examples/hadamard/lean/HadamardQuasipoly/Paper.lean#L57). The title is yours to choose. Each additional theorem, proposition or lemma gets its own object in the array. If it lives in another module, add a `"source"` field on that object. Use the common namespace in `paper.json` and include any remaining namespace components in `name`.

### 3. Attach the English statement

Save the following as `profiles/mine/readings.tex`. Each section starts with `%%` and the exact `name` from `links.json`. Use blank lines between paragraphs, `\(...\)` for inline math and `\[...\]` for a displayed formula. Leave out the LaTeX preamble.

```tex
%% main
There exist \(C\in\mathbb R\) and \(N_0\in\mathbb N\) such that for every
\(N\ge N_0\) and all \(h,d\in\mathbb N\),
if \(\operatorname{HadamardOrder}(h)\), \(N=h\,2^d\)
and \(h\le 2^d\), then
\[
N^{\frac{\log_2 N}{4096}-C\log(\log N)}\le\Gamma(N).
\]
```

Follow the declaration from left to right. Keep the same quantifiers, hypotheses, index ranges and conclusion. Use just enough English to connect the formulas. Write `C\in\mathbb R` when introducing a real variable. In a formula, just use `C`. Use `\operatorname{HadamardOrder}(h)` for a named predicate and leave its definition separate.

### 4. Check the links and open the reader

Run these from the Lean Linker folder.

```sh
python3 app.py --profile profiles/mine --check
python3 app.py --profile profiles/mine 8720
```

Open [127.0.0.1:8720](http://127.0.0.1:8720). Click the shaded heading and compare the displayed Lean, English and paper. Restart after editing a profile. The `profiles/` folder is ignored by Git so you can work on an unpublished paper there.

The first command prints the page, source line and a suggested header such as `%% main 89257f2047d0fc8a`. Paste that header over `%% main` after reviewing the reading. The reader then hides it if the displayed declaration changes. This guard only covers that chunk of source. Recheck the meaning if a definition, section variable or imported result changes.

## Alternatively, ask an AI to do the linking

Give it access to the paper, the existing Lean project and this repository. Replace the bracketed paths and paste the following prompt.

```text
My paper is in [folder with .tex, .pdf and .aux]. Its existing Lean
proof is in [Lake project]. Lean Linker is in [repository].

Create a profile in profiles/mine following the README. Leave my paper
and proof unchanged. Start with [label or result] and then cover the
numbered results that have matching Lean declarations.

For each label, find the actual Lean declaration. Check its namespace,
section variables, definitions, hypotheses and conclusion against the
paper. Record the label, name, title and source in links.json. If the
match is uncertain, missing, weaker or stronger, flag the difference
for me instead of silently treating the claims as equivalent.

Write readings.tex using a %% name header for each linked result.
Transcribe the Lean statement into LaTeX using KaTeX syntax. Add only
the words needed to make sentences. Preserve the order of quantifiers,
hypotheses and conclusions, including exact bounds and index ranges.
Use standard mathematical notation. Write C \in \mathbb{R} for a real
variable and just N for N cast to the reals. Omit Lean type annotations,
coercions and namespace prefixes. Write named predicates with
\operatorname{...}. Use conventional symbols such as \Gamma and \psi.
Leave out definitions, notation advice, proof ideas and commentary.

Run python3 app.py --profile profiles/mine --check. Inspect each
marker, source line and rendered reading. Add the printed source hashes
only after reviewing the translations. Give me the command to open it,
a table of paper labels and Lean names, and any remaining discrepancies.
Say exactly which checks you ran. Don't claim Lean verified the English.
```

## What the checks cover

**Verify** builds the Lake project, replays the source file and asks Lean for the axioms of every linked declaration in that file. A missing report or a dependency on `sorryAx` fails the check. Other additional axioms are shown. **Paper verification** runs `lake build` and the profile's optional audit. Only open trusted projects and profiles. Builds and configured checks run local code.

For the included example, install [Elan](https://github.com/leanprover/elan), then run

```sh
cd examples/hadamard/lean
lake exe cache get
lake build
lake env lean CheckProofs.lean
lake env lean --run Replay.lean
```

The first run downloads the pinned toolchain and dependencies. See [how the eight English readings correspond to Lean](examples/hadamard/README.md). The [proof map](examples/hadamard/lean/PROOF_MAP.md) explains how the eight statements fit together. Lean checks the formal mathematics. Matching it to a paper and translating it into English still require judgment.

## Current limits

- The PDF needs selectable text, numeric page numbers matching physical PDF pages, and headings such as “Lemma 2.3.” If the same words start several lines, set `"margin": 72` in `paper.json` to restrict matches to that many PDF points from the left. Scans and custom numbering need an adapter.
- Ordinary profiles use source text. Use distinct public declaration names and conventional, unindented `theorem` or `lemma` declarations. The reader does a simple search for nearby definitions and proofs. Always check the source line, especially with nested namespaces or local notation.
- The Hadamard example adds a project-specific [Lean exporter](examples/hadamard/Export.lean) for project-wide declaration search, dependency links and the Construction button. If you edit that project's Lean files, run `python3 app.py --reindex` from the repository root. **Automatic rendering** is an approximate view of a helper declaration. **In plain English** is the separately written reading.

Run the reader tests with `python3 -m unittest discover -s tests`. The math renderer is [KaTeX](web/katex/LICENSE).
