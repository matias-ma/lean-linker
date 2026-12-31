# Growth Factor of Completely Pivoted Hadamard Matrices

[Theorem 1](HadamardQuasipoly/Paper.lean#L57) of Matias Andia’s December 2026 paper gives a lower bound at each sufficiently large order $N=h2^d$ where $h$ is a Hadamard order and $h\le 2^d$. The [construction](HadamardQuasipoly/Theorem.lean#L110) proves the bound with $C=8$ and a single threshold for all $h,d$.

$$
\Gamma_{\mathrm{Had}}(N)\ge N^{(\log_2 N)/4096-8\log\log N}.
$$

## Find a proof

[Paper.lean](HadamardQuasipoly/Paper.lean) states and proves the eight numbered results in manuscript order. Each row links the formulation using the paper’s notation to the corresponding construction. The [proof map](PROOF_MAP.md) gives the intermediate steps and all 13 numbered equations. Names are relative to `HadamardQuasipoly`.

| Result | PDF page | TeX label | Statement | Construction |
| --- | ---: | --- | --- | --- |
| Theorem 1 | 1 | `thm:main` | [`Paper.main`](HadamardQuasipoly/Paper.lean#L57) | [`hadamard_growth`](HadamardQuasipoly/Theorem.lean#L146) |
| Proposition 1 | 3 | `prop:transfer` | [`Paper.transfer`](HadamardQuasipoly/Paper.lean#L67) | [`transfer`](HadamardQuasipoly/Transfer.lean#L341) |
| Lemma 1 | 3 | `lem:compare` | [`Paper.compare_pivots`](HadamardQuasipoly/Paper.lean#L84) | [`compare_pivots`](HadamardQuasipoly/Transfer/Comparison.lean#L33) |
| Lemma 2 | 4 | `lem:walsh` | [`Paper.walsh_prefix`](HadamardQuasipoly/Paper.lean#L100) | [`walsh_prefix`](HadamardQuasipoly/Transfer/Sylvester.lean#L260) |
| Proposition 2 | 8 | `prop:sign` | [`Paper.sign_encoding`](HadamardQuasipoly/Paper.lean#L121) | [`sign_encoding`](HadamardQuasipoly/Encoding.lean#L397) |
| Lemma 3 | 8 | `lem:rounding` | [`Paper.rounding`](HadamardQuasipoly/Paper.lean#L133) | [`rounding`](HadamardQuasipoly/Encoding/Rounding.lean#L316) |
| Lemma 4 | 10 | `lem:binary` | [`Paper.binary`](HadamardQuasipoly/Paper.lean#L150) | [`binary`](HadamardQuasipoly/Encoding/Bounds.lean#L495) |
| Proposition 3 | 12 | `prop:real` | [`Paper.real_sources`](HadamardQuasipoly/Paper.lean#L161) | [`real_sources`](HadamardQuasipoly/Sources.lean#L553) |

The entrywise maximum, growth factor, and Hadamard maximum are defined [directly](HadamardQuasipoly/Paper.lean#L18). Lean proves that these definitions agree with those used in the construction. In particular, complete pivoting makes the magnitude of the first pivot equal to the initial maximum. This justifies the normalization in Proposition 2 and Lemma 3.

The correspondence covers the numbered results and the proof of Theorem 1. Lean starts indices at zero and supplies explicit constants for the asymptotic bounds. In Section 4 the paper cites Shah and Urschel for a choice of orthogonal matrices. [The amplifier proof](AMPLIFIER.md) establishes that input independently. The upper bound mentioned after Theorem 1 is a separate consequence. [`quasipolynomial`](HadamardQuasipoly/Theorem.lean#L171) uses Wilkinson’s bound, which suffices for that conclusion. Historical claims, conjectures and external articles are outside the audit.

## Check the project

With Elan installed, run the following in this directory. The project pins Lean 4.20.0 and mathlib `c211948581bde9846a99e32d97a03f0d5307c31e`.

```sh
export LEAN_NUM_THREADS=1
lake exe cache get
lake build
lake env lean CheckProofs.lean
lake env lean --run Replay.lean
```

The thread limit reduces memory use. The cache command downloads precompiled dependencies. [CheckProofs.lean](CheckProofs.lean) prints the eight statements, checks their proof dependencies, and checks that the main construction uses all seven intermediate results and the amplifier proof. The library audit rejects local axioms and any transitive axiom outside `propext`, `Classical.choice`, and `Quot.sound`. [Replay.lean](Replay.lean) loads external dependencies into a fresh environment and resubmits the library to Lean’s kernel.

The comparison used these SHA-256 digests.

| File | SHA-256 |
| --- | --- |
| December 2026 paper PDF | `c743955675fcc60cd3ad0c4e3fa6e4651a490d73a2056cfce6c8b70e4de9b4a0` |
| Manuscript source `main.tex` | `bee6a9e3cde407d9c26c9278a313a5b45f55d26cf09ae0bead25b0c76d070480` |
