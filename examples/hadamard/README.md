# Reading the Hadamard example

The [paper](paper/main.pdf) numbers pivots starting at one. The English readings follow Lean, which starts at zero and uses signed pivots. So the paper's $p_{k+1}(A)$ is the absolute value of `pivot A k`. A block of size $k$ still has size $k$ in both conventions. Unsubscripted logarithms are natural.

[links.json](links.json) pairs each LaTeX label with a statement in [Paper.lean](lean/HadamardQuasipoly/Paper.lean). Each proof in that module applies a theorem elsewhere in the project. **Construction** opens that theorem. Its statement can give more information or use a different normalization.

| Paper | Lean statement | What to compare in the [English readings](readings.tex) |
| --- | --- | --- |
| Theorem 1, p. 1 | [Paper.main](lean/HadamardQuasipoly/Paper.lean#L57) | One constant and one threshold work for every admissible order. The statement gives a lower bound. |
| Proposition 1, p. 3 | [Paper.transfer](lean/HadamardQuasipoly/Paper.lean#L67) | With $r=(s-1)q^2$, we have $r+m\le N$. The next $m$ pivot magnitudes scale by $s$. The construction also gives the signed identity. |
| Lemma 1, p. 3 | [Paper.compare_pivots](lean/HadamardQuasipoly/Paper.lean#L84) | The two alternatives are chosen separately for each column. Only the first $m$ pivots are covered. |
| Lemma 2, p. 4 | [Paper.walsh_prefix](lean/HadamardQuasipoly/Paper.lean#L100) | The signs need only be specified on the Sylvester square. For each extra column, a single sign or zero applies to the whole restricted column. |
| Proposition 2, p. 8 | [Paper.sign_encoding](lean/HadamardQuasipoly/Paper.lean#L121) | Complete pivoting makes the entrywise maximum equal to the magnitude of the first entry. This explains the construction's hypothesis. |
| Lemma 3, p. 8 | [Paper.rounding](lean/HadamardQuasipoly/Paper.lean#L133) | The pivot bound includes pivot $n$. The inverse bound covers sizes $1$ through $n-1$. The construction also covers size zero. |
| Lemma 4, p. 10 | [Paper.binary](lean/HadamardQuasipoly/Paper.lean#L150) | The expansion is an input. After $3\ell n$ steps the remaining block equals $C$. Lean gives the constant 13 in the bound for $\psi$. |
| Proposition 3, p. 12 | [Paper.real_sources](lean/HadamardQuasipoly/Paper.lean#L161) | Normalization and the bound on $\psi$ hold at every step. The growth estimate holds eventually, with coefficient 7 on the logarithmic loss. |

The [project notes](lean/README.md) explain the axiom audit and kernel replay. They also give the hashes of the PDF and manuscript source used for this example. The audit checks the Lean declarations and their dependencies. The English text and the correspondence with the PDF are editorial.
