# Reading the formal proof

The [table of results](README.md#find-a-proof) links the eight manuscript labels
to their Lean statements. This guide follows the argument in the order a reader
can check it. Links to auxiliary steps include private lemmas. The names below
are relative to the namespace `HadamardQuasipoly`.

## Numbered equations

| Equation | Page | Mathematical step | Lean |
| --- | ---: | --- | --- |
| (1) | 2 | Schur complement entry | [`schur_entry`](HadamardQuasipoly/Basic.lean#L286) |
| (2) | 2 | Block inverse with two outer factors | [`block_inverse`](HadamardQuasipoly/BlockInverse.lean#L174) |
| (3) | 3 | Maximum over proper prefixes | [`psi`](HadamardQuasipoly/Basic.lean#L360) |
| (4) | 3 | Lower bound on the scale $s$ | [`Paper.transfer`](HadamardQuasipoly/Paper.lean#L67), [`Transfer.budget_bounds`](HadamardQuasipoly/Transfer.lean#L305) |
| (5) | 4 | Zero column sum on the preparatory rows after taking the tensor product | [`Transfer.inner_sum`](HadamardQuasipoly/Transfer/Layout.lean#L83) |
| (6) | 5 | All-ones submatrix | [`Transfer.ones`](HadamardQuasipoly/Transfer/Layout.lean#L126) |
| (7) | 5 | Blocks of $H$ and their orthogonality | [`Transfer.Design.raw`](HadamardQuasipoly/Transfer/Layout.lean#L474), [`Transfer.Design.raw_had`](HadamardQuasipoly/Transfer/Layout.lean#L477) |
| (8) | 6 | Alternating signs | [`Transfer.sigma`](HadamardQuasipoly/Transfer/Layout.lean#L344) |
| (9) | 9 | Strict gap before rounding | [`normalized_bounds`](HadamardQuasipoly/Encoding/Rounding.lean#L75) |
| (10) | 9 | Neumann series and inverse bound | [`nearby_inverse`](HadamardQuasipoly/Encoding/Stability.lean#L22) |
| (11) | 9 | Entrywise ceiling and binary digits | [`Expansion`](HadamardQuasipoly/Encoding/Chains.lean#L164), [`binary_expansion`](HadamardQuasipoly/Encoding/Chains.lean#L197) |
| (12) | 10 | Schur complement of one gadget | [`half_residual`](HadamardQuasipoly/Encoding/Chains.lean#L30) |
| (13) | 10 | Chains and their right border | [`chains`](HadamardQuasipoly/Encoding/Chains.lean#L251), [`chainRight`](HadamardQuasipoly/Encoding/Chains.lean#L298) |

## Conventions and preliminary identities

| In the paper | In Lean |
| --- | --- |
| $A\in\mathbb R^{n\times n}$ | [`Mat`](HadamardQuasipoly/Basic.lean#L25) stores entries as a function on pairs of natural numbers. The active square is $0\le i,j<n$. [`leading`](HadamardQuasipoly/Basic.lean#L247) restricts it to a matrix on `Fin n`. |
| $A^{(k)}$ | [`stage`](HadamardQuasipoly/Basic.lean#L31) keeps the original indices. [`tail`](HadamardQuasipoly/Elimination.lean#L208) shifts the active corner back to zero. |
| $p_{k+1}(A)$ | The absolute value of `pivot A k`. [`pivot`](HadamardQuasipoly/Basic.lean#L36) is signed. |
| Complete pivoting | [`CP`](HadamardQuasipoly/Basic.lean#L39) requires nonzero pivots and compares with every remaining entry, allowing ties. [`PrefixCP`](HadamardQuasipoly/Elimination.lean#L57) imposes these conditions only for the specified prefix. |
| $g(A)$ | [`growth`](HadamardQuasipoly/Basic.lean#L48) uses the largest pivot magnitude divided by $\lvert A_{11}\rvert$. [`CP.initial_max`](HadamardQuasipoly/Maxima.lean#L128) and [`CP.elimination_max`](HadamardQuasipoly/Maxima.lean#L146) identify both quantities with the entrywise maxima for a nonempty CP matrix. |
| $\lVert\cdot\rVert$ | The matrix norm in the estimates is mathlib’s Euclidean operator norm, selected by `Matrix.L2OpNorm`. |
| $\psi(A),\chi(A)$ | [`psi`](HadamardQuasipoly/Basic.lean#L360) and [`chi`](HadamardQuasipoly/Sources/Middle.lean#L20) are finite maxima over $0\le k<n$, including the empty prefix. [`empty_inverse_norm`](HadamardQuasipoly/Basic.lean#L356) handles $k=0$. |
| Hadamard matrices | [`Had`](HadamardQuasipoly/Basic.lean#L111) uses signs and row orthogonality. [`Had.gram`](HadamardQuasipoly/Maxima.lean#L154) gives $HH^\top=NI$. [`HadamardOrder`](HadamardQuasipoly/Basic.lean#L148) requires a positive order. |
| $\Gamma_{\rm Had}(N)$ | [`gammaHad`](HadamardQuasipoly/Maxima.lean#L51) maximizes over finite sign arrays satisfying both predicates. The auxiliary default is zero. [`gammaHad_attained`](HadamardQuasipoly/Maxima.lean#L91) proves actual attainment for each Hadamard order. |
| “Sufficiently large” | `∀ᶠ n in atTop` means that there is a threshold beyond which the statement holds for every $n$. |

[`schur_entry`](HadamardQuasipoly/Basic.lean#L286) proves the entry formula from linear elimination on columns.
[`block_inverse`](HadamardQuasipoly/BlockInverse.lean#L174) has the outer factors with the signs used in the paper.
[`outer_rows`](HadamardQuasipoly/BlockInverse.lean#L124) and [`outer_cols`](HadamardQuasipoly/BlockInverse.lean#L167) give their exact norms for nonempty trailing blocks.
[`sharp_prefix_inverse`](HadamardQuasipoly/BlockInverse.lean#L194) applies the estimate to a reindexed leading block.

The preliminary estimates are [`had_last_pivot`](HadamardQuasipoly/Maxima.lean#L164), [`had_growth_min`](HadamardQuasipoly/Maxima.lean#L174),
[`Had.condition_one`](HadamardQuasipoly/Maxima.lean#L190) and [`wilkinson`](HadamardQuasipoly/Wilkinson.lean#L291). The last one proves the Wilkinson bound used for precision in Lemma 3.
Historical computations and conjectures mentioned in the introduction are outside
the proof of Theorem 1.

## Section 2 · Transfer to a Hadamard matrix

### Lemma 1 · [`compare_pivots`](HadamardQuasipoly/Transfer/Comparison.lean#L33)

[`ColumnCondition`](HadamardQuasipoly/Transfer/Comparison.lean#L18) expresses the alternatives of a small column and a column
$T\xi$ with $\lVert\xi\rVert_1\le s$. [`column_stages`](HadamardQuasipoly/Elimination.lean#L33) transports the linear
combination through elimination. Terms on eliminated columns vanish.
The remaining entries use [`schur_bound`](HadamardQuasipoly/Basic.lean#L320) with the two different border bounds
and then [`weighted_psi`](HadamardQuasipoly/Basic.lean#L394). The signed identity for each pivot implies the
magnitude identity in the statement.

### Lemma 2 · [`walsh_prefix`](HadamardQuasipoly/Transfer/Sylvester.lean#L260)

[`stage_signScale_abs`](HadamardQuasipoly/Transfer/Sylvester.lean#L92) removes row and column signs. [`sylvester_prefix`](HadamardQuasipoly/Transfer/Sylvester.lean#L185)
then inducts on the dyadic exponent. For $k\le n$ it restricts to the first half.
For $k>n$ it first gets $n$ complete pivots, clears copies of columns, and applies
the induction hypothesis to [`halfTail`](HadamardQuasipoly/Transfer/Sylvester.lean#L172), the Schur complement scaled by $-1/2$.
[`RestrictedColumn`](HadamardQuasipoly/Transfer/Sylvester.lean#L158) explicitly allows a zero column. Sign vectors are extended
to natural indices, with only their values on the specified square relevant.

### Proposition 1 · [`transfer`](HadamardQuasipoly/Transfer.lean#L341)

1. [`Transfer.inner`](HadamardQuasipoly/Transfer/Layout.lean#L70) is $\widehat W_s\otimes W_{q^2}$. [`Transfer.inner_sum`](HadamardQuasipoly/Transfer/Layout.lean#L83)
   proves the preparatory cancellation. The order in [`sylvester_product`](HadamardQuasipoly/Transfer/Layout.lean#L47) and
   the row and column choices in [`Transfer.ones`](HadamardQuasipoly/Transfer/Layout.lean#L126) give the required all-ones rectangle.
2. [`Transfer.sigma`](HadamardQuasipoly/Transfer/Layout.lean#L344) implements the displayed signs, with alternation off the
   designated rows or columns. [`Transfer.Design.raw`](HadamardQuasipoly/Transfer/Layout.lean#L474) takes the permuted outer
   Hadamard matrix and applies the row signs in the last block row. The labels
   stay fixed when the columns of $K$ are permuted.
3. [`Transfer.Layout.preparatory`](HadamardQuasipoly/Transfer.lean#L39) applies Lemma 2. [`Transfer.Layout.clear_early`](HadamardQuasipoly/Transfer.lean#L75)
   subtracts the corresponding preparatory column. [`Transfer.Layout.clear_last`](HadamardQuasipoly/Transfer.lean#L92)
   adds the other $s-1$ columns. [`Transfer.Layout.planted_block`](HadamardQuasipoly/Transfer.lean#L166) and
   [`Transfer.Layout.planted_columns`](HadamardQuasipoly/Transfer.lean#L180) give $sT$ and the column alternatives,
   including $(s-1)t_j\pm t_{j'}$.
4. [`sign_moment`](HadamardQuasipoly/Transfer/Concentration.lean#L27) factors the exponential moment. [`sign_tail`](HadamardQuasipoly/Transfer/Concentration.lean#L96) applies Markov
   with both signs. [`balanced_tail`](HadamardQuasipoly/Transfer/Concentration.lean#L137) conditions on exactly half the signs
   being positive, at cost at most $b+1$. [`placement_threshold`](HadamardQuasipoly/Transfer/Concentration.lean#L244) gives the union
   bound $1/(4N)<1$ at $t=\sqrt{8s\log(2N)}$. [`place_columns`](HadamardQuasipoly/Transfer/Concentration.lean#L281) chooses a single
   permutation satisfying every row and column test. The probabilities are expressed
   as finite counts, clearing the positive denominators.
5. For $M=1+t$, [`Transfer.budget_bounds`](HadamardQuasipoly/Transfer.lean#L305) uses $s\ge16m^2\psi(T)^2\log(2N)$
   to prove $M\ge2$ and $Mm\psi(T)\le s$. Lemma 1 certifies the planted pivots.
   [`complete_block`](HadamardQuasipoly/Elimination.lean#L194) permutes the remaining rows and columns and preserves the
   entire leading square. [`Planted`](HadamardQuasipoly/Transfer.lean#L266) records the cut $(s-1)q^2$, every entry of
   the new leading block, every signed pivot and $g(H)\ge s g(T)$.

## Section 3 · Encoding a real matrix in signs

### Lemma 3 · [`rounding`](HadamardQuasipoly/Encoding/Rounding.lean#L316)

[`first_column`](HadamardQuasipoly/Encoding/Rounding.lean#L22) makes the first entry positive. [`normalized_bounds`](HadamardQuasipoly/Encoding/Rounding.lean#L75) uses
$d_i=1-i/(8n)$ for **zero-based** $i$. The strict margin is at least
$7p_{i+1}(A)/(64n)\ge7/(64n^2)$. [`normalized_inverse_bound`](HadamardQuasipoly/Encoding/Rounding.lean#L154) gives the
factor $(8/7)^2$. [`bits`](HadamardQuasipoly/Encoding/Rounding.lean#L195) is $\lceil(\log n/\log 2)^2\rceil$ and
[`gridRound`](HadamardQuasipoly/Encoding/Rounding.lean#L197) rounds to a nearest point of the dyadic grid.

[`precision`](HadamardQuasipoly/Encoding/Rounding.lean#L216) applies Wilkinson to get $4096n^6g(A)^2\le2^\ell$ for large $n$.
[`nearby_inverse`](HadamardQuasipoly/Encoding/Stability.lean#L22) uses the Neumann series. [`border_product_change`](HadamardQuasipoly/Encoding/Stability.lean#L113) and
[`rounded_stages`](HadamardQuasipoly/Encoding/Stability.lean#L208) compare the three factors in the Schur entry formula.
The explicit error bound $1/(128n^2)$ leaves the pivots strictly maximal.
The result gives the half-pivot bound, inverse factor 4, half-growth bound
and $\psi(C)\le8\psi(A)\le8n$. [`OnGrid`](HadamardQuasipoly/Encoding/Rounding.lean#L277) includes the open lower endpoint
and closed upper endpoint.

### Lemma 4 · [`binary`](HadamardQuasipoly/Encoding/Bounds.lean#L495)

[`binary_expansion`](HadamardQuasipoly/Encoding/Chains.lean#L197) starts at $E_0=\lceil C\rceil$ and subtracts binary
digits. [`Expansion.binaryMatrix`](HadamardQuasipoly/Encoding/Chains.lean#L316) orders the gadgets by column and then by digit.
[`half_pivots`](HadamardQuasipoly/Encoding/Chains.lean#L26) and [`half_residual`](HadamardQuasipoly/Encoding/Chains.lean#L30) give $1,-1,2$ and the update $-yx^\top/2$.
[`Expansion.panel_step`](HadamardQuasipoly/Encoding/Chains.lean#L425) halves the remaining right-hand entries in the same
chain and updates the one affected column in the lower block.
[`Expansion.prefix_decreases`](HadamardQuasipoly/Encoding/Chains.lean#L222) and [`Expansion.prefix_bound`](HadamardQuasipoly/Encoding/Chains.lean#L228) control the
intermediate entries. [`Expansion.binary_tail`](HadamardQuasipoly/Encoding/Chains.lean#L502) identifies the full remainder.

[`Chain.one_block`](HadamardQuasipoly/Encoding/Bounds.lean#L145) writes $G^{-1}h$ and $g=G^{-1}e_3$ in coordinates.
The Gram identity is the scalar equality $\lVert Gv\rVert^2=\lVert v\rVert^2+(\sum v_i)^2$.
The running sum resets between chains. [`Chain.previous_norm`](HadamardQuasipoly/Encoding/Bounds.lean#L197)
and [`Chain.full_blocks`](HadamardQuasipoly/Encoding/Bounds.lean#L213) give the two triangle inequalities in the proof and
the factor $1+2\lVert g\rVert^2=5/2$. [`Chain.energy_bound`](HadamardQuasipoly/Encoding/Bounds.lean#L252) handles a cut
through a gadget, including the two-by-two inverse bound of 2.
[`Expansion.right_norm`](HadamardQuasipoly/Encoding/Bounds.lean#L357) and [`Expansion.lower_norm`](HadamardQuasipoly/Encoding/Bounds.lean#L382) give $\sqrt{\ell}$ and
the bound $n\sqrt{\ell}$ for the two borders. The resulting bound is
$\psi(D)\le13n\ell\psi(C)$.

### Proposition 2 · [`sign_encoding`](HadamardQuasipoly/Encoding.lean#L397)

[`enlarged`](HadamardQuasipoly/Encoding.lean#L17) and [`signMatrix`](HadamardQuasipoly/Encoding.lean#L24) implement the larger sign border.
[`Border.fixed`](HadamardQuasipoly/Encoding.lean#L36) proves that eliminating the two identity blocks leaves
the other entries unchanged. [`Border.sign_tail`](HadamardQuasipoly/Encoding.lean#L94) gives $-2D$.
[`Border.copy_column`](HadamardQuasipoly/Encoding.lean#L198) and [`Border.copy_row`](HadamardQuasipoly/Encoding.lean#L207) identify the selected columns
and rows used for the inverse estimate. [`Border.late_norm`](HadamardQuasipoly/Encoding.lean#L246) uses the two
$\sqrt2$ bounds. [`Expansion.encoded_psi`](HadamardQuasipoly/Encoding.lean#L317) gives
$\psi(T)\le18n\ell\psi(C)\le144n^2\ell$. Since $m=3(3\ell+1)n+1\ge n\ell$
and $\ell$ tends to infinity by [`bits_tendsto`](HadamardQuasipoly/Encoding.lean#L366), [`encoding_littleO`](HadamardQuasipoly/Encoding.lean#L379) gives
$144n^2\ell=o(m^2)$. Applying this estimate with constant 1 gives the required
$\psi(T)\le m^2$ for all sufficiently large $n$. [`Expansion.encoded_growth`](HadamardQuasipoly/Encoding.lean#L287)
supplies the factor 2 that compensates for rounding.

## Section 4 · Real sources and the prescribed order

### The choice of orthogonal matrices

[`amplifier`](HadamardQuasipoly/Sources/Amplifier.lean#L233) is the displayed $4\times4$ array of $n\times n$ blocks.
[`AmplifierData`](HadamardQuasipoly/Sources/Amplifier.lean#L247) records orthogonality, complete pivoting, the norm bounds,
the pivots and the Schur complements after $2n$ and $3n$ steps.
The [separate proof of the choice](AMPLIFIER.md) fills the one place
where the paper appeals to Shah and Urschel’s Proposition 7.11.
The four-block matrix and the transposed iteration are those of the manuscript.

The preceding discussion of the original iteration is formalized separately.
[`inverse_first_entries`](HadamardQuasipoly/Sources/Untransposed.lean#L53) gives the first $n$ entries of each relevant inverse row.
[`inverse_row_amplification`](HadamardQuasipoly/Sources/Untransposed.lean#L82) and [`last_row_psi`](HadamardQuasipoly/Sources/Seed.lean#L89) give the two lower bounds.
[`untransposed_exists`](HadamardQuasipoly/Sources/Untransposed.lean#L179) constructs a sequence, and
[`Untransposed.inverse_superpolynomial`](HadamardQuasipoly/Sources/Untransposed.lean#L225) and [`Untransposed.psi_superpolynomial`](HadamardQuasipoly/Sources/Untransposed.lean#L254)
show that each quantity divided by any fixed power of the order tends to infinity.
[`inverse_column_amplification`](HadamardQuasipoly/Sources/Untransposed.lean#L107) identifies the column that appears after transposition.

### Proposition 3 · [`real_sources`](HadamardQuasipoly/Sources.lean#L553)

1. [`seed_choice`](HadamardQuasipoly/Sources/Seed.lean#L275) chooses $t=(\alpha-1)/(n_0-\alpha)$ for $A_0=(I+tJ)/(1+t)$.
   [`seed_cp`](HadamardQuasipoly/Sources/Seed.lean#L149) proves complete pivoting. [`seed_coercive`](HadamardQuasipoly/Sources/Seed.lean#L204) and [`seed_lower`](HadamardQuasipoly/Sources/Seed.lean#L221)
   give the quadratic-form bounds $A_0\succeq I/(1+t)\succeq I/2$ on every prefix.
   [`reciprocal_pivot_le_inverse`](HadamardQuasipoly/Sources/Seed.lean#L81) and [`seed_inverse_bound`](HadamardQuasipoly/Sources/Seed.lean#L228) compare the reciprocal
   pivot with the inverse norm and then with 2. Hence [`seed_min`](HadamardQuasipoly/Sources/Seed.lean#L246) gives the pivot
   floor $1/2$. Using [`chi_le_norm_psi`](HadamardQuasipoly/Sources/Seed.lean#L253), [`seed_bounds`](HadamardQuasipoly/Sources/Seed.lean#L263) yields
   $\psi(A_0)\le6$ and $\chi(A_0)\le6\alpha(n_0)$.
2. [`Tower`](HadamardQuasipoly/Sources.lean#L302) records $n_i=4^i n_0$, the seed and every step $A_{i+1}=B(A_i^\top)$.
   Transposition preserves elimination and growth by [`stage_tr`](HadamardQuasipoly/Sources/Amplifier.lean#L120) and
   [`growth_transpose`](HadamardQuasipoly/Sources/Amplifier.lean#L132). [`Tower.growth_step`](HadamardQuasipoly/Sources.lean#L387) uses the last Schur complement
   $\lambda A_i^\top$ with $\lambda=\gamma^2/\lVert A_i\rVert$.
   [`amplification_lower`](HadamardQuasipoly/Sources.lean#L22) bounds $\lambda$ below by $n^{1/4}/(3(\log n)^3)$.
   [`alpha_littleO`](HadamardQuasipoly/Sources.lean#L50) proves $n/\alpha=o(n)$. [`amplification_loss`](HadamardQuasipoly/Sources.lean#L63) gives
   $n/\lambda=o(n)$ uniformly in the input norm. [`Tower.lambda_littleO`](HadamardQuasipoly/Sources.lean#L348)
   specializes it to the actual sequence.
   [`Tower.growth_product`](HadamardQuasipoly/Sources.lean#L404) multiplies the step bounds.
   [`Tower.growth_sum`](HadamardQuasipoly/Sources.lean#L422) takes the logarithm of the product.
   [`amplification_sum`](HadamardQuasipoly/Sources.lean#L456) bounds the loss by replacing each $\log\log n_j$
   with $\log\log n_i$. [`quadratic_term`](HadamardQuasipoly/Sources.lean#L469) completes the square.
   [`Tower.cumulative_growth`](HadamardQuasipoly/Sources.lean#L483) and [`Tower.growth_eventually`](HadamardQuasipoly/Sources.lean#L521) give the coefficient
   $1/(16\log 2)$ in the logarithmic bound. [`growth_power_iff`](HadamardQuasipoly/Sources.lean#L545)
   converts it to $g(A_i)\ge n_i^{(\log_2 n_i)/16-7\log\log n_i}$.
3. [`interpolation`](HadamardQuasipoly/Sources/Middle.lean#L18) is $F_k(A)=A_{[k]}^{-1}A_{1:k,:}$. For the first $2n$
   pivots, [`amplifier_identity_prefix`](HadamardQuasipoly/Sources/Amplifier.lean#L291) identifies the identity. For the next
   $n$, [`middle_inverse`](HadamardQuasipoly/Sources/Middle.lean#L164) takes the Schur complement $-\alpha^2 W_{[j]}$.
   [`complementary_geometry`](HadamardQuasipoly/Sources/Middle.lean#L84) uses the upper-right block $U$ to prove both
   Gram identities, equality of the squared least singular values and
   $(W^{(j)})^{-1}=R^\top$. [`central_inverse_bound`](HadamardQuasipoly/Sources/Middle.lean#L121) compares the inverse
   norm to the next pivot. [`first_three_psi`](HadamardQuasipoly/Sources/Middle.lean#L219) and [`first_three_chi`](HadamardQuasipoly/Sources/Middle.lean#L253)
   include the endpoint $j=0$. [`head_inverse`](HadamardQuasipoly/Sources/Middle.lean#L209) covers $j=n$.
4. For $r=3n+k$, [`inputMap`](HadamardQuasipoly/Sources/Late.lean#L26) is the matrix $E$. [`late_right`](HadamardQuasipoly/Sources/Late.lean#L43) and [`late_left`](HadamardQuasipoly/Sources/Late.lean#L65)
   give the actual borders. [`transposed_interpolation`](HadamardQuasipoly/Sources/Middle.lean#L47) turns the product on
   the right into $E F_k(A)^\top$. [`late_inverse_identity`](HadamardQuasipoly/Sources/Late.lean#L161) and [`late_inverse`](HadamardQuasipoly/Sources/Late.lean#L197)
   implement block inversion. [`solve_interpolation`](HadamardQuasipoly/Sources/Late.lean#L245) and
   [`late_interpolation_identity`](HadamardQuasipoly/Sources/Late.lean#L269) solve for $F_r(B)$ by elimination.
   [`full_residual_norm`](HadamardQuasipoly/Sources/Amplifier.lean#L176) bounds the zero-padded Schur complement in that formula.
5. [`amplifier_recurrences`](HadamardQuasipoly/Sources/Late.lean#L406) proves the two displayed big-O estimates
   with explicit constants, writing $B=B(A^\top)$.

$$
\begin{aligned}
\psi(B)&\le \frac{12n}{\alpha^2}+\frac{12\psi(A)}{\lambda}
              +\frac{12\beta}{\lambda^2}\bigl(\psi(A)+\chi(A)\bigr),\\
\chi(B)&\le \frac{36n}{\alpha}+\frac{n+4\alpha\psi(A)}{\lambda}.
\end{aligned}
$$

[`SourceState`](HadamardQuasipoly/Sources.lean#L205) carries the simultaneous hypotheses $\psi(A)\le n$ and
$\chi(A)\le n(\log n)^3$. [`scale_ratios`](HadamardQuasipoly/Sources.lean#L123) gives $1\le\lambda\le\alpha$ and
$\alpha/\lambda\le3(\log n)^2$. The last two estimates in the manuscript
are proved with the following constants.

$$
\begin{aligned}
\psi(B)&\le \frac{12n}{\alpha^2}+\frac{12n}{\lambda}
        +\frac{24\beta n(\log n)^3}{\lambda^2}
        \le264n^{3/4}(\log n)^8,\\
\chi(B)&\le \frac{41\alpha n}{\lambda}\le123n(\log n)^2.
\end{aligned}
$$

[`psi_terms`](HadamardQuasipoly/Sources.lean#L170) substitutes the induction hypotheses. [`psi_step`](HadamardQuasipoly/Sources.lean#L181) bounds
the three terms using $\beta\le\alpha$ and the lower bound on $\lambda$.
[`psiLoss_eq`](HadamardQuasipoly/Sources.lean#L81) and [`psiLoss_littleO`](HadamardQuasipoly/Sources.lean#L92) identify the result and prove it is
$o(n)$. [`chi_terms`](HadamardQuasipoly/Sources.lean#L149) and [`chi_step`](HadamardQuasipoly/Sources.lean#L164) give the two inequalities for $\chi$.
[`state_step`](HadamardQuasipoly/Sources.lean#L229) closes the induction at order $4n$. The bounds along the
sequence are [`Tower.psi_next`](HadamardQuasipoly/Sources.lean#L359), [`Tower.psi_littleO`](HadamardQuasipoly/Sources.lean#L366) and [`Tower.chi_next`](HadamardQuasipoly/Sources.lean#L380).
[`tower_exists`](HadamardQuasipoly/Sources.lean#L309) constructs the whole sequence with these properties.

### Theorem 1 · [`hadamard_growth`](HadamardQuasipoly/Theorem.lean#L146)

- [`split_maximal`](HadamardQuasipoly/Order.lean#L59) and [`factor_order`](HadamardQuasipoly/Order.lean#L82) take the largest divisor $r=2^a$ of
  $2^d$ with $r^2\le N$. They give $N=br$, $b\ge r$ and $\sqrt N/2\le r\le\sqrt N$ using $h\le 2^d$.
  [`HadamardOrder.doublePow`](HadamardQuasipoly/Order.lean#L40) constructs the remaining Hadamard factor by
  iterated tensor doubling.
- [`ready_sources`](HadamardQuasipoly/Theorem.lean#L46) fixes a dyadic seed and a starting index before choosing $N$. [`choose_source_index`](HadamardQuasipoly/Order.lean#L169) takes the largest available $n_i$
  below $r^{1/8}/(\log N)^3$. [`dyadicCeil_least`](HadamardQuasipoly/Order.lean#L29) and [`dyadicCeil_bounds`](HadamardQuasipoly/Order.lean#L20)
  verify the choice of the least power of two $q\ge m$ and $q<2m$.
- [`signOrder_bound`](HadamardQuasipoly/Order.lean#L226), [`sign_budget`](HadamardQuasipoly/Order.lean#L250) and [`budget_fits`](HadamardQuasipoly/Order.lean#L277) bound
  $16q^2m^6\log(2N)$ first by a constant times $n^8(\log N)^{17}$ and then by $r$.
  [`dyadic_quotient`](HadamardQuasipoly/Order.lean#L108) supplies $s=r/q^2$. [`prescribed_transfer`](HadamardQuasipoly/Theorem.lean#L20) applies
  Proposition 1 at exactly $N$.
- [`log_fit`](HadamardQuasipoly/Order.lean#L196) bounds the log rounding loss by $\log 4$.
  [`growth_coefficient`](HadamardQuasipoly/Theorem.lean#L88) compares the two exponents after taking logarithms.
  With $u=\log n$ and $L=\log N$, maximality gives $L-16u\le82\log L$.
  Multiplication by $L+16u\le17L$ bounds the loss in the square.
  [`main_bound`](HadamardQuasipoly/Theorem.lean#L110) combines this with Proposition 3 and the transfer
  to get $\Gamma_{\rm Had}(N)\ge g(A_i)\ge N^{(\log_2 N)/4096-8\log\log N}$.
  [`hadamard_growth`](HadamardQuasipoly/Theorem.lean#L146) chooses one absolute constant and
  one threshold for all $N,h,d$. The consequences are
  [`quasipolynomial`](HadamardQuasipoly/Theorem.lean#L171), [`fixed_factor`](HadamardQuasipoly/Theorem.lean#L189) and [`dyadic_growth`](HadamardQuasipoly/Theorem.lean#L208).
