# How the amplifier hypothesis is discharged

Section 4 of the manuscript uses [Shah and Urschel, *Entry growth in Gaussian
elimination*, Proposition 7.11](https://arxiv.org/pdf/2608.19189v4#page=16)
to choose $W,Q$. The paper gives the four-block construction and the subsequent
iteration. The existence proof below fills in that citation. It uses Haar
invariance and finite sign moments. This is an independent derivation of the
input needed here, without formalizing the cited article in full.

## The precise input

For every sufficiently large $n$ and every CP matrix $A$ with
$\lVert A\rVert_{\max}=1$ and $\alpha/4\le\lVert A\rVert$, [`SU.choose_amplifier`](HadamardQuasipoly/SU.lean#L165)
gives orthogonal $W,Q$ for which $W$ and $B(A)$ are CP. It gives
$\lVert B(A)\rVert_{\max}=1$, $\alpha\le\lVert B(A)\rVert\le3\alpha$,
and the required pivot and Schur identities. The manuscript also bounds
$\lVert A\rVert$ above by $3\alpha$. That upper bound enters the growth and
prefix estimates later. The choice itself only needs the lower bound.

[`SU.shah_urschel`](HadamardQuasipoly/SU.lean#L215) packages the result with the threshold quantified.
[`SU.eventually_parameters`](HadamardQuasipoly/SU/Pivots.lean#L250) proves that the size conditions hold eventually.
[CheckProofs.lean](CheckProofs.lean) extracts the orthogonality, complete pivoting,
norm bounds and both Schur identities from [`AmplifierData`](HadamardQuasipoly/Sources/Amplifier.lean#L247).

## 1. A probability estimate for columns of an orthogonal matrix

On the compact real orthogonal group use normalized Haar measure [`SU.law`](HadamardQuasipoly/SU/RandomSigns.lean#L242).
A useful finite estimate is [`SU.sign_moment_bound`](HadamardQuasipoly/SU/RandomSigns.lean#L194). If vectors $v_i$ satisfy

$$
\sum_i\lVert v_i\rVert^2\le R,\qquad
\sum_i\langle v_i,x\rangle^2\le L\lVert x\rVert^2,
$$

then uniform independent signs $\sigma_i$ satisfy

$$
\mathbb E\left\lVert\sum_i\sigma_i v_i\right\rVert^{2p}
\le (R+4pL)^p.
$$

The proof pairs each sign vector with its image under the flip of one
coordinate and sums the resulting bounds over the coordinates.
[`SU.moment_step`](HadamardQuasipoly/SU/RandomSigns.lean#L159) supplies the induction step.

To estimate a column with certain other columns held fixed, rotate its basis
vector to a normalized sign vector supported on the available coordinates.
[`SU.rotate`](HadamardQuasipoly/SU/RandomSigns.lean#L418) uses a reflection fixing the orthogonal complement of the
difference. [`SU.average_right`](HadamardQuasipoly/SU/RandomSigns.lean#L302) uses right invariance, so the finite
average of the rotated tests has the same integral as the original test.
[`SU.column_estimate`](HadamardQuasipoly/SU/Separation.lean#L76) combines this with the moment bound. Freezing columns
does not require an independence assumption about the columns of a Haar matrix.

## 2. Selecting $W$ before the pivot order is known

Write $t=\lceil\sqrt n\rceil$ and $p=\lceil16\log n\rceil$.
[`SU.choose_orthogonal`](HadamardQuasipoly/SU/Simultaneous.lean#L134) gives an orthogonal matrix whose entries have
magnitude at most $\delta=\sqrt{64p/n}$ and which satisfies a uniform
submatrix estimate. Every invertible $m\times m$ submatrix $C$ with
$2t\le m\le n/2$ satisfies

$$
\lVert C^{-1}\rVert_F^2\ge\frac{mn}{1024t}.
$$

To see the uniformity, fix $m$ rows, $m-t$ base columns and $t$ other
columns. Assume the restricted base columns are linearly independent.
Project onto the orthogonal complement of their span.
[`SU.separation_tail`](HadamardQuasipoly/SU/Separation.lean#L365) gives probability at most $32^{-t^2}$ for all
$t$ target columns to have squared distance at least $512t/n$ from the
span, together with base independence. The estimate follows one column at
a time, keeping the base and previous targets fixed. There are at most
$8^n$ triples of subsets. Since $t^2\ge n$, [`SU.failures_prob`](HadamardQuasipoly/SU/Inverse.lean#L34) bounds
the union by $4^{-n}$.

If the inverse violated the displayed lower bound, it would have $t$ rows
with squared norm below $n/(512t)$. Each of these rows pairs to 1 with
its own column and to 0 with the base columns. Cauchy–Schwarz forces the
excluded separation event. This is [`SU.inverse_submatrix`](HadamardQuasipoly/SU/Inverse.lean#L141).
Since the result is uniform over injective row and column selections,
[`SU.choose_ordered`](HadamardQuasipoly/SU/Residual.lean#L182) can permute to CP order while retaining the bounds.

Let $S_k$ denote the zero-padded Schur complement of $W$ and
$s_k=p_{k+1}(W)$. With $m=n-k$, orthogonality identifies the inverse
of the active residual with the transpose of the complementary block.
It gives $1\le\sqrt m\,s_k$. The Frobenius identity in [`SU.frob_complements`](HadamardQuasipoly/SU/Pivots.lean#L50)
relates the residual to the leading inverse,

$$
\lVert S_k\rVert_F^2+k=\lVert W_{[k]}^{-1}\rVert_F^2+m.
$$

Apply the submatrix estimate to the smaller complementary block when
$\min(k,m)\ge2t$. In the remaining ranges the pivot floor suffices.
[`SU.residual_pivots`](HadamardQuasipoly/SU/Residual.lean#L324) gives the two bounds used in the entry comparisons,

$$
1\le\sqrt n\,s_k,\qquad k\le128 n^{5/4}s_k.
$$

## 3. One rotation for all entries and all steps

Fix the ordered $W$, its residuals $S_k$ and $D=A/\lVert A\rVert$.
For fixed vectors $x,y$ and matrix $M$, we need two tests on the same $Q$,

$$
\begin{aligned}
\lvert x^\top Q y\rvert
    &\le\lVert x\rVert\lVert y\rVert\delta,\\
\left\lvert x^\top Q^\top M Qy
     -\frac{\operatorname{tr}M}{n}x^\top y\right\rvert
    &\le6\lVert x\rVert\lVert y\rVert\lVert M\rVert_F\delta^2.
\end{aligned}
$$

[`SU.linear_tail`](HadamardQuasipoly/SU/Concentration.lean#L108) bounds the probability of failing the first test by
$4^{-p}$. For $x\perp y$, [`SU.rotate_pair`](HadamardQuasipoly/SU/Concentration.lean#L232) reduces to two coordinate
vectors. [`SU.image_bound`](HadamardQuasipoly/SU/Concentration.lean#L179) bounds the coordinates of $M^\top Qx$
using the linear test on the columns of $M$. In [`SU.axis_tail`](HadamardQuasipoly/SU/Concentration.lean#L204) the
column $Qx$ stays fixed while the same estimate is applied to $Qy$.
[`SU.off_tail`](HadamardQuasipoly/SU/Concentration.lean#L248) gives failure probability at most
$(n+1)4^{-p}$ for the resulting bilinear estimate.

For two unit vectors $u,v$, their sum and difference are perpendicular.
Applying the bilinear bound in both orders gives [`SU.diagonal_difference`](HadamardQuasipoly/SU/Concentration.lean#L306).
Average over $v=e_i$ and use [`SU.trace_form`](HadamardQuasipoly/SU/Concentration.lean#L298) to obtain the trace term.
Decomposing a general pair into parallel and perpendicular parts now gives
[`SU.form_tail`](HadamardQuasipoly/SU/Concentration.lean#L417) with failure probability at most $(2n+1)(n+1)4^{-p}$.
Invariance under inversion gives the same estimates for $Q^\top$.

[`SU.EntryTests`](HadamardQuasipoly/SU/Simultaneous.lean#L233) collects all the required cases. For each triple of
indices $(k,i,j)$ there are ten tests, counting the endpoint projection
$P_n$ separately. [`SU.total_cost`](HadamardQuasipoly/SU/Simultaneous.lean#L69) shows that even sixteen tests per
triple have combined failure probability less than $1/2$ by a union bound.
[`SU.choose_rotation`](HadamardQuasipoly/SU/Simultaneous.lean#L244) therefore chooses one $Q$ that works throughout.
No independence between tests is used.

## 4. Complete pivoting of the four-block matrix

Let $P_j$ project onto the first $j$ coordinates. After $u\le2n$ pivots,
write $a=\min(u,n)$ and $b=\max(u-n,0)$. By [`SU.first_stage`](HadamardQuasipoly/SU/Blocks.lean#L164) the
bottom right $2n\times2n$ square is

$$
\begin{pmatrix}
-\alpha^2 WQ P_a Q^\top & -\beta^2 WQ P_a D\\
-\beta^2 W^\top P_b W Q^\top & 0
\end{pmatrix}.
$$

The initial blocks and all four partially eliminated blocks have entries
of magnitude at most 1 by [`SU.early_bounds`](HadamardQuasipoly/SU/Residual.lean#L50). Thus the unit pivots are
complete pivots by [`SU.identity_cp`](HadamardQuasipoly/SU/Blocks.lean#L194).

After $2n+k$ pivots, [`SU.central_stage`](HadamardQuasipoly/SU/Blocks.lean#L294) and [`SU.correction_identity`](HadamardQuasipoly/SU/Blocks.lean#L306)
give the following square, padding eliminated coordinates with zeros,

$$
\begin{pmatrix}
-\alpha^2 S_k & -\beta^2 S_k Q D\\
-\beta^2 Q^\top W^\top S_k & \gamma^2 Q^\top (I-W^\top S_k) Q D
\end{pmatrix}.
$$

A rank-one update proves the formula at each step using $\beta^2=\alpha\gamma$.
For $k<n$, compare all entries with the candidate $\alpha^2s_k$.
The two off-diagonal blocks are bounded by $\beta^2\sqrt n\,s_k\delta$.
For the last block, [`SU.trace_correction`](HadamardQuasipoly/SU/Residual.lean#L263) and [`SU.frob_correction`](HadamardQuasipoly/SU/Pivots.lean#L107) give

$$
\operatorname{tr}(I-W^\top S_k)=k,\qquad
\lVert I-W^\top S_k\rVert_F\le2ns_k.
$$

Hence the quadratic test, $\lVert D\rVert\le1$ and the entry bound
$4/\alpha$ on $D$ give

$$
\gamma^2\left(\frac{k}{n}\frac{4}{\alpha}+12ns_k\delta^2\right)
\le\alpha^2s_k.
$$

The final inequality is [`SU.Parameters.middle_corner`](HadamardQuasipoly/SU/Pivots.lean#L341). This is where
$k\le128 n^{5/4}s_k$ is needed. The remaining loss is controlled by
$n\delta^2\le4096\log n$. The sufficient conditions in [`SU.Parameters`](HadamardQuasipoly/SU/Pivots.lean#L246)
include $\log n\ge100000$. They are chosen for the asymptotic theorem
and make no attempt to minimize the threshold.

[`SU.middle_bounds`](HadamardQuasipoly/SU/Residual.lean#L93) and [`SU.central_cp`](HadamardQuasipoly/SU/Blocks.lean#L329) thus certify the next $n$
pivots. At $k=n$, $S_n=0$ and [`SU.final_block`](HadamardQuasipoly/SU/Blocks.lean#L317) leaves
$\gamma^2D=\lambda A$. The CP property of $A$ gives the last $n$ pivots.
Finally [`SU.amplifier_norms`](HadamardQuasipoly/SU.lean#L101) obtains the lower norm bound from the
$\alpha Q^\top$ submatrix. For the upper bound, split into two halves,
estimate the off-diagonal operator by the larger of its block norms and
add the identity contribution. This completes [`SU.choose_amplifier`](HadamardQuasipoly/SU.lean#L165).
