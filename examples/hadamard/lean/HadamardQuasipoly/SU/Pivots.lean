import HadamardQuasipoly.SU.Simultaneous
import HadamardQuasipoly.Sources.Amplifier

/-!
# Frobenius estimates and the size of the middle pivots
-/

noncomputable section

namespace HadamardQuasipoly.SU

/-!
## Frobenius estimates for complementary blocks

Both inverse Frobenius norms have the same excess over their respective
dimensions. This lets a bound on a small submatrix control the larger
Schur complement.
-/

section Frobenius

open Matrix Real Finset
open scoped Matrix.L2OpNorm

variable {n m : ℕ}

theorem frob_trace (M : Matrix (Fin n) (Fin m) ℝ) :
    frobSq M = (M * Mᵀ).trace := by
  simp [frobSq, Matrix.trace, Matrix.mul_apply, sq]

theorem frob_trace' (M : Matrix (Fin n) (Fin m) ℝ) :
    frobSq M = (Mᵀ * M).trace := by rw [frob_trace, Matrix.trace_mul_comm]

theorem frob_transpose (M : Matrix (Fin n) (Fin m) ℝ) :
    frobSq Mᵀ = frobSq M := by rw [frob_trace, frob_trace' M, Matrix.transpose_transpose]

theorem frob_one (n : ℕ) : frobSq (1 : Sq n) = n := by simp [frob_trace]

theorem frob_neg (M : Matrix (Fin n) (Fin m) ℝ) : frobSq (-M) = frobSq M := by
  simp [frobSq]

theorem frob_product_sum (A : Sq n) (C : Matrix (Fin m) (Fin n) ℝ)
    (gram : Aᵀ * A + Cᵀ * C = 1) (Y : Sq n) :
    frobSq Y = frobSq (A * Y) + frobSq (C * Y) := by
  rw [frob_trace' Y, frob_trace' (A * Y), frob_trace' (C * Y), ← Matrix.trace_add,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc Yᵀ,
    ← Matrix.mul_assoc Aᵀ, ← Matrix.mul_assoc Cᵀ, ← Matrix.mul_add, ← Matrix.add_mul,
    gram, Matrix.one_mul]

theorem frob_complements (A : Sq n) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (D : Sq m)
    (orth : (fromBlocks A B C D)ᵀ * fromBlocks A B C D = 1) (u : IsUnit A)
    (S : Sq m) (inv : Dᵀ * S = 1) :
    frobSq S + n = frobSq A⁻¹ + m := by
  have a : Aᵀ * A + Cᵀ * C = 1 := by
    have h := congrArg Matrix.toBlocks₁₁ orth
    simpa [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.toBlocks₁₁,
      Matrix.one_apply] using h
  have b : Dᵀ * D + Bᵀ * B = 1 := by
    have h := congrArg Matrix.toBlocks₂₂ orth
    simpa [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.toBlocks₂₂,
      Matrix.one_apply, add_comm] using h
  have cross : Bᵀ * A + Dᵀ * C = 0 := by
    have h := congrArg Matrix.toBlocks₂₁ orth
    simpa [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.toBlocks₂₁,
      Matrix.one_apply] using h
  have ainv := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det _).mp u)
  have sinv := mul_eq_one_comm.mp inv
  have e : C * A⁻¹ = -(S * Bᵀ) := by
    have h := congrArg (fun H : Matrix (Fin m) (Fin n) ℝ => S * (H * A⁻¹)) cross
    simp only [Matrix.add_mul, Matrix.mul_assoc, ainv, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, Matrix.mul_add] at h
    rw [← Matrix.mul_assoc S Dᵀ, sinv, Matrix.one_mul, add_eq_zero_iff_neg_eq] at h
    exact h.symm
  have f := frob_product_sum A C a A⁻¹
  have g := frob_product_sum D B b Sᵀ
  rw [ainv, frob_one, e, frob_neg] at f
  rw [frob_transpose, ← frob_transpose (D * Sᵀ), Matrix.transpose_mul,
    Matrix.transpose_transpose, sinv, frob_one, ← frob_transpose (B * Sᵀ),
    Matrix.transpose_mul, Matrix.transpose_transpose] at g
  linarith only [f, g]

theorem frob_left (W M : Sq n) (h : Wᵀ * W = 1) : frobSq (W * M) = frobSq M := by
  rw [frob_trace', Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ,
    h, Matrix.one_mul, ← frob_trace']

theorem frob_entry_bound {M : Sq n} {s : ℝ} (entries : ∀ i j, |M i j| ≤ s) :
    frobSq M ≤ ((n : ℝ) * s) ^ 2 := by
  have h : frobSq M ≤ ∑ _i : Fin n, ∑ _j : Fin n, s ^ 2 := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    exact sq_le_sq.mpr ((entries i j).trans (le_abs_self _))
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h.trans (le_of_eq (by ring))

theorem frob_sub (X Y : Sq n) :
    frobSq (X - Y) ≤ 2 * frobSq X + 2 * frobSq Y := by
  simp only [frobSq, sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  nlinarith only [sq_nonneg (X i j + Y i j)]

theorem frob_correction {W S : Sq n} (ow : Wᵀ * W = 1) {s : ℝ} (hs : 0 ≤ s)
    (floor : 1 ≤ √n * s) (entries : ∀ i j, |S i j| ≤ s) :
    frob (correction W S) ≤ 2 * n * s := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [frob_sq, correction]
  apply (frob_sub _ _).trans
  rw [frob_one, frob_left Wᵀ S (by rw [transpose_transpose]; exact mul_eq_one_comm.mp ow)]
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one floor 2) (Nat.cast_nonneg n)
  rw [mul_pow, Real.sq_sqrt (by positivity)] at h
  nlinarith only [h, frob_entry_bound entries]

theorem colNorm_bound {M : Sq n} {s : ℝ} (hs : 0 ≤ s) (h : ∀ i j, |M i j| ≤ s)
    (j : Fin n) : colNorm M j ≤ √n * s := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [colNorm, norm_sq_vec, mul_pow, Real.sq_sqrt (by positivity)]
  simpa only [lin_axis, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
    (sum_le_sum (s := univ) (fun i _ => sq_le_sq.mpr ((h i j).trans (le_abs_self s))))

theorem rowNorm_bound {M : Sq n} {s : ℝ} (hs : 0 ≤ s) (h : ∀ i j, |M i j| ≤ s)
    (i : Fin n) : rowNorm M i ≤ √n * s :=
  colNorm_bound (M := Mᵀ) hs (fun a b => h b a) i

end Frobenius

/-! Coordinate projections and orthogonal factors in the entry tests. -/

section Projections

open Matrix Real Finset
open scoped Matrix.L2OpNorm
variable {n k : ℕ}

theorem orth_val (U : O n) : U.valᵀ * U.val = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using U.2.1

def asOrthogonal (W : Sq n) (h : Wᵀ * W = 1) : O n := ⟨W, by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h⟩

theorem orth_tr {W : Sq n} (h : Wᵀ * W = 1) : (Wᵀ)ᵀ * Wᵀ = 1 := by
  rw [transpose_transpose]; exact mul_eq_one_comm.mp h

theorem norm_orthogonal {W : Sq n} (h : Wᵀ * W = 1) (x : Vec n) :
    ‖toEuclideanLin W x‖ = ‖x‖ := norm_act (asOrthogonal W h) x

theorem col_orthogonal {W : Sq n} (h : Wᵀ * W = 1) (j : Fin n) :
    colNorm W j = 1 := (norm_orthogonal h _).trans (axis_norm j)

theorem row_orthogonal {W : Sq n} (h : Wᵀ * W = 1) (i : Fin n) :
    rowNorm W i = 1 := col_orthogonal (orth_tr h) i

@[simp] theorem col_one (j : Fin n) : colNorm 1 j = 1 := col_orthogonal (by simp) _

@[simp] theorem row_one (i : Fin n) : rowNorm 1 i = 1 := row_orthogonal (by simp) _

theorem col_orthogonal_mul {W : Sq n} (h : Wᵀ * W = 1) (X : Sq n) (i : Fin n) :
    colNorm (W * X) i = colNorm X i := by rw [colNorm, toLin_mul, norm_orthogonal h]; rfl

@[simp] theorem proj_zero (n : ℕ) : proj n 0 = 0 := by
  ext i j
  simp [proj, Matrix.diagonal_apply]

@[simp] theorem proj_all (n : ℕ) : proj n n = 1 := by
  ext i j
  simp [proj, Matrix.diagonal_apply, Matrix.one_apply]

@[simp] theorem proj_tr (n k : ℕ) : (proj n k)ᵀ = proj n k := Matrix.diagonal_transpose _

theorem proj_mul (n k : ℕ) : proj n k * proj n k = proj n k := by
  unfold proj
  rw [Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  split <;> simp

theorem proj_trace (h : k ≤ n) : (proj n k).trace = k := by
  simp only [proj, Matrix.trace_diagonal, ← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 1
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_congr
    (show ↥(univ.filter fun i : Fin n => i.val < k) ≃ Fin k from
    ⟨fun i => ⟨i.val.val, (mem_filter.mp i.property).2⟩,
      fun i => ⟨i.castLE h, mem_filter.mpr ⟨mem_univ _, i.isLt⟩⟩, fun _ => rfl, fun _ => rfl⟩)

theorem proj_frob (h : k ≤ n) : frob (proj n k) = √k := by
  rw [frob, frob_trace, proj_tr, proj_mul, proj_trace h]

theorem proj_col (k : ℕ) (M : Sq n) (i : Fin n) :
    colNorm (proj n k * M) i ≤ colNorm M i := by
  apply le_of_sq_le_sq _ (colNorm_nonneg _ _)
  simp only [colNorm, norm_sq_vec, lin_axis, proj, Matrix.diagonal_mul]
  apply sum_le_sum
  intro j _
  split <;> simp [sq_nonneg]

theorem row_contraction {W : Sq n} (h : Wᵀ * W = 1) (k : ℕ) (i : Fin n) :
    rowNorm (Wᵀ * proj n k * W) i ≤ 1 := by
  rw [rowNorm, Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose, proj_tr,
    col_orthogonal_mul (orth_tr h)]
  exact (proj_col k W i).trans (col_orthogonal h i).le

theorem partial_product (X Y : Sq n) (k : ℕ) (i j : Fin n) :
    (X * proj n k * Y) i j =
      ∑ a : Fin n, if a.val < k then X i a * Y a j else 0 := by
  rw [Matrix.mul_apply]
  apply sum_congr rfl
  intro a _
  simp only [proj, Matrix.mul_diagonal]
  split <;> simp

theorem partial_succ (X Y : Sq n) (a i j : Fin n) :
    (X * proj n (a.val + 1) * Y) i j =
      (X * proj n a.val * Y) i j + X i a * Y a j := by
  rw [partial_product, partial_product]
  have e (b : Fin n) : (if b.val < a.val + 1 then X i b * Y b j else 0) =
      (if b.val < a.val then X i b * Y b j else 0) +
      (if b = a then X i b * Y b j else 0) := by
    split_ifs <;> first | omega | ring
  simp only [e, sum_add_distrib, sum_ite_eq', mem_univ, if_true]

theorem colNorm_le (X : Sq n) (j : Fin n) : colNorm X j ≤ ‖X‖ := by
  have e := X.l2_opNorm_mulVec (axis j)
  change colNorm X j ≤ ‖X‖ * ‖axis j‖ at e
  rwa [axis_norm, mul_one] at e

end Projections

/-!
## Scalar comparisons for complete pivoting

An explicit log threshold keeps the uses of the entry estimates separate
from the block elimination identities. Its size has no effect on the
coefficient in the growth bound.
-/

section Parameters

open Real Filter
variable {n : ℕ}

structure Parameters (n : ℕ) : Prop extends SourceScales n where
  dim : 2 ≤ n
  large : 100000 ≤ log (n : ℝ)

theorem eventually_parameters : ∀ᶠ n : ℕ in atTop, Parameters n := by
  filter_upwards [eventually_source_scales, eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 100000]
    with n sc hn hl
  exact ⟨sc, hn, hl⟩

namespace Parameters

variable (p : Parameters n)
include p

theorem log_pos : 0 < log (n : ℝ) := by linarith [p.large]

theorem apos : 0 < alpha n := lt_of_lt_of_le zero_lt_one p.alphaLower

theorem bpos : 0 < beta n := lt_of_lt_of_le zero_lt_one p.betaLower

theorem gpos : 0 < gammaScale n := div_pos (Real.exp_pos _) (pow_pos p.log_pos 2)

theorem rpos : 0 < radius n := radius_pos p.dim

theorem npos : 0 < (n : ℝ) := by exact_mod_cast p.positive

theorem scale_square : (alpha n) ^ 2 * (log (n : ℝ)) ^ 2 = √n := by
  rw [alpha, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 p.log_pos.ne')]
  exact (Real.sqrt_eq_iff_mul_self_eq (by positivity) (sq_nonneg (quarter n))).mpr
    (by nlinarith only [quarter_fourth p.positive]) |>.symm

theorem beta_id : (beta n) ^ 2 * log (n : ℝ) = (alpha n) ^ 2 := by
  have := p.log_pos
  rw [beta_square this, alpha, gammaScale]
  field_simp; ring

theorem gamma_id : gammaScale n * log (n : ℝ) = alpha n := by
  have := p.log_pos
  rw [alpha, gammaScale]
  field_simp; ring

theorem rad : √n * radius n ≤ 64 * √(log (n : ℝ)) := by
  rw [mul_comm, ← le_div_iff₀ (Real.sqrt_pos.mpr p.npos)]
  exact radius_bound (by linarith [p.large])

theorem rad_sq : n * radius n ^ 2 ≤ 4096 * log (n : ℝ) := by
  have h := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) p.rpos.le) p.rad 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt p.log_pos.le] at h
  norm_num at h
  exact h

theorem rad_le : √n * radius n ≤ log (n : ℝ) := by
  apply p.rad.trans
  apply le_of_sq_le_sq _ p.log_pos.le
  rw [mul_pow, Real.sq_sqrt p.log_pos.le]
  nlinarith [p.large]

theorem projection_bound :
    (alpha n) ^ 2 * (radius n + 6 * √n * radius n ^ 2) ≤ 1 := by
  have h : √n * (radius n + 6 * √n * radius n ^ 2) ≤ (log (n : ℝ)) ^ 2 := by
    have f := congrArg (fun x : ℝ => 6 * x * radius n ^ 2) (Real.sq_sqrt (Nat.cast_nonneg n))
    dsimp only at f
    nlinarith only [p.rad_le, p.rad_sq, f, mul_le_mul_of_nonneg_right p.large p.log_pos.le]
  apply le_of_mul_le_mul_right _ (pow_pos p.log_pos 2)
  rw [mul_right_comm, p.scale_square, one_mul]
  exact h

theorem square_rad : (alpha n) ^ 2 * radius n ≤ 1 := by
  apply le_trans _ p.projection_bound
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)

theorem alpha_rad : alpha n * radius n ≤ 1 :=
  (mul_le_mul_of_nonneg_right (by nlinarith [p.alphaLower] : alpha n ≤ (alpha n) ^ 2)
    p.rpos.le).trans p.square_rad

theorem beta_rad : beta n * radius n ≤ 1 :=
  (mul_le_mul_of_nonneg_right (by linarith [p.betaLeAlpha, p.bpos] : beta n ≤ alpha n)
    p.rpos.le).trans p.alpha_rad

theorem beta_square_rad : (beta n) ^ 2 * radius n ≤ 1 :=
  (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ p.bpos.le (by linarith [p.betaLeAlpha, p.bpos] : beta n ≤ alpha n) 2)
    p.rpos.le).trans p.square_rad

theorem gamma_small : gammaScale n * (4 / alpha n) ≤ 1 := by
  rw [← mul_div_assoc, div_le_iff₀ p.apos, one_mul]
  exact (mul_le_mul_of_nonneg_left (by linarith [p.large] : (4 : ℝ) ≤ log (n : ℝ))
    p.gpos.le).trans p.gamma_id.le

theorem middle_side {s : ℝ} (hs : 0 ≤ s) :
    (beta n) ^ 2 * (√n * s * radius n) ≤ (alpha n) ^ 2 * s := by
  rw [← p.beta_id, mul_right_comm (√n), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p.rad_le (sq_nonneg _)) hs

theorem middle_corner {s : ℝ} (hs : 0 ≤ s) {k : ℕ}
    (h : (k : ℝ) ≤ 128 * n * quarter n * s) :
    (gammaScale n) ^ 2 * (k / n * (4 / alpha n) + 12 * n * s * radius n ^ 2) ≤ (alpha n) ^ 2 * s := by
  have hq : 0 < quarter n := exp_pos _
  have hn := p.npos
  have hl := p.log_pos
  have t : k / (n : ℝ) * (4 / alpha n) ≤ 512 * log (n : ℝ) * s := by
    calc
      _ ≤ (128 * n * quarter n * s) / n * (4 / alpha n) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h hn.le) (div_nonneg (by norm_num) p.apos.le)
      _ = _ := by rw [alpha]; field_simp; ring
  conv_rhs => rw [← p.gamma_id, mul_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  nlinarith only [t, mul_le_mul_of_nonneg_right p.rad_sq hs,
    mul_le_mul_of_nonneg_right p.large (mul_nonneg hl.le hs), mul_nonneg hl.le hs]

end Parameters

end Parameters

/-!
## Two scales of pivot lower bounds

The unit lower bound on each residual column handles both ends of the
elimination. In the interior the uniform inverse estimate supplies the
extra factor required by the trace term.
-/

section PivotSize

open Real Finset

variable {n : ℕ}

def cutoff (n : ℕ) := ⌈√(n : ℝ)⌉₊

theorem cutoff_pos (hn : 0 < n) : 0 < cutoff n := Nat.ceil_pos.mpr (by positivity)

theorem cutoff_sq (n : ℕ) : n ≤ cutoff n * cutoff n := by
  have e := pow_le_pow_left₀ (Real.sqrt_nonneg _) (Nat.le_ceil (√(n : ℝ))) 2
  rw [Real.sq_sqrt (by positivity), sq] at e
  exact_mod_cast e

theorem cutoff_ub (hn : 0 < n) : (cutoff n : ℝ) ≤ 2 * √n := by
  have h : (1 : ℝ) ≤ √n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  exact (Nat.ceil_lt_add_one (Real.sqrt_nonneg (n : ℝ))).le.trans (by linarith)

theorem quarter_sq (hn : 0 < n) : quarter n ^ 2 = √n := by
  exact (Real.sqrt_eq_iff_mul_self_eq (by positivity) (sq_nonneg (quarter n))).mpr
    (by nlinarith only [quarter_fourth hn]) |>.symm

private theorem pivot_left {N K M q t s : ℝ} (q1 : 1 ≤ q) (nq : q ^ 4 = N)
    (tq : t ≤ 2 * q ^ 2) (k : 0 ≤ K) (kn : K ≤ N)
    (m : 0 ≤ M) (mn : M ≤ N) (hs : 0 ≤ s) (floor : 1 ≤ q ^ 2 * s)
    (large : 2 * t ≤ K → K * N ≤ 1024 * t * (M * s) ^ 2) :
    K ≤ 128 * N * q * s := by
  have q0 : 0 < q := by linarith
  have pos : 0 < N := nq ▸ pow_pos q0 4
  by_cases size : 2 * t ≤ K
  · have a := large size
    have b : K * N ≤ 2048 * q ^ 2 * (N * s) ^ 2 := by
      apply a.trans
      exact mul_le_mul (by linarith) (pow_le_pow_left₀ (mul_nonneg m hs)
        (mul_le_mul_of_nonneg_right mn hs) 2) (sq_nonneg _) (by positivity)
    have c : K ≤ 2048 * N * q ^ 2 * s ^ 2 := le_of_mul_le_mul_right
      (b.trans (le_of_eq (by ring))) pos
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [mul_le_mul kn c k pos.le, show 0 ≤ N ^ 2 * q ^ 2 * s ^ 2 by positivity]
  · have q2 : q ^ 2 ≤ q ^ 3 := pow_le_pow_right₀ q1 (by decide)
    have e := mul_le_mul_of_nonneg_left floor (show 0 ≤ q ^ 3 by positivity)
    rw [← nq]
    nlinarith only [q2, e, tq, not_le.mp size, show 0 ≤ q ^ 5 * s by positivity]

private theorem pivot_right {N K M q t s : ℝ} (q1 : 1 ≤ q)
    (tq : t ≤ 2 * q ^ 2) (k : K ≤ N) (m : 0 < M) (mn : M ≤ N)
    (hs : 0 ≤ s) (floor : 1 ≤ M * s ^ 2)
    (large : 2 * t ≤ M → M * N ≤ 1024 * t * (M * s) ^ 2) :
    K ≤ 128 * N * q * s := by
  have pos : 0 < N := m.trans_le mn
  have q0 : 0 < q := by linarith
  have h : 1 ≤ 2048 * q ^ 2 * s ^ 2 := by
    by_cases size : 2 * t ≤ M
    · have a := (large size).trans (mul_le_mul_of_nonneg_right
        (by linarith : 1024 * t ≤ 2048 * q ^ 2) (sq_nonneg _))
      have b : N ≤ M * (2048 * q ^ 2 * s ^ 2) := le_of_mul_le_mul_left (a.trans (le_of_eq (by ring))) m
      exact le_of_mul_le_mul_left ((mul_one M).le.trans (mn.trans b)) m
    · apply floor.trans
      exact mul_le_mul_of_nonneg_right (by nlinarith [not_le.mp size]) (sq_nonneg _)
  have z : 1 ≤ 128 * q * s := le_of_sq_le_sq (by nlinarith only [h, sq_nonneg (q * s)]) (by positivity)
  apply k.trans
  nlinarith only [mul_le_mul_of_nonneg_left z pos.le]

theorem pivot_size {k m : ℕ} (hm : 0 < m) (split : k + m = n) {s : ℝ} (hs : 0 ≤ s)
    (floor : 1 ≤ √m * s)
    (bound : 2 * cutoff n ≤ min k m →
      (min k m : ℕ) * (n : ℝ) / (1024 * cutoff n) ≤ ((m : ℝ) * s) ^ 2) :
    (k : ℝ) ≤ 128 * n * quarter n * s := by
  have hn : 0 < n := by omega
  have q1 : 1 ≤ quarter n := by
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (show 0 ≤ quarter n from (Real.exp_pos _).le)
    rw [one_pow, quarter_fourth hn]
    exact_mod_cast hn
  have qt : (cutoff n : ℝ) ≤ 2 * quarter n ^ 2 := by rw [quarter_sq hn]; exact cutoff_ub hn
  have km : (k : ℝ) ≤ n := by exact_mod_cast (by omega : k ≤ n)
  have mm : (m : ℝ) ≤ n := by exact_mod_cast (by omega : m ≤ n)
  have large : 2 * (cutoff n : ℝ) ≤ ((min k m : ℕ) : ℝ) →
      (min k m : ℕ) * (n : ℝ) ≤ 1024 * cutoff n * ((m : ℝ) * s) ^ 2 := by
    intro h
    have hh := bound (by exact_mod_cast h)
    have cp := cutoff_pos hn
    rw [div_le_iff₀ (by positivity), mul_comm _ (1024 * (cutoff n : ℝ))] at hh
    exact hh
  rcases le_total k m with a | a
  · rw [min_eq_left a] at large
    exact pivot_left q1 (quarter_fourth hn) qt (Nat.cast_nonneg _) km (Nat.cast_nonneg _) mm hs
      (by rw [quarter_sq hn]; exact floor.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt mm) hs)) large
  · rw [min_eq_right a] at large
    have f := pow_le_pow_left₀ (by norm_num) floor 2
    rw [one_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at f
    exact pivot_right q1 qt km (by exact_mod_cast hm) mm hs f large

end PivotSize

end HadamardQuasipoly.SU
