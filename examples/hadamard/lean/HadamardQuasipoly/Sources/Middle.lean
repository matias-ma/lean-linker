import HadamardQuasipoly.SU.Residual

/-!
# The interpolation ratio χ and the first three groups of pivots
-/

noncomputable section

namespace HadamardQuasipoly

/-! The interpolation matrix Fₖ and the second maximum in Proposition 3. -/

section Chi

open Matrix
open scoped Matrix.L2OpNorm

def interpolation (A : Mat) (n k : ℕ) := (leading A k)⁻¹ * rectangle A k n

def chi (A : Mat) (n : ℕ) : ℝ :=
  if h : 0 < n then
    (Finset.range n).sup' (Finset.nonempty_range_iff.mpr h.ne')
      (fun k => ‖interpolation A n k‖ / |pivot A k|)
  else 0

variable {A : Mat} {n k : ℕ}

theorem chi_at (cp : CP A n) (hk : k < n) :
    ‖interpolation A n k‖ ≤ chi A n * |pivot A k| := by
  apply (div_le_iff₀ (abs_pos.mpr (cp k hk).1)).mp
  rw [chi, dif_pos (Nat.zero_lt_of_lt hk)]
  exact Finset.le_sup' (fun i => ‖interpolation A n i‖ / |pivot A i|) (Finset.mem_range.mpr hk)

theorem chi_le (hn : 0 < n) (cp : CP A n) {x : ℝ}
    (bound : ∀ k < n, ‖interpolation A n k‖ ≤ x * |pivot A k|) : chi A n ≤ x := by
  rw [chi, dif_pos hn]
  apply Finset.sup'_le
  intro k hk
  have h := Finset.mem_range.mp hk
  exact (div_le_iff₀ (abs_pos.mpr (cp k h).1)).mpr (bound k h)

theorem interpolation_bound (A : Mat) (hk : k ≤ n) :
    ‖interpolation A n k‖ ≤ ‖(leading A k)⁻¹‖ * ‖leading A n‖ :=
  (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left (rectangle_bound A hk le_rfl)
    (norm_nonneg _))

theorem transposed_interpolation (A : Mat) (n k : ℕ) :
    rectangle (tr A) n k * (leading (tr A) k)⁻¹ = (interpolation A n k)ᵀ := by
  rw [interpolation, transpose_mul, Matrix.transpose_nonsing_inv]
  rfl

theorem transpose_norm_eq {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]
    (M : Matrix i j ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using M.l2_opNorm_conjTranspose

theorem leading_tr_norm (A : Mat) (n : ℕ) : ‖leading (tr A) n‖ = ‖leading A n‖ :=
  transpose_norm_eq _

theorem leading_tr_inv_norm (A : Mat) (k : ℕ) :
    ‖(leading (tr A) k)⁻¹‖ = ‖(leading A k)⁻¹‖ := by
  rw [show leading (tr A) k = (leading A k)ᵀ from rfl,
    ← Matrix.transpose_nonsing_inv, transpose_norm_eq]

theorem pivot_tr (A : Mat) (k : ℕ) : pivot (tr A) k = pivot A k := by
  rw [pivot, stage_tr]; rfl

end Chi

/-!
## The middle prefixes of the amplifier

Use the two Gram matrices involving the same upper-right block. Their
least singular values agree. The inverse of the trailing square is the
transpose of the residual, giving the norm identity in Proposition 3.
-/

section MiddleInverse

open Matrix Real
open scoped Matrix.L2OpNorm

variable {n j : ℕ} {W : Mat}

theorem complementary_geometry [Nonempty (Fin j)] [Nonempty (Fin n)]
    (X : Matrix (Fin j) (Fin j) ℝ) (U : Matrix (Fin j) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin j) ℝ) (R : Matrix (Fin n) (Fin n) ℝ)
    (o : (fromBlocks X U V R)ᵀ * fromBlocks X U V R = 1) (u : IsUnit X) :
    let S := R - V * X⁻¹ * U
    X * Xᵀ = 1 - U * Uᵀ ∧ Rᵀ * R = 1 - Uᵀ * U ∧
    (‖X⁻¹‖⁻¹) ^ 2 = 1 - ‖U‖ ^ 2 ∧ (‖R⁻¹‖⁻¹) ^ 2 = 1 - ‖U‖ ^ 2 ∧
    S⁻¹ = Rᵀ ∧ 1 ≤ ‖X⁻¹‖ ∧ ‖X⁻¹‖ = ‖R⁻¹‖ ∧ ‖R⁻¹‖ = ‖S‖ := by
  intro S
  have ox := mul_eq_one_comm.mp o
  have trans : (fromBlocks Xᵀ Vᵀ Uᵀ Rᵀ)ᵀ * fromBlocks Xᵀ Vᵀ Uᵀ Rᵀ = 1 := by
    rwa [← Matrix.fromBlocks_transpose, transpose_transpose]
  have ux : IsUnit Xᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp u
  obtain ⟨x, r⟩ := orthogonal_complement_min_singular_sq Xᵀ Vᵀ Uᵀ Rᵀ trans ux
  simp only [← Matrix.transpose_nonsing_inv, transpose_norm_eq] at x r
  obtain ⟨si, inv, _, _, contract⟩ := orthogonal_complements X U V R o u
  change Rᵀ * S = 1 at inv
  have sn : 1 ≤ ‖S‖ := by
    have z := Matrix.l2_opNorm_mul Rᵀ S
    rw [inv, norm_one] at z
    exact z.trans (mul_le_of_le_one_left (norm_nonneg _) contract)
  have eq : ‖X⁻¹‖ = ‖R⁻¹‖ := by
    have a := x.trans r
    simp only [inv_pow, _root_.inv_inj] at a
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp a
  have er : ‖R⁻¹‖ = ‖S‖ := by
    rw [← Matrix.inv_eq_right_inv inv, ← Matrix.transpose_nonsing_inv, transpose_norm_eq]
  refine ⟨?_, ?_, x, r.symm, si, by rwa [eq, er], eq, er⟩
  · rw [eq_sub_iff_add_eq]
    have h := congrArg Matrix.toBlocks₁₁ ox
    simpa [fromBlocks_transpose, fromBlocks_multiply, Matrix.toBlocks₁₁, Matrix.one_apply] using h
  · rw [eq_sub_iff_add_eq, add_comm]
    have h := congrArg Matrix.toBlocks₂₂ o
    simpa [fromBlocks_transpose, fromBlocks_multiply, Matrix.toBlocks₂₂, Matrix.one_apply] using h

theorem central_inverse_bound (orth : orthogonalAt W n) (cp : CP W n) (hj : j < n) :
    1 ≤ n * |pivot W j| ∧ ‖(leading W j)⁻¹‖ ≤ n * |pivot W j| := by
  let m := n - j
  have dim : j + m = n := Nat.add_sub_of_le hj.le
  let X := leading W j
  let U := rightBorder W j m
  let V := lowerBorder W j m
  let R := corner W j j m m
  have h := SU.orthogonal_split orth dim
  have hp (i : ℕ) (hi : i < j) := (cp i (hi.trans hj)).1
  have u : IsUnit X := leading_unit W hp
  have entries (i k : Fin m) : |leading (tail W j) m i k| ≤ |pivot W j| :=
    (cp j hj).2 (j + i) (by omega) (by omega) (j + k) (by omega) (by omega)
  have b := (opNorm_of_entries _ (abs_nonneg _) entries).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : m ≤ n) : (m : ℝ) ≤ n) (abs_nonneg _))
  have id : R - V * X⁻¹ * U = leading (tail W j) m := corner_schur W j m hp
  letI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  by_cases z : j = 0
  · obtain ⟨_, inv, _, _, contract⟩ := orthogonal_complements X U V R h u
    rw [id] at inv
    have s := Matrix.l2_opNorm_mul Rᵀ (leading (tail W j) m)
    rw [inv, norm_one] at s
    exact ⟨s.trans ((mul_le_of_le_one_left (norm_nonneg _) contract).trans b),
      by rw [z, empty_inverse_norm]; positivity⟩
  letI : Nonempty (Fin j) := ⟨⟨0, Nat.pos_of_ne_zero z⟩⟩
  obtain ⟨_, _, _, _, _, lo, e, f⟩ := complementary_geometry X U V R h u
  rw [id] at f
  have a := (e.trans f).le.trans b
  exact ⟨lo.trans a, a⟩

theorem inverse_smul_matrix {k : ℕ} (X : Matrix (Fin k) (Fin k) ℝ)
    (u : IsUnit X) {c : ℝ} (hc : c ≠ 0) : (c • X)⁻¹ = c⁻¹ • X⁻¹ := by
  letI : Invertible c := invertibleOfNonzero hc
  rw [Matrix.inv_smul X c ((Matrix.isUnit_iff_isUnit_det _).mp u), invOf_eq_inv]

variable {A Q : Mat}

private theorem middle_scaled (h : AmplifierData A W Q n) (hj : j ≤ n) :
    leading (tail (amplifier A W Q n) (2 * n)) j = (-(alpha n) ^ 2) • leading W j := by
  ext i k
  exact h.middleSchur i (i.isLt.trans_le hj) k (k.isLt.trans_le hj)

/-- Exact square-root factors in the block inverse bound give 1+9α². -/
theorem middle_inverse (p : SU.Parameters n) (h : AmplifierData A W Q n) (hj : j ≤ n) :
    ‖(leading (amplifier A W Q n) (2 * n + j))⁻¹‖ ≤
      1 + (1 + 9 * (alpha n) ^ 2) / (alpha n) ^ 2 * ‖(leading W j)⁻¹‖ := by
  let B := amplifier A W Q n
  have hn := p.positive
  letI : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  have ap := p.apos
  have id : leading B (2 * n) = 1 := amplifier_identity_prefix A W Q hn le_rfl
  by_cases z : j = 0
  · subst j
    change ‖(leading B (2 * n + 0))⁻¹‖ ≤ _
    rw [Nat.add_zero, id, inv_one, norm_one, empty_inverse_norm, mul_zero, add_zero]
  have ub : ‖rightBorder B (2 * n) j‖ ≤ 3 * alpha n := by
    rw [show rightBorder B (2 * n) j = corner B 0 (2 * n) (2 * n) j by
      ext; simp [rightBorder, corner]]
    exact (corner_norm B (by omega : 0 + 2 * n ≤ 4 * n) (by omega : 2 * n + j ≤ 4 * n)).trans h.upper
  have vb : ‖lowerBorder B (2 * n) j‖ ≤ 3 * alpha n := by
    rw [show lowerBorder B (2 * n) j = corner B (2 * n) 0 j (2 * n) by
      ext; simp [lowerBorder, corner]]
    exact (corner_norm B (by omega : 2 * n + j ≤ 4 * n) (by omega : 0 + 2 * n ≤ 4 * n)).trans h.upper
  have u := leading_unit (tail B (2 * n)) (k := j) (fun i hi => by
    rw [pivot_tail]; exact (h.cp _ (by omega)).1)
  have b := sharp_prefix_inverse B (2 * n) j (Nat.pos_of_ne_zero z)
    (fun i hi => (h.cp _ (by omega)).1) u
  have unitW := leading_unit W (k := j) (fun i hi => (h.cpW _ (hi.trans_le hj)).1)
  have s : leading (tail B (2 * n)) j = (-(alpha n) ^ 2) • leading W j := middle_scaled h hj
  dsimp only at b
  rw [id, inv_one, norm_one, Matrix.one_mul, Matrix.mul_one, s,
    inverse_smul_matrix _ unitW (neg_ne_zero.mpr (pow_ne_zero 2 ap.ne')),
    norm_smul, Real.norm_eq_abs, abs_inv, abs_neg,
    abs_of_nonneg (sq_nonneg _)] at b
  apply b.trans
  apply add_le_add le_rfl
  have root {x : ℝ} (hx : 0 ≤ x) (b : x ≤ 3 * alpha n) :
      √(1 + x ^ 2) ≤ √(1 + 9 * (alpha n) ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith only [pow_le_pow_left₀ hx b 2])
  apply (mul_le_mul (mul_le_mul_of_nonneg_right (root (norm_nonneg _) ub) (by positivity))
    (root (norm_nonneg _) vb) (by positivity) (by positivity)).trans
  rw [mul_right_comm, ← sq, Real.sq_sqrt (by positivity), div_eq_mul_inv, mul_assoc]

private theorem middle_constant (p : SU.Parameters n) :
    (1 + 9 * (alpha n) ^ 2) / (alpha n) ^ 2 ≤ 10 := by
  rw [div_le_iff₀ (pow_pos p.apos 2)]
  nlinarith [p.alphaLower]

theorem head_inverse (p : SU.Parameters n) (h : AmplifierData A W Q n) :
    ‖(leading (amplifier A W Q n) (3 * n))⁻¹‖ ≤ 11 := by
  have norm : ‖(leading W n)⁻¹‖ ≤ 1 := by
    rw [Matrix.inv_eq_left_inv (show (leading W n)ᵀ * leading W n = 1 from h.orthW),
      transpose_norm_eq]
    exact orthogonal_norm_le _ h.orthW
  rw [show 3 * n = 2 * n + n by omega]
  apply (middle_inverse p h le_rfl).trans
  linarith only [mul_le_mul (middle_constant p) norm (norm_nonneg _) (by norm_num)]

theorem first_three_psi (p : SU.Parameters n) (h : AmplifierData A W Q n) {r : ℕ}
    (hr : r < 3 * n) :
    let B := amplifier A W Q n
    1 + ‖(leading B r)⁻¹‖ ≤ 12 * n / (alpha n) ^ 2 * |pivot B r| := by
  intro B
  have hn := p.positive
  have ap := p.apos
  by_cases f : r < 2 * n
  · have inv : ‖(leading B r)⁻¹‖ ≤ 1 := by
      rw [show leading B r = 1 from amplifier_identity_prefix A W Q hn f.le, inv_one]
      cases r with
      | zero => rw [show (1 : Matrix (Fin 0) (Fin 0) ℝ) = 0 from Subsingleton.elim .., norm_zero]; norm_num
      | succ r => rw [norm_one]
    have a2 : (alpha n) ^ 2 ≤ n := by
      have b : (1 : ℝ) ≤ log (n : ℝ) ^ 2 := by nlinarith [p.logFloor]
      have e := le_mul_of_one_le_right (sq_nonneg (alpha n)) b
      rw [p.scale_square] at e
      apply e.trans
      apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
    rw [show |pivot B r| = 1 from h.early r f, mul_one]
    apply (add_le_add le_rfl inv).trans
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt f)
  have hj : j < n := by omega
  have b := middle_inverse p h hj.le
  obtain ⟨one, inv⟩ := central_inverse_bound h.orthW h.cpW hj
  rw [show |pivot B (2 * n + j)| = _ from h.middlePivot j hj,
    ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 ap.ne')]
  change 1 + ‖(leading (amplifier A W Q n) (2 * n + j))⁻¹‖ ≤ _
  linarith only [b, one, mul_le_mul (middle_constant p) inv (norm_nonneg _) (by norm_num)]

theorem first_three_chi (p : SU.Parameters n) (h : AmplifierData A W Q n) {r : ℕ}
    (hr : r < 3 * n) :
    let B := amplifier A W Q n
    ‖interpolation B (4 * n) r‖ ≤ 36 * n / alpha n * |pivot B r| := by
  intro B
  have ap := p.apos
  have b := (le_add_of_nonneg_left zero_le_one).trans (first_three_psi p h hr)
  apply (interpolation_bound B (by omega : r ≤ 4 * n)).trans
  apply (mul_le_mul b h.upper (norm_nonneg _) (by positivity)).trans
  change _ ≤ 36 * n / alpha n * |pivot (amplifier A W Q n) r|
  exact le_of_eq (by field_simp; ring)

end MiddleInverse

end HadamardQuasipoly
