import HadamardQuasipoly.SU.Blocks
import HadamardQuasipoly.Sources.Middle

/-!
# The last group of pivots and the recurrences for ψ and χ
-/

noncomputable section

namespace HadamardQuasipoly

/-!
## The last block column and row of the amplifier

E inserts the scaled input in the first n coordinates of the leading
3n rows. Only the second group of n columns contributes to the bottom
left border.
-/

section LateBorders

open Matrix Real
open scoped Matrix.L2OpNorm
variable {n k : ℕ} {A W Q : Mat}

def inputMap (A : Mat) (n : ℕ) : Matrix (Fin (3 * n)) (Fin n) ℝ :=
  (gammaScale n / ‖leading A n‖) •
    (selector (Fin.castLEEmb (by omega : n ≤ 3 * n)))ᵀ

theorem inputMap_apply (A : Mat) (n : ℕ) (i : Fin (3 * n)) (j : Fin n) :
    inputMap A n i j = if j.val = i.val then gammaScale n / ‖leading A n‖ else 0 := by
  simp [inputMap, selector, Fin.ext_iff, mul_ite]

theorem inputMap_norm (A : Mat) (p : SU.Parameters n) :
    ‖inputMap A n‖ ≤ gammaScale n / ‖leading A n‖ := by
  have b := p.gpos
  rw [inputMap, norm_smul, Real.norm_of_nonneg (by positivity), transpose_norm_eq]
  exact mul_le_of_le_one_right (by positivity) (selector_contract _)

def middleEmbedding (n : ℕ) : Fin n ↪ Fin (3 * n) :=
  ⟨fun i => ⟨n + i.val, by omega⟩, fun i j h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩

theorem late_right (A W Q : Mat) (hn : 0 < n) (hk : k ≤ n) :
    rightBorder (amplifier A W Q n) (3 * n) k = inputMap A n * rectangle A n k := by
  ext i j
  let b : Fin n := ⟨j, j.isLt.trans_le hk⟩
  obtain ⟨a, u, ha, ei⟩ := SU.coordinate hn i.isLt
  have e := congrFun (congrFun (SU.block_layout A W Q hn a 3) u) b
  change amplifier A W Q n (a * n + u) (3 * n + j) = _ at e
  change amplifier A W Q n i (3 * n + j) = _
  rw [ei, Matrix.mul_apply]
  simp only [inputMap_apply, ei, ite_mul, zero_mul]
  have s : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases s with rfl | rfl | rfl
  · simp only [SU.layout, SU.normalized, Matrix.smul_apply, smul_eq_mul] at e
    rw [e]
    simp [Fin.val_inj, rectangle, b, leading, div_eq_mul_inv, mul_assoc]
  · rw [e]
    have h (l : Fin n) : l.val ≠ n + u.val := by omega
    simp [SU.layout, h]
  · rw [e]
    have h (l : Fin n) : l.val ≠ 2 * n + u.val := by omega
    simp [SU.layout, h]

theorem late_left (A W Q : Mat) (hn : 0 < n) (hk : k ≤ n) :
    lowerBorder (amplifier A W Q n) (3 * n) k =
      ((beta n • (leading W n)ᵀ).submatrix (Fin.castLEEmb hk) (Function.Embedding.refl _)) *
        selector (middleEmbedding n) := by
  ext i j
  let b : Fin n := ⟨i, i.isLt.trans_le hk⟩
  obtain ⟨a, v, ha, ej⟩ := SU.coordinate hn j.isLt
  have e := congrFun (congrFun (SU.block_layout A W Q hn 3 a) b) v
  change amplifier A W Q n (3 * n + i) (a * n + v) = _ at e
  change amplifier A W Q n (3 * n + i) j = _
  rw [ej, e, Matrix.mul_apply]
  simp only [selector, Fin.ext_iff, middleEmbedding, Function.Embedding.coeFn_mk, ej, mul_ite, mul_zero]
  have s : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases s with rfl | rfl | rfl
  · have h (l : Fin n) : n + l.val ≠ v.val := by omega
    simp [SU.layout, h]
  · simp [SU.layout, Fin.val_inj, b, leading]
  · have h (l : Fin n) : n + l.val ≠ 2 * n + v.val := by omega
    simp [SU.layout, h]

theorem late_left_norm (p : SU.Parameters n) (h : AmplifierData A W Q n) (hk : k ≤ n) :
    ‖lowerBorder (amplifier A W Q n) (3 * n) k‖ ≤ beta n := by
  rw [late_left A W Q p.positive hk]
  apply (Matrix.l2_opNorm_mul _ _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) (selector_contract _)).trans
  apply (spectral_submatrix _ _ _).trans
  rw [norm_smul, Real.norm_of_nonneg p.bpos.le, transpose_norm_eq]
  exact mul_le_of_le_one_right p.bpos.le (orthogonal_norm_le _ h.orthW)

theorem input_product_bound (p : SU.Parameters n) (h : AmplifierData A W Q n)
    (lo : alpha n / 4 ≤ ‖leading A n‖) :
    ‖(leading (amplifier A W Q n) (3 * n))⁻¹ * inputMap A n‖ ≤ 1 := by
  have pos := lt_of_lt_of_le (div_pos p.apos (by norm_num)) lo
  apply (Matrix.l2_opNorm_mul _ _).trans
  apply (mul_le_mul (head_inverse p h) (inputMap_norm A p) (norm_nonneg _) (by norm_num)).trans
  rw [← mul_div_assoc, div_le_iff₀ pos, one_mul]
  have e := mul_le_mul_of_nonneg_left (by linarith [p.large] : (44 : ℝ) ≤ log (n : ℝ)) p.gpos.le
  linarith only [e, p.gamma_id, lo]

end LateBorders

/-!
## The inverse of a prefix extending past 3n

Keep the inverse of the Schur complement next to the upper border.
Transposing the input identifies their product with the transpose of
the old interpolation matrix.
-/

section LateInverse

open Matrix Real
open scoped Matrix.L2OpNorm

variable {g n k l : ℕ} {A W Q : Mat}

theorem late_schur (h : AmplifierData A W Q n) (hk : k ≤ n) (hl : l ≤ n) :
    let B := amplifier A W Q n
    corner B (3 * n) (3 * n) k l - lowerBorder B (3 * n) k * (leading B (3 * n))⁻¹ *
      rightBorder B (3 * n) l = amplifierScale n ‖leading A n‖ • rectangle A k l := by
  intro B
  have nz (i : ℕ) (hi : i < 3 * n) := (h.cp i (by omega)).1
  ext i j
  have e := h.finalSchur i (i.isLt.trans_le hk) j (j.isLt.trans_le hl)
  change stage B (3 * n) (3 * n + i) (3 * n + j) = _ at e
  rw [schur_entry B nz] at e
  change B (3 * n + i) (3 * n + j) - _ = amplifierScale n ‖leading A n‖ * A i j
  rw [Matrix.mul_assoc]
  simpa only [B, Matrix.mul_apply, lowerBorder, rightBorder, Matrix.mulVec, dotProduct] using e

theorem late_block_inverse
    (G : Matrix (Fin g) (Fin g) ℝ) (U : Matrix (Fin g) (Fin k) ℝ)
    (V : Matrix (Fin k) (Fin g) ℝ) (D M : Matrix (Fin k) (Fin k) ℝ)
    (E : Matrix (Fin g) (Fin n) ℝ) (C : Matrix (Fin n) (Fin k) ℝ) {lam : ℝ}
    (gu : IsUnit G) (mu : IsUnit M) (pos : 0 < lam) (border : U = E * C)
    (schur : D - V * G⁻¹ * U = lam • M) :
    (fromBlocks G U V D)⁻¹ = fromBlocks G⁻¹ 0 0 0 +
      lam⁻¹ • (fromRows (-(G⁻¹ * E * (C * M⁻¹))) M⁻¹ * fromCols (-(V * G⁻¹)) 1) := by
  letI : Invertible G := gu.invertible
  have su : IsUnit (D - V * ⅟ G * U) := by
    rw [Matrix.invOf_eq_nonsing_inv, schur, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul]
    exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ pos.ne')).mul
      ((Matrix.isUnit_iff_isUnit_det _).mp mu)
  letI : Invertible (D - V * ⅟ G * U) := su.invertible
  rw [block_inverse]
  simp only [Matrix.invOf_eq_nonsing_inv]
  rw [schur, inverse_smul_matrix M mu pos.ne', Matrix.mul_smul, Matrix.smul_mul,
    Matrix.fromRows_mul, Matrix.neg_mul, Matrix.one_mul, border]
  simp only [Matrix.mul_assoc]

theorem prefix_reindex (B : Mat) (g k : ℕ) :
    (leading B (g + k)).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (leading B g) (rightBorder B g k) (lowerBorder B g k) (corner B g g k k) := by
  ext i j
  cases i <;> cases j <;> rfl

theorem late_inverse_identity (p : SU.Parameters n)
    (h : AmplifierData (tr A) W Q n) (cp : CP A n) (hk : k ≤ n)
    (pos : 0 < amplifierScale n ‖leading A n‖) :
    let B := amplifier (tr A) W Q n
    let G := leading B (3 * n)
    let E := inputMap (tr A) n
    let V := lowerBorder B (3 * n) k
    let M := leading (tr A) k
    let e : Fin (3 * n) ⊕ Fin k ≃ Fin (3 * n + k) := finSumFinEquiv
    ((leading B (3 * n + k))⁻¹).submatrix e e = fromBlocks G⁻¹ 0 0 0 +
      (amplifierScale n ‖leading A n‖)⁻¹ •
      (fromRows (-(G⁻¹ * E * (interpolation A n k)ᵀ)) M⁻¹ * fromCols (-(V * G⁻¹)) 1) := by
  intro B G E V M e
  have gu : IsUnit G := leading_unit B (fun i hi => (h.cp i (by omega)).1)
  have mu : IsUnit M := leading_unit (tr A) (fun i hi => (cp_tr cp i (hi.trans_le hk)).1)
  have s := late_schur h hk hk
  rw [leading_tr_norm] at s
  rw [← Matrix.inv_submatrix_equiv, prefix_reindex, ← transposed_interpolation]
  exact late_block_inverse _ _ _ _ M E _ gu mu pos (late_right _ _ _ p.positive hk) s

theorem norm_identity_le (k : ℕ) : ‖(1 : Matrix (Fin k) (Fin k) ℝ)‖ ≤ 1 := by
  cases k with
  | zero => rw [show (1 : Matrix (Fin 0) (Fin 0) ℝ) = 0 from Subsingleton.elim .., norm_zero]; norm_num
  | succ k => rw [norm_one]

private theorem left_factor_norm (G : Matrix (Fin g) (Fin g) ℝ)
    (E : Matrix (Fin g) (Fin n) ℝ) (K : ‖G⁻¹ * E‖ ≤ 1) :
    ‖fromRows (-(G⁻¹ * E * (interpolation A n k)ᵀ)) (leading (tr A) k)⁻¹‖ ≤
      ‖interpolation A n k‖ + ‖(leading A k)⁻¹‖ := by
  apply (fromRows_norm _ _).trans
  rw [norm_neg, leading_tr_inv_norm]
  apply add_le_add _ le_rfl
  apply (Matrix.l2_opNorm_mul _ _).trans
  rw [transpose_norm_eq]
  exact mul_le_of_le_one_left (norm_nonneg _) K

theorem late_inverse (p : SU.Parameters n) (h : AmplifierData (tr A) W Q n)
    (cp : CP A n) (lo : alpha n / 4 ≤ ‖leading A n‖) (hk : k ≤ n)
    (pos : 0 < amplifierScale n ‖leading A n‖) :
    let lam := amplifierScale n ‖leading A n‖
    let B := amplifier (tr A) W Q n
    1 + ‖(leading B (3 * n + k))⁻¹‖ ≤
      12 + (12 * beta n / lam) * (‖interpolation A n k‖ + ‖(leading A k)⁻¹‖) := by
  intro lam B
  let G := leading B (3 * n)
  let V := lowerBorder B (3 * n) k
  let E := inputMap (tr A) n
  have gn : ‖G⁻¹‖ ≤ 11 := head_inverse p h
  have kn : ‖G⁻¹ * E‖ ≤ 1 := input_product_bound p h (by rw [leading_tr_norm]; exact lo)
  have right : ‖fromCols (-(V * G⁻¹)) (1 : Matrix (Fin k) (Fin k) ℝ)‖ ≤ 12 * beta n := by
    apply (fromCols_norm _ _).trans
    rw [norm_neg]
    have b : ‖V * G⁻¹‖ ≤ beta n * 11 := (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul (late_left_norm p h hk) gn (norm_nonneg _) p.bpos.le)
    linarith only [b, norm_identity_le k, p.betaLower]
  let e : Fin (3 * n) ⊕ Fin k ≃ Fin (3 * n + k) := finSumFinEquiv
  rw [← reindex_norm _ e e, late_inverse_identity p h cp hk pos]
  apply le_trans (add_le_add le_rfl (norm_add_le _ _))
  rw [← add_assoc, norm_smul, Real.norm_of_nonneg (inv_pos.mpr pos).le]
  apply add_le_add
  · have b := (zero_extension_norm (n := Fin k) G⁻¹).trans gn
    exact (add_le_add le_rfl b).trans (by norm_num)
  · have b := (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul
      (left_factor_norm (A := A) (k := k) G E kn) right (norm_nonneg _) (by positivity))
    apply (mul_le_mul_of_nonneg_left b (inv_pos.mpr pos).le).trans
    unfold lam
    exact le_of_eq (by rw [div_eq_mul_inv]; ring)

end LateInverse

/-!
## Solving for all interpolation columns

Eliminate G in the equation B_[r] F = B_{1:r,:}. The right-hand side
below G reduces to zero and λ times the first k rows of the input. The
upper equations then give the padded Schur complement in the paper.
-/

section FullInterpolation

open Matrix Real
open scoped Matrix.L2OpNorm
variable {g k n : ℕ} {A W Q : Mat}

theorem solve_interpolation
    (G : Matrix (Fin g) (Fin g) ℝ) (U : Matrix (Fin g) (Fin k) ℝ)
    (V : Matrix (Fin k) (Fin g) ℝ) (D : Matrix (Fin k) (Fin k) ℝ)
    (E Uf : Matrix (Fin g) (Fin n) ℝ) (Ur F : Matrix (Fin k) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin n) (Fin k) ℝ)
    (gu : IsUnit G) (u : IsUnit (fromBlocks G U V D)) (top : Uf = E * M) (part : U = E * C)
    (reduced : Ur - V * G⁻¹ * Uf = (D - V * G⁻¹ * U) * F) :
    (fromBlocks G U V D)⁻¹ * fromBlocks G Uf V Ur =
      fromBlocks 1 (G⁻¹ * E * (M - C * F)) 0 F := by
  have gi := Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det _).mp gu)
  have up : G * (G⁻¹ * E * (M - C * F)) + U * F = Uf := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, gi, Matrix.one_mul, top, part,
      Matrix.mul_sub, ← Matrix.mul_assoc, sub_add_cancel]
  have down : V * (G⁻¹ * E * (M - C * F)) + D * F = Ur := by
    rw [sub_eq_iff_eq_add] at reduced
    rw [reduced, Matrix.sub_mul, top, part]
    simp only [Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have eq : fromBlocks G U V D * fromBlocks 1 (G⁻¹ * E * (M - C * F)) 0 F = fromBlocks G Uf V Ur := by
    rw [Matrix.fromBlocks_multiply, up, down]
    simp
  rw [← eq, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp u),
    Matrix.one_mul]

theorem late_interpolation_identity (p : SU.Parameters n) (h : AmplifierData A W Q n)
    (cp : CP A n) (hk : k ≤ n) :
    let B := amplifier A W Q n
    let G := leading B (3 * n)
    let E := inputMap A n
    let F := interpolation A n k
    let S := leading A n - rectangle A n k * F
    let e : Fin (3 * n) ⊕ Fin k ≃ Fin (3 * n + k) := finSumFinEquiv
    let f : Fin (3 * n) ⊕ Fin n ≃ Fin (4 * n) := finSumFinEquiv.trans (finCongr (by omega))
    (interpolation B (4 * n) (3 * n + k)).submatrix e f =
      fromBlocks 1 (G⁻¹ * E * S) 0 F := by
  intro B G E F S e f
  let U := rightBorder B (3 * n) k
  let V := lowerBorder B (3 * n) k
  let D := corner B (3 * n) (3 * n) k k
  let Uf := rightBorder B (3 * n) n
  let Ur := corner B (3 * n) (3 * n) k n
  have gu : IsUnit G := leading_unit B (fun i hi => (h.cp i (by omega)).1)
  have u : IsUnit (fromBlocks G U V D) := by
    rw [show fromBlocks G U V D = (leading B (3 * n + k)).submatrix e e from
      (prefix_reindex B (3 * n) k).symm]
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self, ← Matrix.isUnit_iff_isUnit_det]
    exact leading_unit B (fun i hi => (h.cp _ (by omega)).1)
  have reduced : Ur - V * G⁻¹ * Uf = (D - V * G⁻¹ * U) * F := by
    have x : Ur - V * G⁻¹ * Uf = amplifierScale n ‖leading A n‖ • rectangle A k n :=
      late_schur h hk le_rfl
    have y : D - V * G⁻¹ * U = amplifierScale n ‖leading A n‖ • leading A k := late_schur h hk hk
    have unit := leading_unit A (k := k) (fun i hi => (cp i (hi.trans_le hk)).1)
    rw [x, y, Matrix.smul_mul, show F = (leading A k)⁻¹ * rectangle A k n from rfl,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp unit),
      Matrix.one_mul]
  have rect : (rectangle B (3 * n + k) (4 * n)).submatrix e f = fromBlocks G Uf V Ur := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [interpolation, ← Matrix.submatrix_mul_equiv _ _ _ e, ← Matrix.inv_submatrix_equiv,
    prefix_reindex, rect]
  exact solve_interpolation G U V D E Uf Ur F (leading A n) (rectangle A n k)
    gu u (late_right _ _ _ p.positive le_rfl) (late_right _ _ _ p.positive hk) reduced

theorem late_interpolation (p : SU.Parameters n) (h : AmplifierData A W Q n)
    (cp : CP A n) (lo : alpha n / 4 ≤ ‖leading A n‖) (hi : ‖leading A n‖ ≤ 3 * alpha n)
    (hk : k < n) :
    let B := amplifier A W Q n
    ‖interpolation B (4 * n) (3 * n + k)‖ ≤
      1 + n * |pivot A k| + 3 * alpha n * ‖(leading A k)⁻¹‖ := by
  intro B
  let G := leading B (3 * n)
  let S := leading A n - rectangle A n k * interpolation A n k
  have sn : ‖S‖ ≤ n * |pivot A k| := by
    unfold S interpolation
    rw [← Matrix.mul_assoc]
    exact full_residual_norm A cp hk
  have up : ‖G⁻¹ * inputMap A n * S‖ ≤ n * |pivot A k| :=
    (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (input_product_bound p h lo)).trans sn)
  have down : ‖interpolation A n k‖ ≤ 3 * alpha n * ‖(leading A k)⁻¹‖ := by
    rw [mul_comm]
    exact (interpolation_bound A hk.le).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg _))
  let e : Fin (3 * n) ⊕ Fin k ≃ Fin (3 * n + k) := finSumFinEquiv
  let f : Fin (3 * n) ⊕ Fin n ≃ Fin (4 * n) := finSumFinEquiv.trans (finCongr (by omega))
  rw [← reindex_norm _ e f, late_interpolation_identity p h cp hk.le,
    ← Matrix.fromRows_fromCols_eq_fromBlocks]
  apply (fromRows_norm _ _).trans
  apply add_le_add
  · exact (fromCols_norm _ _).trans (add_le_add (norm_identity_le _) up)
  · apply (fromCols_norm _ _).trans
    rw [norm_zero, zero_add]
    exact down

end FullInterpolation

/-!
## The two recurrences of Proposition 3

Write out absolute constants to keep the induction and its threshold
independent of the final choice of ε.
-/

section Recurrences

open Matrix Real
open scoped Matrix.L2OpNorm

variable {n k : ℕ} {A W Q : Mat}

theorem chi_nonneg (hn : 0 < n) (cp : CP A n) : 0 ≤ chi A n := by
  apply nonneg_of_mul_nonneg_left _ (abs_pos.mpr (cp 0 hn).1)
  exact (norm_nonneg (interpolation A n 0)).trans (chi_at cp hn)

theorem late_pivot_abs (h : AmplifierData (tr A) W Q n) (hk : k < n)
    (pos : 0 < amplifierScale n ‖leading A n‖) :
    |pivot (amplifier (tr A) W Q n) (3 * n + k)| =
      amplifierScale n ‖leading A n‖ * |pivot A k| := by
  rw [h.late _ hk, leading_tr_norm, pivot_tr, abs_mul, abs_of_pos pos]

theorem late_psi_ratio (p : SU.Parameters n) (h : AmplifierData (tr A) W Q n)
    (cp : CP A n) (lo : alpha n / 4 ≤ ‖leading A n‖)
    (pos : 0 < amplifierScale n ‖leading A n‖) (hk : k < n) :
    let B := amplifier (tr A) W Q n
    let lam := amplifierScale n ‖leading A n‖
    1 + ‖(leading B (3 * n + k))⁻¹‖ ≤
      (12 * psi A n / lam + 12 * beta n / lam ^ 2 * (psi A n + chi A n)) * |pivot B (3 * n + k)| := by
  intro B lam
  have bp := p.bpos
  have lp : 0 < lam := pos
  rw [late_pivot_abs h hk pos]
  apply (late_inverse p h cp lo hk.le pos).trans
  have one := reciprocal_le_psi cp hk
  have both := add_le_add (chi_at cp hk) (inverse_le_psi cp hk)
  apply le_trans (add_le_add
    (show (12 : ℝ) ≤ 12 * (psi A n * |pivot A k|) by linarith only [one])
    (mul_le_mul_of_nonneg_left both (by positivity : 0 ≤ 12 * beta n / lam)))
  unfold lam
  exact le_of_eq (by field_simp; ring)

theorem late_chi_ratio (p : SU.Parameters n) (h : AmplifierData (tr A) W Q n)
    (cp : CP A n) (lo : alpha n / 4 ≤ ‖leading A n‖) (hi : ‖leading A n‖ ≤ 3 * alpha n)
    (pos : 0 < amplifierScale n ‖leading A n‖) (hk : k < n) :
    let B := amplifier (tr A) W Q n
    let lam := amplifierScale n ‖leading A n‖
    ‖interpolation B (4 * n) (3 * n + k)‖ ≤
      (n + 4 * alpha n * psi A n) / lam * |pivot B (3 * n + k)| := by
  intro B lam
  rw [late_pivot_abs h hk pos]
  have b := late_interpolation p h (cp_tr cp)
    (by rw [leading_tr_norm]; exact lo) (by rw [leading_tr_norm]; exact hi) hk
  dsimp only at b
  rw [pivot_tr, leading_tr_inv_norm] at b
  apply b.trans
  unfold lam
  rw [← mul_assoc, div_mul_cancel₀ _ pos.ne']
  have one := reciprocal_le_psi cp hk
  have ap := p.apos
  nlinarith only [mul_le_mul_of_nonneg_left (inverse_le_psi cp hk) ap.le,
    mul_le_mul_of_nonneg_left one ap.le, p.alphaLower]

/-- Simultaneous bounds for the two maxima, with the input transposed. -/
theorem amplifier_recurrences (p : SU.Parameters n) (h : AmplifierData (tr A) W Q n)
    (cp : CP A n) (first : |A 0 0| = 1) (lo : alpha n / 4 ≤ ‖leading A n‖)
    (hi : ‖leading A n‖ ≤ 3 * alpha n) :
    let B := amplifier (tr A) W Q n
    let lam := amplifierScale n ‖leading A n‖
    psi B (4 * n) ≤ 12 * n / (alpha n) ^ 2 +
      (12 * psi A n / lam + 12 * beta n / lam ^ 2 * (psi A n + chi A n)) ∧
    chi B (4 * n) ≤ 36 * n / alpha n + (n + 4 * alpha n * psi A n) / lam := by
  intro B lam
  have ap := p.apos
  have bp := p.bpos
  have lp : 0 < lam :=
    div_pos (pow_pos p.gpos 2) (lt_of_lt_of_le (div_pos ap (by norm_num)) lo)
  have pp := zero_le_one.trans (one_le_psi p.positive cp first)
  have ch := chi_nonneg p.positive cp
  have hn := p.positive
  constructor
  · apply psi_le (by omega) h.cp
    intro r hr
    by_cases b : r < 3 * n
    · apply (first_three_psi p h b).trans
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (abs_nonneg _)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt b)
    apply (late_psi_ratio p h cp lo lp (by omega : k < n)).trans
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (abs_nonneg _)
  · apply chi_le (by omega) h.cp
    intro r hr
    by_cases b : r < 3 * n
    · apply (first_three_chi p h b).trans
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (abs_nonneg _)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt b)
    apply (late_chi_ratio p h cp lo hi lp (by omega : k < n)).trans
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (abs_nonneg _)

end Recurrences

end HadamardQuasipoly
