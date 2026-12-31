import HadamardQuasipoly.BlockInverse
import HadamardQuasipoly.Encoding.Stability

/-!
# Orthogonal complementary blocks and the pivot floor
-/

noncomputable section

namespace HadamardQuasipoly

/-! Orthogonal complementary blocks and pivot bounds. -/

open Matrix
open scoped Matrix.L2OpNorm

private theorem norm_trans {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ‖A.transpose‖ = ‖A‖ := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using A.l2_opNorm_conjTranspose

private theorem dot_sq {k : ℕ} (v : Fin k → ℝ) : dotProduct v v = ‖euclid v‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [euclid, dotProduct, Real.norm_eq_abs, sq_abs, sq]

private theorem gram_energy {m n k : ℕ}
    (T : Matrix (Fin m) (Fin k) ℝ) (U : Matrix (Fin n) (Fin k) ℝ)
    (gram : T.transpose * T + U.transpose * U = 1) (x : Fin k → ℝ) :
    ‖euclid (T *ᵥ x)‖ ^ 2 + ‖euclid (U *ᵥ x)‖ ^ 2 = ‖euclid x‖ ^ 2 := by
  have e := congrArg (fun H : Matrix (Fin k) (Fin k) ℝ => dotProduct x (H *ᵥ x)) gram
  have pairing {l : ℕ} (H : Matrix (Fin l) (Fin k) ℝ) :
      dotProduct x (H.transpose *ᵥ (H *ᵥ x)) = ‖euclid (H *ᵥ x)‖ ^ 2 := by
    rw [dotProduct_mulVec, vecMul_transpose, dot_sq]
  simpa only [add_mulVec, dotProduct_add, one_mulVec, ← mulVec_mulVec, pairing, dot_sq] using e

private theorem gram_contract {m n k : ℕ}
    (T : Matrix (Fin m) (Fin k) ℝ) (U : Matrix (Fin n) (Fin k) ℝ)
    (gram : T.transpose * T + U.transpose * U = 1) : ‖T‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]; apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖euclid (T *ᵥ x)‖ ≤ 1 * ‖euclid (fun i => x i)‖
  rw [one_mul]
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (norm_nonneg _)
  linarith only [gram_energy T U gram x, sq_nonneg ‖euclid (U *ᵥ x)‖]

theorem orthogonal_norm_le {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (h : Q.transpose * Q = 1) : ‖Q‖ ≤ 1 :=
  gram_contract Q (0 : Matrix (Fin n) (Fin n) ℝ) (by simp [h])

/-- If W is orthogonal and A is its invertible leading block, then the inverse
of its Schur complement S is the transpose of the complementary block D.
The second identity avoids singular-value decompositions of rectangular blocks. -/
theorem orthogonal_complements {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (orth : (fromBlocks A B C D).transpose * fromBlocks A B C D = 1) (u : IsUnit A) :
    let S := D - C * A⁻¹ * B
    S⁻¹ = D.transpose ∧ D.transpose * S = 1 ∧
    A⁻¹ = A.transpose - C.transpose * S * B.transpose ∧
    ‖A⁻¹‖ ≤ 1 + ‖S‖ ∧ ‖D.transpose‖ ≤ 1 := by
  intro S
  have g := congrArg Matrix.toBlocks₁₁ orth
  have d := congrArg Matrix.toBlocks₂₂ orth
  simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply] at g d
  have id11 : (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ).toBlocks₁₁ = 1 := by
    ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  have id22 : (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ).toBlocks₂₂ = 1 := by
    ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply]
  rw [id11] at g; rw [id22] at d
  have ai := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det _).mp u)
  have ai' := Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det _).mp u)
  let Z := C * A⁻¹
  let W := fromBlocks A B C D
  have fac : fromCols (-Z) (1 : Matrix (Fin n) (Fin n) ℝ) * W = fromCols 0 S := by
    rw [Matrix.fromCols_mul_fromBlocks]
    simp [Z, Matrix.mul_assoc, ai', S, sub_eq_add_neg, add_comm]
  have rev : W * W.transpose = 1 := mul_eq_one_comm.mp orth
  have f := congrArg (fun H : Matrix (Fin n) (Fin m ⊕ Fin n) ℝ => H * W.transpose) fac
  change (fromCols (-Z) (1 : Matrix (Fin n) (Fin n) ℝ) * W) * W.transpose = _ at f
  rw [Matrix.mul_assoc, rev, Matrix.mul_one] at f
  simp only [W, Matrix.fromBlocks_transpose, Matrix.fromCols_mul_fromBlocks,
    Matrix.zero_mul, zero_add] at f
  have zb := congrArg (fun H : Matrix (Fin n) (Fin m ⊕ Fin n) ℝ => H.submatrix id Sum.inl) f
  have sd := congrArg (fun H : Matrix (Fin n) (Fin m ⊕ Fin n) ℝ => H.submatrix id Sum.inr) f
  change -Z = S * B.transpose at zb
  change 1 = S * D.transpose at sd
  have ident := congrArg (fun H : Matrix (Fin m) (Fin m) ℝ => H * A⁻¹) g
  simp only [Matrix.add_mul, Matrix.mul_assoc, ai, Matrix.mul_one, Matrix.one_mul] at ident
  have formula : A⁻¹ = A.transpose - C.transpose * S * B.transpose := by
    change A.transpose + C.transpose * Z = A⁻¹ at ident
    rw [← ident, Matrix.mul_assoc, ← zb, Matrix.mul_neg, sub_neg_eq_add]
  have an := gram_contract A C g
  have cn := gram_contract C A (by rw [add_comm]; exact g)
  have bn := gram_contract B D d
  have dn := gram_contract D B (by rw [add_comm]; exact d)
  refine ⟨Matrix.inv_eq_right_inv sd.symm, mul_eq_one_comm.mp sd.symm, formula, ?_,
    (norm_trans D).le.trans dn⟩
  rw [formula]; apply (norm_sub_le ..).trans
  rw [norm_trans]; apply add_le_add an
  apply (Matrix.l2_opNorm_mul ..).trans
  have e := (Matrix.l2_opNorm_mul C.transpose S).trans
    (mul_le_mul_of_nonneg_right ((norm_trans C).le.trans cn) (norm_nonneg S))
  simpa using mul_le_mul e ((norm_trans B).le.trans bn) (norm_nonneg _) (by positivity)

/-- For an invertible square E, its least singular value is 1/‖E⁻¹‖.
The Gram identity gives its square by taking the extremal norm over unit vectors. -/
private theorem gram_min_singular_sq {m n : ℕ} [Nonempty (Fin m)]
    (E : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin m) ℝ) (u : IsUnit E)
    (g : E.transpose * E + V.transpose * V = 1) : (‖E⁻¹‖⁻¹) ^ 2 = 1 - ‖V‖ ^ 2 := by
  let r := ‖E⁻¹‖
  have rp : 0 ≤ r := norm_nonneg _
  have det := (Matrix.isUnit_iff_isUnit_det _).mp u
  have left := Matrix.nonsing_inv_mul E det
  have right := Matrix.mul_nonsing_inv E det
  have r1 : 1 ≤ r := by
    have b := Matrix.l2_opNorm_mul E⁻¹ E
    rw [left, norm_one] at b
    exact b.trans ((mul_le_mul_of_nonneg_left (gram_contract E V g) rp).trans_eq (mul_one r))
  have rr : 0 ≤ r ^ 2 - 1 := by nlinarith
  have v1 := gram_contract V E (by rw [add_comm]; exact g)
  have vv : 0 ≤ 1 - ‖V‖ ^ 2 := by nlinarith [norm_nonneg V]
  -- ‖x‖ ≤ r ‖E x‖ bounds the other summand in the Gram identity.
  have upper : ‖r • V‖ ≤ Real.sqrt (r ^ 2 - 1) := by
    rw [Matrix.l2_opNorm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    have b := E⁻¹.l2_opNorm_mulVec (euclid (E *ᵥ x))
    change ‖euclid (E⁻¹ *ᵥ (E *ᵥ x))‖ ≤ r * ‖euclid (E *ᵥ x)‖ at b
    rw [mulVec_mulVec, left, one_mulVec] at b
    change ‖euclid ((r • V) *ᵥ x)‖ ≤ _
    rw [smul_mulVec_assoc, show euclid (r • (V *ᵥ x)) = r • euclid (V *ᵥ x) by rfl,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg rp]
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt rr]
    change _ ≤ (r ^ 2 - 1) * ‖euclid (fun i => x i)‖ ^ 2
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) b 2,
      congrArg (fun z : ℝ => r ^ 2 * z) (gram_energy E V g x)]
  -- Conversely ‖V x‖ ≤ ‖V‖ ‖x‖ bounds ‖E⁻¹ y‖ on setting x = E⁻¹ y.
  let c := Real.sqrt (1 - ‖V‖ ^ 2)
  have cp : 0 ≤ c := Real.sqrt_nonneg _
  have cs : c ^ 2 = 1 - ‖V‖ ^ 2 := Real.sq_sqrt vv
  have lower : ‖c • E⁻¹‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    let x := E⁻¹ *ᵥ y
    have ex : E *ᵥ x = (fun i => y i) := by simp [x, mulVec_mulVec, right]
    have energy := gram_energy E V g x
    rw [ex] at energy
    have b := V.l2_opNorm_mulVec (euclid x)
    change ‖euclid (V *ᵥ x)‖ ≤ ‖V‖ * ‖euclid x‖ at b
    change ‖euclid ((c • E⁻¹) *ᵥ y)‖ ≤ 1 * ‖euclid (fun i => y i)‖
    rw [smul_mulVec_assoc, show euclid (c • (E⁻¹ *ᵥ y)) = c • euclid x by rfl,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg cp, one_mul]
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (norm_nonneg _)
    rw [mul_pow, cs]
    nlinarith only [energy, pow_le_pow_left₀ (norm_nonneg _) b 2]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg rp] at upper
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg cp] at lower
  change c * r ≤ 1 at lower
  have ub := pow_le_pow_left₀ (mul_nonneg rp (norm_nonneg V)) upper 2
  have lb := pow_le_pow_left₀ (mul_nonneg cp rp) lower 2
  rw [mul_pow, Real.sq_sqrt rr] at ub
  rw [mul_pow, cs] at lb
  change (r⁻¹) ^ 2 = _
  rw [inv_pow, inv_eq_one_div, div_eq_iff (pow_ne_zero 2 (by linarith : r ≠ 0))]
  nlinarith only [ub, lb]

/-- For a nonempty proper prefix both squared least singular
values equal 1 − ‖C‖², where C is the common off-diagonal block. -/
theorem orthogonal_complement_min_singular_sq {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (orth : (fromBlocks A B C D).transpose * fromBlocks A B C D = 1) (u : IsUnit A) :
    (‖A⁻¹‖⁻¹) ^ 2 = 1 - ‖C‖ ^ 2 ∧ 1 - ‖C‖ ^ 2 = (‖D⁻¹‖⁻¹) ^ 2 := by
  let S := D - C * A⁻¹ * B
  have ds : D.transpose * S = 1 := (orthogonal_complements A B C D orth u).2.1
  have du : IsUnit D.transpose := ⟨⟨_, S, ds, mul_eq_one_comm.mp ds⟩, rfl⟩
  have ge : A.transpose * A + C.transpose * C = 1 := by
    have h := congrArg Matrix.toBlocks₁₁ orth
    simpa [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.toBlocks₁₁,
      Matrix.one_apply] using h
  have gf : D * D.transpose + C * C.transpose = 1 := by
    have h := congrArg Matrix.toBlocks₂₂ (mul_eq_one_comm.mp orth)
    simpa [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.toBlocks₂₂,
      Matrix.one_apply, add_comm] using h
  refine ⟨gram_min_singular_sq A C u ge, ?_⟩
  simpa [← Matrix.transpose_nonsing_inv, norm_trans] using
    (gram_min_singular_sq D.transpose C.transpose du (by simpa using gf)).symm

/-- A column of S must have Euclidean length at least one. Complete pivoting
caps all its entries at the next pivot, giving the paper's pivot floor. -/
theorem orthogonal_pivot_floor {n : ℕ} (hn : 0 < n) (D S : Matrix (Fin n) (Fin n) ℝ)
    (inv : D.transpose * S = 1) (contract : ‖D.transpose‖ ≤ 1) {w : ℝ}
    (pos : 0 ≤ w) (entries : ∀ i j, |S i j| ≤ w) : 1 ≤ Real.sqrt n * w := by
  let j : Fin n := ⟨0, hn⟩
  let c := euclid (fun i => S i j)
  have eq : D.transpose *ᵥ c = fun i => if i = j then 1 else 0 := by
    funext i; exact congrFun (congrFun inv i) j
  have e := D.transpose.l2_opNorm_mulVec c
  change ‖euclid (D.transpose *ᵥ c)‖ ≤ ‖D.transpose‖ * ‖c‖ at e
  rw [eq] at e
  have one : ‖euclid (fun i : Fin n => if i = j then (1 : ℝ) else 0)‖ = 1 := by
    simp [EuclideanSpace.norm_eq, euclid, apply_ite]
  rw [one] at e
  have le : ‖D.transpose‖ * ‖c‖ ≤ ‖c‖ := by simpa using mul_le_mul_of_nonneg_right contract (norm_nonneg c)
  exact e.trans (le.trans (border_norm _ pos (fun i => entries i j)))

end HadamardQuasipoly
