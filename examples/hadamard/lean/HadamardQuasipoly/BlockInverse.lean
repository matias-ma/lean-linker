import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import HadamardQuasipoly.Elimination

/-!
# Block inversion and the norms of the two outer factors
-/

noncomputable section

namespace HadamardQuasipoly

/-! The block inverse formula for Euclidean operator norms. -/

section Blocks

open Matrix
open scoped Matrix.L2OpNorm
variable {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]
  [DecidableEq m] [DecidableEq n] [DecidableEq l]

private theorem euclid_sum {a b : Type*} [Fintype a] [Fintype b] (v : a → ℝ) (w : b → ℝ) :
    ‖(EuclideanSpace.equiv (a ⊕ b) ℝ).symm (Sum.elim v w)‖ ≤
    ‖(EuclideanSpace.equiv a ℝ).symm v‖ + ‖(EuclideanSpace.equiv b ℝ).symm w‖ := by
  simp only [EuclideanSpace.norm_eq, Fintype.sum_sum_type]
  change Real.sqrt ((∑ i, ‖v i‖ ^ 2) + ∑ i, ‖w i‖ ^ 2) ≤
    Real.sqrt (∑ i, ‖v i‖ ^ 2) + Real.sqrt (∑ i, ‖w i‖ ^ 2)
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt (show 0 ≤ ∑ i, ‖v i‖ ^ 2 by positivity),
    Real.sq_sqrt (show 0 ≤ ∑ i, ‖w i‖ ^ 2 by positivity),
    mul_nonneg (Real.sqrt_nonneg (∑ i, ‖v i‖ ^ 2)) (Real.sqrt_nonneg (∑ i, ‖w i‖ ^ 2))]

omit [DecidableEq m] [DecidableEq n] in

theorem fromRows_norm (A : Matrix m l ℝ) (B : Matrix n l ℝ) :
    ‖fromRows A B‖ ≤ ‖A‖ + ‖B‖ := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro x
  change ‖(EuclideanSpace.equiv (m ⊕ n) ℝ).symm (fromRows A B *ᵥ x)‖ ≤ _
  rw [Matrix.fromRows_mulVec]
  apply (euclid_sum _ _).trans
  rw [add_mul]
  exact add_le_add (A.l2_opNorm_mulVec x) (B.l2_opNorm_mulVec x)

private theorem transpose_norm (A : Matrix m n ℝ) : ‖A.transpose‖ = ‖A‖ := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using A.l2_opNorm_conjTranspose

theorem fromCols_norm (A : Matrix l m ℝ) (B : Matrix l n ℝ) :
    ‖fromCols A B‖ ≤ ‖A‖ + ‖B‖ := by
  rw [← transpose_norm (fromCols A B), Matrix.transpose_fromCols]
  simpa [transpose_norm] using fromRows_norm A.transpose B.transpose

theorem zero_extension_norm (G : Matrix m m ℝ) :
    ‖fromBlocks G (0 : Matrix m n ℝ) (0 : Matrix n m ℝ) 0‖ ≤ ‖G‖ := by
  rw [← Matrix.fromRows_fromCols_eq_fromBlocks]
  apply (fromRows_norm ..).trans
  simpa [show fromCols (0 : Matrix n m ℝ) (0 : Matrix n n ℝ) = 0 by ext i j; cases j <;> rfl] using
    fromCols_norm G (0 : Matrix m n ℝ)

/-- The correction to diag(G⁻¹,0) is [X;-I] S⁻¹ [Y,-I]. -/
theorem block_correction (G : Matrix m m ℝ) (U : Matrix m n ℝ) (V : Matrix n m ℝ)
    (D : Matrix n n ℝ) [Invertible G] [Invertible (D - V * ⅟ G * U)] :
    (fromBlocks G U V D)⁻¹ =
      fromBlocks (⅟ G) 0 0 0 +
      fromRows (⅟ G * U) (-1 : Matrix n n ℝ) * ⅟ (D - V * ⅟ G * U) * fromCols (V * ⅟ G) (-1) := by
  letI := fromBlocks₁₁Invertible G U V D
  rw [← Matrix.invOf_eq_nonsing_inv, Matrix.invOf_fromBlocks₁₁_eq, fromRows_mul, fromRows_mul_fromCols]
  simp [Matrix.fromBlocks_add, Matrix.mul_assoc]

end Blocks

/-! Applying block inversion directly to a prefix in the recursive elimination
ordering. The finite reindexing preserves its spectral norm. -/

section PrefixBlocks

open Matrix
open scoped Matrix.L2OpNorm

private theorem vec_reindex_norm {I J : Type*} [Fintype I] [Fintype J] (f : I → ℝ) (e : J ≃ I) :
      ‖(EuclideanSpace.equiv J ℝ).symm (f ∘ e)‖ = ‖(EuclideanSpace.equiv I ℝ).symm f‖ := by
    simp only [EuclideanSpace.norm_eq]; congr 1; exact e.sum_comp (fun i => ‖f i‖ ^ 2)

private theorem reindex_norm_le {I J K M : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype M]
      [DecidableEq J] [DecidableEq M] (A : Matrix I J ℝ) (r : K ≃ I) (c : M ≃ J) :
      ‖A.submatrix r c‖ ≤ ‖A‖ := by
    rw [Matrix.l2_opNorm_def]; apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    change ‖(EuclideanSpace.equiv K ℝ).symm (A.submatrix r c *ᵥ x)‖ ≤ ‖A‖ * ‖x‖
    rw [Matrix.submatrix_mulVec_equiv, vec_reindex_norm _ r]
    let y := (EuclideanSpace.equiv J ℝ).symm (x ∘ c.symm)
    have eq : ‖y‖ = ‖x‖ := vec_reindex_norm x c.symm
    have b := A.l2_opNorm_mulVec y
    rw [eq] at b; exact b

theorem reindex_norm {I J K M : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype M]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq M]
    (A : Matrix I J ℝ) (r : K ≃ I) (c : M ≃ J) : ‖A.submatrix r c‖ = ‖A‖ := by
  exact le_antisymm (reindex_norm_le A r c) (by simpa using reindex_norm_le (A.submatrix r c) r.symm c.symm)

def rightBorder (H : Mat) (p k : ℕ) : Matrix (Fin p) (Fin k) ℝ := fun i j => H i (p + j)

def lowerBorder (H : Mat) (p k : ℕ) : Matrix (Fin k) (Fin p) ℝ := fun i j => H (p + i) j

end PrefixBlocks

/-!
## Block inverse formula and the exact norms of the two outer factors

For nonempty Schur complements we retain the Euclidean direct-sum formula.
-/

section OuterNorm

open Matrix Real
open scoped Matrix.L2OpNorm

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [DecidableEq m] in

theorem outer_rows (A : Matrix m n ℝ) [Nonempty n] :
    ‖fromRows A (1 : Matrix n n ℝ)‖ = √(1 + ‖A‖ ^ 2) := by
  let B := fromRows A (1 : Matrix n n ℝ)
  let N (x : EuclideanSpace ℝ n) := ‖(EuclideanSpace.equiv m ℝ).symm (A *ᵥ x)‖
  let P (x : EuclideanSpace ℝ n) := ‖(EuclideanSpace.equiv (m ⊕ n) ℝ).symm (B *ᵥ x)‖
  have pythagoras (x : EuclideanSpace ℝ n) : P x ^ 2 = N x ^ 2 + ‖x‖ ^ 2 := by
    simp only [P, N, B, Matrix.fromRows_mulVec, Matrix.one_mulVec, EuclideanSpace.norm_eq]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Fintype.sum_sum_type]
    rfl
  change ‖B‖ = _
  apply le_antisymm
  · rw [Matrix.l2_opNorm_def B]
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    change P x ≤ _
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [pythagoras, mul_pow, Real.sq_sqrt (by positivity)]
    have b : N x ≤ ‖A‖ * ‖x‖ := A.l2_opNorm_mulVec x
    nlinarith only [pow_le_pow_left₀ (show 0 ≤ N x from norm_nonneg _) b 2]
  · have bound (x : EuclideanSpace ℝ n) : N x ^ 2 + ‖x‖ ^ 2 ≤ (‖B‖ * ‖x‖) ^ 2 := by
      rw [← pythagoras]
      exact pow_le_pow_left₀ (norm_nonneg _) (B.l2_opNorm_mulVec x) 2
    have b : 0 ≤ ‖B‖ ^ 2 - 1 := by
      let x := EuclideanSpace.single (Classical.arbitrary n) (1 : ℝ)
      have nx : ‖x‖ = 1 := by simp [x]
      have e := bound x
      rw [nx] at e
      nlinarith only [e, sq_nonneg (N x)]
    have a : ‖A‖ ≤ √(‖B‖ ^ 2 - 1) := by
      rw [Matrix.l2_opNorm_def A]
      apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
      intro x
      change N x ≤ _
      apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
      rw [mul_pow, Real.sq_sqrt b]
      nlinarith only [bound x]
    apply (Real.sqrt_le_iff).mpr
    refine ⟨norm_nonneg _, ?_⟩
    have c := pow_le_pow_left₀ (norm_nonneg A) a 2
    rw [Real.sq_sqrt b] at c
    linarith

theorem outer_cols (A : Matrix n m ℝ) [Nonempty n] :
    ‖fromCols A (1 : Matrix n n ℝ)‖ = √(1 + ‖A‖ ^ 2) := by
  rw [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    transpose_fromCols, transpose_one, outer_rows]
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]

/-- Equation (blockinverse) with the signs as displayed in the manuscript. -/
theorem block_inverse (G : Matrix m m ℝ) (U : Matrix m n ℝ) (V : Matrix n m ℝ)
    (D : Matrix n n ℝ) [Invertible G] [Invertible (D - V * ⅟ G * U)] :
    (fromBlocks G U V D)⁻¹ = fromBlocks (⅟ G) 0 0 0 +
      fromRows (-(⅟ G * U)) 1 * ⅟ (D - V * ⅟ G * U) * fromCols (-(V * ⅟ G)) 1 := by
  rw [block_correction]
  have h (A : Matrix m n ℝ) : fromRows (-A) (1 : Matrix n n ℝ) = -fromRows A (-1) := by simp
  have j (A : Matrix n m ℝ) : fromCols (-A) (1 : Matrix n n ℝ) = -fromCols A (-1) := by simp
  rw [h, j, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

theorem sharp_block_inverse (G : Matrix m m ℝ) (U : Matrix m n ℝ) (V : Matrix n m ℝ)
    (D : Matrix n n ℝ) [Nonempty n] [Invertible G] [Invertible (D - V * ⅟ G * U)] :
    ‖(fromBlocks G U V D)⁻¹‖ ≤ ‖⅟ G‖ +
      √(1 + ‖⅟ G * U‖ ^ 2) * ‖⅟ (D - V * ⅟ G * U)‖ * √(1 + ‖V * ⅟ G‖ ^ 2) := by
  rw [block_inverse]
  apply (norm_add_le ..).trans
  apply add_le_add (zero_extension_norm _)
  apply (Matrix.l2_opNorm_mul ..).trans
  apply le_trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul ..) (norm_nonneg _))
  rw [outer_rows, outer_cols, norm_neg, norm_neg]

theorem sharp_prefix_inverse (H : Mat) (p k : ℕ) (hk : 0 < k)
    (hp : ∀ t < p, pivot H t ≠ 0) (tailU : IsUnit (leading (tail H p) k)) :
    let G := leading H p
    let S := leading (tail H p) k
    ‖(leading H (p + k))⁻¹‖ ≤ ‖G⁻¹‖ +
      √(1 + ‖G⁻¹ * rightBorder H p k‖ ^ 2) * ‖S⁻¹‖ * √(1 + ‖lowerBorder H p k * G⁻¹‖ ^ 2) := by
  intro G S
  let U := rightBorder H p k
  let V := lowerBorder H p k
  let D : Matrix (Fin k) (Fin k) ℝ := fun i j => H (p + i) (p + j)
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  letI : Invertible G := (leading_unit H hp).invertible
  have mat : (leading H (p + k)).submatrix finSumFinEquiv finSumFinEquiv = fromBlocks G U V D := by
    ext i j; cases i <;> cases j <;> rfl
  have sch : D - V * ⅟ G * U = S := by
    ext i j
    rw [Matrix.invOf_eq_nonsing_inv]
    change D i j - ((V * G⁻¹) * U) i j = stage H p (p + i) (p + j)
    rw [schur_entry H hp, Matrix.mul_assoc]
    simp [Matrix.mul_apply, D, V, U, lowerBorder, rightBorder, Matrix.mulVec, dotProduct, G]
  have unitSch : IsUnit (D - V * ⅟ G * U) := by rw [sch]; exact tailU
  letI : Invertible (D - V * ⅟ G * U) := unitSch.invertible
  rw [← reindex_norm ((leading H (p + k))⁻¹) finSumFinEquiv finSumFinEquiv,
    ← Matrix.inv_submatrix_equiv, mat]
  have bound := sharp_block_inverse G U V D
  simp only [Matrix.invOf_eq_nonsing_inv] at sch bound
  rw [sch] at bound; exact bound

end OuterNorm

end HadamardQuasipoly
