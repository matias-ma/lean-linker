import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.NoncommRing
import HadamardQuasipoly.Basic

/-!
# Stability of leading inverses and Schur complements
-/

noncomputable section

namespace HadamardQuasipoly

/-! The Neumann series and the resolvent identity in Lemma 3. -/

section InverseBounds

section Perturbation
variable {R : Type*} [NormedRing R] [CompleteSpace R] [Nontrivial R] [NormOneClass R]

/-- The inverse perturbation argument used twice in Lemma 3. It also
constructs the inverse of the perturbed matrix. -/
theorem nearby_inverse (A : Rˣ) (E : R) (h : ‖(↑A⁻¹ : R)‖ * ‖E‖ ≤ 1 / 2) :
    ∃ B : Rˣ, (B : R) = A + E ∧ ‖(↑B⁻¹ : R)‖ ≤ 2 * ‖(↑A⁻¹ : R)‖ ∧
      ‖(↑B⁻¹ : R) - ↑A⁻¹‖ ≤ 2 * ‖E‖ * ‖(↑A⁻¹ : R)‖ ^ 2 := by
  have pos := Units.norm_pos A⁻¹
  have small : ‖E‖ < ‖(↑A⁻¹ : R)‖⁻¹ := by rw [← one_div, lt_div_iff₀ pos]; nlinarith
  let B := A.add E small
  have val : (B : R) = A + E := rfl
  have id : (↑B⁻¹ : R) - ↑A⁻¹ = -((↑B⁻¹ : R) * E*↑A⁻¹) := by
    rw [show E = (B : R) - A by rw [val]; abel]
    simp [mul_sub, sub_mul, mul_assoc]
  have nd := norm_mul_le ((↑B⁻¹ : R) * E) (↑A⁻¹ : R)
  have nd' := mul_le_mul_of_nonneg_right (norm_mul_le (↑B⁻¹ : R) E) pos.le
  have dist : ‖(↑B⁻¹ : R) - ↑A⁻¹‖ ≤ ‖(↑B⁻¹ : R)‖ * ‖E‖ * ‖(↑A⁻¹ : R)‖ := by
    rw [id, norm_neg]; exact nd.trans nd'
  let X := -((↑A⁻¹ : R) * E)
  have nx : ‖X‖ ≤ 1 / 2 := by
    unfold X
    rw [norm_neg]
    exact (norm_mul_le _ _).trans h
  have smallX : ‖X‖ < 1 := by linarith
  have geom : ‖Ring.inverse (1 - X)‖ ≤ 2 := by
    rw [NormedRing.inverse_one_sub X smallX]
    apply (tsum_geometric_le_of_norm_lt_one X smallX).trans
    rw [norm_one, sub_self, zero_add, inv_eq_one_div, div_le_iff₀ (by linarith : 0 < 1 - ‖X‖)]
    linarith
  have resolvent : (↑B⁻¹ : R) = Ring.inverse (1 - X) * ↑A⁻¹ := by
    unfold B X
    rw [Units.add, Units.copy_eq, mul_inv_rev, Units.val_mul, ← Ring.inverse_unit, Units.val_oneSub]
  have hb : ‖(↑B⁻¹ : R)‖ ≤ 2 * ‖(↑A⁻¹ : R)‖ := by
    rw [resolvent]
    exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right geom pos.le)
  refine ⟨B, val, hb, dist.trans ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right hb (mul_nonneg (norm_nonneg E) pos.le)]

theorem inverse_within (B C : R) (hb : IsUnit B) {η : ℝ} (hd : ‖C - B‖ ≤ η)
    (hs : η * ‖Ring.inverse B‖ ≤ 1 / 2) :
    IsUnit C ∧ ‖Ring.inverse C‖ ≤ 2 * ‖Ring.inverse B‖ ∧
    ‖Ring.inverse C - Ring.inverse B‖ ≤ 2 * η * ‖Ring.inverse B‖ ^ 2 := by
  obtain ⟨u, rfl⟩ := hb
  rw [Ring.inverse_unit] at hs ⊢
  have sm := mul_le_mul_of_nonneg_right hd (norm_nonneg (↑u⁻¹ : R))
  obtain ⟨v, hv, h1, h2⟩ := nearby_inverse u (C-↑u) (by nlinarith only [sm, hs])
  have cv : (v : R) = C := by rw [hv]; abel
  rw [← cv, Ring.inverse_unit]
  refine ⟨v.isUnit, h1, h2.trans ?_⟩
  nlinarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg ‖(↑u⁻¹ : R)‖)]

end Perturbation

end InverseBounds

/-! Lemma 3, the entrywise perturbation estimate for rounding. -/

section Perturbation

open scoped Matrix.L2OpNorm
open Matrix

private theorem dot_bound {k : ℕ} (u v : Fin k → ℝ) :
    |dotProduct u v| ≤ ‖euclid u‖ * ‖euclid v‖ := by
  have h := abs_real_inner_le_norm (euclid u) (euclid v)
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, euclid, mul_comm] using h

theorem opNorm_of_entries {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    {δ : ℝ} (hd : 0 ≤ δ) (h : ∀ i j, |A i j| ≤ δ) : ‖A‖ ≤ k * δ := by
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  let v := (EuclideanSpace.equiv (Fin k) ℝ) x
  change ‖euclid (A *ᵥ v)‖ ≤ _
  have hv : euclid v = x := (EuclideanSpace.equiv (Fin k) ℝ).symm_apply_apply x
  have row (i : Fin k) : |(A *ᵥ v) i| ≤ Real.sqrt k * δ * ‖x‖ := by
    apply (dot_bound (A i) v).trans
    rw [hv]; exact mul_le_mul_of_nonneg_right (border_norm _ hd (h i)) (norm_nonneg _)
  apply (border_norm _ (by positivity) row).trans
  apply le_of_eq
  calc _ = (Real.sqrt k) ^ 2 * δ * ‖x‖ := by ring
       _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg k)]

/-- The two inverse estimates in Lemma 3 in the actual spectral norm. -/
theorem rounded_inverse {k : ℕ} (hk : 0 < k) (B C : Matrix (Fin k) (Fin k) ℝ)
    (unit : IsUnit B) {h : ℝ} (hh : 0 ≤ h) (diff : ∀ i j, |C i j - B i j| ≤ h)
    (small : k * h * ‖B⁻¹‖ ≤ 1 / 2) :
    IsUnit C ∧ ‖C⁻¹‖ ≤ 2 * ‖B⁻¹‖ ∧ ‖C⁻¹ - B⁻¹‖ ≤ 2 * k * h * ‖B⁻¹‖ ^ 2 := by
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have de : ‖C - B‖ ≤ k * h := opNorm_of_entries _ hh diff
  simp only [Matrix.nonsing_inv_eq_ringInverse] at small ⊢
  simpa only [mul_assoc] using inverse_within B C unit de small

/-- Three terms in the change of b B⁻¹ c, with arbitrary rectangular borders
represented as vectors. B and C here stand for the two inverse operators. -/
theorem border_product_change {k : ℕ} (B C : Matrix (Fin k) (Fin k) ℝ)
    (b b' c c' : Fin k → ℝ) {h : ℝ} (hh : 0 ≤ h)
    (hb' : ∀ i, |b' i| ≤ 1) (hc : ∀ i, |c i| ≤ 1)
    (db : ∀ i, |b' i - b i| ≤ h) (dc : ∀ i, |c' i - c i| ≤ h)
    (nC : ‖C‖ ≤ 2 * ‖B‖) (nDiff : ‖C - B‖ ≤ 2 * k * h * ‖B‖ ^ 2) :
    |dotProduct b' (C *ᵥ c') - dotProduct b (B *ᵥ c)| ≤ h * (3 * k * ‖B‖ + 2 * k ^ 2 * ‖B‖ ^ 2) := by
  have id : dotProduct b' (C *ᵥ c') - dotProduct b (B *ᵥ c) =
      dotProduct (b' - b) (B *ᵥ c) + dotProduct b' (C *ᵥ (c' - c)) +
      dotProduct b' ((C - B) *ᵥ c) := by simp [sub_dotProduct, mulVec_sub, sub_mulVec, dotProduct_sub]; abel
  have term (M : Matrix (Fin k) (Fin k) ℝ) (v w : Fin k → ℝ) {a b' u : ℝ}
      (ha : 0 ≤ a) (hb' : 0 ≤ b') (hu : ‖M‖ ≤ u)
      (hv : ∀ i, |v i| ≤ a) (hw : ∀ i, |w i| ≤ b') :
      |dotProduct v (M *ᵥ w)| ≤ k * a * u * b' := by
    have hu0 := (norm_nonneg M).trans hu
    apply (bilinear_bound M v w).trans
    calc _ ≤ (Real.sqrt k * a) * u * (Real.sqrt k * b') := by
           gcongr <;> first | exact border_norm _ ha hv | exact border_norm _ hb' hw
         _ = _ := by
           calc _ = (Real.sqrt k) ^ 2 * a * u * b' := by ring
                _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg k)]
  rw [id]
  apply (abs_add_le ..).trans
  apply (add_le_add_right (abs_add_le ..) _).trans
  have e := term B (b' - b) c hh (by norm_num) le_rfl db hc
  have f := term C b' (c' - c) (by norm_num) hh nC hb' dc
  have g := term (C - B) b' c (by norm_num) (by norm_num) nDiff hb' hc
  nlinarith only [e, f, g]

end Perturbation

/-! Bounding the norm of a selector or a diagonal scaling by absolute row and column sums. -/

section RowColumnNorm

open Matrix Finset
open scoped Matrix.L2OpNorm

theorem norm_of_row_col_sums {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (row : ∀ i, ∑ j, |A i j| ≤ R) (col : ∀ j, ∑ i, |A i j| ≤ C) :
    ‖A‖ ≤ Real.sqrt (R * C) := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  change ‖euclid (A *ᵥ x)‖ ≤ Real.sqrt (R * C) * ‖x‖
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  simp only [EuclideanSpace.norm_eq]
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  change (∑ i : Fin n, ‖(A *ᵥ x) i‖ ^ 2) ≤ _
  simp only [Real.norm_eq_abs, sq_abs]
  have cs (i : Fin n) : (A *ᵥ x) i ^ 2 ≤ R * ∑ j, |A i j| * (x j) ^ 2 := by
    apply (sum_sq_le_sum_mul_sum_of_sq_eq_mul univ (fun j _ => abs_nonneg (A i j))
      (fun j _ => mul_nonneg (abs_nonneg (A i j)) (sq_nonneg (x j))) (r := fun j => A i j * x j)
      (fun j _ => by rw [mul_pow, ← mul_assoc, ← sq, sq_abs])).trans
    exact mul_le_mul_of_nonneg_right (row i) (by positivity)
  apply (sum_le_sum (fun i _ => cs i)).trans
  rw [← mul_sum, Finset.sum_comm, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hR
  rw [mul_sum]
  apply sum_le_sum; intro j _; rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (col j) (sq_nonneg _)

end RowColumnNorm

/-! Lemma 3. Two-sided diagonal scaling commutes with each Schur update,
as used for tie breaking in Shah and Urschel, Remark 7.13. -/

def diagonalScale (d : ℕ → ℝ) (A : Mat) : Mat := fun i j => (d i * d j) * A i j

/-- After eliminating the first k indices, entry (i,j) still scales by dᵢ dⱼ. -/
theorem diagonalScale_stage (d : ℕ → ℝ) (A : Mat) {k : ℕ}
    (hd : ∀ t < k, d t ≠ 0) (i j : ℕ) :
    stage (diagonalScale d A) k i j = (d i * d j) * stage A k i j := by
  induction k generalizing i j with
  | zero => rfl
  | succ k ih =>
    have prior := ih (fun t ht => hd t (Nat.lt_succ_of_lt ht))
    have dk := hd k (Nat.lt_succ_self k)
    simp only [stage, update, prior]
    by_cases hp : stage A k k k = 0
    · simp [hp]
    · field_simp [dk, hp]; ring

/-! Lemma 3. Small rounding errors preserve a strict pivot sequence,
including its last pivot. The proof uses actual recursive Schur complements
and includes the empty prefix separately. -/

section Stability

open scoped Matrix.L2OpNorm
open Matrix

def roundingError (h : ℝ) (k : ℕ) (K : ℝ) := h * (1 + 3 * k * K + 2 * k ^ 2 * K ^ 2)

theorem rounded_stages (B C : Mat) {n : ℕ} {h : ℝ} (hh : 0 ≤ h)
    (cp : CP B n) (boundB : ∀ i < n, ∀ j < n, |B i j| ≤ 1)
    (boundC : ∀ i < n, ∀ j < n, |C i j| ≤ 1)
    (diff : ∀ i < n, ∀ j < n, |C i j - B i j| ≤ h)
    (small : ∀ k < n, k * h * ‖(leading B k)⁻¹‖ ≤ 1 / 2)
    (positive : ∀ k < n, roundingError h k ‖(leading B k)⁻¹‖ < |pivot B k|)
    (strict : ∀ k < n, ∀ i, k ≤ i → i < n → ∀ j, k ≤ j → j < n → (i, j) ≠ (k, k) →
        |stage B k i j| + 2 * roundingError h k ‖(leading B k)⁻¹‖ < |pivot B k|) :
    CP C n ∧ (∀ k < n, ∀ i < n, ∀ j < n,
      |stage C k i j - stage B k i j| ≤ roundingError h k ‖(leading B k)⁻¹‖) := by
  have estimates {k : ℕ} (hk : k < n) (pC : ∀ t < k, pivot C t ≠ 0)
      (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n) :
      |stage C k i j - stage B k i j| ≤ roundingError h k ‖(leading B k)⁻¹‖ := by
    by_cases z : k = 0
    · subst k; simpa [roundingError, stage] using diff i hi j hj
    have pB := fun t (ht : t < k) => (cp t (ht.trans hk)).1
    have unit := leading_unit B pB
    obtain ⟨_, op, de⟩ := rounded_inverse (Nat.pos_of_ne_zero z) (leading B k) (leading C k)
      unit hh (fun i j => diff i (i.isLt.trans hk) j (j.isLt.trans hk)) (small k hk)
    have be := border_product_change (leading B k)⁻¹ (leading C k)⁻¹
      (fun t : Fin k => B i t) (fun t : Fin k => C i t)
      (fun t : Fin k => B t j) (fun t : Fin k => C t j) hh
      (fun t => boundC i hi t (t.isLt.trans hk)) (fun t => boundB t (t.isLt.trans hk) j hj)
      (fun t => diff i hi t (t.isLt.trans hk)) (fun t => diff t (t.isLt.trans hk) j hj) op de
    rw [schur_entry C pC, schur_entry B pB,
      show ∀ a b c d : ℝ, a - b - (c - d) = (a - c) - (b - d) by intros; ring]
    apply (abs_sub _ _).trans
    unfold roundingError; nlinarith only [diff i hi j hj, be]
  have nz (k : ℕ) (hk : k < n) : 0 < |pivot C k| := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have pe := estimates hk (fun t ht => abs_pos.mp (ih t ht (ht.trans hk))) k hk k hk
      change |pivot C k - pivot B k| ≤ _ at pe
      have d := (abs_abs_sub_abs_le_abs_sub (pivot C k) (pivot B k)).trans pe
      linarith [(abs_le.mp d).1, positive k hk]
  have all (k : ℕ) (hk : k < n) := estimates hk (fun t ht => abs_pos.mp (nz t (ht.trans hk)))
  refine ⟨?_, all⟩
  intro k hk; refine ⟨abs_pos.mp (nz k hk), ?_⟩
  intro i hi hin j hj hjn
  by_cases eq : (i, j) = (k, k)
  · cases Prod.mk.inj eq with | intro a b => subst i; subst j; rfl
  · have p := all k hk k hk k hk
    change |pivot C k - pivot B k| ≤ _ at p
    have e := all k hk i hin j hjn
    have gap := strict k hk i hi hin j hj hjn eq
    have d := (abs_abs_sub_abs_le_abs_sub (pivot C k) (pivot B k)).trans p
    have tri := abs_add_le (stage C k i j - stage B k i j) (stage B k i j)
    rw [sub_add_cancel] at tri
    apply le_of_lt
    linarith [(abs_le.mp d).1]

end Stability

end HadamardQuasipoly
