import HadamardQuasipoly.Elimination

/-!
# Lemma 1. The pivots of sT
-/

noncomputable section

namespace HadamardQuasipoly

/-!
The first alternative below is a small column. The second allows arbitrary
linear combinations, including those supported on already eliminated columns.
-/

open scoped Matrix.L2OpNorm

def ColumnCondition (S T : Mat) (m N : ℕ) (s M : ℝ) : Prop :=
  ∀ j < N, (∀ i < m, |S i j| ≤ M) ∨
    ∃ ξ : Fin m → ℝ, (∑ a, |ξ a|) ≤ s ∧ ∀ i < m, S i j = ∑ a, ξ a * T i a

private theorem combination_bound {m : ℕ} (v ξ : Fin m → ℝ) {s p : ℝ} (hp : 0 ≤ p)
    (hξ : (∑ a, |ξ a|) ≤ s) (hv : ∀ a, |v a| ≤ p) :
    |∑ a, ξ a * v a| ≤ s * p := by
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hξ hp)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)

/-- Lemma 1 (lem:compare). The signed pivot identity also gives the magnitudes. -/
theorem compare_pivots {m N : ℕ} (hm : 0 < m) (hmN : m ≤ N) {T S : Mat}
    (cp : CP T m) (sign : SignMatrix T m) {s M : ℝ} (hs : 0 < s) (hM : 0 < M)
    (cost : M * m * psi T m ≤ s)
    (block : ∀ i < m, ∀ j < m, S i j = s * T i j)
    (cols : ColumnCondition S T m N s M)
    (below : ∀ i < N, m ≤ i → ∀ j < N, |S i j| ≤ M) :
    PrefixCP S m N ∧ ∀ k < m, pivot S k = s * pivot T k := by
  have piv (k : ℕ) (hk : k < m) : pivot S k = s * pivot T k :=
    scaled_block_stages S T hs.ne' block hk.le k hk k hk
  have nz (k : ℕ) (hk : k < m) : pivot S k ≠ 0 := by
    rw [piv k hk]
    exact mul_ne_zero hs.ne' (cp k hk).1
  have le : M ≤ s := by
    have ψ := one_le_psi hm cp (sign 0 hm 0 hm).abs_eq_one
    have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact (le_mul_of_one_le_right hM.le m1).trans
      ((le_mul_of_one_le_right (by positivity) ψ).trans cost)
  have allCols (j : ℕ) (hj : j < N) (i : ℕ) (hi : i < m) : |S i j| ≤ s := by
    rcases cols j hj with small | ⟨ξ, hξ, hcol⟩
    · exact (small i hi).trans le
    rw [hcol i hi]
    simpa using combination_bound (fun a : Fin m => T i a) ξ zero_le_one hξ
      (fun a => (sign i hi a a.isLt).abs_eq_one.le)
  refine ⟨?_, piv⟩
  intro k hk
  refine ⟨nz k hk, ?_⟩
  intro i hi hin j hj hjn
  rw [piv k hk, abs_mul, abs_of_pos hs]
  have hp (t : ℕ) (ht : t < k) := nz t (ht.trans hk)
  have hlead : leading S k = s • leading T k := by
    ext u v
    exact block u (u.isLt.trans hk) v (v.isLt.trans hk)
  have inv : ‖(leading S k)⁻¹‖ = s⁻¹ * ‖(leading T k)⁻¹‖ := by
    letI : Invertible s := invertibleOfNonzero hs.ne'
    have unit := leading_unit T (fun t (ht : t < k) => (cp t (ht.trans hk)).1)
    rw [hlead, Matrix.inv_smul _ _ ((Matrix.isUnit_iff_isUnit_det ..).1 unit), invOf_eq_inv,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
  have small_bound : M + M * k * ‖(leading T k)⁻¹‖ ≤ s * |pivot T k| := by
    have h := mul_le_mul_of_nonneg_left (weighted_psi cp hk) hM.le
    nlinarith only [h, mul_le_mul_of_nonneg_right cost (abs_nonneg (pivot T k))]
  by_cases sel : i < m
  · rcases cols j hjn with small | ⟨ξ, hξ, hcol⟩
    · have e := schur_bound S hp i j s M hs.le hM.le
        (fun t => by
          rw [block i sel t (t.isLt.trans hk), abs_mul, abs_of_pos hs,
            (sign i sel t (t.isLt.trans hk)).abs_eq_one, mul_one])
        (fun t => small t (t.isLt.trans hk))
      rw [inv, show s * k * (s⁻¹ * ‖(leading T k)⁻¹‖) * M = M * k * ‖(leading T k)⁻¹‖ by
        field_simp; ring] at e
      exact e.trans ((add_le_add_right (small i sel) _).trans small_bound)
    · rw [column_stages S T hs.ne' block j _ hcol hk.le i sel, residual_sum]
      apply combination_bound _ ξ (abs_nonneg _) hξ
      intro a
      rw [residual_col]
      rcases lt_or_ge a.val k with ha | ha
      · rw [eliminated_col T (fun t ht => (cp t (ht.trans hk)).1) ha i, abs_zero]
        exact abs_nonneg _
      exact (cp k hk).2 i hi sel a ha a.isLt
  · have e := schur_bound S hp i j M s hM.le hs.le
      (fun t => below i hin (by omega) t ((t.isLt.trans hk).trans_le hmN))
      (fun t => allCols j hjn t (t.isLt.trans hk))
    rw [inv, show M * k * (s⁻¹ * ‖(leading T k)⁻¹‖) * s = M * k * ‖(leading T k)⁻¹‖ by
      field_simp] at e
    exact e.trans ((add_le_add_right (below i hin (by omega) j hjn) _).trans small_bound)

end HadamardQuasipoly
