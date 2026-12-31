import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.GCongr
import HadamardQuasipoly.Basic

/-!
# Wilkinson’s product bound and its logarithmic estimate
-/

noncomputable section

namespace HadamardQuasipoly

/-! Wilkinson's bound, including the product and its explicit logarithmic estimate.
The determinant bound is the arithmetic–geometric mean inequality on the Gram matrix. -/

open Matrix Real Finset

private def window (A : Mat) (k r : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  fun i j => stage A k (k + i.val) (k + j.val)

private theorem window_det_step (A : Mat) (k r : ℕ) (hp : pivot A k ≠ 0) :
    (window A k (r + 1)).det = pivot A k * (window A (k + 1) r).det := by
  let e : Fin 1 ⊕ Fin r ≃ Fin (r + 1) := finSumFinEquiv.trans (finCongr (Nat.add_comm ..))
  let P : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => pivot A k
  let B : Matrix (Fin 1) (Fin r) ℝ := fun _ j => stage A k k (k + 1 + j.val)
  let C : Matrix (Fin r) (Fin 1) ℝ := fun i _ => stage A k (k + 1 + i.val) k
  let D : Matrix (Fin r) (Fin r) ℝ := fun i j => stage A k (k + 1 + i.val) (k + 1 + j.val)
  let Pinv : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => (pivot A k)⁻¹
  letI : Invertible P := ⟨Pinv, by
    ext i j
    simp [Pinv, P, Matrix.mul_apply, Matrix.one_apply, Subsingleton.elim i j, hp],
    by ext i j; simp [Pinv, P, Matrix.mul_apply, Matrix.one_apply, Subsingleton.elim i j, hp]⟩
  have mat : (window A k (r + 1)).submatrix e e = fromBlocks P B C D := by
    ext i j; cases i <;> cases j <;> simp [e, finSumFinEquiv, window, P, B, C, D, pivot,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Fin.val_eq_zero]
  have sch : D - C * ⅟ P * B = window A (k + 1) r := by
    ext i j
    change D i j - ((C * Pinv) * B) i j = _
    simp [D, B, C, Pinv, Matrix.mul_apply, window, stage, update, pivot, div_eq_mul_inv]; ring
  rw [← Matrix.det_submatrix_equiv_self e, mat, Matrix.det_fromBlocks₁₁, sch]
  simp [P, Matrix.det_unique]

private theorem window_det (A : Mat) {k r n : ℕ} (cp : CP A n) (h : k + r ≤ n) :
    |(window A k r).det| = ∏ j ∈ range r, |pivot A (k + j)| := by
  induction r generalizing k with
  | zero => simp
  | succ r ih =>
    rw [window_det_step A k r (cp k (by omega)).1, abs_mul, ih (by omega),
      Finset.prod_range_succ']
    simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, mul_comm]

/-- Apply log x ≤ x - 1 to the normalized eigenvalues. -/
private theorem log_det_le {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ)
    (hr : 0 < r) (hne : M.det ≠ 0) {p : ℝ} (hp : 0 < p)
    (h : ∀ i j, |M i j| ≤ p) :
    log |M.det| ≤ r * (log p + log r / 2) := by
  let G := M * Mᴴ
  have ps : G.IsHermitian := isHermitian_mul_conjTranspose_self _
  let v := ps.eigenvalues
  have trace_eq : G.trace = ∑ i, v i := by
    conv_lhs => rw [ps.spectral_theorem, trace_mul_cycle]
    simp [v, trace_diagonal]
  have trace_le : ∑ i, v i ≤ r * (r * p ^ 2) := by
    rw [← trace_eq, trace]
    calc
      _ ≤ ∑ _ : Fin r, ∑ _ : Fin r, p ^ 2 := by
        apply sum_le_sum
        intro i _
        simp only [diag_apply, G, Matrix.mul_apply, conjTranspose_apply, star_trivial]
        apply sum_le_sum
        intro j _
        rw [← sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i j) _
      _ = _ := by simp [nsmul_eq_mul]
  have det_eq : ∏ i, v i = |M.det| ^ 2 := by
    have e := ps.det_eq_prod_eigenvalues
    simpa [G, v, Matrix.det_mul, sq_abs, pow_two] using e.symm
  have vpos (i : Fin r) (_ : i ∈ univ) : 0 < v i := by
    refine lt_of_le_of_ne (eigenvalues_self_mul_conjTranspose_nonneg M i) ?_
    intro hi
    have z : ∏ j, v j = 0 := prod_eq_zero (mem_univ i) hi.symm
    rw [det_eq] at z
    exact (pow_ne_zero _ (abs_ne_zero.mpr hne)) z
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have a : 0 < r * p ^ 2 := by positivity
  have e := sum_le_sum (s := univ) (fun i hi =>
    log_le_sub_one_of_pos (div_pos (vpos i hi) a))
  simp_rw [log_div (vpos _ (mem_univ _)).ne' a.ne'] at e
  rw [sum_sub_distrib, ← log_prod _ _ (fun i hi => (vpos i hi).ne'), det_eq,
    sum_sub_distrib, ← sum_div, log_pow, log_mul hr'.ne' (by positivity), log_pow] at e
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one] at e
  linarith only [e, (div_le_iff₀ a).mpr trace_le]

private def blockSum (f : ℕ → ℝ) (k r : ℕ) := ∑ j ∈ range r, f (k + j)

private theorem block_log (A : Mat) {n : ℕ} (cp : CP A n) {k r : ℕ}
    (hr : 0 < r) (h : k + r ≤ n) :
    blockSum (fun j => log |pivot A j|) k r ≤ r * (log |pivot A k| + log r / 2) := by
  have hk : k < n := by omega
  have p (j : ℕ) (hj : j ∈ range r) : 0 < |pivot A (k + j)| :=
    abs_pos.mpr (cp _ (by have := mem_range.mp hj; omega)).1
  have ne : (window A k r).det ≠ 0 := by
    apply abs_pos.mp
    rw [window_det A cp h]
    exact prod_pos p
  have e := log_det_le (window A k r) hr ne (abs_pos.mpr (cp k hk).1)
    (fun i j => (cp k hk).2 _ (by omega) (by omega) _ (by omega) (by omega))
  rw [window_det A cp h, log_prod _ _ (fun j hj => (p j hj).ne')] at e
  exact e

def wilkinsonSum (j : ℕ) := ∑ i ∈ range j, log ((i : ℝ) + 2) / (i + 1 : ℝ)

/-- Bound the change of the mean log pivot when the first element is dropped. -/
private theorem last_log (f : ℕ → ℝ) (n : ℕ)
    (bound : ∀ k r : ℕ, 0 < r → k + r ≤ n → blockSum f k r ≤ r * (f k + log r / 2))
    {k j : ℕ} (h : k + j < n) :
    f (k + j) ≤ blockSum f k (j + 1) / (j + 1 : ℝ) + wilkinsonSum j / 2 := by
  induction j generalizing k with
  | zero => simp [blockSum, wilkinsonSum]
  | succ j ih =>
    have old := ih (k := k + 1) (by omega)
    rw [show k + 1 + j = k + (j + 1) by omega] at old
    let S := blockSum f (k + 1) (j + 1)
    have eq : blockSum f k (j + 1 + 1) = f k + S := by
      simp [S, blockSum, Finset.sum_range_succ' (f := fun t => f (k + t)) (j + 1),
        Nat.add_comm, Nat.add_assoc, Nat.add_left_comm, add_comm]
    have b := bound k (j + 1 + 1) (by omega) (by omega)
    rw [eq] at b ⊢
    push_cast at b ⊢
    change f (k + (j + 1)) ≤ S / (j + 1 : ℝ) + _ at old
    apply old.trans
    have gap : S / (j + 1 : ℝ) ≤ (f k + S) / (j + 1 + 1 : ℝ) + (log (j + 1 + 1 : ℝ) / 2) / (j + 1 : ℝ) := by
      rw [div_add_div _ _ (by positivity) (by positivity)]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      have e := mul_le_mul_of_nonneg_right b (show 0 ≤ (j : ℝ) + 1 by positivity)
      nlinarith only [e]
    rw [wilkinsonSum, wilkinsonSum, sum_range_succ, show (j : ℝ) + 2 = j + 1 + 1 by ring]
    rw [div_right_comm (log _) 2] at gap
    linarith only [gap]

def wilkinsonProduct (n : ℕ) : ℝ :=
  √((n : ℝ) * ∏ i ∈ range (n - 1), ((i : ℝ) + 2) ^ (1 / (i + 1 : ℝ)))

theorem wilkinsonProduct_pos {n : ℕ} (hn : 0 < n) : 0 < wilkinsonProduct n := by
  apply Real.sqrt_pos.2
  exact mul_pos (by positivity) (prod_pos fun _ _ => by positivity)

theorem log_wilkinsonProduct {n : ℕ} (hn : 0 < n) :
    log (wilkinsonProduct n) = (log n + wilkinsonSum (n - 1)) / 2 := by
  have p (i : ℕ) (_ : i ∈ range (n - 1)) : 0 < ((i : ℝ) + 2) ^ (1 / (i + 1 : ℝ)) := by positivity
  rw [wilkinsonProduct, log_sqrt (mul_nonneg (by positivity) (prod_pos p).le),
    log_mul (by positivity) (prod_pos p).ne', log_prod _ _ (fun i hi => (p i hi).ne')]
  congr 2
  apply sum_congr rfl
  intro i _
  rw [log_rpow (by positivity)]
  ring

theorem wilkinson_product {n : ℕ} {A : Mat} (hn : 0 < n) (cp : CP A n) :
    growth A n ≤ wilkinsonProduct n := by
  have first : 0 < |A 0 0| := abs_pos.mpr (cp 0 hn).1
  have individual (j : ℕ) (hj : j < n) : |pivot A j| ≤ wilkinsonProduct n * |A 0 0| := by
    have l := last_log (fun t => log |pivot A t|) n
      (fun _ _ hr h => block_log A cp hr h) (k := 0) (j := j) (by omega)
    have start := block_log A cp (k := 0) (r := j + 1) (by omega) (by omega)
    push_cast at start
    rw [mul_comm (j + 1 : ℝ)] at start
    have mean := (div_le_iff₀ (by positivity : (0 : ℝ) < j + 1)).2 start
    simp only [zero_add] at l
    have mono : wilkinsonSum j ≤ wilkinsonSum (n - 1) := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (show j ≤ n - 1 by omega))
      intro i _ _
      exact div_nonneg (log_nonneg (by linarith [Nat.cast_nonneg i (α := ℝ)])) (by positivity)
    have ln := log_le_log (show 0 < (j : ℝ) + 1 by positivity) (show (j : ℝ) + 1 ≤ n by exact_mod_cast hj)
    apply (log_le_log_iff (abs_pos.mpr (cp j hj).1) (mul_pos (wilkinsonProduct_pos hn) first)).mp
    rw [log_mul (wilkinsonProduct_pos hn).ne' first.ne', log_wilkinsonProduct hn]
    change _ ≤ _ + log |pivot A 0|
    linarith only [l, mean, mono, ln]
  unfold growth
  apply (div_le_iff₀ first).2
  have cap (k : ℕ) (hk : k ≤ n) : peak A k ≤ wilkinsonProduct n * |A 0 0| := by
    induction k with
    | zero => exact (mul_pos (wilkinsonProduct_pos hn) first).le
    | succ k ih => exact max_le (ih (by omega)) (individual _ (by omega))
  exact cap n le_rfl

/-- A quadratic lower estimate on the logarithm, used for the sum in (Wilkinson). -/
private theorem log_lower {x : ℝ} (hx : 0 ≤ x) : x - x ^ 2 / 2 ≤ log (1 + x) := by
  let f := fun t : ℝ => log (1 + t) - t + t ^ 2 / 2
  have der (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt f ((1 + t)⁻¹ - 1 + t) t := by
    have h := ((hasDerivAt_id' t).const_add 1).log (by dsimp; positivity)
    convert (h.sub (hasDerivAt_id' t)).add (((hasDerivAt_id' t).pow 2).div_const 2) using 1
    simp [one_div]
  have m : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (f' := fun t => (1 + t)⁻¹ - 1 + t)
    · exact fun t ht => (der t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (der t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      have ht' : 0 ≤ t := interior_subset ht
      have pos : 0 < 1 + t := by positivity
      rw [show (1 + t)⁻¹ - 1 + t = t ^ 2 / (1 + t) by field_simp; ring]
      positivity
  have h := m (Set.left_mem_Ici (a := (0 : ℝ))) hx hx
  simp [f] at h
  linarith

private def remainder (x : ℝ) := 2 / 3 * ((2 + log x) / x)

/-- Subtract the integral of log t / t. The errors telescope against the remainder. -/
private theorem log_step {x : ℝ} (hx : 3 ≤ x) :
    log (x + 1) / x + remainder (x + 1) ≤
      ((log (x + 1)) ^ 2 - (log x) ^ 2) / 2 + remainder x := by
  have xp : 0 < x := by linarith
  have lp := log_nonneg (show 1 ≤ x by linarith)
  let z := log (x + 1) - log x
  have ez : log (1 + 1 / x) = z := by
    rw [show 1 + 1 / x = (x + 1) / x by field_simp, log_div (by positivity) xp.ne']
  have zu : z ≤ 1 / x := by
    have a := log_le_sub_one_of_pos (show 0 < 1 + 1 / x by positivity)
    rw [ez] at a
    linarith
  have zl : 1 / x - (1 / x) ^ 2 / 2 ≤ z := ez ▸ log_lower (by positivity : 0 ≤ 1 / x)
  have err : log (x + 1) / x ≤ ((log (x + 1)) ^ 2 - (log x) ^ 2) / 2 + (log x + 1) / (2 * x ^ 2) := by
    have e := mul_le_mul_of_nonneg_left zl lp
    rw [show log (x + 1) = z + log x by unfold z; ring,
        show (log x + 1) / (2 * x ^ 2) = (log x + 1) * (1 / x) ^ 2 / 2 by ring,
        div_eq_mul_one_div (z + _)]
    nlinarith only [sq_nonneg (z - 1 / x), e]
  have rem : (log x + 1) / (2 * x ^ 2) + remainder (x + 1) ≤ remainder x := by
    have a : x * z ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ xp).mp zu
    have b : (log x + 1) / (2 * x ^ 2) ≤ 2 / 3 * ((log x + 1) / (x * (x + 1))) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) xp.le) (show 0 ≤ log x + 1 by linarith)]
    apply (add_le_add_right b _).trans
    unfold remainder
    rw [← mul_add, div_add_div _ _ (by positivity) (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    dsimp only [z] at a
    nlinarith only [mul_le_mul_of_nonneg_left a (mul_nonneg xp.le (show 0 ≤ x + 1 by positivity))]
  linarith

private theorem wilkinson_sum_le (j : ℕ) :
    wilkinsonSum j ≤ log (j + 1 : ℝ) ^ 2 / 2 + 2 * log 2 := by
  have sharp (k : ℕ) : wilkinsonSum (k + 2) + remainder (k + 3 : ℝ) ≤
      log (k + 3 : ℝ) ^ 2 / 2 + 2 * log 2 := by
    induction k with
    | zero =>
      have l3 : 1 ≤ log 3 := (le_log_iff_exp_le (by norm_num)).mpr (by linarith [exp_one_lt_d9])
      norm_num [wilkinsonSum, sum_range_succ, remainder]
      nlinarith [log_two_gt_d9, sq_nonneg (log 3 - 1)]
    | succ k ih =>
      have e := log_step (x := (k : ℝ) + 3) (by simp)
      unfold wilkinsonSum at *
      rw [sum_range_succ]
      push_cast
      rw [show (k : ℝ) + 2 + 2 = k + 3 + 1 by ring, show (k : ℝ) + 1 + 3 = k + 3 + 1 by ring,
        show (k : ℝ) + 2 + 1 = k + 3 by ring]
      linarith only [ih, e]
  match j with
  | 0 => simp [wilkinsonSum]; linarith [log_two_gt_d9]
  | 1 =>
    norm_num [wilkinsonSum]
    nlinarith [log_two_gt_d9]
  | k + 2 =>
    have h : 0 ≤ remainder (k + 3 : ℝ) := by
      have := log_nonneg (show 1 ≤ (k : ℝ) + 3 by linarith [Nat.cast_nonneg k (α := ℝ)])
      unfold remainder; positivity
    push_cast
    rw [show (k : ℝ) + 2 + 1 = k + 3 by ring]
    linarith only [h, sharp k]

theorem wilkinson_estimate {n : ℕ} (hn : 0 < n) :
    wilkinsonProduct n ≤ 2 * √(n : ℝ) * (n : ℝ) ^ (log n / 4) := by
  have np : 0 < (n : ℝ) := by positivity
  have e := wilkinson_sum_le (n - 1)
  rw [show ((n - 1 : ℕ) : ℝ) + 1 = n by exact_mod_cast Nat.sub_add_cancel hn] at e
  apply (log_le_log_iff (wilkinsonProduct_pos hn) (by positivity)).mp
  rw [log_wilkinsonProduct hn, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_sqrt np.le, log_rpow np]
  nlinarith only [e]

/-- Equation (Wilkinson). Both inequalities hold also in dimension one. -/
theorem wilkinson {n : ℕ} {A : Mat} (hn : 0 < n) (cp : CP A n) :
    growth A n ≤ wilkinsonProduct n ∧
    wilkinsonProduct n ≤ 2 * √(n : ℝ) * (n : ℝ) ^ (log n / 4) :=
  ⟨wilkinson_product hn cp, wilkinson_estimate hn⟩

end HadamardQuasipoly
