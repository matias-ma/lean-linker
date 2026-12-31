import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrices, elimination and the prefix ratio ψ
-/

noncomputable section

namespace HadamardQuasipoly

/-! Elimination in natural indices. An order n matrix uses the first n rows and columns.
Only the trailing square of each stage enters the pivot comparison. -/

/-- Matrices are restricted to the first n rows and columns at order n. -/
abbrev Mat := ℕ → ℕ → ℝ

def update (A : Mat) (k : ℕ) : Mat :=
  fun i j => A i j - A i k * A k j / A k k

/-- After k steps the active Schur complement has indices i, j ≥ k. -/
def stage (A : Mat) : ℕ → Mat
  | 0 => A
  | k + 1 => update (stage A k) k

/-- Signed pivot. The paper writes p_{k+1} for its absolute value. -/
def pivot (A : Mat) (k : ℕ) := stage A k k k

/-- Complete pivoting in the given order, allowing ties and requiring nonzero pivots. -/
def CP (A : Mat) (n : ℕ) : Prop :=
  ∀ k < n, pivot A k ≠ 0 ∧
    ∀ i, k ≤ i → i < n → ∀ j, k ≤ j → j < n → |stage A k i j| ≤ |pivot A k|

def peak (A : Mat) : ℕ → ℝ
  | 0 => 0
  | k + 1 => max (peak A k) |pivot A k|

/-- For a nonempty CP matrix its first pivot attains the initial maximum norm. -/
def growth (A : Mat) (n : ℕ) := peak A n / |A 0 0|

/-- Kronecker product with W₂ in the manuscript's pivot order. -/
def double (A : Mat) : Mat := fun i j =>
  if i % 2 = 1 ∧ j % 2 = 1 then -A (i / 2) (j / 2) else A (i / 2) (j / 2)

private theorem half_odd (i : ℕ) : (2 * i + 1) / 2 = i := by omega

@[simp] theorem double00 (A : Mat) (i j : ℕ) : double A (2 * i) (2 * j) = A i j := by
  simp [double, half_odd]

@[simp] theorem double01 (A : Mat) (i j : ℕ) : double A (2 * i) (2 * j + 1) = A i j := by
  simp [double, half_odd]

@[simp] theorem double10 (A : Mat) (i j : ℕ) : double A (2 * i + 1) (2 * j) = A i j := by
  simp [double, half_odd]

@[simp] theorem double11 (A : Mat) (i j : ℕ) : double A (2 * i + 1) (2 * j + 1) = -A i j := by
  simp [double, half_odd]

/-! Signs, Hadamard orthogonality and the tensor product. -/

section Phase

open scoped BigOperators

def IsSign (x : ℝ) : Prop := x = 1 ∨ x = -1

lemma IsSign.mul {x y : ℝ} (hx : IsSign x) (hy : IsSign y) : IsSign (x * y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num [IsSign]

lemma IsSign.sq_eq {x : ℝ} (h : IsSign x) : x * x = 1 := by
  rcases h with rfl | rfl <;> norm_num

structure IsHadamard {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ι → ι → ℝ) : Prop where
  sign : ∀ i j, IsSign (A i j)
  orthogonal : ∀ i j, ∑ k, A i k * A j k = if i = j then (Fintype.card ι : ℝ) else 0

/-- The same row-factorization proves that tensor doubling preserves Hadamard form. -/
theorem tensor_hadamard {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : ι → ι → ℝ} {B : κ → κ → ℝ}
    (ha : IsHadamard A) (hb : IsHadamard B) :
    IsHadamard (fun (i j : ι × κ) => A i.1 j.1 * B i.2 j.2) := by
  constructor
  · intro i j; exact (ha.sign _ _).mul (hb.sign _ _)
  · rintro ⟨i, u⟩ ⟨j, v⟩
    rw [Fintype.sum_prod_type]
    simp_rw [show ∀ x y, A i x * B u y * (A j x * B v y) =
        A i x * A j x * (B u y * B v y) by intros; ring,
        ← Finset.mul_sum, hb.orthogonal, ← Finset.sum_mul, ha.orthogonal]
    by_cases h : i = j <;> by_cases g : u = v <;> simp [h, g, Fintype.card_prod]

def W₂ (i j : Bool) : ℝ := if i && j then -1 else 1

theorem W₂_hadamard : IsHadamard W₂ := by
  constructor
  · intro i j; cases i <;> cases j <;> norm_num [W₂, IsSign]
  · intro i j; cases i <;> cases j <;> norm_num [Fintype.sum_bool, W₂]

end Phase

/-! Hadamard orders and doubling by a factor of two. -/

def Had (A : Mat) (n : ℕ) : Prop :=
  IsHadamard (fun (i j : Fin n) => A i j)

def Witness (n : ℕ) (g : ℝ) : Prop := ∃ A, CP A n ∧ Had A n ∧ g ≤ growth A n

private theorem sum_pairs (f : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (2 * n), f j =
    ∑ j ∈ Finset.range n, (f (2 * j) + f (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ,
                      ih, Finset.sum_range_succ]; ring

theorem had_double (A : Mat) {n : ℕ} (h : Had A n) : Had (double A) (2 * n) := by
  constructor
  · intro i j
    have s := h.sign (⟨i.val / 2, by omega⟩ : Fin n) ⟨j.val / 2, by omega⟩
    change IsSign (A (i.val / 2) (j.val / 2)) at s
    unfold double; split <;> rcases s with s | s <;> simp [s, IsSign]
  · intro i j
    have gram (u v : ℕ) (hu : u < n) (hv : v < n) :
        ∑ k ∈ Finset.range n, A u k * A v k = if u = v then (n : ℝ) else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => A u k * A v k)]
      simpa [Fin.ext_iff] using h.orthogonal ⟨u, hu⟩ ⟨v, hv⟩
    simp only [Fintype.card_fin, Fin.ext_iff]
    rw [Fin.sum_univ_eq_sum_range (fun k => double A i k * double A j k)]
    rw [sum_pairs]
    obtain ⟨u, hu | hu⟩ : ∃ u, i.val = 2 * u ∨ i.val = 2 * u + 1 := ⟨i.val / 2, by omega⟩
    all_goals obtain ⟨v, hv | hv⟩ : ∃ v, j.val = 2 * v ∨ j.val = 2 * v + 1 := ⟨j.val / 2, by omega⟩
    all_goals have e := gram u v (by omega) (by omega)
    all_goals rw [hu, hv]; simp only [double00, double01, double10, double11,
      neg_mul, mul_neg, neg_neg, neg_add_cancel, add_neg_cancel, Finset.sum_const_zero,
      Finset.sum_add_distrib]
    all_goals try rw [e]
    all_goals split_ifs <;> norm_num at * <;> first | omega | ring

/-- Positive orders for which a Hadamard matrix exists. -/
def HadamardOrder (h : ℕ) : Prop := 0 < h ∧ ∃ K, Had K h

/-! Bounds on the maximum pivot magnitude. -/

theorem peak_nonneg (A : Mat) (n : ℕ) : 0 ≤ peak A n := by
  cases n with
  | zero => rfl
  | succ n => exact (abs_nonneg _).trans (le_max_right ..)

theorem peak_ge_pivot (A : Mat) {i n : ℕ} (hi : i < n) : |pivot A i| ≤ peak A n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with e | rfl
    · exact (ih e).trans (le_max_left ..)
    · exact le_max_right ..

theorem pivot_le_growth {n : ℕ} {A : Mat} (first : |A 0 0| = 1)
    (i : ℕ) (hi : i < n) : |pivot A i| ≤ growth A n := by
  rw [growth, first, div_one]
  exact peak_ge_pivot _ hi

theorem one_le_growth {n : ℕ} {A : Mat} (hn : 0 < n) (first : |A 0 0| = 1) :
    1 ≤ growth A n := by
  simpa only [pivot, stage, first] using pivot_le_growth first 0 hn

theorem growth_le_of_pivots {n : ℕ} {A : Mat} (first : |A 0 0| = 1)
    {R : ℝ} (hr : 0 ≤ R) (h : ∀ i < n, |pivot A i| ≤ R) : growth A n ≤ R := by
  rw [growth, first, div_one]
  suffices ∀ k ≤ n, peak A k ≤ R from this n le_rfl
  intro k hk
  induction k with
  | zero => exact hr
  | succ k ih => exact max_le (ih (by omega)) (h _ (by omega))

/-! Column interpolation and the Schur complement. -/

/-- The same elimination operations applied to an arbitrary column. -/
def residual (A : Mat) (v : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => v
  | k + 1 => fun i => residual A v k i - stage A k i k * residual A v k k / pivot A k

theorem residual_col (A : Mat) (j k i : ℕ) :
    residual A (A · j) k i = stage A k i j := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp [residual, stage, update, ih, pivot]

theorem residual_sub (A : Mat) (v w : ℕ → ℝ) (k i : ℕ) :
    residual A (v - w) k i = residual A v k i - residual A w k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp [residual, ih]; ring

theorem residual_sum {ι : Type*} [Fintype ι] (A : Mat) (v : ι → ℕ → ℝ) (c : ι → ℝ)
    (k i : ℕ) : residual A (fun x => ∑ t, c t * v t x) k i =
    ∑ t, c t * residual A (v t) k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [residual, ih, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
    congr 1; apply Finset.sum_congr rfl; intros; ring

theorem residual_fixed (A : Mat) (v : ℕ → ℝ) {k : ℕ} (h : ∀ t < k, v t = 0) (i : ℕ) :
    residual A v k i = v i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp [residual, ih (fun t ht => h t (by omega)), h k (by omega)]

theorem eliminated_col (A : Mat) {n : ℕ} (h : ∀ t < n, pivot A t ≠ 0)
    {j : ℕ} (hj : j < n) (i : ℕ) : stage A n i j = 0 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [stage, update]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
    · simp [ih (fun t ht => h t (by omega)) hj']
    · have hp := h j (by omega); unfold pivot at hp; simp [hp]

/-- Any solution of the prefix interpolation equations gives the Schur entry. -/
theorem schur_interpolation (A : Mat) {k : ℕ} (j : ℕ) (c : Fin k → ℝ)
    (hp : ∀ t < k, pivot A t ≠ 0)
    (hc : ∀ x < k, A x j = ∑ t : Fin k, c t * A x t) (i : ℕ) :
    stage A k i j = A i j - ∑ t : Fin k, c t * A i t := by
  let w := fun x => ∑ t : Fin k, c t * A x t
  have h := residual_fixed A ((A · j) - w) (k := k)
    (fun t ht => sub_eq_zero.mpr (hc t ht)) i
  rw [residual_sub, residual_col] at h
  simp only [w, residual_sum, residual_col,
    fun t : Fin k => eliminated_col A hp t.isLt i, mul_zero, Finset.sum_const_zero, sub_zero] at h
  exact h

/-! Prefix inverses and the spectral Schur-entry bound used in (9). -/

section Schur

open scoped Matrix.L2OpNorm
open Matrix

def leading (A : Mat) (k : ℕ) : Matrix (Fin k) (Fin k) ℝ := fun i j => A i j

/-- Nonzero pivots imply that each eliminated block is a unit. Use the last
nonzero coefficient of a putative column dependence and eliminate up to it. -/
theorem leading_unit (A : Mat) {k : ℕ} (hp : ∀ t < k, pivot A t ≠ 0) :
    IsUnit (leading A k) := by
  classical
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w eqv
  by_contra h
  let S := Finset.univ.filter (fun i : Fin k => v i ≠ w i)
  have hn : S.Nonempty := by
    by_contra! empty
    apply h; funext i; by_contra hne
    exact empty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
  let t := S.max' hn
  have ht : t ∈ S := Finset.max'_mem _ _
  let c := v - w
  have hc : c t ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp ht).2
  let f (x : ℕ) := ∑ j : Fin k, c j * A x j
  have hz (x : ℕ) (hx : x < k) : f x = 0 := by
    have e := congrFun eqv (⟨x, hx⟩ : Fin k)
    change (∑ j : Fin k, A x j * v j) = ∑ j : Fin k, A x j * w j at e
    simpa [f, c, sub_mul, mul_sub, Finset.sum_sub_distrib, mul_comm] using sub_eq_zero.mpr e
  have z := residual_fixed A f (k := t.val) (fun l hl => hz l (hl.trans t.isLt)) t.val
  rw [hz t t.isLt] at z
  simp only [f, residual_sum, residual_col] at z
  have e : (∑ j : Fin k, c j * stage A t t j) = c t * pivot A t := by
    apply Finset.sum_eq_single t
    · intro j _ hne
      rcases lt_or_gt_of_ne hne with hj | hj
      · simp [eliminated_col A (fun l hl => hp l (hl.trans t.isLt)) hj t.val]
      · have hjs : j ∉ S := fun hmem => (not_le_of_gt hj) (Finset.le_max' S j hmem)
        have same : v j = w j := by simpa [S] using hjs
        simp [c, same]
    · simp
  exact (mul_ne_zero hc (hp _ t.isLt)) (e.symm.trans z)

/-- Entry formula z - b Aₖ⁻¹ c for the recursive elimination stages. -/
theorem schur_entry (A : Mat) {k : ℕ} (hp : ∀ t < k, pivot A t ≠ 0) (i j : ℕ) :
    stage A k i j = A i j - dotProduct (fun t : Fin k => A i t)
      ((leading A k)⁻¹ *ᵥ fun t : Fin k => A t j) := by
  let c := (leading A k)⁻¹ *ᵥ fun t : Fin k => A t j
  have hc : (leading A k) *ᵥ c = fun t : Fin k => A t j := by
    simp [c, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det ..).1 (leading_unit A hp))]
  rw [schur_interpolation A j c hp]
  · simp [dotProduct, mul_comm, c]
  · intro x hx
    simpa [Matrix.mulVec, dotProduct, leading, mul_comm] using
      (congrFun hc (⟨x, hx⟩ : Fin k)).symm

def euclid {k : ℕ} (v : Fin k → ℝ) := (EuclideanSpace.equiv (Fin k) ℝ).symm v

theorem border_norm {k : ℕ} (v : Fin k → ℝ) {b : ℝ} (hb : 0 ≤ b) (hv : ∀ t, |v t| ≤ b) :
    ‖euclid v‖ ≤ Real.sqrt k * b := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hb, ← Real.sqrt_mul (Nat.cast_nonneg k)]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _ : Fin k, b ^ 2 := Finset.sum_le_sum fun t _ =>
      pow_le_pow_left₀ (abs_nonneg _) (hv t) 2
    _ = _ := by simp [nsmul_eq_mul]

theorem bilinear_bound {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (v w : Fin k → ℝ) :
    |dotProduct v (M *ᵥ w)| ≤ ‖euclid v‖ * ‖M‖ * ‖euclid w‖ := by
  have e := abs_real_inner_le_norm (euclid v) (euclid (M *ᵥ w))
  have he : inner (𝕜 := ℝ) (euclid v) (euclid (M *ᵥ w)) = dotProduct v (M *ᵥ w) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, euclid, mul_comm]
  rw [he] at e
  apply e.trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (M.l2_opNorm_mulVec (euclid w)) (norm_nonneg _)

theorem schur_bound (A : Mat) {k : ℕ} (hp : ∀ t < k, pivot A t ≠ 0) (i j : ℕ)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (row : ∀ t : Fin k, |A i t| ≤ a)
    (col : ∀ t : Fin k, |A t j| ≤ b) :
    |stage A k i j| ≤ |A i j| + a * k * ‖(leading A k)⁻¹‖ * b := by
  rw [schur_entry A hp]
  apply (abs_sub _ _).trans
  apply add_le_add_left
  apply (bilinear_bound ..).trans
  calc
    _ ≤ (Real.sqrt k * a) * ‖(leading A k)⁻¹‖ * (Real.sqrt k * b) := by
      gcongr
      · exact border_norm _ ha row
      · exact border_norm _ hb col
    _ = _ := by
      have e := congrArg (fun x : ℝ => a * x * ‖(leading A k)⁻¹‖ * b) (Real.sq_sqrt (Nat.cast_nonneg k))
      nlinarith only [e]

end Schur

/-!
## Prefix ratios

We use zero-based indices. In the paper's notation, the denominator at
prefix length `k` is `p_{k+1}`. The empty prefix is included.
-/

section Psi

open scoped Matrix.L2OpNorm

def SignMatrix (T : Mat) (n : ℕ) : Prop :=
  ∀ i < n, ∀ j < n, IsSign (T i j)

theorem IsSign.abs_eq_one {x : ℝ} (h : IsSign x) : |x| = 1 := by
  rcases h with rfl | rfl <;> norm_num

theorem empty_inverse_norm (A : Mat) : ‖(leading A 0)⁻¹‖ = 0 := by
  rw [show (leading A 0)⁻¹ = 0 from Subsingleton.elim .., norm_zero]

/-- The maximum in (ψ). We assign value zero to the empty maximum. -/
def psi (A : Mat) (n : ℕ) : ℝ :=
  if h : 0 < n then
    (Finset.range n).sup' (Finset.nonempty_range_iff.mpr h.ne')
      (fun k => (1 + ‖(leading A k)⁻¹‖) / |pivot A k|)
  else 0

theorem psi_at {A : Mat} {n : ℕ} (cp : CP A n) (k : ℕ) (hk : k < n) :
    1 + ‖(leading A k)⁻¹‖ ≤ psi A n * |pivot A k| := by
  apply (div_le_iff₀ (abs_pos.mpr (cp k hk).1)).mp
  rw [psi, dif_pos (Nat.zero_lt_of_lt hk)]
  exact Finset.le_sup' (fun i => (1 + ‖(leading A i)⁻¹‖) / |pivot A i|) (Finset.mem_range.mpr hk)

theorem psi_le {A : Mat} {n : ℕ} (hn : 0 < n) (cp : CP A n) {P : ℝ}
    (bound : ∀ k < n, 1 + ‖(leading A k)⁻¹‖ ≤ P * |pivot A k|) :
    psi A n ≤ P := by
  rw [psi, dif_pos hn]
  apply Finset.sup'_le
  intro k hk
  have h := Finset.mem_range.mp hk
  exact (div_le_iff₀ (abs_pos.mpr (cp k h).1)).mpr (bound k h)

theorem one_le_psi {A : Mat} {n : ℕ} (hn : 0 < n) (cp : CP A n)
    (first : |A 0 0| = 1) : 1 ≤ psi A n := by
  simpa only [pivot, stage, first, empty_inverse_norm, add_zero, mul_one] using psi_at cp 0 hn

theorem reciprocal_le_psi {A : Mat} {n : ℕ} (cp : CP A n) {k : ℕ} (hk : k < n) :
    1 ≤ psi A n * |pivot A k| :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans (psi_at cp k hk)

theorem inverse_le_psi {A : Mat} {n : ℕ} (cp : CP A n) {k : ℕ} (hk : k < n) :
    ‖(leading A k)⁻¹‖ ≤ psi A n * |pivot A k| :=
  (le_add_of_nonneg_left zero_le_one).trans (psi_at cp k hk)

/-- Entrywise estimate used before Proposition 1. -/
theorem weighted_psi {A : Mat} {n : ℕ} (cp : CP A n) {k : ℕ} (hk : k < n) :
    1 + k * ‖(leading A k)⁻¹‖ ≤ n * psi A n * |pivot A k| := by
  have h : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  have e := mul_le_mul_of_nonneg_left (psi_at cp k hk) (Nat.cast_nonneg n)
  nlinarith only [h, Nat.cast_nonneg k (α := ℝ), e,
    mul_le_mul_of_nonneg_right h (norm_nonneg (leading A k)⁻¹), norm_nonneg (leading A k)⁻¹]

end Psi

end HadamardQuasipoly
