import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.LinearCombination
import HadamardQuasipoly.Basic

/-!
# Completing an elimination order and joining pivot sequences
-/

noncomputable section

namespace HadamardQuasipoly

/-! Scaling an eliminated square block and tracking an additional column. -/

section Selection

open scoped Matrix.L2OpNorm

theorem scaled_block_stages (A T : Mat) {m : ℕ} {s : ℝ} (hs : s ≠ 0)
    (block : ∀ i < m, ∀ j < m, A i j = s * T i j) {k : ℕ} (hk : k ≤ m) :
    ∀ i < m, ∀ j < m, stage A k i j = s * stage T k i j := by
  induction k with
  | zero => exact block
  | succ k ih =>
    intro i hi j hj
    have e := ih (by omega)
    simp only [stage, update, e i hi j hj, e i hi k (by omega), e k (by omega) j hj,
      e k (by omega) k (by omega), div_eq_mul_inv, mul_inv_rev]
    linear_combination -(s * stage T k i k * stage T k k j * (stage T k k k)⁻¹) * (mul_inv_cancel₀ hs)

/-- On selected rows an arbitrary border column undergoes the elimination
operators of T, since its row multipliers agree with those of sT. -/
theorem column_stages (A T : Mat) {m : ℕ} {s : ℝ} (hs : s ≠ 0)
    (block : ∀ i < m, ∀ j < m, A i j = s * T i j) (j : ℕ) (v : ℕ → ℝ)
    (border : ∀ i < m, A i j = v i) {k : ℕ} (hk : k ≤ m) :
    ∀ i < m, stage A k i j = residual T v k i := by
  induction k with
  | zero => exact border
  | succ k ih =>
    intro i hi
    have hkm : k < m := by omega
    have e := scaled_block_stages A T hs block hkm.le
    simp only [stage, update, residual, ih hkm.le i hi, ih hkm.le k hkm,
      e i hi k hkm, e k hkm k hkm, pivot, div_eq_mul_inv, mul_inv_rev]
    linear_combination -(stage T k i k * residual T v k k * (stage T k k k)⁻¹) * (mul_inv_cancel₀ hs)

end Selection

/-! Complete a legal prefix by permuting the remaining rows and columns.
The whole leading square is preserved. We also use this construction to
put an orthogonal matrix into complete-pivoting order. -/

section Completion

open Matrix

def PrefixCP (A : Mat) (k n : ℕ) : Prop := ∀ t < k, pivot A t ≠ 0 ∧
  ∀ i, t ≤ i → i < n → ∀ j, t ≤ j → j < n → |stage A t i j| ≤ |pivot A t|

def permNat {n : ℕ} (p : Equiv.Perm (Fin n)) (i : ℕ) := if h : i < n then (p ⟨i, h⟩).val else i

def reorder {n : ℕ} (A : Mat) (p q : Equiv.Perm (Fin n)) : Mat :=
  fun i j => A (permNat p i) (permNat q j)

theorem reorder_had {n : ℕ} {A : Mat} (h : Had A n) (p q : Equiv.Perm (Fin n)) :
    Had (reorder A p q) n := by
  constructor
  · intro i j; simpa [reorder, permNat] using h.sign (p i) (q j)
  · intro i j; simp only [reorder, permNat, Fin.is_lt, dif_pos]
    rw [Equiv.sum_comp q (fun t => A (p i) t * A (p j) t)]
    simpa using h.orthogonal (p i) (p j)

private theorem reordered_stage {k : ℕ} (A : Mat) (p q : ℕ → ℕ)
    (hp : ∀ i < k, p i = i) (hq : ∀ i < k, q i = i) (i j : ℕ) :
    stage (fun x y => A (p x) (q y)) k i j = stage A k (p i) (q j) := by
  induction k generalizing i j with
  | zero => rfl
  | succ k ih =>
    have e := ih (fun t ht => hp t (by omega)) (fun t ht => hq t (by omega))
    simp [stage, update, e, hp k (by omega), hq k (by omega)]

theorem had_unit {n : ℕ} {A : Mat} (hn : 0 < n) (hA : Had A n) :
    IsUnit (leading A n) := by
  let M := leading A n
  have gram : M * M.transpose = (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    simpa [M, leading, Matrix.mul_apply, Matrix.one_apply, mul_ite] using hA.orthogonal i j
  have unit : IsUnit M := by
    apply Matrix.isUnit_of_right_inverse (B := (n : ℝ)⁻¹ • M.transpose)
    rw [Matrix.mul_smul, gram, smul_smul, inv_mul_cancel₀ (by exact_mod_cast (show n ≠ 0 by omega)), one_smul]
  exact unit

private theorem nonzero_remaining {k n : ℕ} (A : Mat) (hkn : k < n) (unit : IsUnit (leading A n))
    (hp : ∀ t < k, pivot A t ≠ 0) : ∃ z : Fin n × Fin n,
      k ≤ z.1.val ∧ k ≤ z.2.val ∧ stage A k z.1 z.2 ≠ 0 := by
  classical
  by_contra! hz
  let M := leading A n
  let c := (leading A k)⁻¹ *ᵥ fun t : Fin k => A t k
  have eq (i : Fin n) : A i k = ∑ t : Fin k, c t * A i t := by
    by_cases hi : k ≤ i.val
    · have e := hz (i, ⟨k, hkn⟩) hi le_rfl
      rw [schur_entry A hp, sub_eq_zero] at e
      simpa [c, dotProduct, mul_comm] using e
    · have e : (leading A k) *ᵥ c = fun t : Fin k => A t k := by
        simp [c, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det ..).1 (leading_unit A hp))]
      simpa [leading, Matrix.mulVec, dotProduct, mul_comm] using
        (congrFun e (⟨i.val, by omega⟩ : Fin k)).symm
  have lin := (Matrix.linearIndependent_cols_iff_isUnit).2 unit
  have rel : M.col (⟨k, hkn⟩ : Fin n) =
      ∑ t : Fin k, c t • M.col (⟨t.val, t.isLt.trans hkn⟩ : Fin n) := by
    funext i; simpa [M, leading, Matrix.col, Finset.sum_apply] using eq i
  have independent := lin.notMem_span_image (s := {i : Fin n | i.val < k})
    (x := (⟨k, hkn⟩ : Fin n)) (by simp)
  apply independent
  rw [rel]
  apply Submodule.sum_mem
  intro t _
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨_, t.isLt, rfl⟩

section
variable {n : ℕ} {P : Mat → Prop}

private theorem choose_pivot {k : ℕ} (A : Mat) (hk : k < n) (unit : IsUnit (leading A n))
    (perm : ∀ p q : Equiv.Perm (Fin n), P (reorder A p q))
    (hp : PrefixCP A k n) : ∃ B, P B ∧ PrefixCP B (k + 1) n ∧
      ∀ i < k, ∀ j < k, B i j = A i j := by
  classical
  let active := (Finset.univ : Finset (Fin n × Fin n)).filter (fun z => k ≤ z.1.val ∧ k ≤ z.2.val)
  obtain ⟨w, hw₁, hw₂, hw⟩ := nonzero_remaining A hk unit (fun t ht => (hp t ht).1)
  have hw' : w ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₁, hw₂⟩
  obtain ⟨z, hz, maximum⟩ := Finset.exists_max_image active (fun z => |stage A k z.1 z.2|) ⟨w, hw'⟩
  let K : Fin n := ⟨k, hk⟩
  let p := Equiv.swap K z.1
  let q := Equiv.swap K z.2
  let B := reorder A p q
  have hz' := (Finset.mem_filter.mp hz).2
  have fix (v : Fin n) (hv : k ≤ v.val) (t : ℕ) (ht : t < k) :
      permNat (Equiv.swap K v) t = t := by
    have htn : t < n := ht.trans hk
    have h₁ : (⟨t, htn⟩ : Fin n) ≠ K := fun h => (Nat.ne_of_lt ht) (congrArg Fin.val h)
    have h₂ : (⟨t, htn⟩ : Fin n) ≠ v := fun h => (Nat.ne_of_lt (ht.trans_le hv)) (congrArg Fin.val h)
    simp [permNat, htn, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have above (v : Fin n) (hv : k ≤ v.val) {t i : ℕ} (ht : t ≤ k) (hi : t ≤ i) (hin : i < n) :
      t ≤ permNat (Equiv.swap K v) i ∧ permNat (Equiv.swap K v) i < n := by
    by_cases h : i < k
    · rw [fix v hv i h]; exact ⟨hi, hin⟩
    · simp only [permNat, dif_pos hin, Equiv.swap_apply_def]
      split_ifs <;> simp_all [K]
      omega
  have st (t : ℕ) (ht : t ≤ k) (i j : ℕ) : stage B t i j = stage A t (permNat p i) (permNat q j) :=
    reordered_stage A _ _ (fun u hu => fix _ hz'.1 u (hu.trans_le ht))
      (fun u hu => fix _ hz'.2 u (hu.trans_le ht)) _ _
  have eq (t : ℕ) (ht : t < k) : pivot B t = pivot A t := by
    simp only [pivot, st t ht.le, p, q, fix _ hz'.1 t ht, fix _ hz'.2 t ht]
  have leading_eq (i : ℕ) (hi : i < k) (j : ℕ) (hj : j < k) : B i j = A i j := by
    simp only [B, reorder, p, q, fix _ hz'.1 i hi, fix _ hz'.2 j hj]
  refine ⟨B, perm p q, ?_, leading_eq⟩
  intro t ht
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with lt | rfl
  · rw [eq t lt]
    refine ⟨(hp t lt).1, ?_⟩
    intro i hi hin j hj hjn
    rw [st t lt.le]
    obtain ⟨a, b⟩ := above _ hz'.1 lt.le hi hin
    obtain ⟨c, d⟩ := above _ hz'.2 lt.le hj hjn
    exact (hp t lt).2 _ a b _ c d
  · have pivotEq : pivot B t = stage A t z.1 z.2 := by simp [pivot, st t le_rfl, permNat, p, q, K, hk]
    rw [pivotEq]
    refine ⟨abs_pos.mp ((abs_pos.mpr hw).trans_le (maximum w hw')), ?_⟩
    intro i hi hin j hj hjn
    obtain ⟨a, b⟩ := above _ hz'.1 le_rfl hi hin
    obtain ⟨c, d⟩ := above _ hz'.2 le_rfl hj hjn
    rw [st t le_rfl]
    exact maximum (⟨_, b⟩, ⟨_, d⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, c⟩)

/-- Complete pivoting for any permutation-stable class of nonsingular matrices. -/
theorem complete_order (unit : ∀ A, P A → IsUnit (leading A n))
    (perm : ∀ A, P A → ∀ p q : Equiv.Perm (Fin n), P (reorder A p q))
    {k : ℕ} (A : Mat) (hk : k ≤ n) (hA : P A) (hp : PrefixCP A k n) :
    ∃ B, P B ∧ CP B n ∧ ∀ i < k, ∀ j < k, B i j = A i j := by
  by_cases e : k = n
  · subst k
    exact ⟨A, hA, hp, fun _ _ _ _ => rfl⟩
  obtain ⟨C, hc, pc, ec⟩ := choose_pivot A (by omega : k < n) (unit A hA) (perm A hA) hp
  obtain ⟨B, hb, pb, eb⟩ := complete_order unit perm C (by omega : k + 1 ≤ n) hc pc
  exact ⟨B, hb, pb, fun i hi j hj => (eb i (by omega) j (by omega)).trans (ec i hi j hj)⟩
termination_by n - k

end

theorem complete_block {n k : ℕ} (A : Mat) (hn : 0 < n) (hk : k ≤ n) (had : Had A n)
    (hp : PrefixCP A k n) :
    ∃ B, Had B n ∧ CP B n ∧ ∀ i < k, ∀ j < k, B i j = A i j :=
  complete_order (P := fun B => Had B n) (fun _ h => had_unit hn h)
    (fun _ h => reorder_had h) A hk had hp

end Completion

/-! Elimination in a trailing block agrees with continuing the original elimination. -/

section Embedding

open scoped Matrix.L2OpNorm

def tail (H : Mat) (d : ℕ) : Mat := fun i j => stage H d (d + i) (d + j)

theorem stage_tail (H : Mat) (d k i j : ℕ) :
    stage (tail H d) k i j = stage H (d + k) (d + i) (d + j) := by
  induction k generalizing i j with
  | zero => rfl
  | succ k ih => simp only [Nat.add_succ, stage, update, ih]; rfl

end Embedding

/-! ## Joining elimination prefixes and taking trailing Schur complements -/

theorem pivot_tail (A : Mat) (d k : ℕ) : pivot (tail A d) k = pivot A (d + k) :=
  stage_tail A d k k k

/-- Concatenation of pivot sequences. -/
theorem PrefixCP.append {A : Mat} {d k N : ℕ} (h : PrefixCP A d N)
    (g : PrefixCP (tail A d) k (N - d)) : PrefixCP A (d + k) N := by
  intro t ht
  by_cases htd : t < d
  · exact h t htd
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt htd)
  obtain ⟨nz, maximal⟩ := g u (by omega)
  rw [← pivot_tail]
  refine ⟨nz, ?_⟩
  intro i hi hin j hj hjn
  have e := maximal (i - d) (by omega) (by omega) (j - d) (by omega) (by omega)
  rwa [stage_tail, Nat.add_sub_of_le (by omega : d ≤ i),
    Nat.add_sub_of_le (by omega : d ≤ j)] at e

/-- Nonzero scaling on the active square preserves the pivot comparisons. -/
theorem PrefixCP.scale {A B : Mat} {k N : ℕ} (h : PrefixCP A k N)
    (hk : k ≤ N) {s : ℝ} (hs : s ≠ 0)
    (he : ∀ i < N, ∀ j < N, B i j = s * A i j) : PrefixCP B k N := by
  intro t ht
  have htN := ht.trans_le hk
  have e := scaled_block_stages B A hs he htN.le
  rw [pivot, e t htN t htN]
  refine ⟨mul_ne_zero hs (h t ht).1, ?_⟩
  intro i hi hin j hj hjn
  rw [e i hin j hjn, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left ((h t ht).2 i hi hin j hj hjn) (abs_nonneg _)

theorem cp_of_tail {A B : Mat} {d n : ℕ} (h : PrefixCP A d (d + n))
    (cp : CP B n) {s : ℝ} (hs : s ≠ 0)
    (he : ∀ i < n, ∀ j < n, tail A d i j = s * B i j) :
    CP A (d + n) := by
  apply h.append
  rw [Nat.add_sub_cancel_left]
  exact PrefixCP.scale (show PrefixCP B n n from cp) le_rfl hs he

/-- Clearing a column which agrees with a scalar multiple of an earlier column. -/
theorem clear_copy {A : Mat} {k : ℕ} (hp : ∀ t < k, pivot A t ≠ 0)
    (j : ℕ) {b : ℕ} (hb : b < k) {c : ℝ}
    (h : ∀ i < k, A i j = c * A i b) (i : ℕ) :
    stage A k i j = A i j - c * A i b := by
  let x : Fin k := ⟨b, hb⟩
  let v := fun t : Fin k => if t = x then c else 0
  have coeff (u : ℕ) : (∑ t : Fin k, v t * A u t) = c * A u b := by
    simp [v, ite_mul, x]
  rw [schur_interpolation A j v hp (fun u hu => (h u hu).trans (coeff u).symm), coeff]

end HadamardQuasipoly
