import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.IntervalCases
import HadamardQuasipoly.Elimination

/-!
# Binary digits, chains and the three pivots of each gadget
-/

noncomputable section

namespace HadamardQuasipoly

/-! The three pivots of a gadget and the first pivot of the sign matrix. -/

/-- A single copy of G₃ with arbitrary outside borders at its third index. -/
def halfGadget (X V : ℕ → ℝ) (Y : Mat) : Mat
  | 0, 0 | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 2 => 1
  | 0, _ + 3 | 1, _ + 3 | _ + 3, 0 | _ + 3, 1 => 0
  | 2, j + 3 => V j
  | i + 3, 2 => X i
  | i + 3, j + 3 => Y i j
  | _, _ => 0

theorem half_pivots (X V : ℕ → ℝ) (Y : Mat) :
    pivot (halfGadget X V Y) 0 = 1 ∧ pivot (halfGadget X V Y) 1 = -1 ∧
    pivot (halfGadget X V Y) 2 = 2 := by norm_num [pivot, stage, update, halfGadget]

theorem half_residual (X V : ℕ → ℝ) (Y : Mat) (i j : ℕ) :
    stage (halfGadget X V Y) 3 (i + 3) (j + 3) = Y i j - X i * V j / 2 := by
  norm_num [stage, update, halfGadget]

/-- The outside entries can already contain halves left by earlier copies. -/
theorem half_complete (X V : ℕ → ℝ) (Y : Mat) (n : ℕ)
    (hx : ∀ i < n, |X i| ≤ 1) (hv : ∀ j < n, |V j| ≤ 1)
    (hy : ∀ i < n, ∀ j < n, |Y i j| ≤ 1) :
    ∀ k < 3, ∀ i, k ≤ i → i < n + 3 → ∀ j, k ≤ j → j < n + 3 →
      |stage (halfGadget X V Y) k i j| ≤ |pivot (halfGadget X V Y) k| := by
  intro k hk i hik hi j hjk hj
  rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;>
    interval_cases k <;> first | omega | norm_num [pivot, stage, update, halfGadget]
  all_goals first
    | exact hx _ (by omega)
    | exact hv _ (by omega)
    | exact hy _ (by omega) _ (by omega)
    | exact le_trans (hx _ (by omega)) (by norm_num)
    | exact le_trans (hv _ (by omega)) (by norm_num)
    | exact le_trans (hy _ (by omega) _ (by omega)) (by norm_num)

def signBorder (D : Mat) : Mat
  | 0, _ | _, 0 => 1
  | i + 1, j + 1 => 1 - 2 * D i j

theorem signBorder_sign (D : Mat) (n : ℕ) (hd : ∀ i < n, ∀ j < n, D i j = 0 ∨ D i j = 1)
    (i j : ℕ) (hi : i < n + 1) (hj : j < n + 1) : |signBorder D i j| = 1 := by
  cases i <;> cases j <;> simp only [signBorder, abs_one]
  rename_i i j
  rcases hd i (by omega) j (by omega) with h | h <;> norm_num [h]

/-- Sign conversion commutes with all later elimination steps. -/
theorem sign_stages (D : Mat) (k i j : ℕ) :
    stage (signBorder D) (k + 1) (i + 1) (j + 1) = -2 * stage D k i j := by
  induction k generalizing i j with
  | zero => simp [stage, update, signBorder]
  | succ k ih =>
    rw [stage, update, ih, ih, ih, ih, stage, update]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

theorem sign_cp (D : Mat) {n : ℕ} (h : CP D n)
    (hd : ∀ i < n, ∀ j < n, D i j = 0 ∨ D i j = 1) : CP (signBorder D) (n + 1) := by
  intro k hk
  cases k with
  | zero =>
    refine ⟨one_ne_zero, ?_⟩
    intro i _ hi j _ hj
    change |signBorder D i j| ≤ |(1 : ℝ)|
    rw [signBorder_sign D n hd i j hi hj, abs_one]
  | succ k =>
    obtain ⟨hp, hm⟩ := h k (by omega)
    change stage (signBorder D) (k + 1) (k + 1) (k + 1) ≠ 0 ∧ _
    rw [sign_stages]
    refine ⟨mul_ne_zero (by norm_num) hp, ?_⟩
    intro i hi hin j hj hjn
    cases i with
    | zero => omega
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [pivot, sign_stages, abs_mul]
        exact mul_le_mul_of_nonneg_left (hm i (by omega) (by omega) j (by omega) (by omega)) (abs_nonneg _)

/-! The digit expansion in Section 3. -/

section Expansion

open Finset

def Binary (x : ℝ) : Prop := x = 0 ∨ x = 1

theorem Binary.nonneg {x : ℝ} (h : Binary x) : 0 ≤ x := by rcases h with rfl | rfl <;> norm_num

theorem Binary.abs_le {x : ℝ} (h : Binary x) : |x| ≤ 1 := by rcases h with rfl | rfl <;> norm_num

private theorem nat_digits (L d : ℕ) (hd : d < 2 ^ L) :
    ∃ f : ℕ → ℝ, (∀ i, Binary (f i)) ∧
      (∑ i ∈ range L, f i * (1 / 2 : ℝ) ^ (i + 1)) = (d : ℝ) / 2 ^ L := by
  induction L generalizing d with
  | zero =>
    have h : d = 0 := by simpa using hd
    exact ⟨fun _ => 0, fun _ => Or.inl rfl, by simp [h]⟩
  | succ L ih =>
    have h : d / 2 < 2 ^ L := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using hd)
    obtain ⟨f, hf, eq⟩ := ih (d / 2) h
    let bit : ℝ := (d % 2 : ℕ)
    have hb : Binary bit := by
      have h := Nat.mod_lt d (by decide : 0 < 2)
      rcases (show d % 2 = 0 ∨ d % 2 = 1 by omega) with h | h <;> simp [bit, Binary, h]
    refine ⟨fun i => if i = L then bit else f i,
      fun i => by dsimp only; split <;> first | exact hb | exact hf _, ?_⟩
    rw [sum_range_succ]
    simp only [if_pos rfl]
    have old : (∑ i ∈ range L, (if i = L then bit else f i) * (1 / 2 : ℝ) ^ (i + 1)) =
        ∑ i ∈ range L, f i * (1 / 2 : ℝ) ^ (i + 1) :=
      sum_congr rfl (fun i hi => by rw [if_neg (mem_range.mp hi).ne])
    rw [old, eq]
    have hsum : (2 : ℝ) * (d / 2 : ℕ) + bit = d := by dsimp [bit]; exact_mod_cast Nat.div_add_mod d 2
    rw [pow_succ, pow_succ, one_div, inv_pow]
    rw [← hsum]; ring_nf; field_simp

private theorem entry_digits (L : ℕ) {x : ℝ} (grid : ∃ a : ℤ, x = a / (2 : ℝ) ^ L)
    (lo : -1 < x) (hi : x ≤ 1) : ∃ z : ℝ, ∃ f : ℕ → ℝ, Binary z ∧
      (∀ i, Binary (f i)) ∧ x = z - ∑ i ∈ range L, f i * (1 / 2 : ℝ) ^ (i + 1) := by
  obtain ⟨a, rfl⟩ := grid
  let M : ℤ := 2 ^ L
  have mp : (0 : ℝ) < 2 ^ L := by positivity
  have al : -M < a := by
    dsimp [M]
    exact_mod_cast (by simpa using (lt_div_iff₀ mp).mp lo : -((2 : ℝ) ^ L) < a)
  have ah : a ≤ M := by dsimp [M]; exact_mod_cast (by simpa using (div_le_iff₀ mp).mp hi : (a : ℝ) ≤ 2 ^ L)
  let z : ℤ := if 0 < a then 1 else 0
  have hz : Binary (z : ℝ) := by dsimp [z]; split <;> norm_num [Binary]
  let d := z * M - a
  have rangeD : 0 ≤ d ∧ d < M := by
    dsimp [d, z]; split <;> simp_all
    omega
  dsimp [M] at rangeD
  have hn : d.toNat < 2 ^ L := by
    exact_mod_cast (show (d.toNat : ℤ) < (2 : ℤ) ^ L by
      simpa [Int.toNat_of_nonneg rangeD.1] using rangeD.2)
  obtain ⟨f, hf, eq⟩ := nat_digits L d.toNat hn
  refine ⟨z, f, hz, hf, ?_⟩
  have de : (d.toNat : ℝ) = (z : ℝ) * 2 ^ L - a := by
    exact_mod_cast (show (d.toNat : ℤ) = z * (2 : ℤ) ^ L - a from Int.toNat_of_nonneg rangeD.1)
  rw [eq, de]; field_simp

/-- After r digits of column j have been eliminated. -/
def digitPrefix (E : ℕ → Mat) (r i j : ℕ) :=
  E 0 i j - ∑ a ∈ range r, E (a + 1) i j * (1 / 2 : ℝ) ^ (a + 1)

/-- We extend the digit matrices by zero outside their active square. -/
structure Expansion (C : Mat) (n l : ℕ) where
  E : ℕ → Mat
  binary : ∀ a i j, Binary (E a i j)
  base : ∀ i < n, ∀ j < n, E 0 i j = (⌈C i j⌉ : ℤ)
  value : ∀ i < n, ∀ j < n, digitPrefix E l i j = C i j
  lower : ∀ i j, -1 < digitPrefix E l i j

private theorem entry_ceil (L : ℕ) {x : ℝ} (grid : ∃ a : ℤ, x = a / (2 : ℝ) ^ L)
    (lo : -1 < x) (hi : x ≤ 1) :
    ∃ f : ℕ → ℝ, (∀ a, Binary (f a)) ∧ f 0 = (⌈x⌉ : ℤ) ∧
      x = f 0 - ∑ i ∈ range L, f (i + 1) * (1 / 2 : ℝ) ^ (i + 1) := by
  obtain ⟨z, f, hz, hf, e⟩ := entry_digits L grid lo hi
  have b : (∑ i ∈ range L, f i * (1 / 2 : ℝ) ^ (i + 1)) < 1 := by
    have u : ∀ k, ∑ i ∈ range k, (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2 : ℝ) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [sum_range_succ, ih, pow_succ]; ring
    apply lt_of_le_of_lt (b := ∑ i ∈ range L, (1 / 2 : ℝ) ^ (i + 1))
    · exact sum_le_sum fun i _ => mul_le_of_le_one_left (by positivity)
        (le_trans (le_abs_self _) (hf i).abs_le)
    rw [u]
    linarith [show 0 < (1 / 2 : ℝ) ^ L by positivity]
  have a : 0 ≤ ∑ i ∈ range L, f i * (1 / 2 : ℝ) ^ (i + 1) :=
    sum_nonneg fun i _ => mul_nonneg (hf i).nonneg (by positivity)
  have ze : z = (⌈x⌉ : ℤ) := by
    rcases hz with rfl | rfl
    · rw [show ⌈x⌉ = 0 by apply Int.ceil_eq_iff.mpr; push_cast; constructor <;> linarith]
      simp
    · rw [show ⌈x⌉ = 1 by apply Int.ceil_eq_iff.mpr; push_cast; constructor <;> linarith]
      simp
  exact ⟨fun k => Nat.casesOn k z f, fun k => by cases k; exact hz; exact hf _, ze, e⟩

theorem binary_expansion {C : Mat} {n l : ℕ}
    (grid : ∀ i < n, ∀ j < n, -1 < C i j ∧ C i j ≤ 1 ∧
      ∃ a : ℤ, C i j = a / (2 : ℝ) ^ l) : Nonempty (Expansion C n l) := by
  let X : Mat := fun i j => if i < n ∧ j < n then C i j else 0
  have xgrid (i j : ℕ) : -1 < X i j ∧ X i j ≤ 1 ∧ ∃ a : ℤ, X i j = a / (2 : ℝ) ^ l := by
    unfold X
    split
    · rename_i h; exact grid i h.1 j h.2
    · exact ⟨by norm_num, by norm_num, 0, by simp⟩
  choose f b z val using fun i j =>
    entry_ceil l (xgrid i j).2.2 (xgrid i j).1 (xgrid i j).2.1
  let E := fun a i j => f i j a
  have d (i j : ℕ) : digitPrefix E l i j = X i j := (val i j).symm
  refine ⟨E, fun a i j => b i j a, ?_, ?_, ?_⟩
  · intro i hi j hj
    simpa [E, X, hi, hj] using z i j
  · intro i hi j hj
    simpa [X, hi, hj] using d i j
  · intro i j
    rw [d]
    exact (xgrid i j).1

namespace Expansion
variable {C : Mat} {n l : ℕ} (d : Expansion C n l)

theorem prefix_decreases {r s : ℕ} (h : r ≤ s) (i j : ℕ) :
    digitPrefix d.E s i j ≤ digitPrefix d.E r i j := by
  apply sub_le_sub_left
  apply sum_le_sum_of_subset_of_nonneg (range_mono h)
  exact fun a _ _ => mul_nonneg (d.binary ..).nonneg (by positivity)

theorem prefix_bound {r : ℕ} (hr : r ≤ l) (i j : ℕ) :
    |digitPrefix d.E r i j| ≤ 1 := by
  refine abs_le.mpr ⟨(d.lower i j).le.trans (d.prefix_decreases hr i j), ?_⟩
  apply (d.prefix_decreases (Nat.zero_le _) i j).trans
  simpa [digitPrefix] using (le_abs_self _).trans (d.binary 0 i j).abs_le

end Expansion

end Expansion

/-!
## Column chains

There are l gadgets in each chain. Gadget t belongs to column t/l and
uses digit t%l + 1. At time t the first t gadgets have been eliminated.
Only the entries in the last n columns depend on t.
-/

section Chains

open Finset

/-- Diagonal copies of G, with e₃ e₃ᵀ below the diagonal within a single chain. -/
def chains (l : ℕ) : Mat := fun i j =>
  if i / 3 = j / 3 then halfGadget 0 0 0 (i % 3) (j % 3)
  else if j / 3 < i / 3 ∧ i / 3 / l = j / 3 / l ∧ i % 3 = 2 ∧ j % 3 = 2 then 1 else 0

theorem chains_binary (l i j : ℕ) : Binary (chains l i j) := by
  unfold chains
  split
  · generalize hi : i % 3 = a
    generalize hj : j % 3 = b
    have ha : a < 3 := hi ▸ Nat.mod_lt i (by decide)
    have hb : b < 3 := hj ▸ Nat.mod_lt j (by decide)
    interval_cases a <;> interval_cases b <;> simp [Binary, halfGadget]
  · split <;> simp [Binary]

/-- Number of processed digits of column j after t gadgets. -/
def taken (l t j : ℕ) := min l (t - j * l)

theorem taken_current {l : ℕ} (hl : 0 < l) (t : ℕ) : taken l t (t / l) = t % l := by
  have e := Nat.mod_add_div t l
  rw [Nat.mul_comm] at e
  unfold taken
  have := Nat.mod_lt t hl
  omega

theorem taken_next {l : ℕ} (hl : 0 < l) (t : ℕ) :
    taken l (t + 1) (t / l) = t % l + 1 := by
  have e := Nat.mod_add_div t l
  rw [Nat.mul_comm] at e
  unfold taken
  have := Nat.mod_lt t hl
  omega

theorem taken_other {l t j : ℕ} (h : t / l ≠ j) :
    taken l (t + 1) j = taken l t j := by
  unfold taken
  by_cases a : j * l ≤ t
  · have e : (j + 1) * l ≤ t := le_of_not_gt fun b => h (Nat.div_eq_of_lt_le a b)
    rw [Nat.succ_mul] at e
    omega
  · omega

theorem taken_full {n j : ℕ} (l : ℕ) (hj : j < n) : taken l (l * n) j = l := by
  have a := Nat.mul_le_mul_right l hj
  rw [Nat.succ_mul, Nat.mul_comm n] at a
  unfold taken
  omega

def chainRight (l t i j : ℕ) : ℝ :=
  if i % 3 = 2 ∧ i / 3 / l = j then (1 / 2 : ℝ) ^ taken l t j else 0

def chainLeft (E : ℕ → Mat) (l i j : ℕ) : ℝ :=
  if j % 3 = 2 then E (j / 3 % l + 1) i (j / 3 / l) else 0

namespace Expansion
variable {C : Mat} {n l : ℕ} (d : Expansion C n l)

/-- Only the trailing principal square of this array is used at time t. -/
def panel (t : ℕ) : Mat := fun i j =>
  if i < 3 * (l * n) then
    if j < 3 * (l * n) then chains l i j
    else chainRight l t i (j - 3 * (l * n))
  else if j < 3 * (l * n) then chainLeft d.E l (i - 3 * (l * n)) j
    else digitPrefix d.E (taken l t (j - 3 * (l * n))) (i - 3 * (l * n)) (j - 3 * (l * n))

/-- D = [I ⊗ F, I ⊗ f; V, E₀] in the order specified in Section 3. -/
def binaryMatrix := d.panel 0

theorem binary_entries (i j : ℕ) : Binary (d.binaryMatrix i j) := by
  unfold binaryMatrix panel
  split
  · split
    · exact chains_binary ..
    · unfold chainRight
      simp [taken]
      split <;> simp [Binary]
  · split
    · unfold chainLeft
      split
      · exact d.binary ..
      · exact Or.inl rfl
    · simp [taken, digitPrefix, d.binary]

theorem panel_bound (t i j : ℕ) : |d.panel t i j| ≤ 1 := by
  unfold panel
  split
  · split
    · exact (chains_binary ..).abs_le
    · unfold chainRight
      split
      · rw [abs_of_nonneg (by positivity)]
        exact pow_le_one₀ (by norm_num) (by norm_num)
      · norm_num
  · split
    · unfold chainLeft
      split
      · exact (d.binary ..).abs_le
      · norm_num
    · exact d.prefix_bound (min_le_left ..) _ _

/-- Relative arrays around the next diagonal gadget. -/
def below (t i : ℕ) := d.panel t (3 * t + (i + 3)) (3 * t + 2)

def beside (t j : ℕ) := d.panel t (3 * t + 2) (3 * t + (j + 3))

def rest (t : ℕ) : Mat := fun i j => d.panel t (3 * t + (i + 3)) (3 * t + (j + 3))

private theorem panel_corner {t : ℕ} (ht : t < l * n) {i j : ℕ} (hi : i < 3) (hj : j < 3) :
    d.panel t (3 * t + i) (3 * t + j) = halfGadget 0 0 0 i j := by
  unfold panel
  rw [if_pos (by omega), if_pos (by omega)]
  simp only [chains, show (3 * t + i) / 3 = t by omega, show (3 * t + j) / 3 = t by omega,
    if_true, show (3 * t + i) % 3 = i by omega, show (3 * t + j) % 3 = j by omega]

private theorem panel_row {t : ℕ} (ht : t < l * n) {i : ℕ} (hi : i < 2) (j : ℕ) :
    d.panel t (3 * t + i) (3 * t + (j + 3)) = 0 := by
  unfold panel
  rw [if_pos (by omega)]
  split
  · unfold chains
    rw [if_neg (by omega), if_neg (by omega)]
  · unfold chainRight
    rw [if_neg (by omega)]

private theorem panel_col {t : ℕ} (ht : t < l * n) (i : ℕ) {j : ℕ} (hj : j < 2) :
    d.panel t (3 * t + (i + 3)) (3 * t + j) = 0 := by
  unfold panel
  split
  · rw [if_pos (by omega)]
    unfold chains
    rw [if_neg (by omega), if_neg (by omega)]
  · rw [if_pos (by omega)]
    unfold chainLeft
    rw [if_neg (by omega)]

theorem panel_head {t : ℕ} (ht : t < l * n) :
    (fun i j => d.panel t (3 * t + i) (3 * t + j)) = halfGadget (d.below t) (d.beside t) (d.rest t) := by
  funext i j
  rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j
  all_goals first
    | rfl
    | exact d.panel_row ht (by decide) _
    | exact d.panel_col ht _ (by decide)
    | rw [d.panel_corner ht (by decide) (by decide)]; rfl

private theorem chainRight_step {t i : ℕ} (hl : 0 < l) (hi : 3 * (t + 1) ≤ i) (j : ℕ) :
    chainRight l t i j - chains l i (3 * t + 2) * chainRight l t (3 * t + 2) j / 2 =
      chainRight l (t + 1) i j := by
  unfold chainRight chains
  rw [show (3 * t + 2) / 3 = t by omega, show (3 * t + 2) % 3 = 2 by omega,
      if_neg (by omega : i / 3 ≠ t)]
  by_cases e : t / l = j
  · subst j
    by_cases same : i / 3 / l = t / l
    · by_cases r : i % 3 = 2
      · simp [r, same, show t < i / 3 by omega, taken_current hl, taken_next hl, pow_succ]
        ring
      · simp [r]
    · simp [same]
  · simp [e, taken_other e]

private theorem bottom_step {t : ℕ} (hl : 0 < l) (i j : ℕ) :
    digitPrefix d.E (taken l t j) i j -
      chainLeft d.E l i (3 * t + 2) * chainRight l t (3 * t + 2) j / 2 =
    digitPrefix d.E (taken l (t + 1) j) i j := by
  unfold chainRight chainLeft
  rw [show (3 * t + 2) / 3 = t by omega, show (3 * t + 2) % 3 = 2 by omega]
  by_cases e : t / l = j
  · subst j
    simp [taken_current hl, taken_next hl, digitPrefix, sum_range_succ, pow_succ]
    ring
  · simp [e, taken_other e]

/-- The rank-one update halves the active entries of f and subtracts the next
weighted digit from just one column of the lower right block. -/
theorem panel_step {t : ℕ} (hl : 0 < l) (ht : t < l * n) (i j : ℕ) :
    d.rest t i j - d.below t i * d.beside t j / 2 =
      d.panel (t + 1) (3 * (t + 1) + i) (3 * (t + 1) + j) := by
  unfold rest below beside
  rw [show 3 * t + (i + 3) = 3 * (t + 1) + i by omega, show 3 * t + (j + 3) = 3 * (t + 1) + j by omega]
  have hp : 3 * t + 2 < 3 * (l * n) := by omega
  by_cases hj : 3 * (t + 1) + j < 3 * (l * n)
  · have z : chains l (3 * t + 2) (3 * (t + 1) + j) = 0 := by
      unfold chains
      rw [if_neg (by omega), if_neg (by omega)]
    simp only [panel, hp, hj, if_true, z, mul_zero, zero_div, sub_zero]
  by_cases hi : 3 * (t + 1) + i < 3 * (l * n)
  · simp only [panel, if_pos hp, if_pos hi, if_neg hj]
    exact chainRight_step hl (by omega) _
  · simp only [panel, if_pos hp, if_neg hi, if_neg hj]
    exact d.bottom_step hl _ _

end Expansion

end Chains

end HadamardQuasipoly

namespace HadamardQuasipoly.Expansion

/-! Complete pivots through the column chains of D. -/

section ChainElimination

variable {C : Mat} {n l : ℕ} (d : Expansion C n l)

theorem chain_tail (hl : 0 < l) {t : ℕ} (ht : t ≤ l * n) :
    tail d.binaryMatrix (3 * t) = fun i j => d.panel t (3 * t + i) (3 * t + j) := by
  induction t with
  | zero => funext i j; simp [tail, stage, binaryMatrix]
  | succ t ih =>
    funext i j
    have h := (ih (by omega)).trans (d.panel_head ht)
    change stage d.binaryMatrix (3 * (t + 1)) (3 * (t + 1) + i) (3 * (t + 1) + j) = _
    rw [show 3 * (t + 1) + i = 3 * t + (i + 3) by omega, show 3 * (t + 1) + j = 3 * t + (j + 3) by omega,
      show 3 * (t + 1) = 3 * t + 3 by omega, ← stage_tail, h, half_residual]
    simpa only [show 3 * (t + 1) + i = 3 * t + (i + 3) by omega,
      show 3 * (t + 1) + j = 3 * t + (j + 3) by omega] using d.panel_step hl ht i j

theorem chain_pivots (hl : 0 < l) {t : ℕ} (ht : t < l * n) :
    pivot d.binaryMatrix (3 * t) = 1 ∧ pivot d.binaryMatrix (3 * t + 1) = -1 ∧
    pivot d.binaryMatrix (3 * t + 2) = 2 := by
  have h := (d.chain_tail hl ht.le).trans (d.panel_head ht)
  have p := half_pivots (d.below t) (d.beside t) (d.rest t)
  rw [← h, pivot_tail, pivot_tail, pivot_tail, Nat.add_zero] at p
  exact p

theorem chain_min (hl : 0 < l) (k : ℕ) (hk : k < 3 * (l * n)) :
    1 ≤ |pivot d.binaryMatrix k| := by
  obtain ⟨ha, hb, hc⟩ := d.chain_pivots hl (t := k / 3) (by omega)
  rcases (show k = 3 * (k / 3) ∨ k = 3 * (k / 3) + 1 ∨ k = 3 * (k / 3) + 2 by omega) with e | e | e
  · rw [e, ha, abs_one]
  · rw [e, hb]; norm_num
  · rw [e, hc]; norm_num

theorem chain_complete (hl : 0 < l) {t : ℕ} (ht : t ≤ l * n) :
    PrefixCP d.binaryMatrix (3 * t) (3 * (l * n) + n) := by
  induction t with
  | zero => intro k hk; omega
  | succ t ih =>
    rw [show 3 * (t + 1) = 3 * t + 3 by omega]
    apply (ih (by omega)).append
    rw [d.chain_tail hl (by omega : t ≤ l * n), d.panel_head ht]
    intro k hk
    have p := half_pivots (d.below t) (d.beside t) (d.rest t)
    refine ⟨?_, ?_⟩
    · interval_cases k <;> norm_num [p.1, p.2.1, p.2.2]
    · let r := 3 * (l * n) + n - 3 * t - 3
      rw [show 3 * (l * n) + n - 3 * t = r + 3 by unfold r; omega]
      exact half_complete _ _ _ r (fun _ _ => d.panel_bound ..) (fun _ _ => d.panel_bound ..)
        (fun _ _ _ _ => d.panel_bound ..) _ hk

theorem binary_tail (hl : 0 < l) (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n) :
    tail d.binaryMatrix (3 * (l * n)) i j = C i j := by
  rw [d.chain_tail hl le_rfl]
  simp [panel, taken_full l hj, d.value i hi j hj]

theorem binary_pivot (hl : 0 < l) (k : ℕ) (hk : k < n) :
    pivot d.binaryMatrix (3 * (l * n) + k) = pivot C k := by
  rw [← pivot_tail]
  simpa only [one_mul] using scaled_block_stages _ C (s := 1) one_ne_zero
    (fun i hi j hj => by rw [one_mul, d.binary_tail hl i hi j hj]) hk.le k hk k hk

theorem binary_cp (hl : 0 < l) (cp : CP C n) : CP d.binaryMatrix (3 * (l * n) + n) := by
  exact cp_of_tail (d.chain_complete hl le_rfl) cp (s := 1) one_ne_zero
    (fun i hi j hj => by rw [one_mul, d.binary_tail hl i hi j hj])

end ChainElimination

end HadamardQuasipoly.Expansion
