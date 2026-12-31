import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Complex.ExponentialBounds
import HadamardQuasipoly.SU.Concentration

/-!
# Choosing one rotation for all entry tests
-/

noncomputable section

namespace HadamardQuasipoly.SU

/-!
## Simultaneous tests

Use one common moment order for all the tests. An index triple accounts
for one elimination step and one entry in a surviving block.
-/

section Simultaneous

open Matrix Real Finset MeasureTheory
open scoped Matrix.L2OpNorm RealInnerProductSpace

variable {n : ℕ}

def moment (n : ℕ) := ⌈16 * log (n : ℝ)⌉₊

def radius (n : ℕ) := scale n (moment n)

def cost (n : ℕ) := formProb n (moment n)

theorem moment_pos (hn : 2 ≤ n) : 0 < moment n := by
  have h : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < n))
  unfold moment
  exact Nat.ceil_pos.mpr (by positivity)

theorem radius_pos (hn : 2 ≤ n) : 0 < radius n := scale_pos (by omega) (moment_pos hn)

theorem radius_bound (hl : 1 ≤ log (n : ℝ)) :
    radius n ≤ 64 * √(log (n : ℝ)) / √n := by
  have hc : (moment n : ℝ) ≤ 17 * log (n : ℝ) :=
    (Nat.ceil_lt_add_one (by linarith : 0 ≤ 16 * log (n : ℝ))).le.trans (by linarith)
  have hp : 0 ≤ log (n : ℝ) := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [radius, scale, Real.sq_sqrt (by positivity), div_pow, mul_pow, Real.sq_sqrt hp,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

private theorem tail_bound (hn : 2 ≤ n) : tailProb (moment n) ≤ 1 / (n : ℝ) ^ 16 := by
  have h : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have he : exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
  rw [tailProb, div_pow, one_pow]
  apply one_div_le_one_div_of_le (by positivity)
  calc
    (n : ℝ) ^ 16 = exp (16 * log (n : ℝ)) := by rw [show (16 : ℝ) = ↑(16 : ℕ) by norm_num,
      Real.exp_nat_mul, Real.exp_log h]
    _ ≤ exp (moment n) := Real.exp_le_exp.mpr (Nat.le_ceil _)
    _ = (exp 1) ^ moment n := by rw [← exp_nat_mul, mul_one]
    _ ≤ (4 : ℝ) ^ moment n := pow_le_pow_left₀ (by positivity) he _

theorem cost_nonneg (n : ℕ) : 0 ≤ cost n := by unfold cost formProb tailProb; positivity

theorem cost_ge (n : ℕ) : tailProb (moment n) ≤ cost n := by
  unfold cost formProb
  apply le_mul_of_one_le_left (tailProb_nonneg _)
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem total_cost (hn : 2 ≤ n) : (n : ℝ) ^ 3 * (16 * cost n) < 1 / 2 := by
  have nh : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have h : 0 < (n : ℝ) := by linarith
  have hc : cost n ≤ 6 * (n : ℝ) ^ 2 * (1 / n ^ 16) := by
    apply mul_le_mul _ (tail_bound hn) (tailProb_nonneg _) (by positivity)
    nlinarith
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 16)) (pow_nonneg h.le 3))
  rw [show (n : ℝ) ^ 3 * (16 * (6 * n ^ 2 * (1 / n ^ 16))) = 96 / n ^ 11 by field_simp; ring]
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith only [pow_le_pow_left₀ (by norm_num) nh 11]

/-- At most r elementary tests may fail, in the union-bound sense. -/
def Tests (r : ℕ) (P : O n → Prop) := prob {U | ¬P U} ≤ r * cost n

theorem Tests.and {r s : ℕ} {P Q : O n → Prop} (a : Tests r P) (b : Tests s Q) :
    Tests (r + s) (fun U => P U ∧ Q U) := by
  unfold Tests
  rw [Nat.cast_add, add_mul]
  apply le_trans _ (add_le_add a b)
  apply le_trans _ (prob_union _ _)
  apply prob_mono
  intro U h
  exact not_and_or.mp h

def linear (U : O n) (x y : Vec n) :=
  ‖⟪x, act U y⟫‖ ≤ ‖x‖ * ‖y‖ * radius n

def quadratic (U : O n) (M : Sq n) (x y : Vec n) :=
  ‖form M (act U x) (act U y) - M.trace / n * ⟪x, y⟫‖ ≤ 6 * ‖x‖ * ‖y‖ * (frob M * radius n ^ 2)

theorem linear_test (hn : 2 ≤ n) (x y : Vec n) : Tests 1 (fun U => linear U x y) := by
  simp only [Tests, linear, not_le, Nat.cast_one, one_mul]
  exact (linear_tail (by omega) (moment_pos hn) x y).trans (cost_ge n)

theorem linear_inv_test (hn : 2 ≤ n) (x y : Vec n) : Tests 1 (fun U : O n => linear U⁻¹ x y) := by
  simp only [Tests, linear, not_le, Nat.cast_one, one_mul]
  exact (linear_tail_inv (by omega) (moment_pos hn) x y).trans (cost_ge n)

theorem quadratic_test (hn : 2 ≤ n) (M : Sq n) (x y : Vec n) :
    Tests 1 (fun U => quadratic U M x y) := by
  simp only [Tests, quadratic, not_le, Nat.cast_one, one_mul]
  exact form_tail hn (moment_pos hn) M x y

theorem quadratic_inv_test (hn : 2 ≤ n) (M : Sq n) (x y : Vec n) :
    Tests 1 (fun U : O n => quadratic U⁻¹ M x y) := by
  simp only [Tests, quadratic, not_le, Nat.cast_one, one_mul]
  exact form_tail_inv hn (moment_pos hn) M x y

theorem simultaneous (hn : 2 ≤ n) {r : ℕ} (hr : r ≤ 16)
    (P : Fin n → Fin n → Fin n → O n → Prop)
    (h : ∀ k i j, Tests r (P k i j)) (A : Set (O n)) (ha : prob A ≤ 1 / 2) :
    ∃ U : O n, U ∉ A ∧ ∀ k i j, P k i j U := by
  let B := fun x : Fin n × Fin n × Fin n => {U | ¬ P x.1 x.2.1 x.2.2 U}
  have b (x : Fin n × Fin n × Fin n) : prob (B x) ≤ 16 * cost n :=
    (h _ _ _).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (cost_nonneg n))
  have bound := prob_iUnion B b
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_mul,
    show (n : ℝ) * (n * n) = n ^ 3 by ring] at bound
  have lt : prob (A ∪ ⋃ x, B x) < 1 :=
    lt_of_le_of_lt (prob_union _ _) (by linarith only [ha, bound, total_cost hn])
  obtain ⟨U, u⟩ := outside lt
  refine ⟨U, fun e => u (Or.inl e), fun k i j => ?_⟩
  exact of_not_not fun e => u (Or.inr (Set.mem_iUnion.mpr ⟨(k, i, j), e⟩))

theorem choose_orthogonal (hn : 2 ≤ n) {t : ℕ} (ht : n ≤ t * t) :
    ∃ U : O n, U ∉ failures n t ∧ ∀ i j, |U i j| ≤ radius n := by
  have h : prob (failures n t) ≤ 1 / 2 := by
    have pos : 0 < t := Nat.pos_of_ne_zero fun e => by rw [e] at ht; omega
    apply (failures_prob pos ht).trans
    apply (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
      (by omega : 1 ≤ n)).trans
    norm_num
  obtain ⟨U, u, b⟩ := simultaneous hn (by decide : 1 ≤ 16)
    (fun _ i j W => linear W (axis i) (axis j)) (fun _ i j => linear_test hn _ _) _ h
  refine ⟨U, u, fun i j => ?_⟩
  simpa only [linear, axis_norm, one_mul, axis_inner, act_axis, Real.norm_eq_abs] using b i i j

end Simultaneous

/-!
## Entry tests for the four-block amplifier

Here W and D (the normalized input) are fixed, as are the padded Schur
complements S. Only the orthogonal matrix Q remains to be chosen.
-/

section EntryTests

open Matrix Finset Real
open scoped Matrix.L2OpNorm RealInnerProductSpace

variable {n : ℕ}

def colNorm (X : Sq n) (j : Fin n) := ‖toEuclideanLin X (axis j)‖

def rowNorm (X : Sq n) (i : Fin n) := colNorm Xᵀ i

theorem colNorm_nonneg (X : Sq n) (i : Fin n) : 0 ≤ colNorm X i := norm_nonneg _

theorem rowNorm_nonneg (X : Sq n) (i : Fin n) : 0 ≤ rowNorm X i := norm_nonneg _

def LinearEntry (X R Y : Sq n) (i j : Fin n) : Prop :=
  |(X * R * Y) i j| ≤ rowNorm X i * colNorm Y j * radius n

def QuadraticEntry (X R M Y : Sq n) (i j : Fin n) : Prop :=
  |(X * Rᵀ * M * R * Y) i j - M.trace / n * (X * Y) i j| ≤
    6 * rowNorm X i * colNorm Y j * (frob M * radius n ^ 2)

theorem inv_val (U : O n) : (U⁻¹).val = U.valᵀ := by
  ext i j
  change star (U j i) = _
  simp

theorem toLin_mul (X Y : Sq n) (x : Vec n) :
    toEuclideanLin (X * Y) x = toEuclideanLin X (toEuclideanLin Y x) := by
  change vec ((X * Y) *ᵥ x) = vec (X *ᵥ (Y *ᵥ x))
  rw [mulVec_mulVec]

theorem form_mul (X Y M : Sq n) (i j : Fin n) :
    form M (toEuclideanLin Xᵀ (axis i)) (toEuclideanLin Y (axis j)) = (X * M * Y) i j := by
  rw [form, ← form_left, ← toLin_mul, form, ← toLin_mul, axis_inner, lin_axis, Matrix.mul_assoc]

theorem inner_mul (X Y : Sq n) (i j : Fin n) :
    ⟪toEuclideanLin Xᵀ (axis i), toEuclideanLin Y (axis j)⟫ = (X * Y) i j := by
  rw [← form_left, form, ← toLin_mul, axis_inner, lin_axis]

theorem linear_iff (U : O n) (X Y : Sq n) (i j : Fin n) :
    LinearEntry X U.val Y i j ↔ linear U (toEuclideanLin Xᵀ (axis i)) (toEuclideanLin Y (axis j)) := by
  rw [linear, ← form, form_mul, Real.norm_eq_abs]
  rfl

theorem quadratic_iff (U : O n) (X Y M : Sq n) (i j : Fin n) :
    QuadraticEntry X U.val M Y i j ↔
      quadratic U M (toEuclideanLin Xᵀ (axis i)) (toEuclideanLin Y (axis j)) := by
  rw [quadratic, rotate_form, form_mul, inner_mul, Real.norm_eq_abs]
  simp only [QuadraticEntry, Matrix.mul_assoc, rowNorm, colNorm]

private theorem test_entry (hn : 2 ≤ n) (X Y : Sq n) (i j : Fin n) :
    Tests 1 (fun U : O n => LinearEntry X U.val Y i j) := by
  simp only [linear_iff]
  exact linear_test hn _ _

private theorem test_transpose (hn : 2 ≤ n) (X Y : Sq n) (i j : Fin n) :
    Tests 1 (fun U : O n => LinearEntry X U.valᵀ Y i j) := by
  simp only [← inv_val, linear_iff]
  exact linear_inv_test hn _ _

private theorem test_conjugate (hn : 2 ≤ n) (X Y M : Sq n) (i j : Fin n) :
    Tests 1 (fun U : O n => QuadraticEntry X U.val M Y i j) := by
  simp only [quadratic_iff]
  exact quadratic_test hn _ _ _

private theorem test_conjugate_transpose (hn : 2 ≤ n) (X Y M : Sq n) (i j : Fin n) :
    Tests 1 (fun U : O n => QuadraticEntry X U.valᵀ M Y i j) := by
  simp only [← inv_val, quadratic_iff]
  exact quadratic_inv_test hn _ _ _

/-- Coordinate projection onto the first k coordinates. -/
def proj (n k : ℕ) : Sq n := Matrix.diagonal fun i => if i.val < k then 1 else 0

/-- The correction after eliminating the first k pivots of W. -/
def correction (W S : Sq n) := 1 - Wᵀ * S

structure EntryTests (W Q D : Sq n) (S : ℕ → Sq n) : Prop where
  q : ∀ i j, LinearEntry 1 Qᵀ 1 i j
  wq : ∀ i j, LinearEntry W Q 1 i j
  wqt : ∀ i j, LinearEntry W Qᵀ 1 i j
  first : ∀ k < n, ∀ i j, QuadraticEntry W Qᵀ (proj n k) 1 i j
  second : ∀ k ≤ n, ∀ i j, LinearEntry W Q (proj n k * D) i j
  third : ∀ k < n, ∀ i j, LinearEntry (Wᵀ * proj n k * W) Qᵀ 1 i j
  upper : ∀ k < n, ∀ i j, LinearEntry (S k) Q D i j
  lower : ∀ k < n, ∀ i j, LinearEntry 1 Qᵀ (Wᵀ * S k) i j
  last : ∀ k < n, ∀ i j, QuadraticEntry 1 Q (correction W (S k)) D i j

theorem choose_rotation (hn : 2 ≤ n) (W D : Sq n) (S : ℕ → Sq n) :
    ∃ Q : O n, EntryTests W Q.val D S := by
  let P := fun (k i j : Fin n) (U : O n) =>
    LinearEntry 1 U.valᵀ 1 i j ∧
    LinearEntry W U.val 1 i j ∧
    LinearEntry W U.valᵀ 1 i j ∧
    QuadraticEntry W U.valᵀ (proj n k) 1 i j ∧
    LinearEntry W U.val (proj n k * D) i j ∧
    LinearEntry W U.val (proj n n * D) i j ∧
    LinearEntry (Wᵀ * proj n k * W) U.valᵀ 1 i j ∧
    LinearEntry (S k) U.val D i j ∧
    LinearEntry 1 U.valᵀ (Wᵀ * S k) i j ∧
    QuadraticEntry 1 U.val (correction W (S k)) D i j
  have all (k i j : Fin n) : Tests 10 (P k i j) := by
    exact (test_transpose hn 1 1 i j).and <|
      (test_entry hn W 1 i j).and <|
      (test_transpose hn W 1 i j).and <|
      (test_conjugate_transpose hn W 1 (proj n k) i j).and <|
      (test_entry hn W (proj n k * D) i j).and <|
      (test_entry hn W (proj n n * D) i j).and <|
      (test_transpose hn (Wᵀ * proj n k * W) 1 i j).and <|
      (test_entry hn (S k) D i j).and <|
      (test_transpose hn 1 (Wᵀ * S k) i j).and <|
        test_conjugate hn 1 D (correction W (S k)) i j
  obtain ⟨U, _, good⟩ := simultaneous hn (by decide : 10 ≤ 16) P all ∅ (by simp [prob])
  -- Distribute the universal quantifiers so each bound has a name.
  simp only [P, forall_and] at good
  obtain ⟨q, wq, wqt, first, second, full, third, upper, lower, last⟩ := good
  let zero : Fin n := ⟨0, by omega⟩
  refine ⟨U, q zero, wq zero, wqt zero, fun k hk => first ⟨k, hk⟩, ?_,
    fun k hk => third ⟨k, hk⟩, fun k hk => upper ⟨k, hk⟩,
    fun k hk => lower ⟨k, hk⟩, fun k hk => last ⟨k, hk⟩⟩
  intro k hk
  rcases hk.eq_or_lt with rfl | lt
  · exact full zero
  · exact second ⟨k, lt⟩

end EntryTests

end HadamardQuasipoly.SU
