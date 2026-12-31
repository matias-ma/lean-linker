import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Finite sign moments and rotations under Haar measure
-/

noncomputable section

namespace HadamardQuasipoly.SU

/-!
## Projection moments of a sum of random signs

A finite sign-flip identity replaces integration by parts. It controls high moments
of both a scalar linear form and a vector projected onto a small subspace.
-/

section SignMoment

open Finset
open scoped RealInnerProductSpace

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Signs (ι : Type*) := ι → Bool

def sign (s : Signs ι) (i : ι) : ℝ := if s i then 1 else -1

omit [Fintype ι] [DecidableEq ι] in

@[simp] theorem sign_sq (s : Signs ι) (i : ι) : sign s i ^ 2 = 1 := by
  unfold sign; split <;> norm_num

def flip (i : ι) : Equiv.Perm (Signs ι) where
  toFun s j := if j = i then !(s j) else s j
  invFun s j := if j = i then !(s j) else s j
  left_inv s := by funext j; by_cases h : j = i <;> simp [h]
  right_inv s := by funext j; by_cases h : j = i <;> simp [h]

omit [Fintype ι] in

@[simp] theorem sign_flip (i j : ι) (s : Signs ι) :
    sign (flip i s) j = if j = i then -sign s j else sign s j := by
  by_cases h : j = i
  · subst j; cases e : s i <;> simp [sign, flip, e]
  · simp [sign, flip, h]

def roll (v : ι → E) (s : Signs ι) : E := ∑ i, sign s i • v i

theorem roll_flip (v : ι → E) (s : Signs ι) (i : ι) :
    roll v (flip i s) = roll v s - (2 * sign s i) • v i := by
  unfold roll
  have e (j : ι) : sign (flip i s) j • v j = sign s j • v j -
      (if j = i then (2 * sign s j) • v j else 0) := by
    by_cases h : j = i
    · subst j; simp [two_mul, add_smul]
    · simp [h]
  simp_rw [e]
  rw [sum_sub_distrib]
  simp

/-- Difference of consecutive sign choices, on the side where the norm increases. -/
private theorem sub_pow {X Y : ℝ} (hy : 0 ≤ Y) (h : Y ≤ X) (p : ℕ) :
    X ^ p - Y ^ p ≤ p * (X - Y) * X ^ (p - 1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hx := hy.trans h
    have e := mul_le_mul_of_nonneg_left ih hx
    have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h p) (sub_nonneg.mpr h)
    cases p with
    | zero => simp
    | succ p =>
      simp only [Nat.succ_sub_one, pow_succ, Nat.cast_succ] at e b ⊢
      nlinarith only [e, b]

def energy (v : ι → E) (s : Signs ι) : ℝ := ‖roll v s‖ ^ 2

private theorem energy_flip (v : ι → E) (s : Signs ι) (i : ι) :
    energy v s - energy v (flip i s) =
      4 * (sign s i * ⟪v i, roll v s⟫ - ‖v i‖ ^ 2) := by
  unfold energy
  rw [roll_flip, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (roll v s),
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, sign_sq]
  ring

private theorem delta_sq (v : ι → E) (s : Signs ι) (i : ι)
    (h : energy v (flip i s) ≤ energy v s) :
    (energy v s - energy v (flip i s)) ^ 2 ≤ 16 * ⟪v i, roll v s⟫ ^ 2 := by
  have e := energy_flip v s i
  have b : energy v s - energy v (flip i s) ≤ 4 * (sign s i * ⟪v i, roll v s⟫) := by
    linarith only [e, sq_nonneg ‖v i‖]
  apply (pow_le_pow_left₀ (sub_nonneg.mpr h) b 2).trans
  rw [mul_pow, mul_pow, sign_sq]
  norm_num

private theorem delta_bound (v : ι → E) (p : ℕ) (s : Signs ι) (i : ι) :
    let X := energy v s
    let Y := energy v (flip i s)
    (X - Y) * (X ^ p - Y ^ p) ≤ 16 * p * (⟪v i, roll v s⟫ ^ 2 * X ^ (p - 1) +
      ⟪v i, roll v (flip i s)⟫ ^ 2 * Y ^ (p - 1)) := by
  have f (t : Signs ι) (h : energy v (flip i t) ≤ energy v t) :
      (energy v t - energy v (flip i t)) * (energy v t ^ p - energy v (flip i t) ^ p) ≤
        16 * p * (⟪v i, roll v t⟫ ^ 2 * energy v t ^ (p - 1)) := by
    have d := sub_pow (by unfold energy; positivity) h p
    have h0 : 0 ≤ energy v t := sq_nonneg _
    have b := mul_le_mul_of_nonneg_right (delta_sq v t i h) (by positivity : 0 ≤ p * energy v t ^ (p - 1))
    nlinarith only [b, mul_le_mul_of_nonneg_left d (sub_nonneg.mpr h)]
  dsimp only
  have invol : flip i (flip i s) = s := (flip i).left_inv s
  have hx : 0 ≤ energy v s := sq_nonneg _
  have hy : 0 ≤ energy v (flip i s) := sq_nonneg _
  rcases le_total (energy v (flip i s)) (energy v s) with h | h
  · apply (f s h).trans
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · have e := f (flip i s) (by rwa [invol])
    rw [invol] at e
    rw [← neg_sub (energy v (flip i s)), ← neg_sub (energy v (flip i s) ^ p), neg_mul_neg]
    apply e.trans
    gcongr
    exact le_add_of_nonneg_left (by positivity)

/-- Pair the contributions from s and the sign vector with coordinate i flipped. -/
private theorem coordinate (v : ι → E) (p : ℕ) (i : ι) :
    ∑ s, sign s i * ⟪v i, roll v s⟫ * energy v s ^ p ≤
    ‖v i‖ ^ 2 * ∑ s, energy v s ^ p +
      (4 * p : ℝ) * ∑ s, ⟪v i, roll v s⟫ ^ 2 * energy v s ^ (p - 1) := by
  let f (s : Signs ι) :=
    (sign s i * ⟪v i, roll v s⟫ - ‖v i‖ ^ 2) * energy v s ^ p
  let g (s : Signs ι) := ⟪v i, roll v s⟫ ^ 2 * energy v s ^ (p - 1)
  have pair (s : Signs ι) : f s + f (flip i s) ≤ 4 * p * (g s + g (flip i s)) := by
    have b := energy_flip v (flip i s) i
    rw [show flip i (flip i s) = s from (flip i).left_inv s] at b
    unfold f g
    have u := congrArg (fun x => x * energy v s ^ p) (energy_flip v s i)
    have w := congrArg (fun x => x * energy v (flip i s) ^ p) b
    have d := delta_bound v p s i
    dsimp only at u w d
    linear_combination (d - u - w) / 4
  have a := sum_le_sum (s := univ) (fun s _ => pair s)
  rw [sum_add_distrib, Equiv.sum_comp (flip i) f, ← mul_sum, sum_add_distrib, Equiv.sum_comp (flip i) g] at a
  have b : ∑ s, f s ≤ 4 * p * ∑ s, g s := by linarith only [a]
  simp only [f, g, sub_mul, sum_sub_distrib, ← mul_sum] at b
  linarith only [b]

private theorem moment_step (v : ι → E) {R L : ℝ}
    (trace : ∑ i, ‖v i‖ ^ 2 ≤ R) (frame : ∀ x : E, ∑ i, ⟪v i, x⟫ ^ 2 ≤ L * ‖x‖ ^ 2) (p : ℕ) :
    ∑ s, energy v s ^ (p + 1) ≤ (R + 4 * p * L) * ∑ s, energy v s ^ p := by
  have id (s : Signs ι) : energy v s = ∑ i, sign s i * ⟪v i, roll v s⟫ := by
    calc
      _ = ⟪roll v s, roll v s⟫ := (real_inner_self_eq_norm_sq _).symm
      _ = _ := by
        rw [show roll v s = ∑ i, sign s i • v i from rfl, sum_inner]
        simp [real_inner_smul_left, roll]
  have ep (s : Signs ι) : 0 ≤ energy v s := sq_nonneg _
  have left : ∑ s, energy v s ^ (p + 1) =
      ∑ i, ∑ s, sign s i * ⟪v i, roll v s⟫ * energy v s ^ p := by
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    rw [← sum_mul, ← id, pow_succ', mul_comm]
  have right (s : Signs ι) :
      4 * p * (∑ i, ⟪v i, roll v s⟫ ^ 2 * energy v s ^ (p - 1)) ≤ 4 * p * L * energy v s ^ p := by
    cases p with
    | zero => simp
    | succ p =>
      rw [← sum_mul, Nat.succ_sub_one, pow_succ' (energy v s) p]
      have h : ∑ i, ⟪v i, roll v s⟫ ^ 2 ≤ L * energy v s := frame _
      rw [mul_assoc _ L, ← mul_assoc L]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (pow_nonneg (ep s) _))
        (by positivity)
  rw [left]
  apply (sum_le_sum (fun i _ => coordinate v p i)).trans
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, add_mul]
  apply add_le_add (mul_le_mul_of_nonneg_right trace (sum_nonneg fun s _ => pow_nonneg (ep s) _))
  rw [sum_comm, mul_sum, mul_sum]
  apply sum_le_sum
  exact fun s _ => right s

/-- Even moments of a Rademacher sum with trace bound R and frame bound L. -/
theorem sign_moment_bound (v : ι → E) {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (trace : ∑ i, ‖v i‖ ^ 2 ≤ R) (frame : ∀ x : E, ∑ i, ⟪v i, x⟫ ^ 2 ≤ L * ‖x‖ ^ 2) (p : ℕ) :
    ∑ s, energy v s ^ p ≤ (Fintype.card (Signs ι) : ℝ) * (R + 4 * p * L) ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    apply (moment_step v trace frame p).trans
    apply (mul_le_mul_of_nonneg_left ih (by positivity)).trans
    calc
      _ = (Fintype.card (Signs ι) : ℝ) * (R + 4 * p * L) ^ (p + 1) := by rw [pow_succ]; ring
      _ ≤ _ := by gcongr; omega

end SignMoment

/-! Haar averaging on the orthogonal group. -/

section Haar

open Matrix MeasureTheory Measure Topology
open scoped Matrix.L2OpNorm

abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

abbrev O (n : ℕ) : Type := ↥(Matrix.orthogonalGroup (Fin n) ℝ)
variable {n : ℕ}

scoped instance oCompact (n : ℕ) : CompactSpace (O n) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : Sq n) 1).of_isClosed_subset
  · have e : (↑(Matrix.orthogonalGroup (Fin n) ℝ) : Set (Sq n)) =
        {U : Sq n | Uᵀ * U = 1} := by
      ext U
      simp [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [e]
    exact isClosed_eq (continuous_id.matrix_transpose.mul continuous_id) continuous_const
  · intro U h
    rw [Metric.mem_closedBall, dist_zero_right]
    nontriviality Sq n
    exact (CStarRing.norm_of_mem_unitary h).le

scoped instance oMeasurable (n : ℕ) : MeasurableSpace (O n) := borel _
scoped instance oBorel (n : ℕ) : BorelSpace (O n) := ⟨rfl⟩

private def whole (n : ℕ) : TopologicalSpace.PositiveCompacts (O n) :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

/-- Normalized Haar measure on O(n). -/
def law (n : ℕ) : Measure (O n) := haarMeasure (whole n)

scoped instance law_probability (n : ℕ) : IsProbabilityMeasure (law n) :=
  ⟨haarMeasure_self (K₀ := whole n)⟩

scoped instance law_left (n : ℕ) : (law n).IsMulLeftInvariant := by
  unfold law; infer_instance

scoped instance law_right (n : ℕ) : (law n).IsMulRightInvariant := by
  constructor
  intro g
  symm
  apply (haarMeasure_eq_iff (whole n) _).mpr
  change (law n).map (· * g) Set.univ = 1
  rw [Measure.map_apply (measurable_mul_const _) MeasurableSet.univ, Set.preimage_univ, measure_univ]

scoped instance law_inv (n : ℕ) : (law n).IsInvInvariant := by
  constructor
  symm
  apply (haarMeasure_eq_iff (whole n) _).mpr
  change (law n).map Inv.inv Set.univ = 1
  rw [Measure.map_apply measurable_inv MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-- The probability of an event, with a real-valued codomain. -/
def prob {n : ℕ} (A : Set (O n)) := (law n).real A

theorem prob_mono {A B : Set (O n)} (h : A ⊆ B) : prob A ≤ prob B := measureReal_mono h

theorem prob_union (A B : Set (O n)) : prob (A ∪ B) ≤ prob A + prob B :=
  measureReal_union_le _ _

theorem prob_le_one (A : Set (O n)) : prob A ≤ 1 :=
  (prob_mono (Set.subset_univ A)).trans_eq measureReal_univ_eq_one

theorem prob_iUnion {ι : Type*} [Fintype ι] (A : ι → Set (O n)) {c : ℝ}
    (h : ∀ i, prob (A i) ≤ c) :
    prob (⋃ i, A i) ≤ (Fintype.card ι : ℝ) * c := by
  apply (measureReal_iUnion_fintype_le (μ := law n) A).trans
  simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

theorem outside {A : Set (O n)} (h : prob A < 1) : ∃ U : O n, U ∉ A := by
  by_contra! e
  rw [Set.eq_univ_of_forall e, prob, measureReal_univ_eq_one] at h
  exact lt_irrefl _ h

theorem prob_inv {A : Set (O n)} (h : MeasurableSet A) :
    prob {U : O n | U⁻¹ ∈ A} = prob A := by
  unfold prob Measure.real
  have e := map_apply (μ := law n) measurable_inv h
  rw [map_inv_eq_self] at e
  exact congrArg ENNReal.toReal e.symm

theorem prob_right (R : O n) {A : Set (O n)} (h : MeasurableSet A) :
    prob {U : O n | U * R ∈ A} = prob A := by
  unfold prob Measure.real
  exact congrArg ENNReal.toReal
    ((measurePreserving_mul_right (law n) R).measure_preimage h.nullMeasurableSet)

/-- Average finitely many right translations. The background event B may
record any previously fixed columns. -/
theorem average_right {ι : Type*} [Fintype ι] [Nonempty ι]
    (R : ι → O n) {A B : Set (O n)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {c : ℝ} (avg : ∀ U : O n, ∑ i, A.indicator (1 : O n → ℝ) (U * R i) ≤
      Fintype.card ι * c * B.indicator (1 : O n → ℝ) U) :
    prob A ≤ c * prob B := by
  have pos : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have ints (i : ι) :
      Integrable (fun U => A.indicator (1 : O n → ℝ) (U * R i)) (law n) :=
    let t := (integrable_const (μ := law n) (1 : ℝ)).indicator hA
    ((measurePreserving_mul_right (law n) (R i)).integrable_comp t.aestronglyMeasurable).mpr t
  have e := integral_mono (integrable_finset_sum Finset.univ (fun i _ => ints i))
    (((integrable_const (μ := law n) (1 : ℝ)).indicator hB).const_mul ((Fintype.card ι : ℝ) * c)) avg
  rw [integral_finset_sum _ (fun i _ => ints i), integral_const_mul] at e
  simp_rw [integral_mul_right_eq_self _ _, integral_indicator_one hA,
    integral_indicator_const (1 : ℝ) hB] at e
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc, smul_eq_mul, mul_one] at e
  exact le_of_mul_le_mul_left e pos

end Haar

/-! Columns of an orthogonal matrix and Householder reflections. -/

section Directions

open Matrix Real Finset
open scoped Matrix.L2OpNorm RealInnerProductSpace

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n m : ℕ}

def vec (x : Fin n → ℝ) : Vec n := (EuclideanSpace.equiv (Fin n) ℝ).symm x

@[simp] theorem vec_apply (x : Fin n → ℝ) (i : Fin n) : vec x i = x i := rfl

def axis (i : Fin n) : Vec n := EuclideanSpace.single i 1

@[simp] theorem axis_apply (i j : Fin n) : axis i j = if j = i then 1 else 0 := by
  simp [axis, EuclideanSpace.single_apply]

@[simp] theorem axis_norm (i : Fin n) : ‖axis i‖ = 1 := by simp [axis]

@[simp] theorem axis_inner (i : Fin n) (x : Vec n) : ⟪axis i, x⟫ = x i := by
  simp [axis, EuclideanSpace.inner_single_left]

@[simp] theorem inner_axis (x : Vec n) (i : Fin n) : ⟪x, axis i⟫ = x i := by
  rw [real_inner_comm, axis_inner]

theorem expand (x : Vec n) : ∑ j, x j • axis j = x := by
  ext i
  rw [← axis_inner i (∑ j, x j • axis j), inner_sum]
  simp [real_inner_smul_right, axis_apply]

theorem inner_vec (x y : Vec n) : ⟪x, y⟫ = ∑ i, x i * y i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp [dotProduct]

theorem norm_sq_vec (x : Vec n) : ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec]
  simp [sq]

abbrev act (U : O n) := Matrix.toEuclideanLin U.val

@[simp] theorem act_apply (U : O n) (x : Vec n) (i : Fin n) :
    act U x i = ∑ j, U i j * x j := rfl

theorem act_axis (U : O n) (j i : Fin n) : act U (axis j) i = U i j := by
  simp [act_apply, axis_apply]

@[simp] theorem act_mul (U V : O n) (x : Vec n) : act (U * V) x = act U (act V x) := by
  change vec ((U.val * V.val) *ᵥ x) = vec (U.val *ᵥ (V.val *ᵥ x))
  rw [Matrix.mulVec_mulVec]

@[simp] theorem act_one (x : Vec n) : act (1 : O n) x = x := by
  change vec ((1 : Sq n) *ᵥ x) = _
  rw [one_mulVec]
  rfl

theorem move (U : O n) (x y : Vec n) : ⟪act U x, y⟫ = ⟪x, act U⁻¹ y⟫ := by
  rw [inner_vec, inner_vec]
  simp only [act_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have e : U⁻¹ i j = U j i := by change star (U j i) = _; simp
  rw [e]; ring

@[simp] theorem inner_act (U : O n) (x y : Vec n) : ⟪act U x, act U y⟫ = ⟪x, y⟫ := by
  rw [move, ← act_mul, inv_mul_cancel, act_one]

@[simp] theorem norm_act (U : O n) (x : Vec n) : ‖act U x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, inner_act, real_inner_self_eq_norm_sq]

theorem matrix_of_isometry (T : Vec n ≃ₗᵢ[ℝ] Vec n) :
    ∃ R : O n, ∀ x : Vec n, act R x = T x := by
  let M : Sq n := fun i j => T (axis j) i
  have h : M ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    ext i j
    have e := T.inner_map_map (axis i) (axis j)
    rw [inner_vec, axis_inner] at e
    simpa [Matrix.star_eq_conjTranspose, Matrix.mul_apply, M, Matrix.one_apply, axis_apply] using e
  refine ⟨⟨M, h⟩, fun x => ?_⟩
  have e := congrArg T (expand x)
  rw [map_sum] at e
  simp only [map_smul] at e
  rw [← e]
  ext i
  change ∑ j, M i j * x j = _
  rw [← axis_inner i (∑ j, x j • T (axis j)), inner_sum]
  simp [real_inner_smul_right, M, mul_comm]

/-- A reflection interchanges equal-length directions and fixes every vector
orthogonal to their difference. -/
theorem rotate {x y : Vec n} (h : ‖x‖ = ‖y‖) :
    ∃ R : O n, act R x = y ∧ ∀ z : Vec n, ⟪x, z⟫ = ⟪y, z⟫ → act R z = z := by
  let K := (Submodule.span ℝ {x - y})ᗮ
  obtain ⟨R, e⟩ := matrix_of_isometry K.reflection
  refine ⟨R, (e x).trans (Submodule.reflection_sub h), ?_⟩
  intro z hz
  rw [e]
  apply Submodule.reflection_mem_subspace_eq_self
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by rw [inner_sub_left, hz, sub_self])

end Directions

end HadamardQuasipoly.SU
