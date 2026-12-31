import HadamardQuasipoly.SU.RandomSigns

/-!
# Simultaneous lower bounds on distances to column spans
-/

noncomputable section

namespace HadamardQuasipoly.SU

/-! Randomize one column in the span of the unexposed columns. -/

section Shuffle

open MeasureTheory Matrix Real Finset
open scoped Matrix.L2OpNorm RealInnerProductSpace

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Markov's inequality in a finite sign space. -/
theorem sign_count {ι Ω : Type*} [DecidableEq ι] [Fintype ι]
    (T : Signs ι → Ω) (A : Set Ω) (v : ι → E)
    {R L Z : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) (hZ : 0 < Z)
    (trace : ∑ i, ‖v i‖ ^ 2 ≤ R) (frame : ∀ x : E, ∑ i, ⟪v i, x⟫ ^ 2 ≤ L * ‖x‖ ^ 2)
    (test : ∀ s, T s ∈ A → Z ≤ energy v s) (p : ℕ) :
    ∑ s, A.indicator (1 : Ω → ℝ) (T s) ≤ (Fintype.card (Signs ι) : ℝ) * ((R + 4 * p * L) / Z) ^ p := by
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hZ _), Finset.sum_mul]
  apply le_trans _ (sign_moment_bound v hR hL trace frame p)
  apply sum_le_sum
  intro s _
  by_cases e : T s ∈ A
  · rw [Set.indicator_of_mem e, Pi.one_apply, one_mul]
    exact pow_le_pow_left₀ hZ.le (test s e) p
  · rw [Set.indicator_of_notMem e, zero_mul]
    exact pow_nonneg (sq_nonneg _) _

def raw (S : Finset (Fin n)) (s : Signs (Fin n)) : Vec n :=
  vec (fun i => if i ∈ S then sign s i else 0)

def flat (S : Finset (Fin n)) (s : Signs (Fin n)) : Vec n :=
  (√(S.card : ℝ))⁻¹ • raw S s

theorem raw_sq (S : Finset (Fin n)) (s : Signs (Fin n)) :
    ‖raw S s‖ ^ 2 = S.card := by
  rw [norm_sq_vec]
  simp [raw, ite_pow]

theorem flat_norm {S : Finset (Fin n)} (hS : S.Nonempty) (s : Signs (Fin n)) :
    ‖flat S s‖ = 1 := by
  have h : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have e : ‖raw S s‖ = √(S.card : ℝ) := by rw [← raw_sq S s, Real.sqrt_sq (norm_nonneg _)]
  rw [flat, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), e, inv_mul_cancel₀ (by positivity)]

theorem shuffle {S : Finset (Fin n)} {j : Fin n} (hj : j ∈ S) :
    ∃ R : Signs (Fin n) → O n, ∀ s,
      act (R s) (axis j) = flat S s ∧ ∀ i ∉ S, act (R s) (axis i) = axis i := by
  choose R e f using fun s : Signs (Fin n) =>
    rotate ((axis_norm j).trans (flat_norm ⟨j, hj⟩ s).symm)
  refine ⟨R, fun s => ⟨e s, fun i hi => f s _ ?_⟩⟩
  have ne : i ≠ j := fun h => hi (h.symm ▸ hj)
  simp [inner_axis, axis_apply, flat, raw, PiLp.smul_apply, ne, ne.symm, hi]

theorem flat_sum (S : Finset (Fin n)) (s : Signs (Fin n)) (F : Vec n →ₗ[ℝ] E) :
    F (flat S s) = (√(S.card : ℝ))⁻¹ • roll (fun i => if i ∈ S then F (axis i) else 0) s := by
  unfold flat
  rw [map_smul, ← expand (raw S s), map_sum]
  congr 1
  unfold roll
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ S <;> simp [raw, h]

/-- The estimate for a single exposed column, in a background event B.
For each realization U the linear map F may depend on the frozen columns.
There is no need to select these maps measurably. -/
theorem column_estimate {S : Finset (Fin n)} {j : Fin n} (hj : j ∈ S)
    {A B : Set (O n)} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (keep : ∀ U V : O n, (∀ i ∉ S, act V (axis i) = act U (axis i)) → V ∈ A → U ∈ B)
    {R L Z : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) (hZ : 0 < Z)
    (test : ∀ U ∈ B, ∃ F : Vec n →ₗ[ℝ] E,
      (∑ i ∈ S, ‖F (axis i)‖ ^ 2 ≤ R) ∧
      (∀ x : E, ∑ i ∈ S, ⟪F (axis i), x⟫ ^ 2 ≤ L * ‖x‖ ^ 2) ∧
      ∀ V ∈ A, ∀ y : Vec n, (∀ i ∉ S, act V (axis i) = act U (axis i)) →
        act V (axis j) = act U y → Z ≤ (S.card : ℝ) * ‖F y‖ ^ 2)
    (p : ℕ) :
    prob A ≤ ((R + 4 * p * L) / Z) ^ p * prob B := by
  obtain ⟨G, hG⟩ := shuffle hj
  apply average_right G ha hb
  intro U
  have frozen (s : Signs (Fin n)) (i : Fin n) (hi : i ∉ S) :
      act (U * G s) (axis i) = act U (axis i) := by rw [act_mul, (hG s).2 i hi]
  by_cases hU : U ∈ B
  · rw [Set.indicator_of_mem hU, Pi.one_apply, mul_one]
    obtain ⟨F, t, f, a⟩ := test U hU
    let v := fun i => if i ∈ S then F (axis i) else 0
    refine sign_count (fun s => U * G s) A v hR hL hZ ?_ ?_ ?_ p
    · simpa [v, apply_ite, ite_pow] using t
    · intro x
      have split (i : Fin n) : ⟪v i, x⟫ ^ 2 = if i ∈ S then ⟪F (axis i), x⟫ ^ 2 else 0 := by
        by_cases h : i ∈ S <;> simp [v, h]
      simpa only [split, Finset.sum_ite_mem, Finset.univ_inter] using f x
    · intro s hs
      have e := a _ hs (flat S s) (frozen s) (by rw [act_mul, (hG s).1])
      have d : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (show S.Nonempty from ⟨j, hj⟩)
      rw [flat_sum, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow, inv_pow,
        Real.sq_sqrt d.le, ← mul_assoc, mul_inv_cancel₀ d.ne', one_mul] at e
      exact e
  · rw [Set.indicator_of_notMem hU, mul_zero]
    exact le_of_eq (sum_eq_zero fun s _ =>
      Set.indicator_of_notMem (fun e => hU (keep U _ (frozen s) e)) _)

end Shuffle

/-! A projection away from the previously exposed columns. -/

section SmallSpace

open Finset Matrix
open scoped Matrix.L2OpNorm RealInnerProductSpace

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {n : ℕ}

omit [DecidableEq I] in

theorem dot_nonneg (x : I → ℝ) : 0 ≤ x ⬝ᵥ x := sum_nonneg (fun i _ => mul_self_nonneg (x i))

omit [DecidableEq I] in

theorem dot_zero {x : I → ℝ} (h : x ⬝ᵥ x = 0) : x = 0 := by
  have e := (sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ => mul_self_nonneg (x i))).mp h
  funext i
  exact (mul_eq_zero.mp (e i (mem_univ _))).elim id id

omit [DecidableEq I] in

theorem gram_unit {Y : Matrix I J ℝ} (h : Function.Injective Y.mulVec) : IsUnit (Yᵀ * Y) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y e
  have k : (Yᵀ * Y) *ᵥ (x - y) = 0 := by rw [mulVec_sub, e, sub_self]
  have b : Y *ᵥ (x - y) = 0 := by
    apply dot_zero
    have a : (x - y) ⬝ᵥ (Yᵀ * Y) *ᵥ (x - y) = 0 := by rw [k, dotProduct_zero]
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at a
    exact a
  apply h
  rw [mulVec_sub] at b
  exact sub_eq_zero.mp b

/-- Orthogonal projection off the column space of Y. -/
def perp (Y : Matrix I J ℝ) : Matrix I I ℝ := 1 - Y * (Yᵀ * Y)⁻¹ * Yᵀ

theorem perp_properties (Y : Matrix I J ℝ) (h : IsUnit (Yᵀ * Y)) :
    (perp Y)ᵀ = perp Y ∧ perp Y * perp Y = perp Y ∧
      (perp Y).trace = (Fintype.card I : ℝ) - Fintype.card J := by
  have u := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h)
  unfold perp
  refine ⟨?_, ?_, ?_⟩
  · simp [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.mul_assoc]
  · have q : (Y * (Yᵀ * Y)⁻¹ * Yᵀ) * Y = Y := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc Y, u, Matrix.mul_one]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.sub_mul, Matrix.one_mul, q, sub_self, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
  · rw [trace_sub, trace_one, trace_mul_cycle, trace_mul_comm (Yᵀ * Y), u, trace_one]

omit [DecidableEq I] in

theorem perp_le (P : Matrix I I ℝ) (hs : Pᵀ = P) (hp : P * P = P) (x : I → ℝ) :
    x ⬝ᵥ P *ᵥ x ≤ x ⬝ᵥ x := by
  have id : (P *ᵥ x) ⬝ᵥ P *ᵥ x = x ⬝ᵥ P *ᵥ x := by
    conv_lhs => lhs; rw [← vecMul_transpose, hs]
    rw [← dotProduct_mulVec, mulVec_mulVec, hp]
  have h := dot_nonneg (x - P *ᵥ x)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, id, dotProduct_comm (P *ᵥ x)] at h
  linarith

omit [DecidableEq I] in
/-- The Euclidean inner product in coordinates, for arbitrary finite row types. -/
theorem inner_coords (x y : EuclideanSpace ℝ I) : ⟪x, y⟫ = ∑ i, x i * y i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp [dotProduct]

omit [DecidableEq I] in

theorem norm_coords (x : EuclideanSpace ℝ I) : ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_coords]
  simp [sq]

omit [DecidableEq I] [Fintype I] in

@[simp] theorem matrix_axis (A : Matrix I (Fin n) ℝ) (i : I) (j : Fin n) :
    Matrix.toEuclideanLin A (axis j) i = A i j := by
  change ∑ r, A i r * axis j r = _
  simp [axis_apply]

/-- Trace and frame bounds on the projected columns, also valid after deleting
columns which have already been exposed. -/
theorem projected_columns (X : Matrix I (Fin n) ℝ) (Y : Matrix I J ℝ) (S : Finset (Fin n))
    (hx : X * Xᵀ = 1) (hy : IsUnit (Yᵀ * Y)) :
    let F := Matrix.toEuclideanLin (perp Y * X)
    (∑ i ∈ S, ‖F (axis i)‖ ^ 2 ≤ (Fintype.card I : ℝ) - Fintype.card J) ∧
    ∀ x : EuclideanSpace ℝ I, ∑ i ∈ S, ⟪F (axis i), x⟫ ^ 2 ≤ 1 * ‖x‖ ^ 2 := by
  intro F
  let A := perp Y * X
  obtain ⟨s, p, t⟩ := perp_properties Y hy
  have e : A * Aᵀ = perp Y := by
    unfold A
    rw [transpose_mul, s, Matrix.mul_assoc, ← Matrix.mul_assoc X, hx, one_mul, p]
  constructor
  · apply (sum_le_univ_sum_of_nonneg (fun i => sq_nonneg ‖F (axis i)‖)).trans
    rw [← t, ← e, Matrix.trace_mul_comm]
    apply le_of_eq
    simp_rw [norm_coords]
    simp only [F, matrix_axis, A, Matrix.trace, diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  · intro x
    apply (sum_le_univ_sum_of_nonneg (fun i => sq_nonneg ⟪F (axis i), x⟫)).trans
    have b (i : Fin n) : ⟪F (axis i), x⟫ = (Aᵀ *ᵥ x) i := by
      simp only [F, inner_coords, matrix_axis, A, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    simp_rw [b, sq]
    change (Aᵀ *ᵥ x) ⬝ᵥ (Aᵀ *ᵥ x) ≤ 1 * (‖x‖ * ‖x‖)
    conv_lhs => lhs; rw [Matrix.mulVec_transpose]
    rw [← dotProduct_mulVec, Matrix.mulVec_mulVec, e, one_mul, ← sq, norm_coords]
    simp_rw [sq]
    exact perp_le _ s p x

end SmallSpace

/-!
## Simultaneous separation from a fixed set of columns

Freeze the columns in J and expose those in T successively. The dimension
in the sign moment bound depends only on the codimension of J inside the
selected rows, not on the number of columns already exposed from T.
-/

section Separation

open Matrix Finset MeasureTheory
open scoped Matrix.L2OpNorm RealInnerProductSpace

variable {n : ℕ}

abbrev Indices (n : ℕ) := Finset (Fin n)

def rows (I : Indices n) (U : O n) : Matrix I (Fin n) ℝ :=
  U.val.submatrix Subtype.val (Equiv.refl _)

def cut (I J : Indices n) (U : O n) : Matrix I J ℝ :=
  U.val.submatrix Subtype.val Subtype.val

theorem rows_orthogonal (I : Indices n) (U : O n) : rows I U * (rows I U)ᵀ = 1 := by
  have h : U.val * U.valᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using U.2.2
  rw [rows, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, h,
    Matrix.submatrix_one _ Subtype.val_injective]

theorem cont_entry (i j : Fin n) : Continuous (fun U : O n => U i j) :=
  (continuous_subtype_val (p := fun M : Sq n => M ∈ Matrix.orthogonalGroup (Fin n) ℝ)).matrix_elem i j

/-- The square of the error in approximating column j on rows I by coefficients a. -/
def distanceSq (I J : Indices n) (U : O n) (j : Fin n) (a : J → ℝ) :=
  ∑ i : I, (U i j - (cut I J U *ᵥ a) i) ^ 2

def separated (I J T : Indices n) (δ : ℝ) : Set (O n) :=
  {U | IsUnit ((cut I J U)ᵀ * cut I J U) ∧
    ∀ j ∈ T, ∀ a : J → ℝ, δ ≤ distanceSq I J U j a}

theorem measurable_separated (I J T : Indices n) (δ : ℝ) : MeasurableSet (separated I J T δ) := by
  have c : Continuous (cut I J) := continuous_matrix fun i j => cont_entry (n := n) i.val j.val
  rw [separated, Set.setOf_and]
  apply MeasurableSet.inter
  · simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact (isOpen_ne.preimage (c.matrix_transpose.matrix_mul c).matrix_det).measurableSet
  · simp only [Set.setOf_forall]
    apply IsClosed.measurableSet
    apply isClosed_iInter
    intro j
    apply isClosed_iInter
    intro _
    apply isClosed_iInter
    intro a
    apply isClosed_le continuous_const
    unfold distanceSq
    apply continuous_finset_sum
    intro i _
    apply Continuous.pow
    apply (cont_entry _ _).sub
    exact continuous_finset_sum _ fun k _ => (c.matrix_elem i k).mul continuous_const

private theorem same_rows {U V : O n} {j : Fin n} (e : act V (axis j) = act U (axis j)) (i : Fin n) :
    V i j = U i j := by rw [← act_axis, ← act_axis U, e]

private theorem same_cut {I J : Indices n} {U V : O n}
    (e : ∀ j ∈ J, act V (axis j) = act U (axis j)) : cut I J V = cut I J U := by
  ext i j
  exact same_rows (e _ j.property) i

private theorem keep_separated {I J T : Indices n} {j : Fin n} {δ : ℝ}
    {U V : O n} (e : ∀ i ∉ (J ∪ T)ᶜ, act V (axis i) = act U (axis i))
    (h : V ∈ separated I J (insert j T) δ) : U ∈ separated I J T δ := by
  have eq : cut I J V = cut I J U := same_cut fun i hi =>
    e i (by simp [hi])
  refine ⟨by rw [← eq]; exact h.1, ?_⟩
  intro k hk a
  have ek := same_rows (e k (by simp [hk]))
  have b := h.2 k (mem_insert_of_mem hk) a
  simpa only [distanceSq, eq, ek] using b

/-- On a separated event the projection itself is an admissible residual. -/
private theorem projected_distance {I J T : Indices n} {j : Fin n} {δ : ℝ}
    {U V : O n} (h : V ∈ separated I J (insert j T) δ)
    (same : ∀ i ∉ (J ∪ T)ᶜ, act V (axis i) = act U (axis i))
    {y : Vec n} (hy : act V (axis j) = act U y) :
    δ ≤ ‖Matrix.toEuclideanLin (perp (cut I J U) * rows I U) y‖ ^ 2 := by
  let Y := cut I J U
  let X := rows I U
  let a := (Yᵀ * Y)⁻¹ *ᵥ Yᵀ *ᵥ X *ᵥ y
  have eq : cut I J V = Y := same_cut fun i hi => same i (by simp [hi])
  have row (i : I) : V i j = (X *ᵥ y) i := by
    rw [← act_axis, hy]
    rfl
  have q : (perp Y * X) *ᵥ y = X *ᵥ y - Y *ᵥ a := by
    rw [← mulVec_mulVec, perp, sub_mulVec, one_mulVec]
    unfold a
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  have b := h.2 _ (mem_insert_self j T) a
  rw [norm_coords]
  change δ ≤ ∑ i, (((perp Y * X) *ᵥ y) i) ^ 2
  rw [q]
  simpa only [distanceSq, row, eq, Pi.sub_apply] using b

private theorem separate_step {I J T : Indices n} {j : Fin n} {t : ℕ}
    (ht : 0 < t) (dim : J.card + t = I.card) (half : 2 * I.card ≤ n)
    (size : T.card < t) (hj : j ∉ J ∪ T) :
    prob (separated I J (insert j T) (512 * t / n)) ≤
      (1 / 32 : ℝ) ^ t * prob (separated I J T (512 * t / n)) := by
  have nt : 0 < (t : ℝ) := by positivity
  have nn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let S := (J ∪ T)ᶜ
  have card : (n : ℝ) ≤ 2 * S.card := by
    have : n ≤ 2 * S.card := by
      rw [show S = (J ∪ T)ᶜ from rfl, Finset.card_compl, Fintype.card_fin]
      have := card_union_le J T
      omega
    exact_mod_cast this
  apply le_trans (b := (((t : ℝ) + 4 * t * 1) / (256 * t)) ^ t * prob (separated I J T (512 * t / n)))
  · apply column_estimate (E := EuclideanSpace ℝ I) (j := j) (S := S) (mem_compl.mpr hj)
      (measurable_separated ..) (measurable_separated ..)
      (fun _ _ e h => keep_separated e h) nt.le zero_le_one (by positivity)
    intro U hu
    obtain ⟨a, b⟩ := projected_columns (rows I U) (cut I J U) S (rows_orthogonal I U) hu.1
    refine ⟨Matrix.toEuclideanLin (perp (cut I J U) * rows I U), a.trans ?_, b, ?_⟩
    · rw [Fintype.card_coe, Fintype.card_coe, ← dim, Nat.cast_add]
      linarith
    intro V hv y e hy
    apply le_trans _ (mul_le_mul_of_nonneg_left (projected_distance hv e hy) (Nat.cast_nonneg _))
    rw [← mul_div_assoc, le_div_iff₀ nn]
    nlinarith only [mul_le_mul_of_nonneg_right card nt.le]
  · apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith

/-- A t-fold projection estimate without assuming independence. -/
theorem separation_tail {I J T : Indices n} {t : ℕ}
    (ht : 0 < t) (dim : J.card + t = I.card) (half : 2 * I.card ≤ n)
    (size : T.card ≤ t) (dis : Disjoint J T) :
    prob (separated I J T (512 * t / n)) ≤ (1 / 32 : ℝ) ^ (t * T.card) := by
  induction T using Finset.induction_on with
  | empty => simpa using prob_le_one (separated I J ∅ (512 * t / n))
  | @insert j T hj ih =>
    rw [card_insert_of_notMem hj] at size ⊢
    rw [Finset.disjoint_insert_right] at dis
    have e := separate_step (I := I) (J := J) (T := T) (j := j) ht dim half size
      (by simp [dis.1, hj])
    apply e.trans
    rw [Nat.mul_succ, pow_add, mul_comm ((1 / 32 : ℝ) ^ (t * T.card))]
    exact mul_le_mul_of_nonneg_left (ih (by omega) dis.2) (by positivity)

end Separation

end HadamardQuasipoly.SU
