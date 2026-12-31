import HadamardQuasipoly.SU.Inverse

/-!
# Linear forms and orthogonal conjugation
-/

noncomputable section

namespace HadamardQuasipoly.SU

/-! Scalar concentration with an arbitrary collection of frozen columns. -/

section LinearTail

open Matrix Real Finset MeasureTheory
open scoped Matrix.L2OpNorm RealInnerProductSpace

variable {n p : ℕ}

def scale (n p : ℕ) : ℝ := √(64 * p / n)

def tailProb (p : ℕ) : ℝ := (1 / 4 : ℝ) ^ p

theorem scale_pos (hn : 0 < n) (hp : 0 < p) : 0 < scale n p := by unfold scale; positivity

theorem tailProb_nonneg (p : ℕ) : 0 ≤ tailProb p := by unfold tailProb; positivity

theorem continuous_act (x : Vec n) : Continuous (fun U : O n => act U x) := by
  apply (PiLp.continuous_equiv_symm _ _).comp
  apply continuous_pi
  intro i
  change Continuous (fun U : O n => ∑ j, U i j * x j)
  exact continuous_finset_sum _ fun j _ => (cont_entry i j).mul continuous_const

private theorem coefficient_sum (U : O n) (a : Vec n) (S : Indices n) :
    ∑ i ∈ S, ‖⟪a, act U (axis i)⟫‖ ^ 2 ≤ ‖a‖ ^ 2 := by
  apply (sum_le_univ_sum_of_nonneg (fun i => sq_nonneg _)).trans
  rw [← norm_act U⁻¹ a, norm_sq_vec]
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  rw [real_inner_comm, move, axis_inner, Real.norm_eq_abs, sq_abs]

private theorem scalar_bessel {S : Indices n} (f : Fin n → ℝ) {C : ℝ}
    (h : ∑ i ∈ S, ‖f i‖ ^ 2 ≤ C) (x : ℝ) : ∑ i ∈ S, ⟪f i, x⟫ ^ 2 ≤ C * ‖x‖ ^ 2 := by
  apply le_trans _ (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  have k := real_inner_mul_inner_self_le (f i) x
  rwa [← sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at k

private theorem scale_test {C w : ℝ} (hn : 0 < n) (hp : 0 < p)
    {d : ℕ} (hd : n ≤ 2 * d) (hc : 0 ≤ C) (hw : C * scale n p < ‖w‖) :
    32 * (p : ℝ) * C ^ 2 ≤ d * ‖w‖ ^ 2 := by
  have hs := pow_le_pow_left₀ (mul_nonneg hc (scale_pos hn hp).le) hw.le 2
  have hdn : (n : ℝ) ≤ 2 * d := by exact_mod_cast hd
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg d))
  rw [mul_pow, scale, Real.sq_sqrt (by positivity), ← mul_div_assoc, ← mul_div_assoc,
    le_div_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hdn (show 0 ≤ (p : ℝ) * C ^ 2 by positivity)]

/-- A linear test can depend on previously exposed columns. -/
theorem conditional_linear (hn : 0 < n) (hp : 0 < p) {j : Fin n} {S : Indices n}
    (hj : j ∈ S) (hd : n ≤ 2 * S.card) (a : O n → Vec n) (c : Continuous a)
    (fixed : ∀ U V, (∀ i ∉ S, act V (axis i) = act U (axis i)) → a V = a U)
    (C : ℝ) (hc : 0 ≤ C) :
    prob {U : O n | ‖a U‖ ≤ C ∧ C * scale n p < ‖⟪a U, act U (axis j)⟫‖} ≤ tailProb p := by
  rcases hc.eq_or_lt with e | h
  · have z : {U : O n | ‖a U‖ ≤ C ∧ C * scale n p < ‖⟪a U, act U (axis j)⟫‖} = ∅ := by
      subst C
      ext U
      simp only [Set.mem_setOf_eq, Set.notMem_empty, iff_false]
      rintro ⟨b, hb⟩
      simp [norm_le_zero_iff.mp b] at hb
    rw [z]
    simpa [prob] using tailProb_nonneg p
  let B := {U : O n | ‖a U‖ ≤ C}
  have hb : MeasurableSet B := (isClosed_le c.norm continuous_const).measurableSet
  have ha := hb.inter (isOpen_lt (continuous_const (y := C * scale n p))
    (c.inner (𝕜 := ℝ) (continuous_act (axis j))).norm).measurableSet
  apply (column_estimate (E := ℝ) hj ha hb ?_ (sq_nonneg C) (sq_nonneg C)
    (show 0 < 32 * (p : ℝ) * C ^ 2 by positivity) ?_ p).trans
  · apply le_trans (mul_le_of_le_one_right (by positivity) (prob_le_one _))
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    nlinarith only [mul_le_mul_of_nonneg_right this (sq_nonneg C)]
  · intro U V agree e
    change ‖a U‖ ≤ C
    exact (fixed U V agree) ▸ (show ‖a V‖ ≤ C from e.1)
  · intro U hu
    let F := (innerₗ (Vec n) (a U)).comp (act U)
    have t : ∑ i ∈ S, ‖F (axis i)‖ ^ 2 ≤ C ^ 2 :=
      (coefficient_sum U (a U) S).trans (pow_le_pow_left₀ (norm_nonneg _) hu 2)
    refine ⟨F, t, scalar_bessel (fun i => F (axis i)) t, ?_⟩
    intro V hv y agree eq
    have hh : C * scale n p < ‖⟪a V, act V (axis j)⟫‖ := hv.2
    rw [fixed U V agree, eq] at hh
    exact scale_test hn hp hd hc hh

def linFail (x y : Vec n) (p : ℕ) : Set (O n) :=
  {U | ‖x‖ * ‖y‖ * scale n p < ‖⟪x, act U y⟫‖}

theorem lin_measurable (x y : Vec n) (p : ℕ) : MeasurableSet (linFail x y p) :=
  (isOpen_lt continuous_const (continuous_const.inner (𝕜 := ℝ) (continuous_act y)).norm).measurableSet

theorem linear_tail (hn : 0 < n) (hp : 0 < p) (x y : Vec n) :
    prob (linFail x y p) ≤ tailProb p := by
  let j : Fin n := ⟨0, hn⟩
  obtain ⟨R, e, _⟩ := rotate (show ‖y‖ = ‖‖y‖ • axis j‖ by simp [norm_smul])
  rw [← prob_right R (lin_measurable _ _ _)]
  apply le_trans _ (conditional_linear hn hp (mem_univ j) (by simp; omega)
    (fun _ => x) continuous_const (fun _ _ _ => rfl) ‖x‖ (norm_nonneg _))
  apply prob_mono
  intro U h
  refine ⟨le_rfl, ?_⟩
  change ‖x‖ * ‖y‖ * scale n p < ‖⟪x, act (U * R) y⟫‖ at h
  rw [act_mul, e, map_smul, real_inner_smul_right, norm_mul, Real.norm_of_nonneg (norm_nonneg _),
    mul_comm ‖x‖, mul_assoc] at h
  exact lt_of_mul_lt_mul_left h (norm_nonneg _)

theorem linear_tail_inv (hn : 0 < n) (hp : 0 < p) (x y : Vec n) :
    prob {U : O n | U⁻¹ ∈ linFail x y p} ≤ tailProb p := by
  rw [prob_inv (lin_measurable _ _ _)]
  exact linear_tail hn hp _ _

end LinearTail

/-!
## Bilinear forms on orthogonal directions

First bound the norm of MᵀUeᵢ by testing its coordinates. Freeze column i
and apply the conditional scalar bound to column j. Reflections move this
estimate from coordinate vectors to an arbitrary orthogonal pair.
-/

section OffDiagonal

open Matrix Real Finset MeasureTheory
open scoped Matrix.L2OpNorm RealInnerProductSpace
variable {n p : ℕ}

def frob {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J ℝ) := √(frobSq M)

theorem frob_nonneg {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J ℝ) :
    0 ≤ frob M := Real.sqrt_nonneg _

theorem frob_sq {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J ℝ) :
    frob M ^ 2 = frobSq M := Real.sq_sqrt (frobSq_nonneg _)

def form (M : Sq n) (x y : Vec n) : ℝ := ⟪x, toEuclideanLin M y⟫

theorem form_sum (M : Sq n) (x y : Vec n) :
    form M x y = ∑ i, x i * ∑ j, M i j * y j := inner_vec _ _

theorem form_swap (M : Sq n) (x y : Vec n) : form M x y = form Mᵀ y x := by
  simp only [form_sum, Finset.mul_sum, Matrix.transpose_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  ring

theorem form_left (M : Sq n) (x y : Vec n) : form M x y = ⟪toEuclideanLin Mᵀ x, y⟫ := by
  rw [form_swap, real_inner_comm]
  rfl

theorem lin_axis (M : Sq n) (i j : Fin n) :
    toEuclideanLin M (axis j) i = M i j := by
  change ∑ k, M i k * axis j k = _
  simp [axis_apply]

theorem sum_column_sq (M : Sq n) : ∑ i, ‖toEuclideanLin M (axis i)‖ ^ 2 = frobSq M := by
  simp only [norm_sq_vec, lin_axis, frobSq]
  rw [sum_comm]

private theorem image_bound (M : Sq n) (U : O n) (i : Fin n)
    (good : ∀ j, U ∉ linFail (toEuclideanLin M (axis j)) (axis i) p) :
    ‖toEuclideanLin Mᵀ (act U (axis i))‖ ≤ frob M * scale n p := by
  have hn := frob_nonneg M
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hn (Real.sqrt_nonneg _))).mp
  rw [norm_sq_vec, mul_pow, frob_sq, ← sum_column_sq, Finset.sum_mul]
  apply sum_le_sum
  intro j _
  have e : ‖⟪toEuclideanLin M (axis j), act U (axis i)⟫‖ ≤
      ‖toEuclideanLin M (axis j)‖ * ‖axis i‖ * scale n p := le_of_not_gt (good j)
  rw [real_inner_comm, ← form, form_left, inner_axis, axis_norm, mul_one] at e
  simpa only [Real.norm_eq_abs, sq_abs, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) e 2

def offFail (M : Sq n) (x y : Vec n) (p : ℕ) : Set (O n) :=
  {U | ‖x‖ * ‖y‖ * (frob M * scale n p ^ 2) < ‖form M (act U x) (act U y)‖}

theorem cont_form (M : Sq n) (x y : Vec n) :
    Continuous (fun U : O n => form M (act U x) (act U y)) :=
  (continuous_act x).inner (𝕜 := ℝ)
    ((toEuclideanLin M).continuous_of_finiteDimensional.comp (continuous_act y))

theorem off_measurable (M : Sq n) (x y : Vec n) (p : ℕ) :
    MeasurableSet (offFail M x y p) :=
  (isOpen_lt continuous_const (cont_form _ _ _).norm).measurableSet

private theorem axis_tail (hn : 2 ≤ n) (hp : 0 < p) (M : Sq n) {i j : Fin n} (hij : j ≠ i) :
    prob (offFail M (axis i) (axis j) p) ≤ (n + 1 : ℝ) * tailProb p := by
  let a := fun U : O n => toEuclideanLin Mᵀ (act U (axis i))
  let C := frob M * scale n p
  have ca : Continuous a :=
    (toEuclideanLin Mᵀ).continuous_of_finiteDimensional.comp (continuous_act _)
  let S := ({i} : Indices n)ᶜ
  have keep (U V : O n) (eq : ∀ l ∉ S, act V (axis l) = act U (axis l)) : a V = a U := by
    unfold a
    rw [eq i (by simp [S])]
  have cond := conditional_linear (by omega) hp
    (show j ∈ S by simp [S, hij]) (by simp [S, card_compl]; omega) a ca keep C
    (mul_nonneg (frob_nonneg _) (Real.sqrt_nonneg _))
  have union := prob_iUnion (fun k => linFail (toEuclideanLin M (axis k)) (axis i) p)
    (fun k => linear_tail (by omega) hp _ _)
  rw [Fintype.card_fin] at union
  rw [add_mul, one_mul]
  apply le_trans _ (add_le_add union cond)
  apply le_trans _ (prob_union _ _)
  apply prob_mono
  intro U h
  by_cases e : ∀ k, U ∉ linFail (toEuclideanLin M (axis k)) (axis i) p
  · refine Or.inr ⟨image_bound M U i e, ?_⟩
    change C * scale n p < ‖⟪a U, act U (axis j)⟫‖
    simpa only [offFail, Set.mem_setOf_eq, axis_norm, one_mul, sq, ← mul_assoc, form_left] using h
  · push_neg at e
    exact Or.inl (Set.mem_iUnion.mpr e)

private theorem rotate_pair {x y : Vec n} (hx : x ≠ 0) (h : ⟪x, y⟫ = 0)
    {i j : Fin n} (hij : j ≠ i) :
    ∃ R : O n, act R x = ‖x‖ • axis i ∧ act R y = ‖y‖ • axis j := by
  obtain ⟨P, ex, _⟩ := rotate (show ‖x‖ = ‖‖x‖ • axis i‖ by simp [norm_smul])
  obtain ⟨Q, ey, fix⟩ := rotate (show ‖act P y‖ = ‖‖y‖ • axis j‖ by simp [norm_smul])
  have g := inner_act P x y
  rw [h, ex, real_inner_smul_left] at g
  have k : ⟪act P y, axis i⟫ = 0 := (real_inner_comm _ _).trans
    ((mul_eq_zero.mp g).resolve_left (norm_ne_zero_iff.mpr hx))
  have f := fix (axis i) (by rw [k]; simp [real_inner_smul_left, axis_apply, hij])
  exact ⟨Q * P, by rw [act_mul, ex, map_smul, f], by rw [act_mul, ey]⟩

theorem form_smul (M : Sq n) (x y : Vec n) (a b : ℝ) :
    form M (a • x) (b • y) = a * b * form M x y := by
  rw [form, map_smul, real_inner_smul_left, real_inner_smul_right, form, mul_assoc]

theorem off_tail (hn : 2 ≤ n) (hp : 0 < p) (M : Sq n) {x y : Vec n} (h : ⟪x, y⟫ = 0) :
    prob (offFail M x y p) ≤ (n + 1 : ℝ) * tailProb p := by
  by_cases hx : x = 0
  · subst x
    have z : offFail M 0 y p = ∅ := by ext U; simp [offFail, form]
    rw [z]
    have h0 := tailProb_nonneg p
    simp [prob]
    positivity
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : j ≠ i := by simp [i, j]
  obtain ⟨R, ex, ey⟩ := rotate_pair hx h hij
  rw [← prob_right R (off_measurable M x y p)]
  apply le_trans _ (axis_tail hn hp M hij)
  apply prob_mono
  intro U hu
  change ‖x‖ * ‖y‖ * (frob M * scale n p ^ 2) < ‖form M (act (U * R) x) (act (U * R) y)‖ at hu
  rw [act_mul, act_mul, ex, ey, map_smul, map_smul, form_smul, norm_mul,
    Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖ * ‖y‖)] at hu
  simpa only [offFail, Set.mem_setOf_eq, axis_norm, one_mul] using
    lt_of_mul_lt_mul_left hu (by positivity)

end OffDiagonal

/-!
## Concentration under orthogonal conjugation

Compare the diagonal quadratic form with every coordinate direction. The
difference of two diagonal values on unit vectors is a sum of two tests
on perpendicular directions. Their average centers the form at its trace.
-/

section Conjugation

open Matrix Real Finset MeasureTheory
open scoped Matrix.L2OpNorm RealInnerProductSpace

variable {n p : ℕ}

theorem rotate_form (U : O n) (M : Sq n) (x y : Vec n) :
    form M (act U x) (act U y) = form (U.valᵀ * M * U.val) x y := by
  rw [form, move, form]
  change ⟪x, vec ((U⁻¹).val *ᵥ (M *ᵥ (U.val *ᵥ y)))⟫ = ⟪x, vec ((U.valᵀ * M * U.val) *ᵥ y)⟫
  rw [mulVec_mulVec, mulVec_mulVec, show (U⁻¹).val = U.valᵀ by
    ext i j; change star (U j i) = _; simp]

theorem form_axis (M : Sq n) (i j : Fin n) : form M (axis i) (axis j) = M i j := by
  rw [form, axis_inner, lin_axis]

theorem trace_form (U : O n) (M : Sq n) :
    ∑ i, form M (act U (axis i)) (act U (axis i)) = M.trace := by
  simp only [rotate_form, form_axis]
  change (U.valᵀ * M * U.val).trace = _
  have h : U.val * U.valᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using U.2.2
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]

private theorem diagonal_difference (U : O n) (M : Sq n) (x y : Vec n)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (a : U ∉ offFail M (x + y) (x - y) p)
    (b : U ∉ offFail M (x - y) (x + y) p) :
    ‖form M (act U x) (act U x) - form M (act U y) (act U y)‖ ≤
      4 * (frob M * scale n p ^ 2) := by
  let d := frob M * scale n p ^ 2
  have hd := mul_nonneg (frob_nonneg M) (sq_nonneg (scale n p))
  have ha : ‖x + y‖ ≤ 2 := by simpa [hx, hy, one_add_one_eq_two] using norm_add_le x y
  have hb : ‖x - y‖ ≤ 2 := by simpa [hx, hy, one_add_one_eq_two] using norm_sub_le x y
  have c : ‖form M (act U (x + y)) (act U (x - y))‖ ≤ 2 * 2 * d :=
    (le_of_not_gt a).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul ha hb (norm_nonneg _) (by norm_num)) hd)
  have e : ‖form M (act U (x - y)) (act U (x + y))‖ ≤ 2 * 2 * d :=
    (le_of_not_gt b).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hb ha (norm_nonneg _) (by norm_num)) hd)
  have eq : form M (act U (x + y)) (act U (x - y)) + form M (act U (x - y)) (act U (x + y)) =
      2 * (form M (act U x) (act U x) - form M (act U y) (act U y)) := by
    simp only [form, map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    ring
  have h := (norm_add_le _ _).trans (add_le_add c e)
  rw [eq, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  change _ ≤ 4 * d
  linarith only [h]

private theorem plus_orthogonal {x y : Vec n} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ⟪x + y, x - y⟫ = 0 := by
  rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, hx, hy, real_inner_comm y x]
  ring

private theorem diagonal_tail (hn : 2 ≤ n) (hp : 0 < p) (M : Sq n) (x : Vec n)
    (hx : ‖x‖ = 1) :
    prob {U : O n | 4 * (frob M * scale n p ^ 2) <
      ‖form M (act U x) (act U x) - M.trace / n‖} ≤
      n * (2 * ((n : ℝ) + 1) * tailProb p) := by
  let A := fun i => offFail M (x + axis i) (x - axis i) p ∪ offFail M (x - axis i) (x + axis i) p
  have bound (i : Fin n) : prob (A i) ≤ 2 * ((n : ℝ) + 1) * tailProb p := by
    have h := plus_orthogonal hx (axis_norm i)
    rw [mul_assoc, two_mul]
    apply (prob_union _ _).trans
    exact add_le_add (off_tail hn hp M h) (off_tail hn hp M ((real_inner_comm _ _).trans h))
  have h := prob_iUnion A bound
  rw [Fintype.card_fin] at h
  apply le_trans _ h
  apply prob_mono
  intro U e
  by_contra f
  have k (i : Fin n) : U ∉ A i := fun hc => f (Set.mem_iUnion.mpr ⟨i, hc⟩)
  rw [Set.mem_setOf_eq] at e
  apply (not_le.mpr e)
  have b := norm_sum_le_of_le (s := univ) (f := fun i =>
    form M (act U x) (act U x) - form M (act U (axis i)) (act U (axis i)))
    (n := fun _ => 4 * (frob M * scale n p ^ 2)) (fun i _ =>
      diagonal_difference U M x (axis i) hx (axis_norm _) (fun h => k i (Or.inl h))
        (fun h => k i (Or.inr h)))
  rw [sum_sub_distrib, trace_form, sum_const, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at b
  have hpos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  apply le_of_mul_le_mul_left _ hpos
  have k' (a : ℝ) : (n : ℝ) * ‖a‖ = ‖(n : ℝ) * a‖ := by rw [norm_mul, Real.norm_of_nonneg hpos.le]
  rw [k', mul_sub, mul_div_cancel₀ _ hpos.ne']
  exact b

def formFail (M : Sq n) (x y : Vec n) (p : ℕ) : Set (O n) :=
  {U | 6 * ‖x‖ * ‖y‖ * (frob M * scale n p ^ 2) <
    ‖form M (act U x) (act U y) - M.trace / n * ⟪x, y⟫‖}

def formProb (n p : ℕ) := (2 * (n : ℝ) + 1) * (n + 1) * tailProb p

theorem form_measurable (M : Sq n) (x y : Vec n) (p : ℕ) :
    MeasurableSet (formFail M x y p) :=
  (isOpen_lt continuous_const ((cont_form _ _ _).sub continuous_const).norm).measurableSet

private theorem unit_tail (hn : 2 ≤ n) (hp : 0 < p) (M : Sq n) (x y : Vec n) (hx : ‖x‖ = 1) :
    prob (formFail M x y p) ≤ formProb n p := by
  let c := ⟪x, y⟫
  let z := y - c • x
  have ortho : ⟪x, z⟫ = 0 := by
    simp only [z, c, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx]
    ring
  have hc : ‖c‖ ≤ ‖y‖ := by
    simpa only [hx, one_mul] using norm_inner_le_norm (𝕜 := ℝ) x y
  have hz : ‖z‖ ≤ 2 * ‖y‖ := by
    apply (norm_sub_le _ _).trans
    rw [norm_smul, hx, mul_one, two_mul]
    exact add_le_add le_rfl hc
  have agg := add_le_add (off_tail hn hp M ortho) (diagonal_tail hn hp M x hx)
  have h := (prob_union _ _).trans agg
  apply le_trans _ (h.trans (le_of_eq (show _ = formProb n p by unfold formProb; ring)))
  apply prob_mono
  intro U hu
  by_contra fail
  have a : ‖form M (act U x) (act U z)‖ ≤ ‖x‖ * ‖z‖ * (frob M * scale n p ^ 2) :=
    le_of_not_gt (fun e => fail (Or.inl e))
  have b : ‖form M (act U x) (act U x) - M.trace / n‖ ≤ 4 * (frob M * scale n p ^ 2) :=
    le_of_not_gt (fun e => fail (Or.inr e))
  rw [formFail, Set.mem_setOf_eq] at hu
  apply (not_le.mpr hu)
  have eq : form M (act U x) (act U y) - M.trace / n * ⟪x, y⟫ =
      form M (act U x) (act U z) + c * (form M (act U x) (act U x) - M.trace / n) := by
    simp only [form, z, c, map_sub, map_smul, inner_sub_right, real_inner_smul_right]
    ring
  rw [eq]
  apply (norm_add_le _ _).trans
  rw [norm_mul, hx]
  rw [hx, one_mul] at a
  have d := mul_nonneg (frob_nonneg M) (sq_nonneg (scale n p))
  apply (add_le_add (a.trans (mul_le_mul_of_nonneg_right hz d))
    (mul_le_mul hc b (norm_nonneg _) (norm_nonneg _))).trans
  exact le_of_eq (by ring)

theorem form_tail (hn : 2 ≤ n) (hp : 0 < p) (M : Sq n) (x y : Vec n) :
    prob (formFail M x y p) ≤ formProb n p := by
  by_cases hx : x = 0
  · have z : formFail M x y p = ∅ := by ext; simp [formFail, hx, form]
    rw [z]
    simp [prob, formProb, tailProb]
    positivity
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u := ‖x‖⁻¹ • x
  have du : ‖u‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hx0.ne']
  apply le_trans _ (unit_tail hn hp M u y du)
  apply prob_mono
  intro U hu
  rw [formFail, Set.mem_setOf_eq] at hu ⊢
  apply lt_of_mul_lt_mul_left _ hx0.le
  have eq : x = ‖x‖ • u := by rw [show ‖x‖ • u = x by exact smul_inv_smul₀ hx0.ne' x]
  calc
    ‖x‖ * (6 * ‖u‖ * ‖y‖ * (frob M * scale n p ^ 2)) = 6 * ‖x‖ * ‖y‖ * (frob M * scale n p ^ 2) := by
      rw [du]; ring
    _ < _ := hu
    _ = _ := by
      conv_lhs => rw [eq]
      rw [form, form, map_smul, real_inner_smul_left, real_inner_smul_left, mul_left_comm,
        ← mul_sub, norm_mul, Real.norm_of_nonneg hx0.le]

theorem form_tail_inv (hn : 2 ≤ n) (hp : 0 < p) (M : Sq n) (x y : Vec n) :
    prob {U : O n | U⁻¹ ∈ formFail M x y p} ≤ formProb n p := by
  rw [prob_inv (form_measurable _ _ _ _)]
  exact form_tail hn hp _ _ _

end Conjugation

end HadamardQuasipoly.SU
