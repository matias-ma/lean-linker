import HadamardQuasipoly.Sources.Middle

/-!
# The last row identity and the seed matrix
-/

noncomputable section

namespace HadamardQuasipoly

/-!
## The last row of an inverse

Eliminating all but the last pivot gives the bottom row of the block
inverse. Besides explaining the role of transposition in Section 4, the
diagonal identity gives a pivot bound from an inverse bound for the seed.
-/

section LastRow

open Matrix Real Finset SU
open scoped Matrix.L2OpNorm RealInnerProductSpace
variable {k n : ℕ} {A : Mat}

theorem select_rows {l : ℕ} (M : Matrix (Fin n) (Fin l) ℝ) (e : Fin k ↪ Fin n) :
    selector e * M = M.submatrix e id := by
  ext i j
  simp [selector, Matrix.mul_apply, ite_mul]

theorem select_cols {l : ℕ} (M : Matrix (Fin l) (Fin n) ℝ) (e : Fin k ↪ Fin n) :
    M * (selector e)ᵀ = M.submatrix id e := by
  ext i j
  simp [selector, Matrix.mul_apply, mul_ite]

theorem rowNorm_eq (X : Sq n) (i : Fin n) : rowNorm X i = ‖euclid (X i)‖ := by
  rw [rowNorm, colNorm]
  congr 1
  ext j
  rw [lin_axis]
  rfl

theorem rowNorm_le (X : Sq n) (i : Fin n) : rowNorm X i ≤ ‖X‖ :=
  (colNorm_le _ _).trans (transpose_norm_eq _).le

theorem entry_le_norm (X : Sq n) (i j : Fin n) : |X i j| ≤ ‖X‖ := by
  have h := norm_inner_le_norm (𝕜 := ℝ) (axis i) (toEuclideanLin X (axis j))
  rw [axis_inner, lin_axis, Real.norm_eq_abs, axis_norm, one_mul] at h
  exact h.trans (colNorm_le X j)

theorem last_row_identity (cp : CP A (k + 1)) :
    let M := leading A (k + 1)
    let H := rectangle A (k + 1) k * (leading A k)⁻¹ * selector (Fin.castLEEmb k.le_succ)
    let t := Fin.last k
    ∀ j, pivot A k * M⁻¹ t j = (1 - H : Sq (k + 1)) t j := by
  intro M H t j
  let f := Fin.castLEEmb k.le_succ
  have u := (Matrix.isUnit_iff_isUnit_det _).mp (leading_unit A (fun i hi => (cp i hi).1))
  have e : SU.residual A (k + 1) k * M⁻¹ = 1 - H := by
    have y : rectangle A k (k + 1) = selector f * M := by rw [select_rows]; rfl
    rw [residual_formula cp k.le_succ, y, Matrix.sub_mul, Matrix.mul_nonsing_inv _ u,
      Matrix.mul_assoc _ _ M⁻¹, Matrix.mul_assoc _ M M⁻¹, Matrix.mul_nonsing_inv _ u,
      Matrix.mul_one]
  rw [← e, Matrix.mul_apply, Finset.sum_eq_single t]
  · rfl
  · intro i _ ne
    have hi : i.val < k := by
      have a : i.val ≠ k := fun g => ne (Fin.ext g)
      omega
    rw [SU.residual, leading, cleared cp k.le_succ t i (Or.inr hi), zero_mul]
  · simp

theorem last_diagonal (cp : CP A (k + 1)) :
    pivot A k * (leading A (k + 1))⁻¹ (Fin.last k) (Fin.last k) = 1 := by
  rw [last_row_identity cp]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, selector]
  have ne (i : Fin k) : (Fin.castLEEmb k.le_succ) i ≠ Fin.last k :=
    fun e => (ne_of_lt i.isLt) (congrArg Fin.val e)
  simp only [ne, if_false, mul_zero, Finset.sum_const_zero, sub_zero]

/-- The last diagonal entry bounds the reciprocal of the last pivot. -/
theorem reciprocal_pivot_le_inverse (cp : CP A (k + 1)) :
    1 / |pivot A k| ≤ ‖(leading A (k + 1))⁻¹‖ := by
  have h := congrArg abs (last_diagonal cp)
  rw [abs_mul, abs_one, mul_comm] at h
  apply (div_le_iff₀ (abs_pos.mpr (cp k k.lt_succ_self).1)).mpr
  exact h.ge.trans (mul_le_mul_of_nonneg_right
    (entry_le_norm _ (Fin.last k) (Fin.last k)) (abs_nonneg _))

theorem last_row_psi (cp : CP A (k + 1)) :
    rowNorm (leading A (k + 1))⁻¹ (Fin.last k) / (1 + ‖leading A (k + 1)‖) ≤ psi A (k + 1) := by
  let M := leading A (k + 1)
  let J := (leading A k)⁻¹
  let H := rectangle A (k + 1) k * J * selector (Fin.castLEEmb k.le_succ)
  let t := Fin.last k
  have h : ‖H‖ ≤ ‖M‖ * ‖J‖ := by
    apply (Matrix.l2_opNorm_mul _ _).trans
    apply (mul_le_of_le_one_right (norm_nonneg _) (selector_contract _)).trans
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
      (rectangle_bound _ le_rfl k.le_succ) (norm_nonneg _))
  have r : |pivot A k| * rowNorm M⁻¹ t = rowNorm (1 - H) t := by
    rw [rowNorm_eq, rowNorm_eq]
    have e : euclid ((1 - H) t) = pivot A k • euclid (M⁻¹ t) := by
      ext j
      exact (last_row_identity cp j).symm
    rw [e, norm_smul, Real.norm_eq_abs]
  have b := (rowNorm_le (1 - H) t).trans ((norm_sub_le _ _).trans (add_le_add (norm_one.le) h))
  rw [← r] at b
  have pp := abs_pos.mpr (cp k k.lt_succ_self).1
  change rowNorm M⁻¹ t / (1 + ‖M‖) ≤ psi A (k + 1)
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ pp
  have f : 1 + ‖J‖ ≤ psi A (k + 1) * |pivot A k| := psi_at cp _ k.lt_succ_self
  apply b.trans
  nlinarith only [f, mul_le_mul_of_nonneg_left f (norm_nonneg M), norm_nonneg J, norm_nonneg M]

end LastRow

/-! Proposition 3, the initial matrix (I+tJ)/(1+t). -/

def seed (t : ℝ) : Mat := fun i j => ((if i = j then 1 else 0) + t) / (1 + t)

private def tailWeight (t : ℝ) (k : ℕ) := t / (1 + k * t)

theorem seed_stage {t : ℝ} (ht : 0 ≤ t) (k i j : ℕ) (hi : k ≤ i) (hj : k ≤ j) :
    stage (seed t) k i j = ((if i = j then 1 else 0) + tailWeight t k) / (1 + t) := by
  induction k generalizing i j with
  | zero => simp [stage, seed, tailWeight]
  | succ k ih =>
    simp only [stage, update, ih i j (by omega) (by omega), ih i k (by omega) le_rfl,
      ih k j le_rfl (by omega), ih k k le_rfl le_rfl,
      if_neg (show i ≠ k by omega), if_neg (show k ≠ j by omega), if_pos rfl, zero_add]
    have wpos : 0 ≤ tailWeight t k := by dsimp [tailWeight]; positivity
    have hp : 1 + tailWeight t k ≠ 0 := by linarith
    have a : 1 + t ≠ 0 := by positivity
    have recW : tailWeight t (k + 1) = tailWeight t k / (1 + tailWeight t k) := by
      unfold tailWeight; push_cast
      have h₁ : 0 < 1 + (k : ℝ) * t := by positivity
      have h₂ : 0 < 1 + (k : ℝ) * t + t := by positivity
      field_simp
      ring_nf
      simp
    rw [recW]
    split_ifs <;> field_simp <;> ring

theorem seed_pivots {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    pivot (seed t) k = (1 + tailWeight t k) / (1 + t) := by
  simp [pivot, seed_stage ht k k k le_rfl le_rfl]

theorem seed_cp {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : CP (seed t) n := by
  intro k _
  have hw : 0 ≤ tailWeight t k := by unfold tailWeight; positivity
  rw [seed_pivots ht]
  refine ⟨by positivity, ?_⟩
  intro i hi _ j hj _
  rw [seed_stage ht k i j hi hj, abs_of_pos (by positivity : 0 < (1 + tailWeight t k) / (1 + t))]
  split_ifs <;> rw [abs_of_nonneg (by positivity)]
  gcongr
  norm_num

/-! Proposition 3, the spectral estimates for the actual starting matrix. -/

section SeedNorm

open Matrix
open scoped Matrix.L2OpNorm

theorem seed_norm {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : 0 < n) :
    ‖leading (seed t) n‖ = (1 + n * t) / (1 + t) := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let J : Matrix (Fin n) (Fin n) ℝ := fun _ _ => 1
  let Q := leading (seed t) n
  have eq : Q = (1 + t)⁻¹ • ((1 : Matrix (Fin n) (Fin n) ℝ) + t • J) := by
    ext i j; simp [Q, leading, seed, J, Matrix.one_apply, div_eq_inv_mul, Fin.val_inj]
  have normJ : ‖J‖ ≤ n := by
    simpa using opNorm_of_entries J (by norm_num : (0 : ℝ) ≤ 1) (by simp [J])
  have pos : 0 < 1 + t := by positivity
  change ‖Q‖ = _
  apply le_antisymm
  · rw [eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr pos)]
    rw [div_eq_inv_mul]; apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr pos.le)
    apply (norm_add_le ..).trans; rw [norm_one, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    linarith [mul_le_mul_of_nonneg_left normJ ht]
  · let v := euclid (fun _ : Fin n => 1)
    let a := (1 + (n : ℝ) * t) / (1 + t)
    have av : 0 ≤ a := by dsimp [a]; positivity
    have ev : euclid (Q *ᵥ v) = a • v := by
      ext i
      change (∑ j : Fin n, Q i j * (1 : ℝ)) = a * (1 : ℝ)
      simp [a, Q, leading, seed, add_div, Finite, Finset.sum_add_distrib,
        ite_div, Finset.sum_div, nsmul_eq_mul, Fin.val_inj]
      ring
    have h := Q.l2_opNorm_mulVec v
    change ‖euclid (Q *ᵥ v)‖ ≤ ‖Q‖ * ‖v‖ at h
    rw [ev, norm_smul, Real.norm_eq_abs, abs_of_nonneg av] at h
    have nv : 0 < ‖v‖ := by
      apply norm_pos_iff.mpr
      intro z; have e := congrArg (fun w : EuclideanSpace ℝ (Fin n) => w ⟨0, hn⟩) z
      norm_num [v, euclid] at e
    exact (mul_le_mul_iff_of_pos_right nv).mp h

open scoped RealInnerProductSpace

/-- Every leading square of the seed dominates I/(1+t) as a quadratic form. -/
theorem seed_coercive {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (x : SU.Vec k) :
    ‖x‖ ^ 2 / (1 + t) ≤ ⟪x, toEuclideanLin (leading (seed t) k) x⟫ := by
  let s := ∑ i, x i
  have h (i : Fin k) : toEuclideanLin (leading (seed t) k) x i =
      (x i + t * s) / (1 + t) := by
    change ∑ j : Fin k, seed t i j * x j = _
    simp only [seed, Fin.val_inj, div_mul_eq_mul_div, ← Finset.sum_div, add_mul, ite_mul,
      one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      ← Finset.mul_sum, s]
  have e : ⟪x, toEuclideanLin (leading (seed t) k) x⟫ = (‖x‖ ^ 2 + t * s ^ 2) / (1 + t) := by
    rw [SU.inner_vec, SU.norm_sq_vec]
    simp only [h, ← mul_div_assoc, ← Finset.sum_div, mul_add, Finset.sum_add_distrib,
      ← Finset.sum_mul, sq, s]
    ring
  rw [e]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem seed_lower {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) {k : ℕ} (x : SU.Vec k) :
    1 / 2 * ‖x‖ ^ 2 ≤ ⟪x, toEuclideanLin (leading (seed t) k) x⟫ := by
  calc
    1 / 2 * ‖x‖ ^ 2 = ‖x‖ ^ 2 / 2 := by ring
    _ ≤ ‖x‖ ^ 2 / (1 + t) := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    _ ≤ _ := seed_coercive ht x

theorem seed_inverse_bound {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (k : ℕ) :
    ‖(leading (seed t) k)⁻¹‖ ≤ 2 := by
  let M := leading (seed t) k
  have u := (Matrix.isUnit_iff_isUnit_det _).mp
    (leading_unit (seed t) (k := k) (fun i hi => (seed_cp ht k i hi).1))
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  let y := toEuclideanLin M⁻¹ x
  change ‖y‖ ≤ 2 * ‖x‖
  have eq : toEuclideanLin M y = x := by
    rw [show y = toEuclideanLin M⁻¹ x from rfl, ← SU.toLin_mul, Matrix.mul_nonsing_inv _ u]
    exact SU.act_one x
  have b : 1 / 2 * ‖y‖ ^ 2 ≤ ⟪y, toEuclideanLin M y⟫ := seed_lower ht hu _
  rw [eq] at b
  have a := b.trans ((le_abs_self _).trans (abs_real_inner_le_norm y x))
  nlinarith [norm_nonneg x, norm_nonneg y]

theorem seed_min {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (k : ℕ) :
    1 / 2 ≤ |pivot (seed t) k| := by
  have cp := seed_cp ht (k + 1)
  have h := (reciprocal_pivot_le_inverse cp).trans (seed_inverse_bound ht hu (k + 1))
  rw [div_le_iff₀ (abs_pos.mpr (cp k k.lt_succ_self).1)] at h
  linarith only [h]

theorem chi_le_norm_psi {A : Mat} {n : ℕ} (hn : 0 < n) (cp : CP A n) :
    chi A n ≤ ‖leading A n‖ * psi A n := by
  apply chi_le hn cp
  intro k hk
  calc
    _ ≤ ‖(leading A k)⁻¹‖ * ‖leading A n‖ := interpolation_bound _ hk.le
    _ ≤ psi A n * |pivot A k| * ‖leading A n‖ :=
      mul_le_mul_of_nonneg_right (inverse_le_psi cp hk) (norm_nonneg _)
    _ = _ := by ring

theorem seed_bounds {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) {n : ℕ} (hn : 0 < n) :
    psi (seed t) n ≤ 6 ∧ chi (seed t) n ≤ 6 * ‖leading (seed t) n‖ := by
  have cp := seed_cp ht n
  have b : psi (seed t) n ≤ 6 := by
    apply psi_le hn cp
    intro k _
    linarith only [seed_inverse_bound ht hu k, seed_min ht hu k]
  refine ⟨b, (chi_le_norm_psi hn cp).trans ?_⟩
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right b (norm_nonneg _)

/-- Starting value t for which the spectral norm is exactly α. -/
theorem seed_choice {n : ℕ} (p : SU.Parameters n) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ‖leading (seed t) n‖ = alpha n := by
  have l := p.alphaLarge
  have u := p.alphaUpper
  let t := (alpha n - 1) / (n - alpha n)
  have d : 0 < (n : ℝ) - alpha n := by linarith
  have ht : 0 < t := div_pos (by linarith) d
  have hu : t < 1 := (div_lt_one d).mpr (by linarith)
  refine ⟨t, ht, hu, ?_⟩
  rw [seed_norm ht.le p.positive, div_eq_iff (by positivity)]
  unfold t
  field_simp
  ring

end SeedNorm

end HadamardQuasipoly
