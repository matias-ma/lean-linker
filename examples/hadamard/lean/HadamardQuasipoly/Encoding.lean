import HadamardQuasipoly.Encoding.Bounds
import HadamardQuasipoly.Encoding.Rounding

/-!
# Proposition 2. The enlarged sign border
-/

noncomputable section

namespace HadamardQuasipoly

/-! The enlarged sign border in Proposition 2. -/

section Border

/-- The three-by-three block matrix after removal of the first pivot and the factor -2. -/
def enlarged (D : Mat) (r : ℕ) : Mat := fun i j =>
  if i < 2 * r then
    if j < 2 * r then (if i = j then 1 else 0)
    else if i < r ∧ i = j - 2 * r then 1 else 0
  else if j < 2 * r then (if r + (i - 2 * r) = j then 1 else 0)
    else D (i - 2 * r) (j - 2 * r)

def signMatrix (D : Mat) (r : ℕ) : Mat := signBorder (enlarged D r)

namespace Border
variable {D : Mat} {r : ℕ}

theorem enlarged_binary (hd : ∀ i j, Binary (D i j)) (r i j : ℕ) :
    Binary (enlarged D r i j) := by
  unfold enlarged
  split_ifs <;> first | exact hd .. | exact Or.inl rfl | exact Or.inr rfl

/-- In the first block the column below the pivot is zero. In the second block
the row to its right is zero. Neither kind of pivot changes the trailing array. -/
theorem fixed (D : Mat) {r k i j : ℕ} (hk : k ≤ 2 * r) (hi : k ≤ i) (hj : k ≤ j) :
    stage (enlarged D r) k i j = enlarged D r i j := by
  induction k generalizing i j with
  | zero => rfl
  | succ k ih =>
    have prev := ih (i := i) (j := j) (by omega) (by omega) (by omega)
    rw [stage, update, prev]
    have z : stage (enlarged D r) k i k = 0 ∨ stage (enlarged D r) k k j = 0 := by
      by_cases h : k < r
      · left
        have old := ih (i := i) (j := k) (by omega) (by omega) le_rfl
        rw [old]
        unfold enlarged
        split_ifs <;> first | rfl | omega
      · right
        have old := ih (i := k) (j := j) (by omega) le_rfl (by omega)
        rw [old]
        unfold enlarged
        split_ifs <;> first | rfl | omega
    rcases z with z | z <;> simp [z]

theorem head_pivot (D : Mat) {k : ℕ} (hk : k < 2 * r) : pivot (enlarged D r) k = 1 := by
  rw [pivot, fixed D hk.le le_rfl le_rfl]
  simp [enlarged, hk]

theorem head_complete (hd : ∀ i j, Binary (D i j)) (r : ℕ) :
    PrefixCP (enlarged D r) (2 * r) (2 * r + r) := by
  intro k hk
  rw [head_pivot D hk]
  refine ⟨one_ne_zero, ?_⟩
  intro i hi _ j hj _
  rw [fixed D hk.le hi hj, abs_one]
  exact (enlarged_binary hd r i j).abs_le

theorem enlarged_tail (D : Mat) (r : ℕ) : tail (enlarged D r) (2 * r) = D := by
  funext i j
  rw [tail, fixed D le_rfl (by omega) (by omega)]
  simp [enlarged]

theorem complete (hd : ∀ i j, Binary (D i j)) (cp : CP D r) :
    CP (signMatrix D r) (3 * r + 1) := by
  have h : CP (enlarged D r) (2 * r + r) := cp_of_tail (head_complete hd r) cp
    (s := 1) one_ne_zero (by simp [enlarged_tail])
  rw [show 3 * r = 2 * r + r by omega]
  exact sign_cp _ h (fun i _ j _ => enlarged_binary hd r i j)

theorem signs (hd : ∀ i j, Binary (D i j)) (r : ℕ) : SignMatrix (signMatrix D r) (3 * r + 1) := by
  intro i hi j hj
  exact (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp
    (signBorder_sign _ _ (fun x _ y _ => enlarged_binary hd r x y) i j hi hj)

theorem sign_pivot_early (D : Mat) {k : ℕ} (hk : k < 2 * r) :
    pivot (signMatrix D r) (k + 1) = -2 := by
  unfold signMatrix pivot
  rw [sign_stages]
  change -2 * pivot (enlarged D r) k = _
  rw [head_pivot D hk, mul_one]

theorem sign_tail (D : Mat) (r i j : ℕ) :
    tail (signMatrix D r) (2 * r + 1) i j = -2 * D i j := by
  rw [tail, signMatrix, show 2 * r + 1 + i = 2 * r + i + 1 by omega,
    show 2 * r + 1 + j = 2 * r + j + 1 by omega,
    sign_stages]
  change -2 * tail (enlarged D r) (2 * r) i j = _
  rw [enlarged_tail]

theorem sign_pivot (D : Mat) (r k : ℕ) :
    pivot (signMatrix D r) (2 * r + 1 + k) = -2 * pivot D k := by
  rw [← pivot_tail]
  have e : tail (signMatrix D r) (2 * r + 1) = fun i j => -2 * D i j :=
    funext fun i => funext (sign_tail D r i)
  rw [e]
  exact scaled_block_stages _ _ (m := k + 1) (by norm_num : (-2 : ℝ) ≠ 0) (by intros; rfl)
    (by omega : k ≤ k + 1) k (by omega) k (by omega)

end Border

end Border

end HadamardQuasipoly

namespace HadamardQuasipoly.Border

/-! Leading inverse estimates for the enlarged sign border. -/

section BorderNorm

open Matrix Finset Real
open scoped Matrix.L2OpNorm

variable {D : Mat} {r k : ℕ}

private theorem neg_two (B : Matrix (Fin k) (Fin k) ℝ) (u : IsUnit B) :
    IsUnit ((-2 : ℝ) • B) ∧ ‖((-2 : ℝ) • B)⁻¹‖ = ‖B⁻¹‖ / 2 := by
  have e : ((-1 / 2 : ℝ) • B⁻¹) * ((-2 : ℝ) • B) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp u),
      smul_smul, show (-1 / 2 : ℝ) * (-2) = 1 by norm_num, one_smul]
  refine ⟨Matrix.isUnit_of_left_inverse e, ?_⟩
  rw [Matrix.inv_eq_left_inv e, norm_smul, Real.norm_eq_abs]
  norm_num [abs_div]
  ring

private theorem one_block (D : Mat) (r : ℕ) : leading (signMatrix D r) 1 = 1 := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [leading, signMatrix, signBorder]

theorem early_norm (D : Mat) {k : ℕ} (hk : k ≤ 2 * r) :
    ‖(leading (signMatrix D r) (k + 1))⁻¹‖ ≤ 1 + 2 * k := by
  let T := signMatrix D r
  by_cases z : k = 0
  · subst k
    rw [Nat.zero_add, one_block]
    simp
  letI : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero z⟩⟩
  have h : leading (tail T 1) k = (-2 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
    ext i j
    change stage T (0 + 1) (1 + i) (1 + j) = _
    rw [Nat.add_comm 1 i.val, Nat.add_comm 1 j.val]
    unfold T signMatrix
    rw [sign_stages]
    simp [stage, enlarged, i.isLt.trans_le hk, j.isLt.trans_le hk, Matrix.one_apply, Fin.ext_iff]
  have inv : IsUnit (leading (tail T 1) k) ∧ ‖(leading (tail T 1) k)⁻¹‖ = 1 / 2 := by
    rw [h]
    simpa using neg_two (1 : Matrix (Fin k) (Fin k) ℝ) isUnit_one
  have nz : ∀ t < 1, pivot T t ≠ 0 := by
    intro t ht
    rw [show t = 0 by omega]
    exact one_ne_zero
  have left : ‖rightBorder T 1 k‖ ≤ √(k : ℝ) := by
    apply norm_le_of_squares _ (by positivity)
    rw [sq_sqrt (by positivity)]
    simp [rightBorder, T, signMatrix, signBorder]
  have right : ‖lowerBorder T 1 k‖ ≤ √(k : ℝ) := by
    apply norm_le_of_squares _ (by positivity)
    rw [sq_sqrt (by positivity)]
    simp [lowerBorder, T, signMatrix, signBorder]
  have a := sharp_prefix_inverse T 1 k (Nat.pos_of_ne_zero z) nz inv.1
  dsimp only at a
  have u : (leading T 1)⁻¹ = 1 := by rw [one_block]; simp
  rw [u, Matrix.one_mul, Matrix.mul_one, norm_one, inv.2, Nat.add_comm 1] at a
  apply a.trans
  calc
    _ ≤ 1 + √(1 + (√(k : ℝ)) ^ 2) * (1 / 2) * √(1 + (√(k : ℝ)) ^ 2) := by gcongr
    _ ≤ 1 + 2 * (k : ℝ) := by
      rw [sq_sqrt (by positivity)]
      have K : 1 ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero z
      nlinarith [Real.sq_sqrt (show 0 ≤ 1 + (k : ℝ) by positivity)]

/-- The matrix of distinct coordinate columns. -/
def pick {c k : ℕ} (f : Fin k → Fin c) : Matrix (Fin c) (Fin k) ℝ :=
  fun i j => if i = f j then 1 else 0

theorem pick_norm {c k : ℕ} (f : Fin k → Fin c) (hf : Function.Injective f) (hk : 0 < k) :
    ‖pick f‖ = 1 := by
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have e : (pick f)ᴴ * pick f = 1 := by
    ext i j
    simp [Matrix.mul_apply, pick, ite_mul, Matrix.one_apply, hf.eq_iff, eq_comm]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, e, norm_one, one_pow]

theorem copy_column (D : Mat) {j : ℕ} (hj : j < r) (i : ℕ) (hi : i < 2 * r + 1) :
    signMatrix D r i (2 * r + 1 + j) = signMatrix D r i (j + 1) := by
  cases i with
  | zero => simp [signMatrix, signBorder]
  | succ i =>
    rw [show 2 * r + 1 + j = (2 * r + j) + 1 by omega]
    simp only [signMatrix, signBorder, enlarged]
    split_ifs <;> first | rfl | omega

theorem copy_row (D : Mat) {i : ℕ} (hi : i < r) (j : ℕ) (hj : j < 2 * r + 1) :
    signMatrix D r (2 * r + 1 + i) j = signMatrix D r (r + i + 1) j := by
  cases j with
  | zero => simp [signMatrix, signBorder]
  | succ j =>
    rw [show 2 * r + 1 + i = (2 * r + i) + 1 by omega]
    simp only [signMatrix, signBorder, enlarged]
    split_ifs <;> first | rfl | omega

/-- The two interpolation matrices are restrictions of the identity to the
positions in the first and second blocks, respectively. -/
private theorem copies (hk : 0 < k) (hkr : k ≤ r)
    (u : IsUnit (leading (signMatrix D r) (2 * r + 1))) :
    let T := signMatrix D r
    let c := 2 * r + 1
    let G := leading T c
    ‖G⁻¹ * rightBorder T c k‖ = 1 ∧ ‖lowerBorder T c k * G⁻¹‖ = 1 := by
  intro T c G
  let f : Fin k → Fin c := fun j => ⟨j.val + 1, by unfold c; omega⟩
  let g : Fin k → Fin c := fun i => ⟨r + i.val + 1, by unfold c; omega⟩
  have hf : Function.Injective f := by
    intro i j h; apply Fin.ext; simpa [f] using congrArg Fin.val h
  have hg : Function.Injective g := by
    intro i j h; apply Fin.ext; simpa [g] using congrArg Fin.val h
  have X : rightBorder T c k = G * pick f := by
    ext i j
    simp only [Matrix.mul_apply, pick, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
    exact copy_column D (j.isLt.trans_le hkr) i i.isLt
  have Y : lowerBorder T c k = (pick g)ᴴ * G := by
    ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, star_trivial, pick, ite_mul, one_mul, zero_mul,
      sum_ite_eq', mem_univ, if_true]
    exact copy_row D (i.isLt.trans_le hkr) j j.isLt
  have unit : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det _).mp u
  rw [X, Y, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ unit, Matrix.one_mul,
    Matrix.mul_assoc, Matrix.mul_nonsing_inv _ unit, Matrix.mul_one,
    Matrix.l2_opNorm_conjTranspose, pick_norm f hf hk, pick_norm g hg hk]
  exact ⟨rfl, rfl⟩

theorem late_norm (hd : ∀ i j, Binary (D i j)) (cp : CP D r) (hk : k < r) :
    ‖(leading (signMatrix D r) (2 * r + 1 + k))⁻¹‖ ≤
      ‖(leading (signMatrix D r) (2 * r + 1))⁻¹‖ + ‖(leading D k)⁻¹‖ := by
  by_cases h : k = 0
  · subst k; rw [Nat.add_zero, empty_inverse_norm, add_zero]
  have pos := Nat.pos_of_ne_zero h
  let T := signMatrix D r
  let c := 2 * r + 1
  have hp : ∀ t < c, pivot T t ≠ 0 := fun t ht =>
    (complete hd cp t (by unfold c at ht; omega)).1
  have e : leading (tail T c) k = (-2 : ℝ) • leading D k := by
    ext i j
    exact sign_tail D r i j
  have u := leading_unit D (k := k) (fun i hi => (cp i (hi.trans hk)).1)
  obtain ⟨v, q⟩ := neg_two _ u
  have b := sharp_prefix_inverse T c k pos hp (by rw [e]; exact v)
  obtain ⟨left, right⟩ := copies pos hk.le (leading_unit T hp)
  dsimp only at b
  rw [left, right, e, q, one_pow, show (1 : ℝ) + 1 = 2 by norm_num] at b
  apply b.trans
  apply le_of_eq
  have z := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith only [congrArg (fun x => x * ‖(leading D k)⁻¹‖) z]

end BorderNorm

end HadamardQuasipoly.Border

namespace HadamardQuasipoly

/-! Growth and the prefix ratios of the enlarged sign matrix. -/

section SignBounds

open scoped Matrix.L2OpNorm

namespace Expansion
variable {C : Mat} {n l : ℕ} (d : Expansion C n l)

def encoded := signMatrix d.binaryMatrix (3 * (l * n) + n)

theorem encoded_growth (hl : 0 < l) (first : C 0 0 = 1) :
    2 * growth C n ≤ growth d.encoded (3 * (3 * (l * n) + n) + 1) := by
  let r := 3 * (l * n) + n
  have f : |d.encoded 0 0| = 1 := by simp [encoded, signMatrix, signBorder]
  rw [mul_comm]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp
  apply growth_le_of_pivots (by rw [first, abs_one]) (by
    have := one_le_growth (show 0 < 3 * (3 * (l * n) + n) + 1 by omega) f
    linarith)
  intro k hk
  have e := pivot_le_growth f (2 * r + 1 + (3 * (l * n) + k))
    (show 2 * r + 1 + (3 * (l * n) + k) < 3 * (3 * (l * n) + n) + 1 by unfold r; omega)
  unfold encoded at e ⊢
  unfold r at e
  rw [Border.sign_pivot, d.binary_pivot hl k hk, abs_mul, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at e
  linarith

private theorem head_ratio (D : Mat) {r k : ℕ} (hk : k < 2 * r + 1) :
    1 + ‖(leading (signMatrix D r) k)⁻¹‖ ≤ (2 + 4 * r) * |pivot (signMatrix D r) k| := by
  cases k with
  | zero =>
    rw [empty_inverse_norm, show pivot (signMatrix D r) 0 = 1 by rfl, abs_one]
    linarith [Nat.cast_nonneg r (α := ℝ)]
  | succ k =>
    have h : k < 2 * r := by omega
    have u : (k : ℝ) ≤ 2 * r := by exact_mod_cast h.le
    rw [Border.sign_pivot_early D h, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [Border.early_norm D h.le, Nat.cast_nonneg r (α := ℝ)]

theorem encoded_psi (hn : 0 < n) (hl : 0 < l) (cp : CP C n) (first : C 0 0 = 1) :
    psi d.encoded (3 * (3 * (l * n) + n) + 1) ≤ 18 * n * l * psi C n := by
  let D := d.binaryMatrix
  let r := 3 * (l * n) + n
  have cpD : CP D r := d.binary_cp hl cp
  have hd : ∀ i j, Binary (D i j) := d.binary_entries
  have hψ := one_le_psi hn cp (by rw [first, abs_one])
  have N : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have L : 1 ≤ (l : ℝ) := by exact_mod_cast hl
  have nl : (n : ℝ) ≤ n * l := le_mul_of_one_le_right (by positivity) L
  have cost : 2 + 4 * (r : ℝ) ≤ 18 * n * l := by
    unfold r; push_cast; nlinarith only [N, nl]
  apply psi_le (by omega) (Border.complete hd cpD)
  intro k hk
  by_cases h : k < 2 * r + 1
  · apply (head_ratio D h).trans
    exact mul_le_mul_of_nonneg_right (cost.trans (le_mul_of_one_le_right (by positivity) hψ))
      (abs_nonneg _)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  have hj : j < r := by unfold r at *; omega
  rw [Border.sign_pivot, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have a := Border.late_norm hd cpD hj
  have b := Border.early_norm D (r := r) le_rfl
  have c := psi_at cpD j hj
  have e := mul_le_mul_of_nonneg_right (d.binary_psi hn hl cp first) (abs_nonneg (pivot D j))
  have reci : 1 ≤ psi C n * |pivot D j| := d.reciprocal_binary hn hl cp first j hj
  have f := mul_le_mul_of_nonneg_left reci (by positivity : (0 : ℝ) ≤ 18 * n * l)
  have g := mul_le_mul_of_nonneg_left reci (by positivity : (0 : ℝ) ≤ 5 * n * l)
  push_cast at b
  change 1 + ‖(leading (signMatrix D r) (2 * r + 1 + j))⁻¹‖ ≤ 18 * n * l * psi C n * (2 * |pivot D j|)
  change psi D r * |pivot D j| ≤ _ at e
  dsimp only [D, r] at a b c e cost f g ⊢
  nlinarith only [a, b, c, e, cost, f, g, N, nl]

end Expansion

end SignBounds

/-! Proposition 2. Encoding a real CP matrix in a CP sign matrix. -/

section Sign

open Real Filter

def signOrder (n : ℕ) := 3 * (3 * bits n + 1) * n + 1

theorem signOrder_pos (n : ℕ) : 0 < signOrder n := by unfold signOrder; omega

/-- The precision ℓ = ⌈(log₂ n)²⌉ tends to infinity. -/
theorem bits_tendsto : Tendsto (fun n : ℕ => (bits n : ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro K
  have t := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually_ge_atTop (max K 1)] with n h
  have a : max K 1 ≤ log (n : ℝ) / log 2 := by
    apply (le_div_iff₀ (by linarith [log_two_gt_d9] : 0 < log 2)).mpr
    exact (mul_le_of_le_one_right (by positivity) (by linarith [log_two_lt_d9])).trans h
  have b := (le_max_right K 1).trans a
  exact ((le_max_left K 1).trans a).trans
    ((show log n / log 2 ≤ (log n / log 2) ^ 2 by nlinarith).trans (Nat.le_ceil _))

/-- The uniform bound 18 n ℓ ψ(C) ≤ 144 n² ℓ is o(m²), since m ≥ ℓ n. -/
theorem encoding_littleO :
    (fun n : ℕ => 144 * (n : ℝ) ^ 2 * bits n) =o[atTop] (fun n => (signOrder n : ℝ) ^ 2) := by
  apply Asymptotics.isLittleO_iff.mpr
  intro c hc
  filter_upwards [bits_tendsto.eventually_ge_atTop (144 / c)] with n h
  have a : 144 ≤ (bits n : ℝ) * c := (div_le_iff₀ hc).mp h
  have b : (bits n : ℝ) * n ≤ signOrder n := by
    have bound : bits n * n ≤ signOrder n :=
      (Nat.mul_le_mul_right n (show bits n ≤ 3 * (3 * bits n + 1) by omega)).trans
        (Nat.le_succ _)
    exact_mod_cast bound
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc
    144 * (n : ℝ) ^ 2 * bits n ≤ ((bits n : ℝ) * c) * n ^ 2 * bits n := by gcongr
    _ = c * ((bits n : ℝ) * n) ^ 2 := by ring
    _ ≤ c * (signOrder n : ℝ) ^ 2 := by gcongr

/-- Proposition 2 (prop:sign), with m = 3(3ℓ+1)n + 1. -/
theorem sign_encoding : ∀ᶠ n : ℕ in atTop, ∀ A : Mat,
    CP A n → |A 0 0| = 1 → psi A n ≤ n →
    ∃ T, CP T (signOrder n) ∧ SignMatrix T (signOrder n) ∧
      growth A n ≤ growth T (signOrder n) ∧ psi T (signOrder n) ≤ (signOrder n : ℝ) ^ 2 := by
  filter_upwards [rounding, eventually_gt_atTop 0, bits_tendsto.eventually_gt_atTop 0,
    encoding_littleO.bound zero_lt_one] with n round_n hn hl budget
  intro A cp first hpsi
  have pos : 0 < bits n := by exact_mod_cast (show 0 < (bits n : ℝ) from hl)
  obtain ⟨C, ccp, grid, c0, _, _, gain, psiC, cost⟩ := round_n A cp first hpsi
  obtain ⟨d⟩ := binary_expansion (C := C) (n := n) (l := bits n) grid
  obtain ⟨hd, cpD, _, _⟩ := binary d hn pos ccp c0
  have order : signOrder n = 3 * (3 * (bits n * n) + n) + 1 := by unfold signOrder; ring
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at budget
  have bound : 18 * n * (bits n : ℝ) * psi C n ≤ (signOrder n : ℝ) ^ 2 := by
    apply (mul_le_mul_of_nonneg_left (psiC.trans cost) (by positivity : (0 : ℝ) ≤ 18 * n * bits n)).trans
    exact (le_of_eq (by ring)).trans budget
  have final := (d.encoded_psi hn pos ccp c0).trans bound
  rw [order] at final ⊢
  refine ⟨d.encoded, Border.complete hd cpD, Border.signs hd _, ?_, final⟩
  linarith only [gain, d.encoded_growth pos c0]

end Sign

end HadamardQuasipoly
