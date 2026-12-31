import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import HadamardQuasipoly.Encoding.Stability
import HadamardQuasipoly.Transfer.Sylvester
import HadamardQuasipoly.Wilkinson

/-!
# Lemma 3. Breaking ties and rounding to the dyadic grid
-/

noncomputable section

namespace HadamardQuasipoly

/-! Negating just the first column preserves all pivot magnitudes and leading inverse norms. -/

section Positive

open scoped Matrix.L2OpNorm
open Matrix

theorem first_column {A : Mat} {n : ℕ} (cp : CP A n) (first : |A 0 0| = 1) :
    ∃ P, CP P n ∧ P 0 0 = 1 ∧ (∀ k, |pivot P k| = |pivot A k|) ∧
      ∀ k, ‖(leading P k)⁻¹‖ = ‖(leading A k)⁻¹‖ := by
  have sg : IsSign (A 0 0) := (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp first
  let v (k : ℕ) : ℝ := if k = 0 then A 0 0 else 1
  have vsg (k : ℕ) : IsSign (v k) := by dsimp [v]; split; exact sg; exact Or.inl rfl
  let P := signScale A (fun _ => 1) v
  have e (k i j : ℕ) : |stage P k i j| = |stage A k i j| :=
    stage_signScale_abs A _ v (fun _ => Or.inl rfl) vsg k i j
  have ap (k : ℕ) : |pivot P k| = |pivot A k| := e k k k
  refine ⟨P, ?_, by simp [P, signScale, v, sg.sq_eq], ap, ?_⟩
  · intro k hk
    refine ⟨abs_pos.mp (by rw [ap]; exact abs_pos.mpr (cp k hk).1), ?_⟩
    intro i hi hin j hj hjn
    rw [e, ap]
    exact (cp k hk).2 i hi hin j hj hjn
  · intro k
    let D := diagonal (fun j : Fin k => v j)
    have self : D * D = 1 := by
      ext i j
      simp only [D, diagonal_mul_diagonal, diagonal_apply, one_apply]
      split_ifs <;> simp_all [IsSign.sq_eq (vsg _)]
    have H : D.conjTranspose = D := by ext i j; by_cases eq : i = j <;> simp [D, diagonal_apply, eq, eq_comm]
    have mat : leading P k = leading A k * D := by ext i j; simp [P, signScale, leading, D]
    rw [mat, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv self]
    have sq := Matrix.l2_opNorm_conjTranspose_mul_self (D * (leading A k)⁻¹)
    rw [Matrix.conjTranspose_mul, H, Matrix.mul_assoc, ← Matrix.mul_assoc D, self, Matrix.one_mul,
      Matrix.l2_opNorm_conjTranspose_mul_self] at sq
    have eq : ‖D * (leading A k)⁻¹‖ = ‖(leading A k)⁻¹‖ := by
      nlinarith [norm_nonneg (D * (leading A k)⁻¹), norm_nonneg (leading A k)⁻¹]
    exact eq

end Positive

/-! Lemma 3. Explicit linear weights for the diagonal tie breaking in
Shah and Urschel, Remark 7.13. Indices begin at zero. -/

section Normalize

open Matrix
open scoped Matrix.L2OpNorm

def pivotWeight (n i : ℕ) : ℝ := 1 - i / (8 * (n : ℝ))

def normalized (A : Mat) (n : ℕ) : Mat := diagonalScale (pivotWeight n) A

private theorem weight_lower {n i : ℕ} (hi : i < n) : 7 / 8 < pivotWeight n i := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hi)
  have lt : (i : ℝ) < n := by exact_mod_cast hi
  unfold pivotWeight
  have q : (i : ℝ) / (8 * n) < 1 / 8 := (div_lt_iff₀ (by positivity)).2 (by linarith)
  linarith

theorem normalized_bounds (A : Mat) {n : ℕ} (hn : 0 < n) (cp : CP A n)
    (unit : A 0 0 = 1) :
    let B := normalized A n
    CP B n ∧ B 0 0 = 1 ∧
    (∀ k < n, 3 / 4 * |pivot A k| ≤ |pivot B k|) ∧
    (∀ k < n, ∀ i, k ≤ i → i < n → ∀ j, k ≤ j → j < n → (i, j) ≠ (k, k) →
      |stage B k i j| + 7 / (64 * (n : ℝ)) * |pivot A k| ≤ |pivot B k|) ∧
    (∀ i < n, ∀ j < n, (i, j) ≠ (0, 0) → |B i j| ≤ 1 - 1 / (8 * (n : ℝ))) := by
  intro B
  let d := pivotWeight n
  have N : 0 < (n : ℝ) := by exact_mod_cast hn
  have dl {i : ℕ} (hi : i < n) : 7 / 8 < d i := weight_lower hi
  have dp {i : ℕ} (hi : i < n) : 0 < d i := by linarith [dl hi]
  have st {k : ℕ} (hk : k < n) (i j : ℕ) :
      stage B k i j = (d i * d j) * stage A k i j :=
    diagonalScale_stage d A (fun _ ht => (dp (ht.trans hk)).ne') i j
  have piv {k : ℕ} (hk : k < n) : pivot B k = (d k * d k) * pivot A k := st hk k k
  have mag {k : ℕ} (hk : k < n) : |pivot B k| = (d k * d k) * |pivot A k| := by
    rw [piv hk, abs_mul, abs_of_pos (mul_pos (dp hk) (dp hk))]
  have mono {k i : ℕ} (hi : k ≤ i) : d i ≤ d k := by
    dsimp [d, pivotWeight]; gcongr
  have step {k i : ℕ} (hi : k < i) : d i ≤ d k - 1 / (8 * (n : ℝ)) := by
    have le : (k : ℝ) + 1 ≤ i := by exact_mod_cast hi
    have q : (k : ℝ) / (8 * n) + 1 / (8 * n) ≤ (i : ℝ) / (8 * n) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right le (by positivity)
    dsimp [d, pivotWeight]; linarith
  have bound {k i j : ℕ} (hk : k < n) (hi : k ≤ i) (hin : i < n)
      (hj : k ≤ j) (hjn : j < n) :
      |stage B k i j| ≤ (d i * d j) * |pivot A k| := by
    rw [st hk, abs_mul, abs_of_pos (mul_pos (dp hin) (dp hjn))]
    apply mul_le_mul_of_nonneg_left _ (mul_pos (dp hin) (dp hjn)).le
    exact (cp k hk).2 i hi hin j hj hjn
  refine ⟨?_, by simp [B, normalized, diagonalScale, pivotWeight, unit], ?_, ?_, ?_⟩
  · intro k hk
    refine ⟨by rw [piv hk]; exact mul_ne_zero (mul_pos (dp hk) (dp hk)).ne' (cp k hk).1, ?_⟩
    rw [mag hk]
    intro i hi hin j hj hjn
    exact (bound hk hi hin hj hjn).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul (mono hi) (mono hj) (dp hjn).le (dp hk).le)
        (abs_nonneg (pivot A k)))
  · intro k hk
    rw [mag hk]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg (pivot A k))
    nlinarith [dl hk, sq_nonneg (d k - 7 / 8)]
  · intro k hk i hi hin j hj hjn ne
    have strict : k < i ∨ k < j := by
      by_cases h : k < i
      · exact Or.inl h
      · right; by_contra h'; exact ne (by rw [show i = k by omega, show j = k by omega])
    have loss : d i * d j ≤ (d k - 1 / (8 * (n : ℝ))) * d k := by
      rcases strict with h | h
      · exact mul_le_mul (step h) (mono hj) (dp hjn).le ((dp hin).le.trans (step h))
      · rw [mul_comm (d i)]
        exact mul_le_mul (step h) (mono hi) (dp hin).le ((dp hjn).le.trans (step h))
    have gap : 7 / (64 * (n : ℝ)) ≤ d k * (1 / (8 * (n : ℝ))) := by
      calc 7 / (64 * (n : ℝ)) = (7 / 8) * (1 / (8 * (n : ℝ))) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right (dl hk).le (by positivity)
    rw [mag hk]
    nlinarith only [bound hk hi hin hj hjn, mul_le_mul_of_nonneg_right loss (abs_nonneg (pivot A k)),
      mul_le_mul_of_nonneg_right gap (abs_nonneg (pivot A k))]

  · intro i hi j hj ne
    have b := bound hn (Nat.zero_le _) hi (Nat.zero_le _) hj
    have d0 : d 0 = 1 := by simp [d, pivotWeight]
    have a0 : |pivot A 0| = 1 := by simp [pivot, stage, unit]
    rw [a0, mul_one] at b
    apply b.trans
    by_cases h : 0 < i
    · have u := step h
      rw [d0] at u
      exact (mul_le_of_le_one_right (dp hi).le ((mono (Nat.zero_le j)).trans d0.le)).trans u
    · have h' : 0 < j := by
        by_contra h'
        exact ne (by rw [show i = 0 by omega, show j = 0 by omega])
      have u := step h'
      rw [d0] at u
      exact (mul_le_of_le_one_left (dp hj).le ((mono (Nat.zero_le i)).trans d0.le)).trans u

/-- Bₖ⁻¹ = Dₖ⁻¹ Aₖ⁻¹ Dₖ⁻¹ and each diagonal weight exceeds 7/8. -/
theorem normalized_inverse_bound (A : Mat) {k n : ℕ} (hk : k ≤ n) (u : IsUnit (leading A k)) :
    ‖(leading (normalized A n) k)⁻¹‖ ≤ (8 / 7 : ℝ) ^ 2 * ‖(leading A k)⁻¹‖ := by
  classical
  let w (i : Fin k) := pivotWeight n i
  let D := diagonal w
  let J := diagonal (fun i => (w i)⁻¹)
  have low (i : Fin k) : 7 / 8 < w i := weight_lower (i.isLt.trans_le hk)
  have pos (i : Fin k) : 0 < w i := by linarith [low i]
  have factor : leading (normalized A n) k = D * leading A k * D := by
    ext i j; simp [D, diagonal_mul, mul_diagonal, leading, normalized, diagonalScale, w]; ring
  have cancel : D * J = 1 := by
    simp [D, J, diagonal_mul_diagonal, fun i => (pos i).ne']
  have right := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp u)
  have inv : (leading (normalized A n) k)⁻¹ = J * (leading A k)⁻¹ * J := by
    apply Matrix.inv_eq_right_inv
    rw [factor, Matrix.mul_assoc, ← Matrix.mul_assoc D, ← Matrix.mul_assoc D, cancel, Matrix.one_mul,
      ← Matrix.mul_assoc, Matrix.mul_assoc D, right, Matrix.mul_one, cancel]
  have entry (i : Fin k) : |(w i)⁻¹| ≤ 8 / 7 := by
    rw [abs_of_pos (inv_pos.mpr (pos i)), inv_eq_one_div, div_le_div_iff₀ (pos i) (by norm_num)]
    linarith [low i]
  have op : ‖J‖ ≤ 8 / 7 := by
    have sums := norm_of_row_col_sums J (by norm_num : (0 : ℝ) ≤ 8 / 7) (by norm_num : (0 : ℝ) ≤ 8 / 7)
      (fun i => by simpa [J, diagonal_apply, apply_ite] using entry i)
      (fun j => by simpa [J, diagonal_apply, apply_ite] using entry j)
    rw [← sq, Real.sqrt_sq (by norm_num)] at sums
    exact sums
  rw [inv]
  calc ‖J * (leading A k)⁻¹ * J‖ ≤ (‖J‖ * ‖(leading A k)⁻¹‖) * ‖J‖ :=
        (Matrix.l2_opNorm_mul ..).trans (by gcongr; exact Matrix.l2_opNorm_mul ..)
       _ ≤ ((8 / 7) * ‖(leading A k)⁻¹‖) * (8 / 7) := by gcongr
       _ = _ := by ring

end Normalize

/-! Lemma 3. The precision and the nearest dyadic grid used in Section 3. -/

section Grid

open scoped Matrix.L2OpNorm
open Real Filter

def bits (n : ℕ) : ℕ := ⌈(log n / log 2) ^ 2⌉₊

def gridRound (L : ℕ) (x : ℝ) : ℝ := round (x * 2 ^ L) / (2 : ℝ) ^ L

theorem grid_error (L : ℕ) (x : ℝ) :
    |gridRound L x - x| ≤ 1 / (2 : ℝ) ^ L / 2 := by
  have pos : (0 : ℝ) < 2 ^ L := by positivity
  have e := abs_sub_round (x * (2 : ℝ) ^ L)
  rw [abs_sub_comm] at e
  unfold gridRound
  rw [div_sub' pos.ne', abs_div, abs_of_pos pos, div_le_iff₀ pos]
  rw [mul_comm (2 ^ L) x]
  convert e using 1
  field_simp

@[simp] theorem grid_one (L : ℕ) : gridRound L 1 = 1 := by
  unfold gridRound
  rw [one_mul, ← Int.cast_ofNat 2, ← Int.cast_pow, round_intCast]
  simp

/-- Wilkinson leaves more than enough precision for the perturbation bounds. -/
private theorem precision {A : Mat} {n : ℕ} (hn : 0 < n) (big : 16 ≤ log n)
    (cp : CP A n) (first : |A 0 0| = 1) :
    4096 * (n : ℝ) ^ 6 * (growth A n) ^ 2 ≤ (2 : ℝ) ^ bits n := by
  have np : 0 < (n : ℝ) := by positivity
  have gp : 0 < growth A n := lt_of_lt_of_le zero_lt_one (one_le_growth hn first)
  have lg := log_le_log gp ((wilkinson_product hn cp).trans (wilkinson_estimate hn))
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_sqrt np.le, log_rpow np] at lg
  have l2 : 0 < log 2 := by linarith [log_two_gt_d9]
  have bits_lb : log n ^ 2 ≤ (bits n : ℝ) * log 2 := by
    have e := mul_le_mul_of_nonneg_right (Nat.le_ceil ((log n / log 2) ^ 2)) l2.le
    apply le_trans _ e
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith only [mul_nonneg (sq_nonneg (log n))
      (mul_nonneg l2.le (show 0 ≤ 1 - log 2 by linarith [log_two_lt_d9]))]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    show (4096 : ℝ) = 2 ^ 12 by norm_num, log_pow, log_pow, log_pow, log_pow]
  push_cast
  nlinarith only [lg, bits_lb, big, sq_nonneg (log n - 16), log_two_lt_d9]

private theorem error_budget {n : ℕ} {g : ℝ} (hn : 0 < n) (hg : 1 ≤ g)
    (prec : 4096 * (n : ℝ) ^ 6 * g ^ 2 ≤ (2 : ℝ) ^ bits n) :
    let h := 1 / (2 : ℝ) ^ bits n
    let L := 2 * n * g
    h ≤ 1 / (128 * (n : ℝ) ^ 2) ∧
    ∀ k ≤ n, ∀ K : ℝ, 0 ≤ K → K ≤ L →
      k * h * K ≤ 1 / 2 ∧ roundingError h k K ≤ 1 / (128 * (n : ℝ) ^ 2) := by
  intro h L
  have N : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have np : 0 < (n : ℝ) := by positivity
  have gp : 0 < g := by linarith
  have hp : 0 < h := by unfold h; positivity
  have lp : 0 < L := by unfold L; positivity
  have large : 1 ≤ n * L := by
    have l : 1 ≤ L := one_le_mul_of_one_le_of_one_le (by linarith) hg
    exact one_le_mul_of_one_le_of_one_le N l
  have total : roundingError h n L ≤ 1 / (128 * (n : ℝ) ^ 2) := by
    have u : 1 + 3 * n * L + 2 * (n : ℝ) ^ 2 * L ^ 2 ≤ 6 * (n * L) ^ 2 := by
      nlinarith only [large, sq_nonneg (n * L - 1)]
    apply (mul_le_mul_of_nonneg_left u hp.le).trans
    unfold h L
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [prec, mul_nonneg (pow_nonneg np.le 6) (sq_nonneg g)]
  constructor
  · exact le_trans (by unfold roundingError; nlinarith only
      [show 0 ≤ h * (3 * n * L + 2 * (n : ℝ) ^ 2 * L ^ 2) by positivity]) total
  intro k hk K hK KL
  have e : roundingError h k K ≤ 1 / (128 * (n : ℝ) ^ 2) := by
    apply le_trans _ total
    unfold roundingError
    gcongr
  refine ⟨?_, e⟩
  have u : k * h * K ≤ roundingError h k K := by
    unfold roundingError
    nlinarith only [show 0 ≤ h * (1 + 2 * k * K + 2 * (k : ℝ) ^ 2 * K ^ 2) by positivity]
  apply (u.trans e).trans
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- A grid point in the half-open interval used for the binary expansion. -/
def OnGrid (l : ℕ) (x : ℝ) : Prop :=
  -1 < x ∧ x ≤ 1 ∧ ∃ z : ℤ, x = (z : ℝ) / (2 : ℝ) ^ l

private theorem grid_entries {n : ℕ} (hn : 0 < n) {B : Mat} (first : B 0 0 = 1)
    (away : ∀ i < n, ∀ j < n, (i, j) ≠ (0, 0) → |B i j| ≤ 1 - 1 / (8 * (n : ℝ)))
    (small : 1 / (2 : ℝ) ^ bits n ≤ 1 / (128 * (n : ℝ) ^ 2)) :
    ∀ i < n, ∀ j < n, OnGrid (bits n) (gridRound (bits n) (B i j)) := by
  have N : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have ne : 0 < (n : ℝ) := by positivity
  have h : 1 / (128 * (n : ℝ) ^ 2) < 1 / (8 * n) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  intro i hi j hj
  refine ⟨?_, ?_, round (B i j * 2 ^ bits n), rfl⟩
  all_goals
    by_cases eq : (i, j) = (0, 0)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      norm_num [first]
    have b := abs_le.mp (away i hi j hj eq)
    have d := abs_le.mp (grid_error (bits n) (B i j))
    linarith [show (0 : ℝ) < 1 / 2 ^ bits n by positivity]

private theorem small_error {n : ℕ} (hn : 0 < n) {p e : ℝ}
    (hp : 1 ≤ n * p) (he : e ≤ 1 / (128 * (n : ℝ) ^ 2)) :
    e ≤ 1 / 4 * p ∧ 2 * e < 7 / (64 * (n : ℝ)) * p := by
  have np : 0 < (n : ℝ) := by positivity
  have N : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have lo : 1 / (n : ℝ) ≤ p := (div_le_iff₀ np).mpr (by linarith only [hp])
  constructor
  · refine he.trans (le_trans ?_ (mul_le_mul_of_nonneg_left lo (by norm_num : (0 : ℝ) ≤ 1 / 4)))
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left lo (by positivity : 0 ≤ 7 / (64 * (n : ℝ))))
    rw [div_mul_div_comm]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 2))
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos np]

/-- Lemma 3 (lem:rounding). The inverse bound includes the empty prefix. -/
theorem rounding : ∀ᶠ n : ℕ in atTop, ∀ A : Mat, CP A n → |A 0 0| = 1 → psi A n ≤ n →
    ∃ C : Mat, CP C n ∧ (∀ i < n, ∀ j < n, OnGrid (bits n) (C i j)) ∧ C 0 0 = 1 ∧
      (∀ k < n, 1 / 2 * |pivot A k| ≤ |pivot C k|) ∧
      (∀ k < n, ‖(leading C k)⁻¹‖ ≤ 4 * ‖(leading A k)⁻¹‖) ∧
      growth A n / 2 ≤ growth C n ∧ psi C n ≤ 8 * psi A n ∧ 8 * psi A n ≤ 8 * (n : ℝ) := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 16)]
    with n hn big
  intro A cp first hpsi
  have np : 0 < (n : ℝ) := by positivity
  have gp := one_le_growth hn first
  have pp := one_le_psi hn cp first
  obtain ⟨P, pcp, p0, piv, inv⟩ := first_column cp first
  let B := normalized P n
  obtain ⟨bcp, b0, lower, gap, away⟩ := normalized_bounds P hn pcp p0
  let C : Mat := fun i j => gridRound (bits n) (B i j)
  have c0 : C 0 0 = 1 := by simp only [C, show B 0 0 = 1 from b0, grid_one]
  let h := 1 / (2 : ℝ) ^ bits n
  have hp : 0 < h := by unfold h; positivity
  let L := 2 * n * growth A n
  have lb (k : ℕ) (hk : k < n) : ‖(leading B k)⁻¹‖ ≤ 2 * ‖(leading A k)⁻¹‖ := by
    have e := normalized_inverse_bound P hk.le (leading_unit P (fun t ht => (pcp t (ht.trans hk)).1))
    rw [inv] at e
    exact e.trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))
  have cap (k : ℕ) (hk : k < n) : ‖(leading B k)⁻¹‖ ≤ L := by
    have a := inverse_le_psi cp hk
    calc
      _ ≤ 2 * (psi A n * |pivot A k|) := (lb k hk).trans (by gcongr)
      _ ≤ 2 * ((n : ℝ) * growth A n) := by gcongr; exact pivot_le_growth first k hk
      _ = L := by unfold L; ring
  obtain ⟨grid, err⟩ := error_budget hn gp (precision hn big cp first)
  have entries (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n) : OnGrid (bits n) (C i j) :=
    grid_entries hn b0 away grid i hi j hj
  have bbound (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n) : |B i j| ≤ 1 := by
    simpa only [pivot, stage, b0, abs_one] using (bcp 0 hn).2 i (Nat.zero_le _) hi j (Nat.zero_le _) hj
  have cbound (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n) : |C i j| ≤ 1 :=
    abs_le.mpr ⟨(entries i hi j hj).1.le, (entries i hi j hj).2.1⟩
  have diff (i : ℕ) (_ : i < n) (j : ℕ) (_ : j < n) : |C i j - B i j| ≤ h :=
    (grid_error (bits n) (B i j)).trans (by change h / 2 ≤ h; linarith)
  have sm (k : ℕ) (hk : k < n) := err k hk.le _ (norm_nonneg _) (cap k hk)
  have changes (k : ℕ) (hk : k < n) :=
    small_error hn ((reciprocal_le_psi cp hk).trans (mul_le_mul_of_nonneg_right hpsi (abs_nonneg _)))
      (sm k hk).2
  have low (k : ℕ) (hk : k < n) : 3 / 4 * |pivot A k| ≤ |pivot B k| := by
    rw [← piv]
    exact lower k hk
  obtain ⟨ccp, stages⟩ := rounded_stages B C hp.le bcp bbound cbound diff (fun k hk => (sm k hk).1)
    (fun k hk => by linarith only [(changes k hk).1, low k hk, abs_pos.mpr (cp k hk).1])
    (fun k hk i hi hin j hj hjn ne => by
      have g := gap k hk i hi hin j hj hjn ne
      rw [piv] at g
      exact lt_of_lt_of_le (add_lt_add_left (changes k hk).2 _) g)
  have pivots (k : ℕ) (hk : k < n) : 1 / 2 * |pivot A k| ≤ |pivot C k| := by
    have d := (abs_abs_sub_abs_le_abs_sub (pivot C k) (pivot B k)).trans (stages k hk k hk k hk)
    linarith only [(changes k hk).1, low k hk, (abs_le.mp d).1]
  have inverses (k : ℕ) (hk : k < n) : ‖(leading C k)⁻¹‖ ≤ 4 * ‖(leading A k)⁻¹‖ := by
    by_cases z : k = 0
    · subst k
      rw [empty_inverse_norm, empty_inverse_norm, mul_zero]
    have unit := leading_unit B (k := k) (fun t ht => (bcp t (ht.trans hk)).1)
    have op := (rounded_inverse (Nat.pos_of_ne_zero z) _ (leading C k) unit hp.le
      (fun i j => diff i (i.isLt.trans hk) j (j.isLt.trans hk)) (sm k hk).1).2.1
    linarith only [op, lb k hk]
  refine ⟨C, ccp, entries, c0, pivots, inverses, ?_, ?_, by gcongr⟩
  · have f : |C 0 0| = 1 := by rw [c0, abs_one]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    apply growth_le_of_pivots first (by linarith [one_le_growth hn f])
    intro k hk
    linarith only [pivots k hk, pivot_le_growth f k hk]
  · apply psi_le hn ccp
    intro k hk
    have a := mul_le_mul_of_nonneg_left (pivots k hk) (show 0 ≤ psi A n by linarith)
    nlinarith only [inverses k hk, psi_at cp k hk, a]

end Grid

end HadamardQuasipoly
