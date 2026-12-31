import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Complex.ExponentialBounds
import HadamardQuasipoly.Sources.Orthogonal

/-!
# The four-block amplifier and the input scales
-/

noncomputable section

namespace HadamardQuasipoly

/-! Uniform choice of the starting order in Proposition 3. -/

section Scales

open Real Filter

def quarter (n : ℕ) : ℝ := exp (log n / 4)

def alpha (n : ℕ) : ℝ := quarter n / log n

def beta (n : ℕ) : ℝ := quarter n / (log n * sqrt (log n))

def gammaScale (n : ℕ) : ℝ := quarter n / (log n) ^ 2

def amplifierScale (n : ℕ) (a : ℝ) := (gammaScale n) ^ 2 / a

theorem quarter_fourth {n : ℕ} (hn : 0 < n) : (quarter n) ^ 4 = n := by
  rw [quarter, ← Real.exp_nat_mul,
    show (4 : ℕ) * (log (n : ℝ) / 4) = log (n : ℝ) by push_cast; ring,
    Real.exp_log (by exact_mod_cast hn)]

structure SourceScales (n : ℕ) : Prop where
  positive : 0 < n
  logLarge : exp 1 ≤ log n
  logFloor : 2 ≤ log n
  alphaLower : 1 ≤ alpha n
  alphaUpper : 2 * alpha n ≤ n
  alphaSmall : 3 * alpha n ≤ n
  alphaLarge : 100 ≤ alpha n
  betaLeAlpha : 2 * beta n ≤ alpha n
  nextLower : alpha n ≤ alpha (4 * n)
  nextUpper : alpha (4 * n) ≤ 4 * alpha n
  betaLower : 1 ≤ beta n

theorem eventually_source_scales : ∀ᶠ n : ℕ in atTop, SourceScales n := by
  have t := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have power := (isLittleO_pow_exp_pos_mul_atTop 5 (by norm_num : (0 : ℝ) < 1 / 4)).bound
    (by norm_num : (0 : ℝ) < 1 / 3)
  filter_upwards [t.eventually power, t.eventually_ge_atTop 100, t.eventually_ge_atTop (exp 1),
    eventually_ge_atTop 1] with n hp h100 he hn
  let L := log (n : ℝ)
  let q := quarter n
  change 100 ≤ L at h100
  have lp : 0 < L := by linarith
  have qp : 0 < q := exp_pos _
  have hp' : 3 * L ^ 5 ≤ q := by
    change ‖L ^ 5‖ ≤ 1 / 3 * ‖exp (1 / 4 * L)‖ at hp
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (exp_pos _).le] at hp
    change _ ≤ exp (L / 4); rw [show L / 4 = 1 / 4 * L by ring]; linarith
  have L1 : 1 ≤ L := by linarith
  have L2 : L ≤ L ^ 2 := by nlinarith
  have L5 := pow_le_pow_right₀ L1 (show 2 ≤ 5 by decide)
  have q2 : 2 ≤ q := by linarith
  have q4 := quarter_fourth hn
  change q ^ 4 = (n : ℝ) at q4
  have qn : 2 * q ≤ n := by
    have w := pow_le_pow_right₀ (by linarith : 1 ≤ q) (show 2 ≤ 4 by decide)
    nlinarith [mul_le_mul_of_nonneg_right q2 qp.le]
  have log4 : log ((4 * n : ℕ) : ℝ) = log 4 + L := by
    push_cast; rw [log_mul (by norm_num) (by exact_mod_cast (Nat.ne_of_gt hn))]
  have lg4 := log_pos (by norm_num : (1 : ℝ) < 4)
  have lg4u := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  let q' := quarter (4 * n)
  have eq := quarter_fourth (Nat.mul_pos (by decide : 0 < 4) hn)
  change q' ^ 4=↑(4 * n : ℕ) at eq
  push_cast at eq
  have q'pos : 0 < q' := exp_pos _
  have lo : (4 / 3 : ℝ) * q ≤ q' := by
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) q'pos.le
    rw [mul_pow, eq, ← q4]; nlinarith only [pow_nonneg qp.le 4]
  have hi : q' ≤ 2 * q := by
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
    rw [mul_pow, eq, ← q4]; nlinarith only [pow_nonneg qp.le 4]
  have B : sqrt L ≤ L := by nlinarith [Real.sq_sqrt lp.le, Real.sqrt_nonneg L]
  have s9 : 9 ≤ sqrt L := by nlinarith [Real.sq_sqrt lp.le, Real.sqrt_nonneg L]
  have den : 0 < L * sqrt L := by positivity
  have b1 : 1 ≤ beta n := (one_le_div den).2 (by nlinarith [mul_le_mul_of_nonneg_left B lp.le])
  have aprop : alpha n = q / L := rfl
  have a1 : 1 ≤ alpha n := (one_le_div lp).2 (by linarith)
  have aq : alpha n ≤ q := div_le_self qp.le L1
  refine ⟨hn, he, by linarith, a1, by linarith, ?_, ?_, ?_, ?_, ?_, b1⟩
  · rw [aprop, ← mul_div_assoc, div_le_iff₀ lp]
    nlinarith only [mul_le_mul_of_nonneg_left (show 3 ≤ L by linarith)
      (Nat.cast_nonneg n (α := ℝ)), qn, qp]
  · rw [aprop, le_div_iff₀ lp]; nlinarith only [hp', L5, mul_le_mul_of_nonneg_right h100 lp.le]
  · change 2 * (q / (L * sqrt L)) ≤ q / L
    rw [← mul_div_assoc, div_le_div_iff₀ den lp]
    nlinarith only [mul_le_mul_of_nonneg_right s9 (show 0 ≤ q * L by positivity), mul_nonneg qp.le lp.le]
  · change q / L ≤ q' / log ((4 * n : ℕ) : ℝ)
    rw [log4, div_le_div_iff₀ lp (by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_right lo lp.le,
      mul_le_mul_of_nonneg_right (show log 4 ≤ L / 3 by linarith) qp.le]
  · change q' / log ((4 * n : ℕ) : ℝ) ≤ 4 * (q / L)
    rw [log4, ← mul_div_assoc, div_le_div_iff₀ (by linarith) lp]
    nlinarith only [mul_le_mul_of_nonneg_right hi lp.le, mul_nonneg qp.le lg4.le, mul_nonneg qp.le lp.le]

theorem beta_square {n : ℕ} (lp : 0 < log (n : ℝ)) : (beta n) ^ 2 = alpha n * gammaScale n := by
  unfold beta alpha gammaScale
  rw [div_pow, mul_pow, Real.sq_sqrt lp.le]
  field_simp; ring

end Scales

/-! Transposition preserves pivot magnitudes and growth. -/

def tr (A : Mat) : Mat := fun i j => A j i

theorem stage_tr (A : Mat) (k : ℕ) : stage (tr A) k = tr (stage A k) := by
  induction k with
  | zero => rfl
  | succ k ih => funext i j; simp [stage, ih, tr, update, mul_comm]

theorem cp_tr {A : Mat} {n : ℕ} (h : CP A n) : CP (tr A) n := by
  intro k hk
  simpa [pivot, stage_tr, tr] using
    And.intro (h k hk).1 (fun i hi hin j hj hjn => (h k hk).2 j hj hjn i hi hin)

def rectangle (A : Mat) (n k : ℕ) : Matrix (Fin n) (Fin k) ℝ := fun i j => A i j

theorem growth_transpose (A : Mat) (n : ℕ) : growth (tr A) n = growth A n := by
  have e : ∀ k, peak (tr A) k = peak A k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => simp [peak, ih, pivot, stage_tr, tr]
  simp [growth, e, tr]

/-! Coordinate restrictions and the cancellation in the column interpolation
estimate of Proposition 3. -/

section SourceSubmatrix

open Matrix Finset
open scoped Matrix.L2OpNorm

def selector {k n : ℕ} (f : Fin k ↪ Fin n) : Matrix (Fin k) (Fin n) ℝ :=
  fun i j => if f i = j then 1 else 0

theorem selector_contract {k n : ℕ} (f : Fin k ↪ Fin n) : ‖selector f‖ ≤ 1 := by
  apply (norm_of_row_col_sums _ (R := 1) (C := 1) (by norm_num) (by norm_num) ?_ ?_).trans (by norm_num)
  · intro i; simp [selector, abs_ite]
  · intro j
    by_cases h : ∃ i, f i = j
    · obtain ⟨i, rfl⟩ := h; simp [selector, abs_ite]
    · have no (i : Fin k) : f i ≠ j := fun e => h ⟨i, e⟩
      simp [selector, no]

theorem spectral_submatrix {k l n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (r : Fin k ↪ Fin n) (c : Fin l ↪ Fin m) : ‖A.submatrix r c‖ ≤ ‖A‖ := by
  have fac : A.submatrix r c = selector r * A * (selector c).transpose := by
    ext i j; simp [Matrix.mul_apply, selector, ite_mul, mul_ite, Matrix.transpose_apply]
  rw [fac]
  have ct : ‖(selector c).transpose‖ = ‖selector c‖ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (selector c).l2_opNorm_conjTranspose
  have b := (Matrix.l2_opNorm_mul ..).trans (mul_le_mul_of_nonneg_right (selector_contract r) (norm_nonneg A))
  apply (Matrix.l2_opNorm_mul ..).trans; rw [ct]
  simpa using mul_le_mul b (selector_contract c) (norm_nonneg _) (by positivity)

theorem rectangle_bound (A : Mat) {n u v : ℕ} (hu : u ≤ n) (hv : v ≤ n) :
    ‖rectangle A u v‖ ≤ ‖leading A n‖ :=
  spectral_submatrix (leading A n) (Fin.castLEEmb hu) (Fin.castLEEmb hv)

/-- The full residual A−A_{:,1:k}Aₖ⁻¹A_{1:k,:} vanishes on selected indices
and agrees with the active Schur complement elsewhere. -/
theorem full_residual_norm (A : Mat) {n k : ℕ} (cp : CP A n) (hk : k < n) :
    ‖leading A n - rectangle A n k * (leading A k)⁻¹ * rectangle A k n‖ ≤ n * |pivot A k| := by
  let P := leading A k
  let X := rectangle A n k
  let Y := rectangle A k n
  have u := (Matrix.isUnit_iff_isUnit_det _).mp (leading_unit A (k := k) (fun j hj => (cp j (hj.trans hk)).1))
  apply opNorm_of_entries _ (abs_nonneg _)
  intro i j
  by_cases ik : i.val < k
  · let i' : Fin k := ⟨i.val, ik⟩
    have eq : (X * P⁻¹ * Y) i j = (P * (P⁻¹ * Y)) i' j := by rw [Matrix.mul_assoc]; rfl
    have cancel : P * (P⁻¹ * Y) = Y := by rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ u, Matrix.one_mul]
    change |A i j - (X * P⁻¹ * Y) i j| ≤ _
    rw [eq, cancel]; simp [Y, rectangle, i']
  by_cases jk : j.val < k
  · let j' : Fin k := ⟨j.val, jk⟩
    have eq : (X * P⁻¹ * Y) i j = (X * P⁻¹ * P) i j' := rfl
    have cancel : X * P⁻¹ * P = X := by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ u, Matrix.mul_one]
    change |A i j - (X * P⁻¹ * Y) i j| ≤ _
    rw [eq, cancel]; simp [X, rectangle, j']
  · have e := (cp k hk).2 i (by omega) i.isLt j (by omega) j.isLt
    rw [schur_entry A (fun t ht => (cp t (ht.trans hk)).1)] at e
    simpa [Matrix.mul_assoc, Matrix.mul_apply, Matrix.mulVec, dotProduct, leading, rectangle] using e

def corner (A : Mat) (r c u v : ℕ) : Matrix (Fin u) (Fin v) ℝ :=
  fun i j => A (r + i) (c + j)

theorem corner_norm (A : Mat) {r c u v n : ℕ} (hr : r + u ≤ n) (hc : c + v ≤ n) :
    ‖corner A r c u v‖ ≤ ‖leading A n‖ := by
  let emb (a t : ℕ) (h : a + t ≤ n) : Fin t ↪ Fin n :=
    ⟨fun i => ⟨a + i, by have := i.isLt; omega⟩,
      fun i j e => Fin.ext (by have := congrArg Fin.val e; dsimp at this; omega)⟩
  exact spectral_submatrix (leading A n) (emb r u hr) (emb c v hc)

theorem corner_schur (A : Mat) (u k : ℕ) (nz : ∀ j < u, pivot A j ≠ 0) :
    corner A u u k k - lowerBorder A u k * (leading A u)⁻¹ * rightBorder A u k = leading (tail A u) k := by
  ext i j
  change A (u + i) (u + j) - _ = stage A u (u + i) (u + j)
  rw [schur_entry A nz, Matrix.mul_assoc]
  simp [Matrix.mul_apply, lowerBorder, rightBorder, Matrix.mulVec, dotProduct, leading]

end SourceSubmatrix

/-! The four-block amplifier in Section 4 and its growth inequality. -/

section Amplifier

open Matrix Real Filter
open scoped Matrix.L2OpNorm

def orthogonalAt (W : Mat) (n : ℕ) : Prop :=
  (leading W n).transpose * leading W n = 1

/-- The product on the finite order-n square. -/
def productAt (n : ℕ) (U V : Mat) : Mat :=
  fun i j => ∑ h : Fin n, U i h * V h j

def amplifier (A W Q : Mat) (n : ℕ) : Mat := fun i j =>
  let u := i % n
  let v := j % n
  match i / n, j / n with
  | 0, 0 | 1, 1 => if u = v then 1 else 0
  | 0, 2 => alpha n * Q v u
  | 0, 3 => (gammaScale n / ‖leading A n‖) * A u v
  | 1, 2 => beta n * productAt n W (tr Q) u v
  | 2, 0 => alpha n * productAt n W Q u v
  | 3, 1 => beta n * W v u
  | _, _ => 0

/-- The Shah and Urschel construction, including the lower bound (7.5) on the
pivots of the orthogonal central block and the last residual (7.12). -/
structure AmplifierData (A W Q : Mat) (n : ℕ) : Prop where
  orthW : orthogonalAt W n
  orthQ : orthogonalAt Q n
  cpW : CP W n
  cp : CP (amplifier A W Q n) (4 * n)
  first : |amplifier A W Q n 0 0| = 1
  lower : alpha n ≤ ‖leading (amplifier A W Q n) (4 * n)‖
  upper : ‖leading (amplifier A W Q n) (4 * n)‖ ≤ 3 * alpha n
  early : ∀ k < 2 * n, |pivot (amplifier A W Q n) k| = 1
  middleSchur : ∀ i < n, ∀ j < n, tail (amplifier A W Q n) (2 * n) i j = -(alpha n) ^ 2 * W i j
  middlePivot : ∀ j < n, |pivot (amplifier A W Q n) (2 * n + j)| = (alpha n) ^ 2 * |pivot W j|
  finalSchur : ∀ i < n, ∀ j < n, tail (amplifier A W Q n) (3 * n) i j = amplifierScale n ‖leading A n‖ * A i j
  middle : ∀ j < n, 1 / (log n) ^ 2 ≤ |pivot (amplifier A W Q n) (2 * n + j)|
  late : ∀ j < n, pivot (amplifier A W Q n) (3 * n + j) = amplifierScale n ‖leading A n‖ * pivot A j

/-- The precise external input needed for the iteration. Proved in `SU.shah_urschel`. -/
def ShahUrschel : Prop := ∀ᶠ n : ℕ in atTop, ∀ A : Mat, CP A n → |A 0 0| = 1 →
  alpha n / 4 ≤ ‖leading A n‖ → ∃ W Q, AmplifierData A W Q n

theorem amplifier_growth {A W Q : Mat} {n : ℕ} (h : AmplifierData A W Q n)
    (first : |A 0 0| = 1) (lp : 0 < amplifierScale n ‖leading A n‖) :
    amplifierScale n ‖leading A n‖ * growth A n ≤ growth (amplifier A W Q n) (4 * n) := by
  let B := amplifier A W Q n
  let lam := amplifierScale n ‖leading A n‖
  have bound (t : ℕ) (ht : t ≤ n) : lam * peak A t ≤ peak B (4 * n) := by
    induction t with
    | zero => simp [peak]; exact peak_nonneg ..
    | succ j ih =>
      have h' := ih (by omega)
      rw [peak, mul_max_of_nonneg _ _ lp.le]; apply max_le h'
      have ge := peak_ge_pivot B (show 3 * n + j < 4 * n by omega)
      rw [show pivot B (3 * n + j) = lam * pivot A j from h.late j (by omega), abs_mul, abs_of_pos lp] at ge
      exact ge
  simpa [growth, first, h.first, B, lam] using bound n le_rfl

end Amplifier

/-! The leading identity block of the amplifier. -/

section AmplifierEarly

open Matrix Real
open scoped Matrix.L2OpNorm

theorem amplifier_identity_prefix (A W Q : Mat) {n k : ℕ} (hn : 0 < n) (hk : k ≤ 2 * n) :
    leading (amplifier A W Q n) k = 1 := by
  ext i j
  have q (u : Fin k) : u.val / n = 0 ∨ u.val / n = 1 := by
    have e : u.val / n < 2 := (Nat.div_lt_iff_lt_mul hn).2 (u.isLt.trans_le hk)
    have aux (v : ℕ) (h : v < 2) : v = 0 ∨ v = 1 := by omega
    exact aux _ e
  have modq (i j : Fin k) (h : i.val / n = j.val / n) : (i.val % n = j.val % n) ↔ i = j := by
    have e := Nat.mod_add_div i.val n
    have e' := Nat.mod_add_div j.val n
    rw [Fin.ext_iff]; constructor
    · intro hh; rw [hh, h] at e; omega
    · intro eq; rw [eq]
  rcases q i with a | a <;> rcases q j with b | b
  · simp [leading, amplifier, a, b, modq i j (a.trans b.symm), Matrix.one_apply]
  · have ne : i ≠ j := by rintro rfl; omega
    simp [leading, amplifier, a, b, ne, Matrix.one_apply]
  · have ne : i ≠ j := by rintro rfl; omega
    simp [leading, amplifier, a, b, ne, Matrix.one_apply]
  · simp [leading, amplifier, a, b, modq i j (a.trans b.symm), Matrix.one_apply]

end AmplifierEarly

end HadamardQuasipoly
