import Mathlib.Analysis.SpecialFunctions.Log.Base
import HadamardQuasipoly.SU
import HadamardQuasipoly.Sources.Late
import HadamardQuasipoly.Sources.Seed

/-!
# Proposition 3. The transposed iteration and its growth
-/

noncomputable section

namespace HadamardQuasipoly

/-! Quantitative induction for ψ and χ in Proposition 3. -/

section IterationBounds

open Matrix Real Filter
open scoped Matrix.L2OpNorm
variable {n : ℕ}

theorem amplification_lower (p : SU.Parameters n) {a : ℝ}
    (lo : alpha n / 4 ≤ a) (hi : a ≤ 3 * alpha n) :
    alpha n / (3 * (log (n : ℝ)) ^ 2) = quarter n / (3 * (log (n : ℝ)) ^ 3) ∧
      quarter n / (3 * (log (n : ℝ)) ^ 3) ≤ amplifierScale n a := by
  have ap := p.apos
  have lp := p.log_pos
  have pos : 0 < a := by linarith
  constructor
  · rw [alpha, div_div]; congr 1; ring
  calc
    quarter n / (3 * (log (n : ℝ)) ^ 3) = (gammaScale n) ^ 2 / (3 * alpha n) := by
      have q : 0 < quarter n := exp_pos _
      rw [gammaScale, alpha]
      field_simp; ring
    _ ≤ amplifierScale n a := div_le_div_of_nonneg_left (sq_nonneg _) pos hi

/-- Every fixed power of log n is negligible compared with n^(1/4). -/
private theorem log_power_small (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (log (n : ℝ)) ^ k ≤ c * quarter n := by
  have t := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have a := (isLittleO_pow_exp_pos_mul_atTop k (by norm_num : (0 : ℝ) < 1 / 4)).bound hc
  filter_upwards [t.eventually a] with n h
  change ‖(log (n : ℝ)) ^ k‖ ≤ c * ‖exp (1 / 4 * log (n : ℝ))‖ at h
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (exp_pos _).le] at h
  rw [quarter, show log (n : ℝ) / 4 = 1 / 4 * log (n : ℝ) by ring]
  exact (le_abs_self _).trans h

/-- The estimate n/α = o(n) in Section 4. -/
theorem alpha_littleO :
    (fun n : ℕ => (n : ℝ) / alpha n) =o[atTop] (fun n => (n : ℝ)) := by
  apply Asymptotics.isLittleO_iff.mpr
  intro c hc
  filter_upwards [SU.eventually_parameters, log_power_small 1 hc] with n p h
  have ap := p.apos
  have qp : 0 < quarter n := exp_pos _
  rw [pow_one] at h
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _),
    alpha, div_div_eq_mul_div, div_le_iff₀ qp]
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)).trans_eq (by ring)

/-- The estimate n/λ = o(n) is uniform in the allowed input norm a. -/
theorem amplification_loss {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, alpha n / 4 ≤ a → a ≤ 3 * alpha n →
      0 < (n : ℝ) / amplifierScale n a ∧ (n : ℝ) / amplifierScale n a ≤ c * n := by
  filter_upwards [SU.eventually_parameters, log_power_small 3 (show 0 < c / 3 by positivity)]
    with n p h
  intro a lo hi
  have lp := p.log_pos
  have qp : 0 < quarter n := exp_pos _
  have lb := (amplification_lower p lo hi).2
  have pos : 0 < amplifierScale n a := lt_of_lt_of_le (by positivity) lb
  refine ⟨div_pos p.npos pos, ?_⟩
  apply (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) lb).trans
  rw [div_div_eq_mul_div, div_le_iff₀ qp]
  have b : 3 * (log (n : ℝ)) ^ 3 ≤ c * quarter n := by linarith only [h]
  exact (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg n)).trans_eq (by ring)

def psiLoss (n : ℕ) := 264 * (n : ℝ) * (log (n : ℝ)) ^ 8 / quarter n

theorem psiLoss_eq (hn : 0 < n) :
    psiLoss n = 264 * (n : ℝ) ^ (3 / 4 : ℝ) * (log (n : ℝ)) ^ 8 := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have e : (n : ℝ) ^ (3 / 4 : ℝ) * quarter n = (n : ℝ) := by
    rw [Real.rpow_def_of_pos pos, quarter, ← Real.exp_add,
      show log (n : ℝ) * (3 / 4) + log (n : ℝ) / 4 = log (n : ℝ) by ring, Real.exp_log pos]
  have q : 0 < quarter n := exp_pos _
  rw [psiLoss, div_eq_iff q.ne']
  linear_combination -264 * (log (n : ℝ)) ^ 8 * e

/-- The error in the new ψ bound is o(n). -/
theorem psiLoss_littleO : psiLoss =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  apply Asymptotics.isLittleO_iff.mpr
  intro c hc
  filter_upwards [log_power_small 8 (show 0 < c / 264 by positivity)] with n h
  have qp : 0 < quarter n := exp_pos _
  have pos : 0 ≤ psiLoss n := by unfold psiLoss; positivity
  rw [Real.norm_of_nonneg pos, Real.norm_of_nonneg (Nat.cast_nonneg _),
    psiLoss, div_le_iff₀ qp]
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 264 * (n : ℝ))).trans
  exact le_of_eq (by ring)

/-- A common threshold for the two negligible terms and the final logarithmic loss. -/
structure LargeSource (n : ℕ) : Prop extends SU.Parameters n where
  alphaLoss : (n : ℝ) / alpha n ≤ n
  lambdaLoss : ∀ a : ℝ, alpha n / 4 ≤ a → a ≤ 3 * alpha n →
    (n : ℝ) / amplifierScale n a ≤ n
  psiLoss_le : psiLoss n ≤ n

theorem eventually_large_source : ∀ᶠ n : ℕ in atTop, LargeSource n := by
  have αBound := (Asymptotics.isLittleO_iff.mp alpha_littleO) zero_lt_one
  filter_upwards [SU.eventually_parameters, αBound, amplification_loss zero_lt_one,
    (Asymptotics.isLittleO_iff.mp psiLoss_littleO) zero_lt_one] with n p a b h
  refine ⟨p, ?_, ?_, ?_⟩
  · have ap := p.apos
    rwa [Real.norm_of_nonneg (by positivity), one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)] at a
  · intro x lo hi
    simpa only [one_mul] using (b x lo hi).2
  · rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)] at h
    exact (Real.le_norm_self _).trans h

/-- The scale comparisons in the two induction estimates. -/
theorem scale_ratios (p : LargeSource n) {a : ℝ}
    (lo : alpha n / 4 ≤ a) (hi : a ≤ 3 * alpha n) :
    1 ≤ amplifierScale n a ∧ amplifierScale n a ≤ alpha n ∧
      alpha n / amplifierScale n a ≤ 3 * (log (n : ℝ)) ^ 2 := by
  have h := amplification_lower p.toParameters lo hi
  have lp := p.log_pos
  have qp : 0 < quarter n := exp_pos _
  have pos : 0 < amplifierScale n a := lt_of_lt_of_le (by positivity) h.2
  have one : 1 ≤ amplifierScale n a := by
    apply le_of_mul_le_mul_left _ p.npos
    rw [mul_one]
    exact (div_le_iff₀ pos).mp (p.lambdaLoss a lo hi)
  have ap := p.apos
  have upper : amplifierScale n a ≤ alpha n := by
    have e : gammaScale n = alpha n / log (n : ℝ) := by
      rw [gammaScale, alpha, div_div, sq]
    rw [amplifierScale, e]
    apply (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) lo).trans
    rw [div_pow, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    have hL : 4 ≤ (log (n : ℝ)) ^ 2 := by nlinarith [p.logFloor]
    linarith only [mul_le_mul_of_nonneg_left hL (sq_nonneg (alpha n))]
  refine ⟨one, upper, (div_le_iff₀ pos).mpr ?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity)).mp (h.1.le.trans h.2)

/-- The second recurrence gives χ(B) = O(α n/λ). -/
theorem chi_terms {N a y lam : ℝ} (hn : 0 ≤ N) (ha : N / a ≤ N) (ha1 : 1 ≤ a)
    (hy : y ≤ N) (lp : 0 < lam) (la : lam ≤ a) :
    36 * N / a + (N + 4 * a * y) / lam ≤ 41 * a * N / lam := by
  have f : 36 * N / a ≤ 36 * a * N / lam := by
    rw [mul_div_assoc]
    apply (mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 36)).trans
    rw [le_div_iff₀ lp]
    linarith only [mul_le_mul_of_nonneg_right la hn]
  have g : N + 4 * a * y ≤ 5 * a * N := by
    linarith only [mul_le_mul_of_nonneg_right ha1 hn,
      mul_le_mul_of_nonneg_left hy (show 0 ≤ a by linarith)]
  apply (add_le_add f (div_le_div_of_nonneg_right g lp.le)).trans
  exact le_of_eq (by ring)

/-- The ratio α/λ gives the sharper O(n log² n) output estimate. -/
theorem chi_step {N a L lam : ℝ} (hn : 0 ≤ N) (ratio : a / lam ≤ 3 * L ^ 2) :
    41 * a * N / lam ≤ 123 * N * L ^ 2 := by
  rw [show 41 * a * N / lam = 41 * N * (a / lam) by ring]
  linarith only [mul_le_mul_of_nonneg_left ratio hn]

/-- Substitute the bounds on ψ and χ, retaining all three terms in the paper. -/
theorem psi_terms {N a b L y z lam : ℝ} (hn : 0 ≤ N) (hb : 0 ≤ b) (hl : 1 ≤ L)
    (hy : y ≤ N) (hz : z ≤ N * L ^ 3) (lp : 0 < lam) :
    12 * N / a ^ 2 + (12 * y / lam + 12 * b / lam ^ 2 * (y + z)) ≤
      12 * N / a ^ 2 + (12 * N / lam + 24 * b * N * L ^ 3 / lam ^ 2) := by
  have n3 := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 3) hl) hn
  have sum : y + z ≤ 2 * N * L ^ 3 := by linarith only [n3, hy, hz]
  apply add_le_add le_rfl
  refine add_le_add (div_le_div_of_nonneg_right (by linarith only [hy]) lp.le) ?_
  apply (mul_le_mul_of_nonneg_left sum (by positivity : 0 ≤ 12 * b / lam ^ 2)).trans
  exact le_of_eq (by ring)

private theorem psi_step {N a b L lam : ℝ} (hn : 0 ≤ N) (ha : 1 ≤ a)
    (ba : b ≤ a) (hl : 1 ≤ L) (lb : a / (3 * L ^ 2) ≤ lam) :
    12 * N / a ^ 2 + (12 * N / lam + 24 * b * N * L ^ 3 / lam ^ 2) ≤
      264 * N * L ^ 7 / a := by
  have ap : 0 < a := by linarith
  have lp : 0 < L := by linarith
  have n2 := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hl) hn
  have n7 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (show 2 ≤ 7 by decide)) hn
  have f : 12 * N / a ^ 2 ≤ 12 * N / a :=
    div_le_div_of_nonneg_left (by positivity) ap (by nlinarith)
  have g : 12 * N / lam ≤ 36 * N * L ^ 2 / a := by
    apply (div_le_div_of_nonneg_left (by positivity) (by positivity) lb).trans
    exact le_of_eq (by field_simp; ring)
  have r : 24 * b * N * L ^ 3 / lam ^ 2 ≤ 216 * N * L ^ 7 / a := by
    apply le_trans (b := 24 * a * N * L ^ 3 / (a / (3 * L ^ 2)) ^ 2)
    · exact (div_le_div_of_nonneg_right (by gcongr) (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) lb 2))
    · exact le_of_eq (by field_simp; ring)
  apply (add_le_add f (add_le_add g r)).trans
  rw [← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ ap.le
  linarith only [hn, n2, n7]

/-- The simultaneous hypotheses ψ(A) ≤ n and χ(A) ≤ n (log n)³. -/
structure SourceState (A : Mat) (n : ℕ) : Prop where
  cp : CP A n
  first : |A 0 0| = 1
  lower : alpha n / 4 ≤ ‖leading A n‖
  upper : ‖leading A n‖ ≤ 3 * alpha n
  psi_bound : psi A n ≤ n
  chi_bound : chi A n ≤ n * (log (n : ℝ)) ^ 3

theorem seed_state (p : LargeSource n) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ‖leading (seed t) n‖ = alpha n ∧ SourceState (seed t) n := by
  obtain ⟨t, t0, t1, eq⟩ := seed_choice p.toParameters
  obtain ⟨a, b⟩ := seed_bounds t0.le t1.le p.positive
  have ap := p.apos
  have nn : 6 ≤ (n : ℝ) := by linarith [p.alphaUpper, p.alphaLarge]
  refine ⟨t, t0, t1, eq, seed_cp t0.le n, ?_, ?_, ?_, a.trans nn, ?_⟩
  · simp [seed, ne_of_gt (by positivity : 0 < 1 + t)]
  · linarith
  · linarith
  · apply b.trans
    rw [eq]
    have L : 8 ≤ (log (n : ℝ)) ^ 3 := by
      exact (show (8 : ℝ) ≤ 2 ^ 3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) p.logFloor 3)
    linarith only [nn, p.alphaUpper, mul_le_mul_of_nonneg_left L (Nat.cast_nonneg n)]

theorem state_step {A W Q : Mat} (p : LargeSource n) (s : SourceState A n)
    (h : AmplifierData (tr A) W Q n) :
    let B := amplifier (tr A) W Q n
    SourceState B (4 * n) ∧ psi B (4 * n) ≤ psiLoss n ∧
      chi B (4 * n) ≤ 123 * n * (log (n : ℝ)) ^ 2 := by
  intro B
  let L := log (n : ℝ)
  let a := alpha n
  let lam := amplifierScale n ‖leading A n‖
  have l1 : 1 ≤ L := by unfold L; linarith [p.logFloor]
  have al := amplification_lower p.toParameters s.lower s.upper
  have lb : a / (3 * L ^ 2) ≤ lam := al.1.le.trans al.2
  obtain ⟨pr, cr⟩ := amplifier_recurrences p.toParameters h s.cp s.first s.lower s.upper
  have nn := (Nat.cast_nonneg n (α := ℝ))
  obtain ⟨one, upper, ratio⟩ := scale_ratios p s.lower s.upper
  have pos : 0 < lam := zero_lt_one.trans_le one
  have chiB := (cr.trans (chi_terms nn p.alphaLoss p.alphaLower s.psi_bound pos upper)).trans
    (chi_step nn ratio)
  have psiB : psi B (4 * n) ≤ psiLoss n := by
    have terms := pr.trans (psi_terms nn p.bpos.le l1 s.psi_bound s.chi_bound pos)
    apply (terms.trans (psi_step nn p.alphaLower (by linarith [p.betaLeAlpha, p.bpos]) l1 lb)).trans
    apply le_of_eq
    have l := p.log_pos
    rw [alpha, psiLoss, div_div_eq_mul_div]
    ring
  have lr : log (n : ℝ) ≤ log ((4 * n : ℕ) : ℝ) :=
    Real.log_le_log p.npos (by exact_mod_cast (by omega : n ≤ 4 * n))
  refine ⟨⟨h.cp, h.first, ?_, ?_, ?_, ?_⟩, psiB, chiB⟩
  · exact (show alpha (4 * n) / 4 ≤ alpha n by linarith [p.nextUpper]).trans h.lower
  · exact h.upper.trans (by linarith [p.nextLower])
  · exact (psiB.trans p.psiLoss_le).trans (by exact_mod_cast (by omega : n ≤ 4 * n))
  · apply chiB.trans
    calc
      123 * (n : ℝ) * L ^ 2 ≤ n * L ^ 3 := by
        have hL : 123 ≤ L := by dsimp [L]; linarith [p.large]
        linarith only [mul_le_mul_of_nonneg_right hL (mul_nonneg nn (sq_nonneg L))]
      _ ≤ ((4 * n : ℕ) : ℝ) * (log ((4 * n : ℕ) : ℝ)) ^ 3 := by
        apply mul_le_mul _ (pow_le_pow_left₀ p.log_pos.le lr 3) (pow_nonneg p.log_pos.le 3)
          (Nat.cast_nonneg _)
        exact_mod_cast (by omega : n ≤ 4 * n)

end IterationBounds

/-!
## The sequence in Proposition 3

The construction records the exact seed and the two matrices chosen at
every step. Thus the recurrence refers to the sequence itself, including
the transpose before each amplification.
-/

section Tower

open Matrix Real Filter
open scoped Matrix.L2OpNorm

def sourceOrder (n₀ i : ℕ) := 4 ^ i * n₀

@[simp] theorem sourceOrder_zero (n₀ : ℕ) : sourceOrder n₀ 0 = n₀ := by simp [sourceOrder]

theorem sourceOrder_succ (n₀ i : ℕ) : sourceOrder n₀ (i + 1) = 4 * sourceOrder n₀ i := by
  simp only [sourceOrder, pow_succ]
  ring

theorem sourceOrder_ge (n₀ i : ℕ) : n₀ ≤ sourceOrder n₀ i :=
  Nat.le_mul_of_pos_left _ (by positivity)

theorem sourceOrder_dyadic {n₀ : ℕ} (h : ∃ a : ℕ, n₀ = 2 ^ a) (i : ℕ) :
    ∃ b : ℕ, sourceOrder n₀ i = 2 ^ b := by
  obtain ⟨a, e⟩ := h
  refine ⟨2 * i + a, ?_⟩
  rw [sourceOrder, e, pow_add, pow_mul]; rfl

structure Tower (n₀ : ℕ) (A : ℕ → Mat) : Prop where
  large : ∀ i, LargeSource (sourceOrder n₀ i)
  initial : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ A 0 = seed t ∧ ‖leading (A 0) n₀‖ = alpha n₀
  state : ∀ i, SourceState (A i) (sourceOrder n₀ i)
  next : ∀ i, ∃ W Q, AmplifierData (tr (A i)) W Q (sourceOrder n₀ i) ∧
    A (i + 1) = amplifier (tr (A i)) W Q (sourceOrder n₀ i)

theorem tower_exists : ∀ᶠ n₀ : ℕ in atTop, ∃ A : ℕ → Mat, Tower n₀ A := by
  classical
  obtain ⟨N, b⟩ := eventually_atTop.mp eventually_large_source
  filter_upwards [eventually_ge_atTop N] with n₀ hn
  have l (i : ℕ) := b _ (hn.trans (sourceOrder_ge n₀ i))
  obtain ⟨t, t0, t1, e, h⟩ := seed_state (b _ hn)
  let T (i : ℕ) := {X : Mat // SourceState X (sourceOrder n₀ i)}
  have step (i : ℕ) (x : T i) : ∃ y : T (i + 1), ∃ W Q,
      AmplifierData (tr x.val) W Q (sourceOrder n₀ i) ∧
      y.val = amplifier (tr x.val) W Q (sourceOrder n₀ i) := by
    have s := x.property
    obtain ⟨W, Q, g⟩ := SU.choose_amplifier (l i).toParameters (tr x.val) (cp_tr s.cp)
      s.first (by rw [leading_tr_norm]; exact s.lower)
    refine ⟨⟨_, ?_⟩, W, Q, g, rfl⟩
    rw [sourceOrder_succ]
    exact (state_step (l i) s g).1
  choose f hf using step
  let z : T 0 := ⟨seed t, by rw [sourceOrder_zero]; exact h⟩
  let chain : ∀ i, T i := Nat.rec (motive := T) z f
  exact ⟨fun i => (chain i).val, l, ⟨t, t0, t1, by simp [chain, z], by simpa [chain, z] using e⟩,
    fun i => (chain i).property,
    fun i => hf i (chain i)⟩

namespace Tower
variable {n₀ : ℕ} {A : ℕ → Mat} (z : Tower n₀ A)
include z

theorem order_tendsto : Tendsto (sourceOrder n₀) atTop atTop := by
  have pos : 0 < n₀ := by simpa using (z.large 0).positive
  apply tendsto_atTop.2
  intro m
  filter_upwards [eventually_ge_atTop m] with i hi
  calc
    m ≤ i := hi
    _ ≤ 2 ^ i := Nat.lt_two_pow_self.le
    _ ≤ 4 ^ i := Nat.pow_le_pow_left (by decide) _
    _ ≤ _ := Nat.le_mul_of_pos_right _ pos

/-- The little-o estimate along the actual inputs of the iteration. -/
theorem lambda_littleO :
    (fun i => (sourceOrder n₀ i : ℝ) /
      amplifierScale (sourceOrder n₀ i) ‖leading (A i) (sourceOrder n₀ i)‖) =o[atTop]
        (fun i => (sourceOrder n₀ i : ℝ)) := by
  apply Asymptotics.isLittleO_iff.mpr
  intro c hc
  filter_upwards [z.order_tendsto.eventually (amplification_loss hc)] with i b
  have e := b _ (z.state i).lower (z.state i).upper
  rw [Real.norm_of_nonneg e.1.le, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact e.2

theorem psi_next (i : ℕ) :
    psi (A (i + 1)) (sourceOrder n₀ (i + 1)) ≤
      264 * (sourceOrder n₀ i : ℝ) ^ (3 / 4 : ℝ) * (log (sourceOrder n₀ i : ℝ)) ^ 8 := by
  obtain ⟨W, Q, h, e⟩ := z.next i
  rw [e, sourceOrder_succ, ← psiLoss_eq (z.large i).positive]
  exact (state_step (z.large i) (z.state i) h).2.1

theorem psi_littleO :
    (fun i => psi (A (i + 1)) (sourceOrder n₀ (i + 1))) =o[atTop]
      (fun i => (sourceOrder n₀ i : ℝ)) := by
  apply Asymptotics.isLittleO_iff.mpr
  intro c hc
  filter_upwards [z.order_tendsto.eventually ((Asymptotics.isLittleO_iff.mp psiLoss_littleO) hc)]
    with i h
  have u := z.psi_next i
  rw [← psiLoss_eq (z.large i).positive] at u
  have t := z.state (i + 1)
  have p := zero_le_one.trans (one_le_psi (z.large (i + 1)).positive t.cp t.first)
  rw [Real.norm_of_nonneg p]
  exact u.trans ((Real.le_norm_self _).trans h)

theorem chi_next (i : ℕ) :
    chi (A (i + 1)) (sourceOrder n₀ (i + 1)) ≤
      123 * sourceOrder n₀ i * (log (sourceOrder n₀ i : ℝ)) ^ 2 := by
  obtain ⟨W, Q, h, e⟩ := z.next i
  rw [e, sourceOrder_succ]
  exact (state_step (z.large i) (z.state i) h).2.2

theorem growth_step (i : ℕ) :
    let n := sourceOrder n₀ i
    amplifierScale n ‖leading (A i) n‖ * growth (A i) n ≤
      growth (A (i + 1)) (sourceOrder n₀ (i + 1)) := by
  intro n
  obtain ⟨W, Q, h, e⟩ := z.next i
  have s := z.state i
  have p := z.large i
  have pos : 0 < amplifierScale n ‖leading (tr (A i)) n‖ := by
    rw [leading_tr_norm]
    exact div_pos (pow_pos p.gpos 2) (lt_of_lt_of_le (div_pos p.apos (by norm_num)) s.lower)
  have b := amplifier_growth h s.first pos
  rw [leading_tr_norm, growth_transpose] at b
  rw [e, sourceOrder_succ]
  exact b

/-- Multiply the lower bounds for the successive transposed amplifications. -/
theorem growth_product (i : ℕ) :
    ∏ j ∈ Finset.range i, quarter (sourceOrder n₀ j) /
      (3 * (log (sourceOrder n₀ j : ℝ)) ^ 3) ≤ growth (A i) (sourceOrder n₀ i) := by
  induction i with
  | zero =>
    rw [Finset.prod_range_zero]
    exact one_le_growth (z.large 0).positive (z.state 0).first
  | succ i ih =>
    have p := z.large i
    have s := z.state i
    have gp := zero_le_one.trans (one_le_growth p.positive s.first)
    have q : 0 < quarter (sourceOrder n₀ i) := exp_pos _
    have lp := p.log_pos
    rw [Finset.prod_range_succ, mul_comm]
    exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans
      ((mul_le_mul_of_nonneg_right (amplification_lower p.toParameters s.lower s.upper).2 gp).trans
        (z.growth_step i))

theorem growth_sum (i : ℕ) :
    ∑ j ∈ Finset.range i, log (quarter (sourceOrder n₀ j) /
      (3 * (log (sourceOrder n₀ j : ℝ)) ^ 3)) ≤ log (growth (A i) (sourceOrder n₀ i)) := by
  have pos (j : ℕ) : 0 < quarter (sourceOrder n₀ j) /
      (3 * (log (sourceOrder n₀ j : ℝ)) ^ 3) :=
    div_pos (exp_pos _) (mul_pos (by norm_num) (pow_pos (z.large j).log_pos 3))
  have bound := Real.log_le_log (Finset.prod_pos fun j _ => pos j) (z.growth_product i)
  rw [Real.log_prod _ _ (fun j _ => (pos j).ne')] at bound
  exact bound

end Tower

end Tower

/-! Proposition 3. Growth on the sequence of real source matrices. -/

section RealSources

open Matrix Real Filter
open scoped Matrix.L2OpNorm

variable {n₀ : ℕ} {A : ℕ → Mat}

theorem sourceOrder_log (hn : 0 < n₀) (i : ℕ) :
    log (sourceOrder n₀ i : ℝ) = log (n₀ : ℝ) + i * log 4 := by
  rw [sourceOrder, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, add_comm]

theorem one_le_log_four : (1 : ℝ) ≤ log 4 := by
  rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
  linarith [Real.exp_one_lt_d9]

/-- Bound the displayed sum in Proposition 3 term by term, with u = log n₀ and v = log 4.
In the loss term replace each log log nⱼ by log log nᵢ. -/
theorem amplification_sum (u v : ℝ) (hu : 0 < u) (hv : 0 ≤ v) (i : ℕ) :
    i * u / 4 + (i : ℝ) * (i - 1) * v / 8 - i * (3 * log (u + i * v) + log 3) ≤
      ∑ j ∈ Finset.range i, ((u + j * v) / 4 - 3 * log (u + j * v) - log 3) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have hpos : 0 < u + (i : ℝ) * v := by positivity
    have hm := Real.log_le_log hpos (show u + (i : ℝ) * v ≤ u + (i + 1 : ℝ) * v by linarith)
    nlinarith only [ih, mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ i + 1 by positivity)]

/-- Completing the square yields the leading coefficient 1/(16 log 2) in Proposition 3. -/
theorem quadratic_term (u : ℝ) (j : ℕ) :
    j * u / 4 + (j : ℝ) * (j - 1) * Real.log 4 / 8 =
      ((u + j * Real.log 4) ^ 2 - u ^ 2) / (16 * Real.log 2) - j * Real.log 4 / 8 := by
  rw [show Real.log 4 = 2 * Real.log 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num]
  field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))]; ring

namespace Tower

variable (z : Tower n₀ A)
include z

theorem base_large : LargeSource n₀ := by simpa using z.large 0

theorem cumulative_growth (i : ℕ) :
    let L := log (sourceOrder n₀ i : ℝ)
    (L ^ 2 - (log (n₀ : ℝ)) ^ 2) / (16 * log 2) - 6 * L * log L ≤
      log (growth (A i) (sourceOrder n₀ i)) := by
  have p := z.base_large
  have term (j : ℕ) :
      log (quarter (sourceOrder n₀ j) / (3 * (log (sourceOrder n₀ j : ℝ)) ^ 3)) =
        (log (n₀ : ℝ) + j * log 4) / 4 - 3 * log (log (n₀ : ℝ) + j * log 4) - log 3 := by
    have q : 0 < quarter (sourceOrder n₀ j) := exp_pos _
    have lp := (z.large j).log_pos
    rw [← sourceOrder_log p.positive, Real.log_div q.ne' (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, quarter, Real.log_exp]
    ring
  have total := z.growth_sum i
  simp_rw [term] at total
  have b := (amplification_sum _ _ p.log_pos (by linarith [one_le_log_four]) i).trans total
  rw [quadratic_term, ← sourceOrder_log p.positive] at b
  intro L
  have l1 : 1 ≤ log L := by
    have hp := (z.large i).logLarge
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hp
  have order : L = log (n₀ : ℝ) + i * log 4 := sourceOrder_log p.positive i
  have iv : (i : ℝ) * log 4 ≤ L := by linarith only [order, p.log_pos]
  have ii : (i : ℝ) ≤ L := by
    apply le_trans _ iv
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) one_le_log_four
  have l3 : log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have lp : 0 ≤ L := (Nat.cast_nonneg i).trans ii
  apply le_trans _ b
  change _ ≤ (L ^ 2 - (log (n₀ : ℝ)) ^ 2) / (16 * log 2) -
    i * log 4 / 8 - i * (3 * log L + log 3)
  linarith only [iv, ii, lp, mul_le_mul_of_nonneg_left l1 lp,
    mul_le_mul_of_nonneg_right ii (by linarith : 0 ≤ log L),
    mul_le_mul_of_nonneg_left l3 (Nat.cast_nonneg i)]

end Tower

theorem Tower.growth_eventually (z : Tower n₀ A) :
    ∀ᶠ i : ℕ in atTop, let n := sourceOrder n₀ i
      (log (n : ℝ)) ^ 2 / (16 * log 2) - 7 * log (n : ℝ) * log (log (n : ℝ)) ≤ log (growth (A i) n) := by
  let b := (log (n₀ : ℝ)) ^ 2 / (16 * log 2)
  filter_upwards [eventually_ge_atTop ⌈b⌉₊] with i hi
  let L := log (sourceOrder n₀ i : ℝ)
  have h : b ≤ (i : ℝ) := (Nat.le_ceil b).trans (by exact_mod_cast hi)
  have hl : (i : ℝ) ≤ L := by
    have a := le_mul_of_one_le_right (Nat.cast_nonneg i) one_le_log_four
    exact a.trans ((le_add_of_nonneg_left z.base_large.log_pos.le).trans_eq
      (sourceOrder_log z.base_large.positive i).symm)
  have l1 : 1 ≤ log L := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (z.large i).logLarge
  intro n
  apply le_trans _ (z.cumulative_growth i)
  change L ^ 2 / (16 * log 2) - 7 * L * log L ≤ (L ^ 2 - (log (n₀ : ℝ)) ^ 2) / (16 * log 2) - 6 * L * log L
  rw [sub_div]
  have f : b ≤ L * log L :=
    (h.trans hl).trans (le_mul_of_one_le_right ((Nat.cast_nonneg i).trans hl) l1)
  unfold b at f
  linarith only [f]

/-- Convert the logarithmic estimate to the base-two exponent used in the paper. -/
theorem growth_power_iff {x g : ℝ} (hx : 0 < x) (hg : 0 < g) (k C : ℝ) :
    x ^ (1 / k * logb 2 x - C * log (log x)) ≤ g ↔
      (log x) ^ 2 / (k * log 2) - C * log x * log (log x) ≤ log g := by
  rw [← Real.log_le_log_iff (by positivity) hg, Real.log_rpow hx, Real.logb]
  ring_nf

/-- Proposition 3 (prop:real). The implicit constant in the error
term can be taken to be 7. The tower records all the choices in the proof. -/
theorem real_sources : ∀ᶠ n₀ : ℕ in atTop, (∃ a : ℕ, n₀ = 2 ^ a) →
    ∃ A : ℕ → Mat, Tower n₀ A ∧
      (∀ i, let n := sourceOrder n₀ i
        CP (A i) n ∧ |A i 0 0| = 1 ∧ psi (A i) n ≤ n ∧ ∃ b : ℕ, n = 2 ^ b) ∧
      ∀ᶠ i : ℕ in atTop, let n := sourceOrder n₀ i
        (n : ℝ) ^ (1 / 16 * logb 2 n - 7 * log (log (n : ℝ))) ≤ growth (A i) n := by
  filter_upwards [tower_exists] with n₀ h
  intro dyadic
  obtain ⟨A, z⟩ := h
  refine ⟨A, z, fun i => ⟨(z.state i).cp, (z.state i).first, (z.state i).psi_bound,
    sourceOrder_dyadic dyadic i⟩, ?_⟩
  filter_upwards [z.growth_eventually] with i bound
  have hg := zero_lt_one.trans_le (one_le_growth (z.large i).positive (z.state i).first)
  exact (growth_power_iff (z.large i).npos hg 16 7).2 bound

end RealSources

end HadamardQuasipoly
