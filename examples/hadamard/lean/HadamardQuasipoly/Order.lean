import HadamardQuasipoly.Encoding
import HadamardQuasipoly.Sources

/-!
# Dyadic choices and the available order for the sign matrix
-/

noncomputable section

namespace HadamardQuasipoly

/-! The two dyadic roundings used to attain the prescribed order in Theorem 1. -/

section Order

open Real
/-- Least dyadic ceiling of a positive integer. -/
def dyadicCeil (n : ℕ) := 2 ^ (Nat.log2 (n - 1) + (if 1 < n then 1 else 0))

theorem dyadicCeil_bounds {n : ℕ} (h : 0 < n) : n ≤ dyadicCeil n ∧ dyadicCeil n < 2 * n := by
  by_cases hn : 1 < n
  · have e := Nat.lt_log2_self (n := n - 1)
    have f := Nat.log2_self_le (n := n - 1) (by omega)
    simp only [dyadicCeil, if_pos hn, pow_succ] at *
    omega
  · obtain rfl : n = 1 := by omega
    norm_num [dyadicCeil, Nat.log2]

theorem dyadicCeil_least {n q : ℕ} (hn : 0 < n) (nq : n ≤ q) (hq : ∃ c : ℕ, q = 2 ^ c) :
    dyadicCeil n ≤ q := by
  obtain ⟨c, rfl⟩ := hq
  have h := (dyadicCeil_bounds hn).2
  unfold dyadicCeil at *
  apply Nat.pow_le_pow_right (by decide)
  by_contra! e
  have b := Nat.pow_le_pow_right (by decide : 0 < 2) e
  rw [pow_succ] at b
  omega

theorem HadamardOrder.doublePow {h : ℕ} (hs : HadamardOrder h) (a : ℕ) :
    HadamardOrder (h * 2 ^ a) := by
  induction a with
  | zero => simpa using hs
  | succ a ih =>
    rw [pow_succ, ← mul_assoc, mul_comm _ 2]
    obtain ⟨hp, K, hK⟩ := ih
    exact ⟨by omega, double K, had_double K hK⟩

/-- Orders to which Theorem 1 applies. -/
def Eligible (N : ℕ) : Prop :=
  ∃ h d : ℕ, HadamardOrder h ∧ N = h * 2 ^ d ∧ h ≤ 2 ^ d

theorem Eligible.order {N : ℕ} (h : Eligible N) : HadamardOrder N := by
  obtain ⟨h, d, s, rfl, _⟩ := h
  exact s.doublePow d

def splitExponent (N d : ℕ) := Nat.findGreatest (fun j : ℕ => (2 ^ j) ^ 2 ≤ N) d

theorem split_maximal {N d : ℕ} (hn : 0 < N) :
    splitExponent N d ≤ d ∧ (2 ^ splitExponent N d) ^ 2 ≤ N ∧
      ∀ j ≤ d, (2 ^ j) ^ 2 ≤ N → j ≤ splitExponent N d := by
  exact ⟨Nat.findGreatest_le _, Nat.findGreatest_spec (P := fun j : ℕ => (2 ^ j) ^ 2 ≤ N) (Nat.zero_le d)
    (by simpa using (show 1 ≤ N from hn)), fun _ hj e => Nat.le_findGreatest hj e⟩

theorem split_size {N d : ℕ} (hn : 0 < N) (hd : √N ≤ (2 : ℝ) ^ d) :
    √N ≤ 2 * 2 ^ splitExponent N d := by
  let a := splitExponent N d
  obtain ⟨ad, _, maximal⟩ := split_maximal (d := d) hn
  rcases ad.eq_or_lt with e | lt
  · rw [e]
    linarith only [hd, show 0 ≤ (2 : ℝ) ^ d by positivity]
  · have b : N < (2 ^ (a + 1)) ^ 2 := lt_of_not_ge fun e =>
      (Nat.not_succ_le_self a) (maximal (a + 1) lt e)
    have c : √N ≤ (2 : ℝ) ^ (a + 1) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      exact_mod_cast b.le
    rw [pow_succ] at c
    exact c.trans_eq (mul_comm _ _)

/-- The largest admissible dyadic divisor lies between √N / 2 and √N. -/
theorem factor_order {N : ℕ} (h : Eligible N) :
    ∃ a b : ℕ, let r := 2 ^ a
      N = b * r ∧ HadamardOrder b ∧ r ≤ b ∧ √N ≤ 2 * (r : ℝ) ∧ (r : ℝ) ≤ √N := by
  have hn := h.order.1
  obtain ⟨u, d, order, eq, large⟩ := h
  let a := splitExponent N d
  let b := u * 2 ^ (d - a)
  have hm := split_maximal (d := d) hn
  have prod : N = b * 2 ^ a := by
    unfold b
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hm.1]
    exact eq
  refine ⟨a, b, prod, order.doublePow _, ?_, ?_, ?_⟩
  · have r : (2 ^ a) ^ 2 ≤ b * 2 ^ a := hm.2.1.trans_eq prod
    rw [sq] at r
    exact le_of_mul_le_mul_right r (by positivity)
  · have bound : N ≤ (2 ^ d) ^ 2 := by
      rw [eq, sq]
      exact Nat.mul_le_mul_right _ large
    have hd : √N ≤ (2 : ℝ) ^ d := by
      apply (Real.sqrt_le_iff).2
      exact ⟨by positivity, by exact_mod_cast bound⟩
    simpa only [Nat.cast_pow, Nat.cast_ofNat, a] using split_size hn hd
  · apply Real.le_sqrt_of_sq_le
    exact_mod_cast hm.2.1

theorem dyadic_quotient {a q : ℕ} (hq : ∃ c : ℕ, q = 2 ^ c) (hr : q ^ 2 ≤ 2 ^ a) :
    ∃ s : ℕ, (∃ e : ℕ, s = 2 ^ e) ∧ s * q ^ 2 = 2 ^ a := by
  obtain ⟨c, rfl⟩ := hq
  rw [← pow_mul] at hr
  have b : c * 2 ≤ a := by
    by_contra! e
    exact (not_lt.mpr hr) (Nat.pow_lt_pow_right (by decide) e)
  exact ⟨2 ^ (a - c * 2), ⟨_, rfl⟩, by rw [← pow_mul, ← pow_add, Nat.sub_add_cancel b]⟩

end Order

/-!
## Fitting the source sequence into the available power of two

The target for n is r^(1/8)/(log N)^3. It eventually exceeds any
fixed member of the sequence, uniformly in the admissible factorizations.
-/

section SourceSelection

open Real Filter

def sizeLimit (N r : ℕ) : ℝ := (r : ℝ) ^ (1 / 8 : ℝ) / (log (N : ℝ)) ^ 3

theorem sizeLimit_iff {n N r : ℕ} (hl : 0 < log (N : ℝ)) :
    (n : ℝ) ≤ sizeLimit N r ↔ (n : ℝ) ^ 8 * (log (N : ℝ)) ^ 24 ≤ r := by
  have e : ((r : ℝ) ^ (1 / 8 : ℝ)) ^ 8 = r := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  rw [sizeLimit, le_div_iff₀ (by positivity)]
  have f : ((n : ℝ) * (log (N : ℝ)) ^ 3) ^ 8 = (n : ℝ) ^ 8 * (log (N : ℝ)) ^ 24 := by ring
  constructor
  · intro h
    simpa only [f, e] using pow_le_pow_left₀ (by positivity) h 8
  · intro h
    apply le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by positivity)
    rwa [f, e]

theorem limit_large {ε : ℝ} (he : 0 < ε) {m : ℕ} (hm : 0 < m) :
    ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, (N : ℝ) ^ ε ≤ 2 * (r : ℝ) → (m : ℝ) ≤ sizeLimit N r := by
  let C : ℝ := 2 * (m : ℝ) ^ 8
  have cp : 0 < C := by unfold C; positivity
  have t := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have b := (isLittleO_pow_exp_pos_mul_atTop 24 he).bound (one_div_pos.mpr cp)
  filter_upwards [t.eventually b, t.eventually_gt_atTop 0, eventually_gt_atTop 0] with N h hl hn
  intro r hr
  change 0 < log (N : ℝ) at hl
  rw [sizeLimit_iff hl]
  change ‖(log (N : ℝ)) ^ 24‖ ≤ 1 / C * ‖exp (ε * log (N : ℝ))‖ at h
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (exp_pos _).le, mul_comm ε,
    ← Real.rpow_def_of_pos (by positivity), one_div, ← div_eq_inv_mul, le_div_iff₀ cp] at h
  unfold C at h
  linarith only [h, hr]

theorem sourceOrder_strict {n₀ : ℕ} (hn : 0 < n₀) : StrictMono (sourceOrder n₀) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [sourceOrder_succ]
  have := sourceOrder_ge n₀ i
  omega

theorem choose_source_index {n₀ i₀ : ℕ} (hn : 0 < n₀) {x : ℝ}
    (large : (sourceOrder n₀ i₀ : ℝ) ≤ x) :
    ∃ i ≥ i₀, (sourceOrder n₀ i : ℝ) ≤ x ∧ x < 4 * (sourceOrder n₀ i : ℝ) ∧
      ∀ j, (sourceOrder n₀ j : ℝ) ≤ x → j ≤ i := by
  classical
  have mono := sourceOrder_strict hn
  have unb : ∃ i, x < (sourceOrder n₀ i : ℝ) := by
    obtain ⟨i, h⟩ := exists_nat_gt x
    exact ⟨i, h.trans_le (by exact_mod_cast mono.id_le i)⟩
  let a := Nat.find unb
  have lt : x < (sourceOrder n₀ a : ℝ) := Nat.find_spec unb
  have all (j : ℕ) (h : (sourceOrder n₀ j : ℝ) ≤ x) : j < a :=
    mono.lt_iff_lt.mp (by exact_mod_cast h.trans_lt lt)
  have pos := all i₀ large
  refine ⟨a - 1, by omega, le_of_not_gt (Nat.find_min unb (by change a - 1 < a; omega)), ?_,
    fun j h => by have := all j h; omega⟩
  have f := sourceOrder_succ n₀ (a - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ a)] at f
  rw [f, Nat.cast_mul, Nat.cast_ofNat] at lt
  exact lt

theorem log_sizeLimit {N r : ℕ} (hl : 0 < log (N : ℝ)) (hr : 0 < r) :
    log (sizeLimit N r) = log (r : ℝ) / 8 - 3 * log (log (N : ℝ)) := by
  rw [sizeLimit, Real.log_div (by positivity) (by positivity), Real.log_pow,
    Real.log_rpow (by positivity)]
  ring

theorem log_fit {N r n : ℕ} (hl : 1 ≤ log (N : ℝ)) (hr : 0 < r) (hn : 0 < n)
    (lb : (n : ℝ) ≤ sizeLimit N r) (ub : sizeLimit N r < 4 * (n : ℝ)) :
    log (r : ℝ) / 8 - 3 * log (log (N : ℝ)) - log 4 < log (n : ℝ) ∧
    log (n : ℝ) ≤ log (r : ℝ) / 8 - 3 * log (log (N : ℝ)) := by
  have hp := zero_lt_one.trans_le hl
  have a := Real.log_le_log (by positivity) lb
  have b := Real.log_lt_log (lt_of_lt_of_le (by positivity) lb) ub
  rw [log_sizeLimit hp hr] at a b
  rw [Real.log_mul (by norm_num) (by positivity)] at b
  exact ⟨by linarith only [b], a⟩

theorem fit_le {N r n : ℕ} (hl : 1 ≤ log (N : ℝ)) (hr : 0 < r) (hn : 0 < n)
    (rN : r ≤ N) (lb : (n : ℝ) ≤ sizeLimit N r) : n ≤ N := by
  have h := Real.log_le_log (by positivity) lb
  rw [log_sizeLimit (zero_lt_one.trans_le hl) hr] at h
  have e := Real.log_le_log (by positivity : 0 < (r : ℝ)) (by exact_mod_cast rN : (r : ℝ) ≤ N)
  have np : 0 < (N : ℝ) := by exact_mod_cast hr.trans_le rN
  suffices (n : ℝ) ≤ N by exact_mod_cast this
  apply (Real.log_le_log_iff (by positivity) np).mp
  linarith only [h, e, Real.log_nonneg hl, hl]

end SourceSelection

/-! The order budget in the proof of Theorem 1. -/

section Budget

open Real Filter
variable {N n r q m : ℕ}

theorem signOrder_bound (hn : 0 < n) (hl : 1 ≤ log (n : ℝ)) :
    (signOrder n : ℝ) ≤ 50 * n * (log (n : ℝ)) ^ 2 := by
  let L := log (n : ℝ)
  have e : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have d : L / log 2 ≤ 2 * L := by
    have pos : 0 < log 2 := by linarith [Real.log_two_gt_d9]
    rw [div_le_iff₀ pos]
    change 1 ≤ L at hl
    nlinarith [Real.log_two_gt_d9]
  have f : 0 ≤ L / log 2 :=
    div_nonneg (zero_le_one.trans hl) (by linarith [Real.log_two_gt_d9])
  have b : (bits n : ℝ) ≤ 5 * L ^ 2 := by
    apply (Nat.ceil_lt_add_one (sq_nonneg (L / log 2))).le.trans
    change 1 ≤ L at hl
    nlinarith [pow_le_pow_left₀ f d 2]
  rw [signOrder]
  push_cast
  change 1 ≤ L at hl
  change _ ≤ 50 * n * L ^ 2
  nlinarith only [mul_le_mul_of_nonneg_right b (Nat.cast_nonneg n), e,
    mul_le_mul_of_nonneg_left (by nlinarith : 1 ≤ L ^ 2) (Nat.cast_nonneg n)]

def orderConstant : ℝ := 128 * 50 ^ 8

theorem sign_budget (hp : 0 < n) (lo : 1 ≤ log (n : ℝ)) (hn : n ≤ N)
    (hq : q < 2 * signOrder n) :
    16 * (q : ℝ) ^ 2 * (signOrder n : ℝ) ^ 6 * log (2 * (N : ℝ)) ≤
      orderConstant * (n : ℝ) ^ 8 * (log (N : ℝ)) ^ 17 := by
  let m := (signOrder n : ℝ)
  let L := log (N : ℝ)
  have u : log (n : ℝ) ≤ L := Real.log_le_log (by positivity) (by exact_mod_cast hn)
  have a : 1 ≤ L := lo.trans u
  have l : 0 ≤ L := zero_le_one.trans a
  have qmax : (q : ℝ) ≤ 2 * m := by unfold m; exact_mod_cast hq.le
  have mmax : m ≤ 50 * n * L ^ 2 := (signOrder_bound hp lo).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans lo) u 2) (by positivity))
  have np : 0 < (N : ℝ) := by exact_mod_cast hp.trans_le hn
  have x : log (2 * (N : ℝ)) ≤ 2 * L := by
    rw [Real.log_mul (by norm_num) np.ne']
    unfold L at *
    linarith only [a, Real.log_two_lt_d9]
  have m0 : 0 ≤ m := Nat.cast_nonneg _
  have z : 0 ≤ log (2 * (N : ℝ)) := Real.log_nonneg (by
    have : 1 ≤ (N : ℝ) := by exact_mod_cast hp.trans_le hn
    linarith)
  calc
    _ ≤ 16 * (2 * m) ^ 2 * m ^ 6 * (2 * L) := by gcongr
    _ = 128 * m ^ 8 * L := by ring
    _ ≤ 128 * (50 * n * L ^ 2) ^ 8 * L := by gcongr
    _ = orderConstant * (n : ℝ) ^ 8 * L ^ 17 := by unfold orderConstant; ring

theorem budget_fits (hp : 0 < n) (lo : 1 ≤ log (n : ℝ)) (hn : n ≤ N)
    (large : orderConstant ≤ (log (N : ℝ)) ^ 7) (hq : q < 2 * signOrder n)
    (fit : (n : ℝ) ≤ sizeLimit N r) :
    16 * (q : ℝ) ^ 2 * (signOrder n : ℝ) ^ 6 * log (2 * (N : ℝ)) ≤ r := by
  have l := (zero_lt_one.trans_le lo).trans_le
    (Real.log_le_log (by positivity) (by exact_mod_cast hn : (n : ℝ) ≤ N))
  apply (sign_budget hp lo hn hq).trans
  calc
    _ ≤ (log (N : ℝ)) ^ 7 * (n : ℝ) ^ 8 * (log (N : ℝ)) ^ 17 := by gcongr
    _ = (n : ℝ) ^ 8 * (log (N : ℝ)) ^ 24 := by ring
    _ ≤ _ := (sizeLimit_iff l).mp fit

theorem square_budget (hm : 0 < m) (hl : 1 ≤ log (2 * (N : ℝ)))
    (budget : 16 * (q : ℝ) ^ 2 * (m : ℝ) ^ 6 * log (2 * (N : ℝ)) ≤ r) : q ^ 2 ≤ r := by
  have b : 1 ≤ (m : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hm)
  suffices (q : ℝ) ^ 2 ≤ r by exact_mod_cast this
  apply le_trans _ budget
  calc
    _ ≤ 16 * (q : ℝ) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (by norm_num)
    _ ≤ 16 * (q : ℝ) ^ 2 * m ^ 6 := le_mul_of_one_le_right (by positivity) b
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hl

theorem transfer_budget {s : ℕ} (hq : 0 < q) (prod : s * q ^ 2 = r)
    (hl : 1 ≤ log (2 * (N : ℝ))) {P : ℝ} (hp : 0 ≤ P) (cap : P ≤ (m : ℝ) ^ 2)
    (budget : 16 * (q : ℝ) ^ 2 * (m : ℝ) ^ 6 * log (2 * (N : ℝ)) ≤ r) :
    16 * (m : ℝ) ^ 2 * P ^ 2 * log (2 * (N : ℝ)) ≤ s := by
  have lg := zero_le_one.trans hl
  have e : (r : ℝ) = s * (q : ℝ) ^ 2 := by exact_mod_cast prod.symm
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (q : ℝ) ^ 2)
  calc
    _ ≤ 16 * (m : ℝ) ^ 2 * ((m : ℝ) ^ 2) ^ 2 * log (2 * (N : ℝ)) * (q : ℝ) ^ 2 := by gcongr
    _ = 16 * (q : ℝ) ^ 2 * (m : ℝ) ^ 6 * log (2 * (N : ℝ)) := by ring
    _ ≤ _ := budget.trans_eq e

theorem budget_eventually : ∀ᶠ N : ℕ in atTop, exp 1 ≤ log (N : ℝ) ∧
    orderConstant ≤ (log (N : ℝ)) ^ 7 := by
  have t := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually_ge_atTop (exp 1), t.eventually_ge_atTop orderConstant] with N h b
  refine ⟨h, le_trans b ?_⟩
  change exp 1 ≤ log (N : ℝ) at h
  exact le_self_pow₀ (by linarith [Real.exp_one_gt_d9] : 1 ≤ log (N : ℝ)) (by decide)

end Budget

end HadamardQuasipoly
