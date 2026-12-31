import HadamardQuasipoly.Maxima
import HadamardQuasipoly.Order
import HadamardQuasipoly.Transfer

/-!
# Theorem 1 and the growth consequences in the introduction
-/

noncomputable section

namespace HadamardQuasipoly

/-! Use the order budget to transfer the sign matrix to the prescribed order. -/

section Prescribed

open Real Filter
variable {n m N a b : ℕ}

theorem prescribed_transfer (T : Mat) (hm : 0 < m) (cp : CP T m)
    (sign : SignMatrix T m) (cap : psi T m ≤ (m : ℝ) ^ 2)
    (order : HadamardOrder b) (prod : N = b * 2 ^ a) (wide : 2 ^ a ≤ b)
    (hl : 1 ≤ log (2 * (N : ℝ)))
    (budget : 16 * (dyadicCeil m : ℝ) ^ 2 * m ^ 6 * log (2 * (N : ℝ)) ≤ 2 ^ a) :
    Witness N (growth T m) := by
  let q := dyadicCeil m
  have dq : ∃ c : ℕ, q = 2 ^ c := ⟨_, rfl⟩
  have mq : m ≤ q := (dyadicCeil_bounds hm).1
  have pos := hm.trans_le mq
  have bud : 16 * (q : ℝ) ^ 2 * m ^ 6 * log (2 * (N : ℝ)) ≤ ((2 ^ a : ℕ) : ℝ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using budget
  obtain ⟨s, ds, eq⟩ := dyadic_quotient dq (square_budget hm hl bud)
  have hs : 1 ≤ s := by obtain ⟨k, rfl⟩ := ds; exact Nat.one_le_pow k 2 (by decide)
  have first := (sign 0 hm 0 hm).abs_eq_one
  have pp := zero_le_one.trans (one_le_psi hm cp first)
  have enough := transfer_budget pos eq hl pp cap bud
  have total : b * s * q ^ 2 = N := by rw [mul_assoc, eq, prod]
  obtain ⟨K, hK⟩ := order.2
  obtain ⟨H, had, c, planted⟩ := transfer hm T cp sign ds dq mq K hK (eq.le.trans wide)
    (by rw [total]; exact enough)
  rw [← total]
  exact ⟨H, c, had, (le_mul_of_one_le_left (zero_le_one.trans (one_le_growth hm first))
    (by exact_mod_cast hs : (1 : ℝ) ≤ s)).trans planted.2.2.2⟩

/-- Fix a dyadic seed and starting index for Propositions 2 and 3. -/
theorem ready_sources : ∃ n₀ i₀ : ℕ, ∃ A : ℕ → Mat, Tower n₀ A ∧
    ∀ i ≥ i₀, let n := sourceOrder n₀ i
      (n : ℝ) ^ (1 / 16 * logb 2 n - 7 * log (log (n : ℝ))) ≤ growth (A i) n ∧
      ∃ T, CP T (signOrder n) ∧ SignMatrix T (signOrder n) ∧
        growth (A i) n ≤ growth T (signOrder n) ∧ psi T (signOrder n) ≤ (signOrder n : ℝ) ^ 2 := by
  obtain ⟨M, b⟩ := eventually_atTop.mp (real_sources.and sign_encoding)
  let n₀ := 2 ^ M
  have h : M ≤ n₀ := (Nat.lt_two_pow_self).le
  obtain ⟨A, z, s, e⟩ := (b n₀ h).1 ⟨M, rfl⟩
  obtain ⟨i₀, g⟩ := eventually_atTop.mp e
  refine ⟨n₀, i₀, A, z, fun i hi => ⟨g i hi, ?_⟩⟩
  obtain ⟨cp, first, ps, _⟩ := s i
  exact (b _ (h.trans (sourceOrder_ge n₀ i))).2 _ cp first ps

theorem fit_source {A : Mat} (p : LargeSource n)
    (encoded : ∃ T, CP T (signOrder n) ∧ SignMatrix T (signOrder n) ∧
      growth A n ≤ growth T (signOrder n) ∧ psi T (signOrder n) ≤ (signOrder n : ℝ) ^ 2)
    (order : HadamardOrder b) (prod : N = b * 2 ^ a) (wide : 2 ^ a ≤ b)
    (large : orderConstant ≤ (log (N : ℝ)) ^ 7) (logs : 1 ≤ log (N : ℝ))
    (fit : (n : ℝ) ≤ sizeLimit N (2 ^ a)) : growth A n ≤ gammaHad N := by
  obtain ⟨T, cp, sign, growth_ge, cap⟩ := encoded
  have hb := order.1
  have hr : 0 < (2 : ℕ) ^ a := by positivity
  have hn : 0 < N := prod.symm ▸ Nat.mul_pos hb hr
  have nr : 2 ^ a ≤ N := prod.symm ▸ Nat.le_mul_of_pos_left _ hb
  have nN := fit_le logs hr p.positive nr fit
  have hl : 1 ≤ log (2 * (N : ℝ)) :=
    logs.trans (Real.log_le_log (by positivity) (by linarith [Nat.cast_nonneg N (α := ℝ)]))
  have enough := budget_fits p.positive (by linarith [p.logFloor]) nN large
    (dyadicCeil_bounds (signOrder_pos n)).2 fit
  rw [Nat.cast_pow, Nat.cast_ofNat] at enough
  have w := prescribed_transfer T (signOrder_pos n) cp sign cap order prod wide hl enough
  exact growth_ge.trans (witness_le hn w)

end Prescribed

section Theorem

open Real Filter

/-- Pass from the source order to N. With u = log n, R = log r and L = log N,
maximality of n and the dyadic split give L − 16u ≤ 82 log L. -/
theorem growth_coefficient {u R L : ℝ} (hu : 1 ≤ u) (ul : u ≤ L) (ll : 1 ≤ log L)
    (fit : R / 8 - 3 * log L - log 4 < u) (large : L / 2 ≤ log 2 + R) :
    L ^ 2 / (4096 * log 2) - 8 * L * log L ≤ u ^ 2 / (16 * log 2) - 7 * u * log u := by
  have lp := zero_le_one.trans (hu.trans ul)
  have p : 0 < log 2 := by linarith [Real.log_two_gt_d9]
  have l4 : log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  have diff : L - 16 * u ≤ 82 * log L := by
    linarith only [fit, large, l4, ll, Real.log_two_lt_d9]
  have loss := mul_le_mul diff (by linarith : L + 16 * u ≤ 17 * L)
    (by linarith : 0 ≤ L + 16 * u) (by linarith)
  have leading : L ^ 2 / (4096 * log 2) ≤ u ^ 2 / (16 * log 2) + L * log L := by
    rw [div_le_iff₀ (by positivity), add_mul,
      show u ^ 2 / (16 * log 2) * (4096 * log 2) = 256 * u ^ 2 by field_simp; ring]
    nlinarith only [loss, mul_le_mul_of_nonneg_right
      (by linarith [Real.log_two_gt_d9] : 1394 ≤ 4096 * log 2)
      (mul_nonneg lp (zero_le_one.trans ll))]
  have slack := mul_le_mul ul (Real.log_le_log (zero_lt_one.trans_le hu) ul) (Real.log_nonneg hu) lp
  linarith only [leading, slack]

/-- The prescribed-order bound, with the universal error coefficient 8. -/
theorem main_bound : ∀ᶠ N : ℕ in atTop, Eligible N →
    (N : ℝ) ^ (1 / 4096 * logb 2 N - 8 * log (log (N : ℝ))) ≤ gammaHad N := by
  obtain ⟨n₀, i₀, A, z, ready⟩ := ready_sources
  have available := limit_large (by norm_num : (0 : ℝ) < 1 / 2) (z.large i₀).positive
  filter_upwards [budget_eventually, available] with N size enough
  intro h
  have hp : 0 < (N : ℝ) := by exact_mod_cast h.order.1
  have hl : 1 ≤ log (N : ℝ) := by linarith [size.1, Real.exp_one_gt_d9]
  have ll : 1 ≤ log (log (N : ℝ)) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) size.1
  obtain ⟨a, b, prod, order, wide, large, _⟩ := factor_order h
  let r : ℕ := 2 ^ a
  have rp : 0 < r := by unfold r; positivity
  have rN : r ≤ N := prod.symm ▸ Nat.le_mul_of_pos_left _ order.1
  obtain ⟨i, ge, fit, next, _⟩ := choose_source_index z.base_large.positive
    (enough r (by rw [← Real.sqrt_eq_rpow]; exact large))
  let n := sourceOrder n₀ i
  have p := z.large i
  have nN := fit_le hl rp p.positive rN fit
  obtain ⟨growth, encoded⟩ := ready i ge
  have planted := fit_source p encoded order prod wide size.2 hl fit
  refine le_trans ?_ (growth.trans planted)
  have lower : log (N : ℝ) / 2 ≤ log 2 + log (r : ℝ) := by
    have e := Real.log_le_log (Real.sqrt_pos.2 hp) large
    rw [Real.log_sqrt hp.le, Real.log_mul (by norm_num) (by positivity)] at e
    exact e
  have ln : 1 ≤ log (n : ℝ) := le_trans (by norm_num) p.logFloor
  have coef := growth_coefficient ln (Real.log_le_log p.npos (by exact_mod_cast nN))
    ll (log_fit hl rp p.positive fit next).1 lower
  have np : 0 < (n : ℝ) := p.npos
  apply (growth_power_iff hp (by positivity) 4096 8).2
  rw [Real.log_rpow np, Real.logb]
  exact coef.trans_eq (by ring)

/-- Theorem 1 (thm:main). One threshold works for all h and d with h ≤ 2^d. -/
theorem hadamard_growth : ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ h d : ℕ,
    HadamardOrder h → N = h * 2 ^ d → h ≤ 2 ^ d →
      (N : ℝ) ^ (1 / 4096 * logb 2 N - C * log (log (N : ℝ))) ≤ gammaHad N := by
  obtain ⟨N₀, bound⟩ := eventually_atTop.mp main_bound
  exact ⟨8, N₀, fun N hN h d ho eq large => bound N hN ⟨h, d, ho, eq, large⟩⟩

end Theorem

/-! Consequences in the introduction for eligible, fixed-factor and dyadic orders. -/

section Consequences

open Real Filter

private theorem gamma_upper_simple {n : ℕ} (hn : 0 < n) (logn : 2 ≤ log (n : ℝ)) :
    gammaHad n ≤ (n : ℝ) ^ log (n : ℝ) := by
  obtain ⟨a, b⟩ := gammaHad_wilkinson hn
  apply (a.trans b).trans
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_sqrt hp.le, Real.log_rpow hp, Real.log_rpow hp]
  nlinarith [Real.log_two_lt_d9]

/-- Quasipolynomial growth along the orders in Theorem 1. -/
theorem quasipolynomial : ∀ᶠ N : ℕ in atTop, Eligible N →
    (N : ℝ) ^ (1 / 8192 * logb 2 N) ≤ gammaHad N ∧
      gammaHad N ≤ (N : ℝ) ^ log (N : ℝ) := by
  have l2 : 0 < log 2 := by linarith [Real.log_two_gt_d9]
  have t := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have e := Real.isLittleO_log_id_atTop.bound (by positivity : 0 < 1 / (65536 * log 2))
  filter_upwards [main_bound, t.eventually_ge_atTop 2, t.eventually e] with N b g l
  intro order
  change 2 ≤ log (N : ℝ) at g
  have hn := order.order.1
  refine ⟨le_trans ?_ (b order), gamma_upper_simple hn g⟩
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
  change ‖log (log (N : ℝ))‖ ≤ 1 / (65536 * log 2) * ‖log (N : ℝ)‖ at l
  rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ log (N : ℝ))),
    Real.norm_of_nonneg (by linarith : 0 ≤ log (N : ℝ))] at l
  rw [Real.logb]
  linear_combination 8 * l

theorem fixed_factor {h : ℕ} (hh : HadamardOrder h) :
    ∀ᶠ d : ℕ in atTop, let n := h * 2 ^ d
      (log (n : ℝ)) ^ 2 / (4096 * log 2) - 8 * log (n : ℝ) * log (log (n : ℝ)) ≤ log (gammaHad n) := by
  obtain ⟨M, b⟩ := eventually_atTop.mp main_bound
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop h] with d hd hdh
  intro n
  have p : d ≤ 2 ^ d := Nat.lt_two_pow_self.le
  have nM : M ≤ n := (hd.trans p).trans (Nat.le_mul_of_pos_left _ hh.1)
  have eligible : Eligible n := ⟨h, d, hh, rfl, hdh.trans p⟩
  have hn : 0 < (n : ℝ) := by exact_mod_cast eligible.order.1
  have gp := zero_lt_one.trans_le (gammaHad_ge_one eligible.order)
  exact (growth_power_iff hn gp 4096 8).1 (b n nM eligible)

theorem order_one : HadamardOrder 1 := by
  refine ⟨by decide, fun _ _ => 1, fun _ _ => Or.inl rfl, ?_⟩
  intro i j
  simp [Subsingleton.elim i j]

/-- The lower bound 2^(d²/4096 − O(d log d)) in the introduction. -/
theorem dyadic_growth : ∀ᶠ d : ℕ in atTop,
    (2 : ℝ) ^ ((d : ℝ) ^ 2 / 4096 - 8 * d * log (d : ℝ)) ≤ gammaHad (2 ^ d) := by
  filter_upwards [fixed_factor order_one, eventually_gt_atTop 0] with d b hd
  have hh : HadamardOrder (2 ^ d) := by simpa using order_one.doublePow d
  have gp := zero_lt_one.trans_le (gammaHad_ge_one hh)
  have l2 : 0 < log 2 := by linarith [Real.log_two_gt_d9]
  have dp : 0 < (d : ℝ) := by positivity
  apply (Real.log_le_log_iff (by positivity) gp).mp
  rw [Real.log_rpow (by norm_num)]
  simp only [one_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at b
  apply le_trans _ b
  have h := Real.log_le_log (by positivity : 0 < (d : ℝ) * log 2)
    (mul_le_of_le_one_right dp.le (by linarith [Real.log_two_lt_d9] : log 2 ≤ 1))
  rw [show ((d : ℝ) * log 2) ^ 2 / (4096 * log 2) = (d : ℝ) ^ 2 / 4096 * log 2 by field_simp; ring]
  nlinarith only [mul_le_mul_of_nonneg_left h (mul_nonneg dp.le l2.le)]

end Consequences

end HadamardQuasipoly
