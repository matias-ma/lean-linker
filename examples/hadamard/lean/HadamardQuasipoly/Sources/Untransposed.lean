import HadamardQuasipoly.Maxima
import HadamardQuasipoly.Sources

/-!
# What goes wrong without the transpose
-/

noncomputable section

namespace HadamardQuasipoly

/-!
## Why the transpose matters

The discussion immediately preceding Proposition 3 concerns the original
iteration. Here the amplifier acts on A itself. The last block column
identifies the first n entries of the last row of the new inverse.
-/

section InverseRow

open Matrix Real SU
open scoped Matrix.L2OpNorm
variable {n : ℕ} {A W Q : Mat}

def firstGroup (n : ℕ) : Fin n ↪ Fin (4 * n) := Fin.castLEEmb (by omega)

def lastGroup (n : ℕ) : Fin n ↪ Fin (4 * n) :=
  ⟨fun i => ⟨3 * n + i.val, by omega⟩, fun i j e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))⟩

theorem final_column (A W Q : Mat) (hn : 0 < n) :
    leading (amplifier A W Q n) (4 * n) * (selector (lastGroup n))ᵀ =
      (gammaScale n / ‖leading A n‖) • ((selector (firstGroup n))ᵀ * leading A n) := by
  rw [select_cols]
  ext i j
  obtain ⟨a, v, ha, e⟩ := coordinate hn i.isLt
  have eq := congrFun (congrFun (block_layout A W Q hn a 3) v) j
  change amplifier A W Q n (a * n + v) (3 * n + j) = _ at eq
  change amplifier A W Q n i (3 * n + j) = _
  rw [e, eq, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  simp only [selector, transpose_apply, Fin.ext_iff, firstGroup, Fin.castLEEmb_apply,
    Fin.coe_castLE, e, ite_mul, zero_mul]
  by_cases az : a = 0
  · subst a
    simp [layout, SU.normalized, Fin.val_inj, div_eq_mul_inv, mul_assoc]
  have ne (l : Fin n) : l.val ≠ a * n + v.val :=
    ne_of_lt (lt_of_lt_of_le l.isLt ((Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero az)).trans
      (Nat.le_add_right _ _)))
  have s : a = 1 ∨ a = 2 ∨ a = 3 := by omega
  rcases s with rfl | rfl | rfl <;> simp only [layout, ne, if_false, Finset.sum_const_zero,
    mul_zero, Matrix.zero_apply]

theorem inverse_first_entries (p : SU.Parameters n) (cp : CP A n)
    (lo : alpha n / 4 ≤ ‖leading A n‖) (h : AmplifierData A W Q n) (i j : Fin n) :
    (leading (amplifier A W Q n) (4 * n))⁻¹ (lastGroup n i) (firstGroup n j) =
      (‖leading A n‖ / gammaScale n) * (leading A n)⁻¹ i j := by
  let M := leading A n
  let G := leading (amplifier A W Q n) (4 * n)
  let c := gammaScale n / ‖M‖
  have un := (Matrix.isUnit_iff_isUnit_det _).mp (leading_unit A (k := n) (fun i hi => (cp i hi).1))
  have ug := (Matrix.isUnit_iff_isUnit_det _).mp (leading_unit (amplifier A W Q n)
    (k := 4 * n) (fun i hi => (h.cp i hi).1))
  have e : (selector (lastGroup n))ᵀ * M⁻¹ = c • (G⁻¹ * (selector (firstGroup n))ᵀ) := by
    have f := congrArg (fun X => G⁻¹ * X * M⁻¹) (final_column A W Q p.positive)
    dsimp only at f
    change G⁻¹ * (G * _) * M⁻¹ = G⁻¹ * (c • (_ * M)) * M⁻¹ at f
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ug, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc G⁻¹ _ M⁻¹, Matrix.mul_assoc _ M M⁻¹,
      Matrix.mul_nonsing_inv _ un, Matrix.mul_one] at f
    exact f
  rw [select_cols] at e
  have col := congrFun (congrFun e (lastGroup n i)) j
  simp only [Matrix.smul_apply, smul_eq_mul, submatrix_apply, id_eq, Matrix.mul_apply,
    transpose_apply, selector, (lastGroup n).injective.eq_iff, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at col
  have a : 0 < ‖M‖ := lt_of_lt_of_le (div_pos p.apos (by norm_num)) lo
  have cp' : 0 < c := div_pos p.gpos a
  change G⁻¹ (lastGroup n i) (firstGroup n j) = ‖M‖ / gammaScale n * M⁻¹ i j
  rw [col, ← mul_assoc, show ‖M‖ / gammaScale n = c⁻¹ from (inv_div _ _).symm,
    inv_mul_cancel₀ cp'.ne', one_mul]

theorem inverse_row_amplification (p : SU.Parameters n) (cp : CP A n)
    (lo : alpha n / 4 ≤ ‖leading A n‖) (h : AmplifierData A W Q n) (i : Fin n) :
    log (n : ℝ) / 4 * rowNorm (leading A n)⁻¹ i ≤
      ‖leading A n‖ / gammaScale n * rowNorm (leading A n)⁻¹ i ∧
    ‖leading A n‖ / gammaScale n * rowNorm (leading A n)⁻¹ i ≤
      rowNorm (leading (amplifier A W Q n) (4 * n))⁻¹ (lastGroup n i) := by
  have gp := p.gpos
  constructor
  · apply mul_le_mul_of_nonneg_right _ (rowNorm_nonneg _ _)
    rw [le_div_iff₀ gp]
    linarith only [lo, p.gamma_id]
  · let G := (leading (amplifier A W Q n) (4 * n))⁻¹
    let r := lastGroup n i
    have b := Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.image (firstGroup n))
      (fun j => sq_nonneg (G r j))
    rw [Finset.sum_image (firstGroup n).injective.injOn] at b
    apply le_of_sq_le_sq _ (rowNorm_nonneg _ _)
    simp only [mul_pow, rowNorm, colNorm, norm_sq_vec, lin_axis, transpose_apply, Finset.mul_sum]
    apply le_trans _ b
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro j _
    change _ = ((leading (amplifier A W Q n) (4 * n))⁻¹ (lastGroup n i) (firstGroup n j)) ^ 2
    rw [inverse_first_entries p cp lo h, mul_pow]

theorem inverse_column_amplification (p : SU.Parameters n) (cp : CP A n)
    (lo : alpha n / 4 ≤ ‖leading A n‖) (h : AmplifierData (tr A) W Q n) (i : Fin n) :
    ‖leading A n‖ / gammaScale n * colNorm (leading A n)⁻¹ i ≤
      rowNorm (leading (amplifier (tr A) W Q n) (4 * n))⁻¹ (lastGroup n i) := by
  have e := (inverse_row_amplification p (cp_tr cp) (by rw [leading_tr_norm]; exact lo) h i).2
  rw [leading_tr_norm, show leading (tr A) n = (leading A n)ᵀ from rfl,
    ← Matrix.transpose_nonsing_inv, rowNorm, transpose_transpose] at e
  exact e

def lastInverseRow (A : Mat) : ℕ → ℝ
  | 0 => 0
  | k + 1 => rowNorm (leading A (k + 1))⁻¹ (Fin.last k)

theorem lastInverseRow_eq (A : Mat) (hn : 0 < n) (i : Fin n) (e : i.val + 1 = n) :
    lastInverseRow A n = rowNorm (leading A n)⁻¹ i := by
  cases n with
  | zero => omega
  | succ k =>
    have : i = Fin.last k := Fin.ext (by simp; omega)
    rw [lastInverseRow, this]

theorem lastInverseRow_pos (hn : 0 < n) (cp : CP A n) : 0 < lastInverseRow A n := by
  cases n with
  | zero => omega
  | succ k =>
    let M := (leading A (k + 1))⁻¹
    let i := Fin.last k
    have ne : M i i ≠ 0 := by
      intro e
      have h : pivot A k * M i i = 1 := last_diagonal cp
      rw [e, mul_zero] at h
      exact zero_ne_one h
    rw [lastInverseRow, rowNorm_eq]
    exact norm_pos_iff.mpr fun e => ne (congrArg (fun v : Vec (k + 1) => v i) e)

theorem lastInverseRow_step (p : SU.Parameters n) (cp : CP A n)
    (lo : alpha n / 4 ≤ ‖leading A n‖) (h : AmplifierData A W Q n) :
    log (n : ℝ) / 4 * lastInverseRow A n ≤ lastInverseRow (amplifier A W Q n) (4 * n) := by
  have hn := p.positive
  let i : Fin n := ⟨n - 1, by omega⟩
  rw [lastInverseRow_eq A hn i (by dsimp [i]; omega),
    lastInverseRow_eq _ (by omega : 0 < 4 * n) (lastGroup n i) (by simp [lastGroup, i]; omega)]
  exact le_trans (inverse_row_amplification p cp lo h i).1 (inverse_row_amplification p cp lo h i).2

end InverseRow

/-!
## Iterating without transposition

For comparison with Proposition 3, the original iteration makes both
the norm of the last row of the inverse and ψ grow faster than any
polynomial in the order. No restriction to a particular choice of W,Q.
-/

section Untransposed

open Matrix Real Filter
open scoped Matrix.L2OpNorm

/-- The state that survives both kinds of amplifier step. -/
structure AmplifierInput (A : Mat) (n : ℕ) : Prop where
  cp : CP A n
  first : |A 0 0| = 1
  lower : alpha n / 4 ≤ ‖leading A n‖
  upper : ‖leading A n‖ ≤ 3 * alpha n

structure Untransposed (n₀ : ℕ) (A : ℕ → Mat) : Prop where
  large : ∀ i, SU.Parameters (sourceOrder n₀ i)
  state : ∀ i, AmplifierInput (A i) (sourceOrder n₀ i)
  next : ∀ i, ∃ W Q, AmplifierData (A i) W Q (sourceOrder n₀ i) ∧
    A (i + 1) = amplifier (A i) W Q (sourceOrder n₀ i)

theorem untransposed_exists :
    ∀ᶠ n₀ : ℕ in atTop, ∃ A : ℕ → Mat, Untransposed n₀ A := by
  classical
  obtain ⟨N, b⟩ := eventually_atTop.mp eventually_large_source
  filter_upwards [eventually_ge_atTop N] with n₀ hn
  have l (i : ℕ) := (b _ (hn.trans (sourceOrder_ge n₀ i))).toParameters
  obtain ⟨t, _, _, _, h⟩ := seed_state (b _ hn)
  let T (i : ℕ) := {X : Mat // AmplifierInput X (sourceOrder n₀ i)}
  have step (i : ℕ) (x : T i) : ∃ y : T (i + 1), ∃ W Q,
      AmplifierData x.val W Q (sourceOrder n₀ i) ∧
      y.val = amplifier x.val W Q (sourceOrder n₀ i) := by
    have s := x.property
    obtain ⟨W, Q, g⟩ := SU.choose_amplifier (l i) x.val s.cp s.first s.lower
    refine ⟨⟨_, ?_⟩, W, Q, g, rfl⟩
    rw [sourceOrder_succ]
    exact ⟨g.cp, g.first, le_trans (by linarith only [(l i).nextUpper]) g.lower,
      g.upper.trans (by linarith only [(l i).nextLower])⟩
  choose f hf using step
  let z : T 0 := ⟨seed t, by rw [sourceOrder_zero]; exact ⟨h.cp, h.first, h.lower, h.upper⟩⟩
  let chain : ∀ i, T i := Nat.rec (motive := T) z f
  exact ⟨fun i => (chain i).val, l, fun i => (chain i).property, fun i => hf i (chain i)⟩

private theorem eventually_doubles {a : ℕ → ℝ} (pos : ∀ i, 0 < a i)
    (step : ∀ᶠ i in atTop, 2 * a i ≤ a (i + 1)) : Tendsto a atTop atTop := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp step
  have lower (j : ℕ) : (2 : ℝ) ^ j * a k ≤ a (k + j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (hk _ (by omega))
  have t : Tendsto (fun j : ℕ => (2 : ℝ) ^ j * a k) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const (pos k)
  apply tendsto_atTop.2
  intro c
  obtain ⟨j, hj⟩ := eventually_atTop.mp (t.eventually_ge_atTop c)
  filter_upwards [eventually_ge_atTop (k + j)] with i hi
  have e : k + (i - k) = i := by omega
  simpa only [e] using (hj (i - k) (by omega)).trans (lower (i - k))

namespace Untransposed

variable {n₀ : ℕ} {A : ℕ → Mat} (z : Untransposed n₀ A)
include z

/-- The factor log n / 4 eventually dominates twice the growth of n^d. -/
theorem inverse_superpolynomial (d : ℕ) :
    Tendsto (fun i => lastInverseRow (A i) (sourceOrder n₀ i) / (sourceOrder n₀ i : ℝ) ^ d)
      atTop atTop := by
  have npos : 0 < n₀ := by simpa using (z.large 0).positive
  apply eventually_doubles
  · intro i
    exact div_pos (lastInverseRow_pos (z.large i).positive (z.state i).cp)
      (pow_pos (z.large i).npos _)
  obtain ⟨k, hk⟩ := exists_nat_gt ((8 : ℝ) * 4 ^ d)
  filter_upwards [eventually_ge_atTop k] with i hi
  have hl : 8 * (4 : ℝ) ^ d ≤ log (sourceOrder n₀ i : ℝ) := by
    rw [sourceOrder_log npos]
    have b := Real.log_nonneg (by exact_mod_cast npos : 1 ≤ (n₀ : ℝ))
    have c : (k : ℝ) ≤ i := by exact_mod_cast hi
    linarith only [b, c, hk, le_mul_of_one_le_right (Nat.cast_nonneg i) one_le_log_four]
  obtain ⟨W, Q, h, e⟩ := z.next i
  let n := sourceOrder n₀ i
  have s := z.state i
  have a := lastInverseRow_step (z.large i) s.cp s.lower h
  have p : 0 < (n : ℝ) := (z.large i).npos
  have b : 2 * (4 : ℝ) ^ d * lastInverseRow (A i) n ≤ log (n : ℝ) / 4 * lastInverseRow (A i) n :=
    mul_le_mul_of_nonneg_right (by dsimp [n]; linarith only [hl])
      (lastInverseRow_pos (z.large i).positive s.cp).le
  rw [e, sourceOrder_succ, Nat.cast_mul, Nat.cast_ofNat, mul_pow, ← mul_div_assoc]
  rw [div_le_div_iff₀ (pow_pos p _) (mul_pos (by positivity) (pow_pos p _))]
  apply le_trans _ (mul_le_mul_of_nonneg_right (b.trans a) (pow_nonneg p.le d))
  apply le_of_eq
  ring

theorem psi_superpolynomial (d : ℕ) :
    Tendsto (fun i => psi (A i) (sourceOrder n₀ i) / (sourceOrder n₀ i : ℝ) ^ d)
      atTop atTop := by
  apply tendsto_atTop.2
  intro c
  filter_upwards [(z.inverse_superpolynomial (d + 1)).eventually_ge_atTop (2 * max c 0)]
    with i hi
  let n := sourceOrder n₀ i
  have p := z.large i
  have s := z.state i
  have h : lastInverseRow (A i) n / (1 + ‖leading (A i) n‖) ≤ psi (A i) n := by
    have r := s.cp
    have hn := p.positive
    change CP _ n at r
    change 0 < n at hn
    generalize n = m at r hn ⊢
    cases m with
    | zero => omega
    | succ k => exact last_row_psi r
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast p.positive
  have b : 1 + ‖leading (A i) n‖ ≤ 2 * n := by
    linarith only [hn, show ‖leading (A i) n‖ ≤ n from s.upper.trans p.alphaSmall]
  have np : 0 < (n : ℝ) := p.npos
  rw [le_div_iff₀ (pow_pos np (d + 1)), pow_succ] at hi
  rw [le_div_iff₀ (pow_pos np d)]
  apply le_trans (mul_le_mul_of_nonneg_right (le_max_left c 0) (pow_nonneg np.le _))
  apply le_trans _ h
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left b (mul_nonneg (le_max_right _ _) (pow_nonneg np.le _))).trans
  apply le_trans _ hi
  apply le_of_eq
  ring

end Untransposed

end Untransposed

end HadamardQuasipoly
