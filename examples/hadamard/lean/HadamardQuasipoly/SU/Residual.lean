import HadamardQuasipoly.SU.Pivots

/-!
# Entry bounds and padded Schur complements
-/

noncomputable section

namespace HadamardQuasipoly.SU

/-!
## Comparing the entries of the amplifier with the proposed pivots

The first two groups use coordinate projections. In the third group, the
trace of the correction is exactly k. Its contribution is the only use of
the stronger interior pivot bound.
-/

section EntryBounds

open Matrix Real
open scoped Matrix.L2OpNorm
variable {n : ℕ} {W Q D : Sq n} {S : ℕ → Sq n}

structure EarlyBounds (W Q D : Sq n) : Prop where
  q : ∀ i j, |alpha n * Qᵀ i j| ≤ 1
  wq : ∀ i j, |alpha n * (W * Q) i j| ≤ 1
  wqt : ∀ i j, |beta n * (W * Qᵀ) i j| ≤ 1
  wt : ∀ i j, |beta n * Wᵀ i j| ≤ 1
  input : ∀ i j, |gammaScale n * D i j| ≤ 1
  first : ∀ k ≤ n, ∀ i j, |(alpha n) ^ 2 * (W * Q * proj n k * Qᵀ) i j| ≤ 1
  second : ∀ k ≤ n, ∀ i j, |(beta n) ^ 2 * (W * Q * proj n k * D) i j| ≤ 1
  third : ∀ k ≤ n, ∀ i j, |(beta n) ^ 2 * (Wᵀ * proj n k * W * Qᵀ) i j| ≤ 1

structure MiddleBounds (W Q D T : Sq n) (s : ℝ) : Prop where
  upper : ∀ i j, |(beta n) ^ 2 * (T * Q * D) i j| ≤ (alpha n) ^ 2 * s
  lower : ∀ i j, |(beta n) ^ 2 * (Qᵀ * Wᵀ * T) i j| ≤ (alpha n) ^ 2 * s
  corner : ∀ i j, |(gammaScale n) ^ 2 * (Qᵀ * correction W T * Q * D) i j| ≤ (alpha n) ^ 2 * s

private theorem abs_scaled {a b x y : ℝ} (ha : 0 ≤ a) (hx : |x| ≤ b) (hy : a * b ≤ y) :
    |a * x| ≤ y := by
  rw [abs_mul, abs_of_nonneg ha]
  exact (mul_le_mul_of_nonneg_left hx ha).trans hy

private theorem centered {x y a b : ℝ} (e : |x - y| ≤ a) (h : |y| ≤ b) : |x| ≤ b + a := by
  have m := abs_add_le y (x - y)
  rw [add_sub_cancel] at m
  exact m.trans (add_le_add h e)

theorem early_bounds (p : Parameters n) (ow : Wᵀ * W = 1) (oq : Qᵀ * Q = 1)
    (flat : ∀ i j, |W i j| ≤ radius n) (en : ∀ i j, |D i j| ≤ 4 / alpha n)
    (dn : ‖D‖ ≤ 1) (t : EntryTests W Q D S) : EarlyBounds W Q D := by
  have q (i j : Fin n) : |Qᵀ i j| ≤ radius n := by simpa [LinearEntry] using t.q i j
  have c (i : Fin n) : colNorm D i ≤ 1 := (colNorm_le _ _).trans dn
  refine ⟨fun i j => abs_scaled p.apos.le (q i j) p.alpha_rad, ?_, ?_,
    fun i j => abs_scaled p.bpos.le (flat j i) p.beta_rad,
    fun i j => abs_scaled p.gpos.le (en i j) p.gamma_small, ?_, ?_, ?_⟩
  · intro i j
    apply abs_scaled p.apos.le _ p.alpha_rad
    simpa [LinearEntry, row_orthogonal ow] using t.wq i j
  · intro i j
    apply abs_scaled p.bpos.le _ p.beta_rad
    simpa [LinearEntry, row_orthogonal ow] using t.wqt i j
  · intro k hk i j
    rcases hk.eq_or_lt with rfl | h
    · rw [proj_all, Matrix.mul_one, Matrix.mul_assoc, mul_eq_one_comm.mp oq, Matrix.mul_one]
      exact abs_scaled (sq_nonneg _) (flat i j) p.square_rad
    apply abs_scaled (sq_nonneg _) _ p.projection_bound
    have a := t.first k h i j
    simp only [QuadraticEntry, transpose_transpose, Matrix.mul_one, proj_trace h.le,
      row_orthogonal ow, col_one, one_mul, mul_one, proj_frob h.le] at a
    apply centered (a.trans _) _
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast h.le)) (by norm_num))
        (sq_nonneg _)
    · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) / n)]
      exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one p.npos).mpr
        (by exact_mod_cast h.le))).trans (flat i j)
  · intro k hk i j
    apply abs_scaled (sq_nonneg _) _ p.beta_square_rad
    have a := t.second k hk i j
    rw [LinearEntry, ← Matrix.mul_assoc, row_orthogonal ow, one_mul] at a
    exact a.trans (mul_le_of_le_one_left p.rpos.le ((proj_col _ _ _).trans (c j)))
  · intro k hk i j
    apply abs_scaled (sq_nonneg _) _ p.beta_square_rad
    rcases hk.eq_or_lt with rfl | h
    · simpa [ow] using q i j
    have a := t.third k h i j
    rw [LinearEntry, Matrix.mul_one, col_one, mul_one] at a
    exact a.trans (mul_le_of_le_one_left p.rpos.le (row_contraction ow _ _))

theorem middle_bounds (p : Parameters n) (ow : Wᵀ * W = 1)
    (en : ∀ i j, |D i j| ≤ 4 / alpha n) (dn : ‖D‖ ≤ 1) (t : EntryTests W Q D S)
    {k : ℕ} (hk : k < n) {s : ℝ} (hs : 0 ≤ s)
    (entries : ∀ i j, |S k i j| ≤ s) (trace : (correction W (S k)).trace = k)
    (floor : 1 ≤ √n * s) (strong : (k : ℝ) ≤ 128 * n * quarter n * s) :
    MiddleBounds W Q D (S k) s := by
  have c (i : Fin n) : colNorm D i ≤ 1 := (colNorm_le _ _).trans dn
  constructor
  · intro i j
    apply abs_scaled (sq_nonneg _) _ (p.middle_side hs)
    refine (t.upper k hk i j).trans (mul_le_mul_of_nonneg_right ?_ p.rpos.le)
    exact (mul_le_of_le_one_right (rowNorm_nonneg _ _) (c j)).trans
      (rowNorm_bound hs entries i)
  · intro i j
    apply abs_scaled (sq_nonneg _) _ (p.middle_side hs)
    have a := t.lower k hk i j
    rw [LinearEntry, Matrix.one_mul, ← Matrix.mul_assoc, row_one, one_mul,
      col_orthogonal_mul (orth_tr ow)] at a
    exact a.trans (mul_le_mul_of_nonneg_right (colNorm_bound hs entries j) p.rpos.le)
  · intro i j
    apply abs_scaled (sq_nonneg _) _ (p.middle_corner hs strong)
    have a := t.last k hk i j
    rw [QuadraticEntry, Matrix.one_mul, Matrix.one_mul, trace, row_one, mul_one] at a
    apply centered (a.trans _) _
    · have b := frob_correction ow hs floor entries
      have h := mul_le_mul (mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 6) (c j))
        (mul_le_mul_of_nonneg_right b (sq_nonneg (radius n)))
        (mul_nonneg (frob_nonneg _) (sq_nonneg _)) (by norm_num)
      exact h.trans (le_of_eq (by ring))
    · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) / n)]
      exact mul_le_mul_of_nonneg_left (en i j) (by positivity)

end EntryBounds

/-!
## Put the sampled orthogonal matrix in complete-pivoting order

Submatrix estimates hold simultaneously, so sorting the pivots requires
no independence from the sample.
-/

section OrthogonalChoice

open Matrix Real Finset
open scoped Matrix.L2OpNorm
variable {n : ℕ}

def extend (X : Sq n) : Mat := fun i j =>
  if h : i < n ∧ j < n then X ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

@[simp] theorem leading_extend (X : Sq n) : leading (extend X) n = X := by
  ext i j
  simp [leading, extend]

theorem orthogonal_permute (U : O n) (p q : Equiv.Perm (Fin n)) :
    (U.val.submatrix p q)ᵀ * U.val.submatrix p q = 1 := by
  rw [transpose_submatrix, submatrix_mul_equiv, orth_val]
  simp

def orbit (U : O n) (W : Mat) := ∃ p q : Equiv.Perm (Fin n),
  leading W n = U.val.submatrix p q

theorem orbit.orth {U : O n} {W : Mat} (h : orbit U W) : orthogonalAt W n := by
  obtain ⟨p, q, e⟩ := h
  rw [orthogonalAt, e]
  exact orthogonal_permute U p q

private theorem order_orthogonal (U : O n) : ∃ W, orbit U W ∧ CP W n := by
  have unit (A : Mat) (h : orbit U A) : IsUnit (leading A n) :=
    Matrix.isUnit_of_left_inverse h.orth
  have perm (A : Mat) (h : orbit U A) (r s : Equiv.Perm (Fin n)) :
      orbit U (reorder A r s) := by
    obtain ⟨p, q, e⟩ := h
    refine ⟨r.trans p, s.trans q, ?_⟩
    ext i j
    simpa [leading, reorder, permNat] using congrFun (congrFun e (r i)) (s j)
  have h : orbit U (extend U.val) :=
    ⟨Equiv.refl _, Equiv.refl _, leading_extend _⟩
  obtain ⟨W, g, cp, _⟩ := complete_order unit perm _ (Nat.zero_le n) h (by intro i hi; omega)
  exact ⟨W, g, cp⟩

structure Ordered (W : Mat) (n : ℕ) : Prop where
  orth : orthogonalAt W n
  cp : CP W n
  flat : ∀ i j, |leading W n i j| ≤ radius n
  large : ∀ {m : ℕ}, 2 * cutoff n ≤ m → 2 * m ≤ n → ∀ ρ κ : Fin m → Fin n,
    Function.Injective ρ → Function.Injective κ → IsUnit ((leading W n).submatrix ρ κ) →
    (m : ℝ) * n / (1024 * cutoff n) ≤ frobSq ((leading W n).submatrix ρ κ)⁻¹

theorem choose_ordered (hn : 2 ≤ n) : ∃ W : Mat, Ordered W n := by
  obtain ⟨U, u, f⟩ := choose_orthogonal hn (cutoff_sq n)
  obtain ⟨W, orb, cp⟩ := order_orthogonal U
  refine ⟨W, orb.orth, cp, ?_, ?_⟩
  · obtain ⟨p, q, e⟩ := orb
    rw [e]
    exact fun i j => f _ _
  · intro m size half ρ κ hρ hκ
    obtain ⟨p, q, e⟩ := orb
    rw [e]
    exact inverse_submatrix u (cutoff_pos (by omega)) size half _ _
      (p.injective.comp hρ) (q.injective.comp hκ)

end OrthogonalChoice

/-!
## Padded Schur complements

The natural-index elimination updates the entire matrix. Every row and
column removed by an earlier pivot is exactly zero, so restriction to the
original order already realizes the padding used in the matrix formulas.
-/

section Residual

open Matrix Real Finset
open scoped Matrix.L2OpNorm
variable {n k : ℕ} {W : Mat}

def residual (W : Mat) (n k : ℕ) := leading (stage W k) n

theorem cleared (cp : CP W n) (hk : k ≤ n) (i j : ℕ) (h : i < k ∨ j < k) :
    stage W k i j = 0 := by
  induction k generalizing i j with
  | zero => omega
  | succ k ih =>
    have nz : stage W k k k ≠ 0 := (cp k (by omega)).1
    simp only [stage, update]
    by_cases a : i = k
    · subst i
      field_simp
    by_cases b : j = k
    · subst j
      field_simp
    rw [ih (by omega) i j (by omega)]
    rcases h with h | h
    · have z : stage W k i k = 0 := by
        exact ih (by omega : k ≤ n) i k (by omega)
      simp [z]
    · have z : stage W k k j = 0 := by
        exact ih (by omega : k ≤ n) k j (by omega)
      simp [z]

theorem residual_bound (cp : CP W n) (hk : k < n) (i j : Fin n) :
    |residual W n k i j| ≤ |pivot W k| := by
  by_cases h : i.val < k ∨ j.val < k
  · rw [residual, leading, cleared cp hk.le i j h, abs_zero]
    exact abs_nonneg _
  exact (cp k hk).2 i (by omega) i.isLt j (by omega) j.isLt

theorem residual_last (cp : CP W n) : residual W n n = 0 := by
  ext i j
  exact cleared cp le_rfl i j (Or.inl i.isLt)

theorem residual_formula (cp : CP W n) (hk : k ≤ n) :
    residual W n k = leading W n - rectangle W n k * (leading W k)⁻¹ * rectangle W k n := by
  ext i j
  change stage W k i j = W i j - _
  rw [schur_entry W (fun t ht => (cp t (ht.trans_le hk)).1), Matrix.mul_assoc]
  simp [Matrix.mul_apply, rectangle, Matrix.mulVec, dotProduct]

private theorem corner_product (ow : orthogonalAt W n) (hk : k ≤ n) :
    rectangle W k n * (leading W n)ᵀ * rectangle W n k = leading W k := by
  let a := Fin.castLE hk
  let e : Equiv.Perm (Fin n) := Equiv.refl _
  let X := leading W n
  have b : X * Xᵀ = 1 := mul_eq_one_comm.mp ow
  change X.submatrix a e * ((Xᵀ).submatrix e e) * X.submatrix e a = X.submatrix a a
  rw [submatrix_mul_equiv, submatrix_mul_equiv, b, Matrix.one_mul]

/-- The trace term in the bottom right block of the third group of pivots. -/
theorem trace_correction (ow : orthogonalAt W n) (cp : CP W n) (hk : k ≤ n) :
    (correction (leading W n) (residual W n k)).trace = k := by
  have u := (Matrix.isUnit_iff_isUnit_det _).mp
    (leading_unit W (fun t ht => (cp t (ht.trans_le hk)).1))
  have e : (leading W n)ᵀ * leading W n = 1 := ow
  rw [correction, residual_formula cp hk, Matrix.mul_sub, e, sub_sub_cancel,
    ← Matrix.mul_assoc, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, corner_product ow hk,
    Matrix.mul_nonsing_inv _ u]
  simp

private theorem leading_large {m : ℕ} (h : Ordered W n) (hk : 2 * cutoff n ≤ m)
    (half : 2 * m ≤ n) : (m : ℝ) * n / (1024 * cutoff n) ≤ frobSq (leading W m)⁻¹ := by
  let f := Fin.castLEEmb (by omega : m ≤ n)
  exact h.large hk half f f f.injective f.injective (leading_unit W
    (fun i hi => (h.cp i (by omega)).1))

private theorem trailing_large {m : ℕ} (h : Ordered W n) (split : k + m = n)
    (hk : 2 * cutoff n ≤ m) (half : 2 * m ≤ n) (u : IsUnit (corner W k k m m)) :
    (m : ℝ) * n / (1024 * cutoff n) ≤ frobSq (corner W k k m m)⁻¹ := by
  let f : Fin m ↪ Fin n := ⟨fun i => ⟨k + i, by omega⟩, fun i j e =>
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))⟩
  exact h.large hk half f f f.injective f.injective u

theorem orthogonal_split {m : ℕ} (ow : orthogonalAt W n) (split : k + m = n) :
    let M := fromBlocks (leading W k) (rightBorder W k m) (lowerBorder W k m) (corner W k k m m)
    Mᵀ * M = 1 := by
  let e : Fin k ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr split)
  intro M
  have eq : (leading W n).submatrix e e = M := by ext i j; cases i <;> cases j <;> rfl
  rw [← eq, transpose_submatrix, submatrix_mul_equiv, show (leading W n)ᵀ * leading W n = 1 from ow]
  simp

private theorem residual_large {m : ℕ} (h : Ordered W n) (split : k + m = n)
    (size : 2 * cutoff n ≤ min k m) :
    ((min k m : ℕ) : ℝ) * n / (1024 * cutoff n) ≤ frobSq (leading (tail W k) m) := by
  let X := leading W k
  let B := rightBorder W k m
  let C := lowerBorder W k m
  let D := corner W k k m m
  let S := leading (tail W k) m
  have o := orthogonal_split h.orth split
  have hp (j : ℕ) (hj : j < k) := (h.cp j (by omega)).1
  have u := leading_unit W hp
  have inv : Dᵀ * S = 1 := by
    rw [show S = D - C * X⁻¹ * B from (corner_schur W k m hp).symm]
    exact (orthogonal_complements X B C D o u).2.1
  rcases le_total k m with a | a
  · rw [min_eq_left a] at size ⊢
    apply (leading_large h size (by omega)).trans
    have e := frob_complements X B C D o u S inv
    change frobSq X⁻¹ ≤ frobSq S
    linarith only [e, show (k : ℝ) ≤ m by exact_mod_cast a]
  · rw [min_eq_right a] at size ⊢
    have du : IsUnit D := by
      apply Matrix.isUnit_of_left_inverse (B := Sᵀ)
      simpa using congrArg Matrix.transpose inv
    apply (trailing_large h split size (by omega) du).trans
    change frobSq D⁻¹ ≤ frobSq S
    rw [← frob_transpose, Matrix.transpose_nonsing_inv, Matrix.inv_eq_right_inv inv]

theorem residual_pivots (h : Ordered W n) (hk : k < n) :
    1 ≤ √n * |pivot W k| ∧ (k : ℝ) ≤ 128 * n * quarter n * |pivot W k| := by
  let m := n - k
  have split : k + m = n := Nat.add_sub_of_le hk.le
  have hm : 0 < m := Nat.sub_pos_of_lt hk
  have hp (j : ℕ) (hj : j < k) := (h.cp j (hj.trans hk)).1
  obtain ⟨_, inv, _, _, contract⟩ := orthogonal_complements _ _ _ _
    (orthogonal_split h.orth split) (leading_unit W hp)
  rw [corner_schur W k m hp] at inv
  have entries (i j : Fin m) : |leading (tail W k) m i j| ≤ |pivot W k| :=
    (h.cp k hk).2 (k + i) (by omega) (by omega) (k + j) (by omega) (by omega)
  have floor := orthogonal_pivot_floor hm _ _ inv contract (abs_nonneg _) entries
  refine ⟨floor.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
    (by exact_mod_cast (show m ≤ n by omega))) (abs_nonneg _)), ?_⟩
  apply pivot_size hm split (abs_nonneg _) floor
  exact fun size => (residual_large h split size).trans (frob_entry_bound entries)

end Residual

/-! Rank-one updates in all four corners of the middle residual. -/

section RankUpdate

open Matrix Finset
open scoped Matrix.L2OpNorm
variable {n : ℕ}

private theorem sum_update (u v w : Fin n → ℝ) (x y : ℝ) :
    ∑ k, (u k - x * v k / y) * w k =
      ∑ k, u k * w k - x * (∑ k, v k * w k) / y := by
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

variable {S T : Sq n} {a : Fin n}
variable (step : ∀ i j, T i j = S i j - S i a * S a j / S a a)
include step

theorem update_right (Y : Sq n) (i j : Fin n) :
    (T * Y) i j = (S * Y) i j - S i a * (S * Y) a j / S a a := by
  simp only [Matrix.mul_apply, step]
  exact sum_update (fun k => S i k) (fun k => S a k) (fun k => Y k j) _ _

theorem update_left (X : Sq n) (i j : Fin n) :
    (X * T) i j = (X * S) i j - (X * S) i a * S a j / S a a := by
  simp only [Matrix.mul_apply, step]
  have e := sum_update (fun k => S k j) (fun k => S k a) (fun k => X i k) (S a j) (S a a)
  simpa only [mul_comm] using e

theorem update_both (X Y : Sq n) (i j : Fin n) :
    (X * T * Y) i j = (X * S * Y) i j - (X * S) i a * (S * Y) a j / S a a := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [update_left step]
  exact sum_update (fun k => (X * S) i k) (fun k => S a k) (fun k => Y k j) _ _

end RankUpdate

end HadamardQuasipoly.SU
