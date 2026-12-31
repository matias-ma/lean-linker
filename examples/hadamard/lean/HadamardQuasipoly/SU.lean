import HadamardQuasipoly.SU.Blocks

/-!
# Proving the Shah–Urschel input to Section 4
-/

noncomputable section

namespace HadamardQuasipoly.SU

/-!
## Spectral norm of the amplifier

The two large α blocks act in disjoint halves. Bound the off-diagonal
operator by the larger of the two block norms, then add the identity part.
-/

section AmplifierNorm

open Matrix Real
open scoped Matrix.L2OpNorm
variable {n : ℕ}

private theorem sum_norm_sq (x : Fin n ⊕ Fin n → ℝ) :
    ‖(EuclideanSpace.equiv _ ℝ).symm x‖ ^ 2 =
      ‖vec (x ∘ Sum.inl)‖ ^ 2 + ‖vec (x ∘ Sum.inr)‖ ^ 2 := by
  simp only [vec, EuclideanSpace.norm_eq, Fintype.sum_sum_type]
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  rfl

private theorem offdiag_norm (X Y : Sq n) {c : ℝ} (hx : ‖X‖ ≤ c) (hy : ‖Y‖ ≤ c) :
    ‖fromBlocks 0 X Y 0‖ ≤ c := by
  have hc := (norm_nonneg X).trans hx
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  change ‖(EuclideanSpace.equiv _ ℝ).symm (fromBlocks 0 X Y 0 *ᵥ x)‖ ≤ c * ‖x‖
  apply le_of_sq_le_sq _ (by positivity)
  rw [sum_norm_sq, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec,
    zero_add, add_zero, mul_pow]
  have b (A : Sq n) (ha : ‖A‖ ≤ c) (v : Fin n → ℝ) :
      ‖vec (A *ᵥ v)‖ ^ 2 ≤ c ^ 2 * ‖vec v‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((A.l2_opNorm_mulVec (vec v)).trans
      (mul_le_mul_of_nonneg_right ha (norm_nonneg _))) 2
  have e : ‖x‖ ^ 2 = ‖vec (x ∘ Sum.inl)‖ ^ 2 + ‖vec (x ∘ Sum.inr)‖ ^ 2 := sum_norm_sq x
  rw [e, mul_add, add_comm]
  exact add_le_add (b Y hy _) (b X hx _)

private theorem identity_border (hn : 0 < n) (X Y : Sq n) {c : ℝ} (hx : ‖X‖ ≤ c) (hy : ‖Y‖ ≤ c) :
    ‖fromBlocks 1 X Y 0‖ ≤ 1 + c := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have e : fromBlocks 1 X Y 0 = fromBlocks 1 (0 : Sq n) 0 (0 : Sq n) + fromBlocks 0 X Y 0 := by
    simp [Matrix.fromBlocks_add]
  rw [e]
  apply (norm_add_le _ _).trans
  exact add_le_add ((zero_extension_norm _).trans (norm_one.le)) (offdiag_norm X Y hx hy)

private theorem four_norm (X Y Z T : Sq n) :
    ‖fromBlocks X Y Z T‖ ≤ (‖X‖ + ‖Y‖) + (‖Z‖ + ‖T‖) := by
  rw [← Matrix.fromRows_fromCols_eq_fromBlocks]
  exact (fromRows_norm _ _).trans (add_le_add (fromCols_norm _ _) (fromCols_norm _ _))

theorem orthogonal_norm (hn : 0 < n) {X : Sq n} (h : Xᵀ * X = 1) : ‖X‖ = 1 := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  apply le_antisymm (orthogonal_norm_le _ h)
  have b := Matrix.l2_opNorm_mul Xᵀ X
  rw [h, norm_one] at b
  exact b.trans (mul_le_of_le_one_left (norm_nonneg _) (orthogonal_norm_le _ (orth_tr h)))

private def half (B : Mat) (n a b : ℕ) := corner B (a * n) (b * n) (2 * n) (2 * n)

private def halves (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (by omega))

private theorem norm_half (B : Mat) (n a b : ℕ) :
    ‖half B n a b‖ = ‖fromBlocks (block B n a b) (block B n a (b + 1))
      (block B n (a + 1) b) (block B n (a + 1) (b + 1))‖ := by
  rw [← reindex_norm _ (halves n) (halves n)]
  congr 1
  ext i j
  have l (i : Fin n) : (halves n (Sum.inl i)).val = i.val := rfl
  have r (i : Fin n) : (halves n (Sum.inr i)).val = n + i := rfl
  cases i <;> cases j <;> simp [half, corner, l, r, block, Nat.add_mul, Nat.add_assoc]

private theorem norm_layout (B : Mat) (n : ℕ) :
    ‖leading B (4 * n)‖ = ‖fromBlocks (leading B (2 * n)) (half B n 0 2)
      (half B n 2 0) (half B n 2 2)‖ := by
  let e : Fin (2 * n) ⊕ Fin (2 * n) ≃ Fin (4 * n) := finSumFinEquiv.trans (finCongr (by omega))
  rw [← reindex_norm _ e e]
  congr 1
  ext i j
  have l (i : Fin (2 * n)) : (e (Sum.inl i)).val = i.val := rfl
  have r (i : Fin (2 * n)) : (e (Sum.inr i)).val = 2 * n + i := rfl
  cases i <;> cases j <;> simp [half, corner, leading, l, r]

private theorem product_orthogonal {X Y : Sq n} (hx : Xᵀ * X = 1) (hy : Yᵀ * Y = 1) :
    (X * Y)ᵀ * (X * Y) = 1 := by
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ, hx, Matrix.one_mul, hy]

theorem amplifier_norms (A : Mat) (p : Parameters n) {W Q : Mat}
    (ow : orthogonalAt W n) (oq : orthogonalAt Q n) :
    alpha n ≤ ‖leading (amplifier A W Q n) (4 * n)‖ ∧
    ‖leading (amplifier A W Q n) (4 * n)‖ ≤ 3 * alpha n := by
  let B := amplifier A W Q n
  let w := leading W n
  let q := leading Q n
  let d := normalized A n
  have hw : wᵀ * w = 1 := ow
  have hq : qᵀ * q = 1 := oq
  have f (i j : ℕ) : block B n i j = layout w q d i j := block_layout A W Q p.positive i j
  have e : ‖alpha n • qᵀ‖ = alpha n := by
    rw [norm_smul, Real.norm_of_nonneg p.apos.le, orthogonal_norm p.positive (orth_tr hq), mul_one]
  constructor
  · have h : ‖block B n 0 2‖ ≤ ‖leading B (4 * n)‖ :=
      corner_norm B (by omega : 0 * n + n ≤ 4 * n) (by omega : 2 * n + n ≤ 4 * n)
    rw [f] at h
    exact e.symm.le.trans h
  have zero : half B n 2 2 = 0 := by
    rw [← norm_le_zero_iff, norm_half]
    simp only [f, layout]
    exact (four_norm _ _ _ _).trans (by simp)
  have x : ‖half B n 0 2‖ ≤ alpha n + beta n + gammaScale n := by
    rw [norm_half]
    simp only [f, layout]
    apply (four_norm _ _ _ _).trans
    rw [e, norm_smul, norm_smul, Real.norm_of_nonneg p.gpos.le, Real.norm_of_nonneg p.bpos.le,
      orthogonal_norm p.positive (product_orthogonal hw (orth_tr hq)), mul_one, norm_zero]
    have dl : ‖d‖ ≤ 1 := normalized_norm _ _
    linarith only [mul_le_of_le_one_right p.gpos.le dl]
  have y : ‖half B n 2 0‖ ≤ alpha n + beta n + gammaScale n := by
    rw [norm_half]
    simp only [f, layout]
    apply (four_norm _ _ _ _).trans
    rw [norm_smul, norm_smul, Real.norm_of_nonneg p.apos.le, Real.norm_of_nonneg p.bpos.le,
      orthogonal_norm p.positive (product_orthogonal hw hq), orthogonal_norm p.positive (orth_tr hw),
      mul_one, mul_one, norm_zero]
    linarith only [p.gpos]
  change ‖leading B (4 * n)‖ ≤ _
  rw [norm_layout, zero, show leading B (2 * n) = 1 from amplifier_identity_prefix A W Q p.positive le_rfl]
  apply (identity_border (by have := p.positive; omega) _ _ x y).trans
  have g : 4 * gammaScale n ≤ alpha n := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (by linarith [p.large]) p.gpos.le).trans p.gamma_id.le
  linarith only [p.alphaLarge, p.betaLeAlpha, g]

end AmplifierNorm

/-!
## The amplifier existence result used in Section 4

We verify the conclusion of Shah and Urschel, Proposition 7.11, needed
here, including the two residual formulas. The concentration argument
is independent and the complete-pivoting tests are for the displayed
four-block matrix in the manuscript.
-/

section AmplifierChoice

open Matrix Real Filter
open scoped Matrix.L2OpNorm

variable {n : ℕ}

theorem choose_amplifier (p : Parameters n) (A : Mat) (cp : CP A n)
    (first : |A 0 0| = 1) (lo : alpha n / 4 ≤ ‖leading A n‖) :
    ∃ W Q, AmplifierData A W Q n := by
  obtain ⟨W, h⟩ := choose_ordered p.dim
  let w := leading W n
  let D := normalized A n
  let S := residual W n
  obtain ⟨U, t⟩ := choose_rotation p.dim w D S
  let Q := extend U.val
  let q := leading Q n
  have eq : q = U.val := leading_extend _
  have oq : qᵀ * q = 1 := by rw [eq, orth_val]
  have ow : wᵀ * w = 1 := h.orth
  have tests : EntryTests w q D S := eq.symm ▸ t
  have en := normalized_entry cp first p lo
  have dn := normalized_norm A n
  let B := amplifier A W Q n
  have early : PrefixCP B (2 * n) (4 * n) :=
    identity_cp p (early_bounds p ow oq h.flat en dn tests)
  have middle (k : ℕ) (hk : k < n) : MiddleBounds w q D (S k) |pivot W k| := by
    obtain ⟨floor, strong⟩ := residual_pivots h hk
    exact middle_bounds p ow en dn tests hk (abs_nonneg _) (residual_bound h.cp hk)
      (trace_correction h.orth h.cp hk.le) floor strong
  have pre : PrefixCP B (3 * n) (4 * n) := central_cp p h.orth oq h.cp early middle
  have last := final_block A p h.orth (show orthogonalAt Q n from oq) h.cp
  have pos : 0 < amplifierScale n ‖leading A n‖ :=
    div_pos (pow_pos p.gpos 2) (lt_of_lt_of_le (div_pos p.apos (by norm_num)) lo)
  have cb : CP B (4 * n) := by
    rw [show 4 * n = 3 * n + n by omega] at pre ⊢
    exact cp_of_tail pre cp pos.ne' last
  have ef (k : ℕ) (hk : k < 2 * n) : |pivot B k| = 1 := by
    rw [id_pivot (identity_entries A W Q p.positive) hk, abs_one]
  have mp (j : ℕ) (hj : j < n) :
      |pivot B (2 * n + j)| = (alpha n) ^ 2 * |pivot W j| := by
    rw [central_pivot A p h.orth (show orthogonalAt Q n from oq) h.cp hj,
      abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
  obtain ⟨lower, upper⟩ := amplifier_norms A p h.orth (show orthogonalAt Q n from oq)
  refine ⟨W, Q, h.orth, oq, h.cp, cb, ef 0 (by have := p.positive; omega), lower, upper,
    ef, ?_, mp, last, ?_, ?_⟩
  · intro i hi j hj
    exact (central_start A p h.orth (show orthogonalAt Q n from oq)).northWest ⟨i, hi⟩ ⟨j, hj⟩
  · intro j hj
    rw [mp j hj, div_le_iff₀ (pow_pos p.log_pos 2), mul_right_comm, p.scale_square]
    exact (residual_pivots h hj).1
  · intro j hj
    rw [← pivot_tail]
    change stage (tail B (3 * n)) j j j = _
    exact scaled_block_stages _ A pos.ne' last hj.le j hj j hj

/-- The input that was a hypothesis of the earlier development. -/
theorem shah_urschel : ShahUrschel :=
  eventually_parameters.mono fun _ p => choose_amplifier p

end AmplifierChoice

end HadamardQuasipoly.SU
