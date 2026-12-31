import HadamardQuasipoly.SU.Residual

/-!
# The first three groups of complete pivots
-/

noncomputable section

namespace HadamardQuasipoly.SU

/-! Contiguous blocks of the amplifier in its natural index order. -/

section Slices

open Matrix Real Finset
open scoped Matrix.L2OpNorm
variable {n : ℕ}

def block (B : Mat) (n a b : ℕ) : Sq n := corner B (a * n) (b * n) n n

def normalized (A : Mat) (n : ℕ) := ‖leading A n‖⁻¹ • leading A n

def layout (W Q D : Sq n) (a b : ℕ) : Sq n :=
  match a, b with
  | 0, 0 | 1, 1 => 1
  | 0, 2 => alpha n • Qᵀ
  | 0, 3 => gammaScale n • D
  | 1, 2 => beta n • (W * Qᵀ)
  | 2, 0 => alpha n • (W * Q)
  | 3, 1 => beta n • Wᵀ
  | _, _ => 0

theorem block_layout (A W Q : Mat) (hn : 0 < n) (a b : ℕ) :
    block (amplifier A W Q n) n a b =
      layout (leading W n) (leading Q n) (normalized A n) a b := by
  ext i j
  change amplifier A W Q n (a * n + i) (b * n + j) = _
  have quot (c : ℕ) (l : Fin n) : (c * n + l.val) / n = c := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt l.isLt, add_zero]
  have rem (c : ℕ) (l : Fin n) : (c * n + l.val) % n = l.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt l.isLt]
  simp only [amplifier, quot, rem]
  unfold layout
  split <;> simp [Matrix.one_apply, Fin.ext_iff, normalized, Matrix.mul_apply, leading, productAt, tr,
    div_eq_mul_inv, mul_assoc]

theorem normalized_norm (A : Mat) (n : ℕ) : ‖normalized A n‖ ≤ 1 := by
  rw [normalized, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact inv_mul_le_one

theorem normalized_entry {A : Mat} (cp : CP A n) (first : |A 0 0| = 1)
    (p : Parameters n) (lo : alpha n / 4 ≤ ‖leading A n‖) (i j : Fin n) :
    |normalized A n i j| ≤ 4 / alpha n := by
  have e := (cp 0 p.positive).2 i (Nat.zero_le _) i.isLt j (Nat.zero_le _) j.isLt
  change |A i j| ≤ |A 0 0| at e
  rw [first] at e
  have h : 0 < ‖leading A n‖ := lt_of_lt_of_le (div_pos p.apos (by norm_num)) lo
  rw [normalized, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr h)]
  apply (mul_le_of_le_one_right (inv_pos.mpr h).le e).trans
  rw [inv_eq_one_div, div_le_div_iff₀ h p.apos]
  linarith only [lo]

/-- A coordinate in the first d blocks. -/
theorem coordinate {i d : ℕ} (hn : 0 < n) (hi : i < d * n) :
    ∃ a : ℕ, ∃ j : Fin n, a < d ∧ i = a * n + j := by
  exact ⟨i / n, ⟨i % n, Nat.mod_lt i hn⟩, (Nat.div_lt_iff_lt_mul hn).mpr hi,
    (by simp only [mul_comm _ n, add_comm]; exact (Nat.mod_add_div i n).symm)⟩

variable {A W Q B : Mat} {k : ℕ}

theorem original_bound (hn : 0 < n)
    (test : EarlyBounds (leading W n) (leading Q n) (normalized A n))
    {i j : ℕ} (hi : i < 4 * n) (hj : j < 4 * n) :
    |amplifier A W Q n i j| ≤ 1 := by
  obtain ⟨a, u, _, rfl⟩ := coordinate hn hi
  obtain ⟨b, v, _, rfl⟩ := coordinate hn hj
  change |block (amplifier A W Q n) n a b u v| ≤ 1
  rw [block_layout A W Q hn]
  unfold layout
  split
  all_goals first
    | exact test.q u v
    | exact test.wq u v
    | exact test.wqt u v
    | exact test.wt u v
    | exact test.input u v
    | simp [Matrix.one_apply, abs_ite] <;> split <;> simp

variable (id : ∀ i < 2 * n, ∀ j < 2 * n, B i j = if i = j then 1 else 0)
include id

theorem id_row (hk : k ≤ 2 * n) (i j : ℕ) (hi : k ≤ i) (ui : i < 2 * n) :
    stage B k i j = B i j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    have e : stage B k i k = 0 := by
      rw [ih (by omega) k (by omega), id i ui k (by omega), if_neg (by omega)]
    simp [stage, update, e, ih (by omega) j (by omega)]

theorem id_col (hk : k ≤ 2 * n) (i j : ℕ) (hj : k ≤ j) (uj : j < 2 * n) :
    stage B k i j = B i j := by
  have e : ∀ i < 2 * n, ∀ j < 2 * n, tr B i j = if i = j then 1 else 0 := by
    intro u hu v hv
    simp [tr, id v hv u hu, eq_comm]
  have h := id_row e hk j i hj uj
  rwa [stage_tr] at h

theorem id_pivot (hk : k < 2 * n) : pivot B k = 1 := by
  rw [pivot, id_row id hk.le k k le_rfl hk, id k hk k hk, if_pos rfl]

theorem id_step (hk : k < 2 * n) (i j : ℕ) :
    stage B (k + 1) i j = stage B k i j - B i k * B k j := by
  have e : stage B k k k = 1 := id_pivot id hk
  rw [stage, update, e, div_one, id_col id hk.le i k le_rfl hk, id_row id hk.le k j le_rfl hk]

theorem id_block (hk : k ≤ 2 * n) (a b : ℕ) (i j : Fin n) :
    stage B k (a * n + i) (b * n + j) = block B n a b i j -
      (block B n a 0 * proj n (min k n) * block B n 0 b) i j -
      (block B n a 1 * proj n (k - n) * block B n 1 b) i j := by
  induction k with
  | zero => simp [block, corner, stage]
  | succ k ih =>
    rw [id_step id (by omega : k < 2 * n), ih (by omega)]
    by_cases e : k < n
    · let l : Fin n := ⟨k, e⟩
      rw [min_eq_left e.le, min_eq_left e, show k + 1 - n = k - n by omega,
        partial_succ _ _ l]
      simp only [block, corner, zero_mul, zero_add, l]
      ring
    · let l : Fin n := ⟨k - n, by omega⟩
      rw [min_eq_right (by omega : n ≤ k), min_eq_right (by omega : n ≤ k + 1),
        show k + 1 - n = l.val + 1 by dsimp [l]; omega, partial_succ _ _ l]
      simp only [block, corner, one_mul, l, Nat.add_sub_of_le (by omega : n ≤ k)]
      ring

end Slices

/-! The two identity blocks and their partially eliminated products. -/

section IdentityPivots

open Matrix Real
open scoped Matrix.L2OpNorm

variable {n k : ℕ} {A W Q : Mat}

theorem identity_entries (A W Q : Mat) (hn : 0 < n) :
    ∀ i < 2 * n, ∀ j < 2 * n, amplifier A W Q n i j = if i = j then 1 else 0 := by
  intro i hi j hj
  have e := congrFun (congrFun (amplifier_identity_prefix A W Q hn le_rfl)
    (⟨i, hi⟩ : Fin (2 * n))) (⟨j, hj⟩ : Fin (2 * n))
  simpa [leading, Matrix.one_apply, Fin.ext_iff] using e

structure FirstStage (B : Mat) (W Q D : Sq n) (k : ℕ) : Prop where
  northWest : ∀ i j : Fin n, stage B k (2 * n + i) (2 * n + j) =
    -(alpha n) ^ 2 * (W * Q * proj n (min k n) * Qᵀ) i j
  northEast : ∀ i j : Fin n, stage B k (2 * n + i) (3 * n + j) =
    -(beta n) ^ 2 * (W * Q * proj n (min k n) * D) i j
  southWest : ∀ i j : Fin n, stage B k (3 * n + i) (2 * n + j) =
    -(beta n) ^ 2 * (Wᵀ * proj n (k - n) * W * Qᵀ) i j
  southEast : ∀ i j : Fin n, stage B k (3 * n + i) (3 * n + j) = 0

theorem first_stage (A W Q : Mat) (p : Parameters n) (hk : k ≤ 2 * n) :
    FirstStage (amplifier A W Q n) (leading W n) (leading Q n) (normalized A n) k := by
  have e := id_block (identity_entries A W Q p.positive) hk
  have f := block_layout A W Q p.positive
  constructor
  · intro i j
    rw [e 2 2 i j]
    simp only [f, layout, Matrix.smul_mul, Matrix.mul_smul, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · intro i j
    rw [e 2 3 i j, beta_square p.log_pos]
    simp only [f, layout, Matrix.smul_mul, Matrix.mul_smul, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · intro i j
    rw [e 3 2 i j]
    simp only [f, layout, Matrix.smul_mul, Matrix.mul_smul, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc]
    ring
  · intro i j
    rw [e 3 3 i j]
    simp [f, layout]

theorem final_coordinates {i : ℕ} (h : 2 * n ≤ i) (u : i < 4 * n) :
    (∃ j : Fin n, i = 2 * n + j) ∨ (∃ j : Fin n, i = 3 * n + j) := by
  by_cases e : i < 3 * n
  · exact Or.inl ⟨⟨i - 2 * n, by omega⟩, Nat.add_sub_of_le h |>.symm⟩
  · exact Or.inr ⟨⟨i - 3 * n, by omega⟩, Nat.add_sub_of_le (by omega) |>.symm⟩

theorem identity_cp (p : Parameters n)
    (test : EarlyBounds (leading W n) (leading Q n) (normalized A n)) :
    PrefixCP (amplifier A W Q n) (2 * n) (4 * n) := by
  have e := identity_entries A W Q p.positive
  intro k hk
  rw [id_pivot e hk, abs_one]
  refine ⟨one_ne_zero, ?_⟩
  intro i hi ui j hj uj
  by_cases a : i < 2 * n
  · rw [id_row e hk.le i j hi a]
    exact original_bound p.positive test ui uj
  by_cases b : j < 2 * n
  · rw [id_col e hk.le i j hj b]
    exact original_bound p.positive test ui uj
  have h := first_stage A W Q p hk.le
  rcases final_coordinates (le_of_not_gt a) ui with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases final_coordinates (le_of_not_gt b) uj with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [h.northWest i j, neg_mul, abs_neg]
    exact test.first _ (min_le_right _ _) i j
  · rw [h.northEast i j, neg_mul, abs_neg]
    exact test.second _ (min_le_right _ _) i j
  · rw [h.southWest i j, neg_mul, abs_neg]
    exact test.third _ (by omega) i j
  · rw [h.southEast i j, abs_zero]
    exact zero_le_one

end IdentityPivots

/-!
## Eliminating the central block

After the identity pivots, the leading block is −α²W. Each subsequent
pivot performs a rank-one update of the padded residual S of W. We keep
the two outer factors explicit so that all four updates use the same S.
-/

section CentralPivots

open Matrix Real
open scoped Matrix.L2OpNorm
variable {n k : ℕ} {A W Q B : Mat}

structure CentralStage (B : Mat) (T X Y D : Sq n) (k : ℕ) : Prop where
  northWest : ∀ i j : Fin n, stage B (2 * n + k) (2 * n + i) (2 * n + j) =
    -(alpha n) ^ 2 * T i j
  northEast : ∀ i j : Fin n, stage B (2 * n + k) (2 * n + i) (3 * n + j) =
    -(beta n) ^ 2 * (T * Y) i j
  southWest : ∀ i j : Fin n, stage B (2 * n + k) (3 * n + i) (2 * n + j) =
    -(beta n) ^ 2 * (X * T) i j
  southEast : ∀ i j : Fin n, stage B (2 * n + k) (3 * n + i) (3 * n + j) =
    (gammaScale n) ^ 2 * (D i j - (X * T * Y) i j)

theorem central_start (A : Mat) (p : Parameters n)
    (ow : orthogonalAt W n) (oq : orthogonalAt Q n) :
    let w := leading W n
    let q := leading Q n
    let D := normalized A n
    CentralStage (amplifier A W Q n) w (qᵀ * wᵀ) (q * D) D 0 := by
  intro w q D
  have hw : wᵀ * w = 1 := ow
  have hq : qᵀ * q = 1 := oq
  have h : FirstStage (amplifier A W Q n) w q D (2 * n) := first_stage A W Q p le_rfl
  have x : qᵀ * wᵀ * w = qᵀ := by rw [Matrix.mul_assoc, hw, Matrix.mul_one]
  have eq : min (2 * n) n = n := min_eq_right (by omega)
  have sub : 2 * n - n = n := by omega
  constructor
  · intro i j
    rw [Nat.add_zero, h.northWest, eq, proj_all, Matrix.mul_one, Matrix.mul_assoc,
      mul_eq_one_comm.mp hq, Matrix.mul_one]
  · intro i j
    rw [Nat.add_zero, h.northEast, eq, proj_all, Matrix.mul_one, Matrix.mul_assoc]
  · intro i j
    rw [Nat.add_zero, h.southWest, sub, proj_all, Matrix.mul_one, hw, Matrix.one_mul, x]
  · intro i j
    rw [Nat.add_zero, h.southEast, x, ← Matrix.mul_assoc, hq, Matrix.one_mul, sub_self, mul_zero]

private theorem next_central {T X Y D T' : Sq n} (p : Parameters n)
    (a : Fin n) (h : CentralStage B T X Y D a.val)
    (nz : T a a ≠ 0) (step : ∀ i j, T' i j = T i j - T i a * T a j / T a a) :
    CentralStage B T' X Y D (a.val + 1) := by
  have ap := p.apos
  constructor
  · intro i j
    rw [← Nat.add_assoc, stage, update, h.northWest, h.northWest, h.northWest, h.northWest, step]
    field_simp
    ring
  · intro i j
    rw [← Nat.add_assoc, stage, update, h.northEast, h.northWest, h.northEast, h.northWest, update_right step]
    field_simp
    ring
  · intro i j
    rw [← Nat.add_assoc, stage, update, h.southWest, h.southWest, h.northWest, h.northWest, update_left step]
    field_simp
    ring
  · intro i j
    rw [← Nat.add_assoc, stage, update, h.southEast, h.southWest, h.northEast, h.northWest,
      update_both step, beta_square p.log_pos]
    field_simp
    ring

theorem central_stage (A : Mat) (p : Parameters n)
    (ow : orthogonalAt W n) (oq : orthogonalAt Q n) (cp : CP W n) (hk : k ≤ n) :
    let w := leading W n
    let q := leading Q n
    let D := normalized A n
    CentralStage (amplifier A W Q n) (residual W n k) (qᵀ * wᵀ) (q * D) D k := by
  induction k with
  | zero => exact central_start A p ow oq
  | succ k ih =>
    let a : Fin n := ⟨k, hk⟩
    exact next_central p a (ih (by omega)) (cp k hk).1 (fun _ _ => rfl)

theorem correction_identity (w q T D : Sq n) (oq : qᵀ * q = 1) :
    D - qᵀ * wᵀ * T * (q * D) = qᵀ * correction w T * q * D := by
  rw [correction, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, oq, Matrix.sub_mul,
    Matrix.one_mul]
  simp only [Matrix.mul_assoc]

theorem central_pivot (A : Mat) (p : Parameters n) (ow : orthogonalAt W n)
    (oq : orthogonalAt Q n) (cp : CP W n) (hk : k < n) :
    pivot (amplifier A W Q n) (2 * n + k) = -(alpha n) ^ 2 * pivot W k :=
  (central_stage A p ow oq cp hk.le).northWest ⟨k, hk⟩ ⟨k, hk⟩

theorem final_block (A : Mat) (p : Parameters n) (ow : orthogonalAt W n)
    (oq : orthogonalAt Q n) (cp : CP W n) :
    ∀ i < n, ∀ j < n, tail (amplifier A W Q n) (3 * n) i j = amplifierScale n ‖leading A n‖ * A i j := by
  intro i hi j hj
  let a : Fin n := ⟨i, hi⟩
  let b : Fin n := ⟨j, hj⟩
  have f := (central_stage A p ow oq cp le_rfl).southEast a b
  rw [show 2 * n + n = 3 * n by omega, residual_last cp, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.zero_apply, sub_zero, normalized, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
    ← div_eq_mul_inv] at f
  exact f

theorem central_cp (p : Parameters n) (ow : orthogonalAt W n)
    (oq : orthogonalAt Q n) (cp : CP W n)
    (initial : PrefixCP (amplifier A W Q n) (2 * n) (4 * n))
    (test : ∀ k < n, MiddleBounds (leading W n) (leading Q n) (normalized A n)
      (residual W n k) |pivot W k|) :
    PrefixCP (amplifier A W Q n) (3 * n) (4 * n) := by
  intro u hu
  by_cases e : u < 2 * n
  · exact initial u e
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt e)
  have hk : k < n := by omega
  rw [central_pivot A p ow oq cp hk]
  refine ⟨mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 p.apos.ne')) (cp k hk).1, ?_⟩
  intro i hi ui j hj uj
  rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (alpha n))]
  have h := central_stage A p ow oq cp hk.le
  have t := test k hk
  rcases final_coordinates (by omega : 2 * n ≤ i) ui with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases final_coordinates (by omega : 2 * n ≤ j) uj with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [h.northWest i j, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (alpha n))]
    exact mul_le_mul_of_nonneg_left (residual_bound cp hk i j) (sq_nonneg _)
  · rw [h.northEast i j, neg_mul, abs_neg, ← Matrix.mul_assoc]
    exact t.upper _ _
  · rw [h.southWest i j, neg_mul, abs_neg]
    exact t.lower _ _
  · rw [h.southEast i j, ← Matrix.sub_apply, correction_identity _ _ _ _ oq]
    exact t.corner _ _

end CentralPivots

end HadamardQuasipoly.SU
