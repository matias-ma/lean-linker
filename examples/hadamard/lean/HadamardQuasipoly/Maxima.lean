import Mathlib.Data.Fintype.Pi
import HadamardQuasipoly.SU
import HadamardQuasipoly.Sources.Seed
import HadamardQuasipoly.Wilkinson

/-!
# The Hadamard maximum, the last pivot and the condition number
-/

noncomputable section

namespace HadamardQuasipoly

/-! The maximum in Theorem 1. Enumeration uses all sign arrays in the
given order. Thus each allowed row/column ordering is represented. -/

section Maxima

open Finset Real
open scoped Classical

private def ofSigns {n : ℕ} (b : Fin n → Fin n → Bool) : Mat := fun i j =>
  if hi : i < n then if hj : j < n then if b ⟨i, hi⟩ ⟨j, hj⟩ then 1 else -1 else 0 else 0

private theorem sameCP {n : ℕ} {A B : Mat} (same : ∀ i < n, ∀ j < n, A i j = B i j)
    (h : CP A n) : CP B n ∧ peak A n = peak B n := by
  have e (k : ℕ) (hk : k ≤ n) (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n) :
      stage A k i j = stage B k i j := by
    induction k generalizing i j with
    | zero => exact same i hi j hj
    | succ k ih =>
      have hkn : k < n := by omega
      simp only [stage, update, ih hkn.le i hi j hj, ih hkn.le i hi k hkn,
        ih hkn.le k hkn j hj, ih hkn.le k hkn k hkn]
  have p (k : ℕ) (hk : k < n) : pivot A k = pivot B k := e _ hk.le _ hk _ hk
  constructor
  · intro k hk; rw [← p k hk]; refine ⟨(h k hk).1, ?_⟩
    intro i hi hin j hj hjn; rw [← e k hk.le i hin j hjn]
    exact (h k hk).2 i hi hin j hj hjn
  · suffices ∀ k ≤ n, peak A k = peak B k from this n le_rfl
    intro k hk; induction k with
    | zero => rfl
    | succ k ih => rw [peak, peak, ih (by omega), p k (by omega)]

private def growthSet (n : ℕ) : Finset ℝ :=
  insert 0 ((univ.filter (fun b : Fin n → Fin n → Bool => CP (ofSigns b) n ∧ Had (ofSigns b) n)).image
    (fun b => growth (ofSigns b) n))

/-- Zero also covers orders without a CP Hadamard matrix. At a positive
Hadamard order every eligible growth is positive. -/
def gammaHad (n : ℕ) := (growthSet n).max' (by exact ⟨0, mem_insert_self ..⟩)

private theorem attained_mem {A : Mat} {n : ℕ} (hn : 0 < n) (cp : CP A n) (had : Had A n) :
    growth A n ∈ growthSet n := by
  let b (i j : Fin n) : Bool := decide (A i j = 1)
  have eq (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n) : A i j = ofSigns b i j := by
    rcases had.sign (⟨i, hi⟩ : Fin n) ⟨j, hj⟩ with h | h <;> change A i j = _ at h <;>
      norm_num [ofSigns, b, hi, hj, h]
  obtain ⟨cpb, pk⟩ := sameCP eq cp
  apply mem_insert_of_mem; apply mem_image.mpr; refine ⟨b, mem_filter.mpr ⟨mem_univ _, cpb, ?_⟩, ?_⟩
  · change IsHadamard (fun i j : Fin n => ofSigns b i j)
    simpa only [fun i j : Fin n => (eq i i.isLt j j.isLt).symm] using had
  · simp [growth, ← pk, ← eq 0 hn 0 hn]

theorem witness_le {g : ℝ} {n : ℕ} (hn : 0 < n) (w : Witness n g) : g ≤ gammaHad n := by
  obtain ⟨A, h₁, h₂, ge⟩ := w
  exact ge.trans (Finset.le_max' _ _ (attained_mem hn h₁ h₂))

private theorem gamma_le {n : ℕ} {z : ℝ} (hz : 0 ≤ z)
    (bound : ∀ A : Mat, CP A n → Had A n → growth A n ≤ z) : gammaHad n ≤ z := by
  apply Finset.max'_le
  intro g hg
  rcases mem_insert.mp hg with rfl | h
  · exact hz
  obtain ⟨b, hb, rfl⟩ := mem_image.mp h
  exact bound _ (mem_filter.mp hb).2.1 (mem_filter.mp hb).2.2

theorem HadamardOrder.cp {n : ℕ} (h : HadamardOrder n) : ∃ A, CP A n ∧ Had A n := by
  obtain ⟨hn, H, u⟩ := h
  obtain ⟨A, ha, c, _⟩ := complete_order (P := fun B => Had B n) (fun _ e => had_unit hn e)
    (fun _ e => reorder_had e) H (Nat.zero_le n) u (by intro i hi; omega)
  exact ⟨A, c, ha⟩

theorem had_first {n : ℕ} {A : Mat} (hn : 0 < n) (h : Had A n) : |A 0 0| = 1 :=
  (h.sign ⟨0, hn⟩ ⟨0, hn⟩).abs_eq_one

theorem gammaHad_ge_one {n : ℕ} (h : HadamardOrder n) : 1 ≤ gammaHad n := by
  obtain ⟨A, c, u⟩ := h.cp
  exact witness_le h.1 ⟨A, c, u, one_le_growth h.1 (had_first h.1 u)⟩

theorem gammaHad_attained {n : ℕ} (h : HadamardOrder n) :
    ∃ A, CP A n ∧ Had A n ∧ gammaHad n = growth A n := by
  have mem : gammaHad n ∈ growthSet n := Finset.max'_mem _ _
  rcases mem_insert.mp mem with z | e
  · linarith [gammaHad_ge_one h]
  obtain ⟨b, hb, v⟩ := mem_image.mp e
  exact ⟨_, (mem_filter.mp hb).2.1, (mem_filter.mp hb).2.2, v.symm⟩

theorem gammaHad_wilkinson {n : ℕ} (hn : 0 < n) :
    gammaHad n ≤ wilkinsonProduct n ∧
    wilkinsonProduct n ≤ 2 * √(n : ℝ) * (n : ℝ) ^ (log n / 4) :=
  ⟨gamma_le (wilkinsonProduct_pos hn).le (fun _ cp _ => wilkinson_product hn cp),
    wilkinson_estimate hn⟩

end Maxima

/-!
## The pivot and growth conventions from the introduction

For a CP matrix the initial pivot attains the entrywise maximum. The
largest pivot magnitude also attains the maximum over all active squares.
-/

section HadamardBasics

open Matrix Real
open scoped Matrix.L2OpNorm

variable {n : ℕ} {A : Mat}

theorem CP.pivot_max (cp : CP A n) {k : ℕ} (hk : k < n) :
    IsGreatest {x : ℝ | ∃ i j : ℕ, k ≤ i ∧ i < n ∧ k ≤ j ∧ j < n ∧ x = |stage A k i j|}
      |pivot A k| := by
  refine ⟨⟨k, k, le_rfl, hk, le_rfl, hk, rfl⟩, ?_⟩
  rintro _ ⟨i, j, hi, ui, hj, uj, rfl⟩
  exact (cp k hk).2 i hi ui j hj uj

theorem CP.initial_max (hn : 0 < n) (cp : CP A n) :
    IsGreatest {x : ℝ | ∃ i j : Fin n, x = |A i j|} |A 0 0| := by
  refine ⟨⟨⟨0, hn⟩, ⟨0, hn⟩, rfl⟩, ?_⟩
  rintro _ ⟨i, j, rfl⟩
  exact (cp 0 hn).2 i (Nat.zero_le _) i.isLt j (Nat.zero_le _) j.isLt

theorem peak_attained (A : Mat) (hn : 0 < n) : ∃ k < n, peak A n = |pivot A k| := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases le_total (peak A n) |pivot A n| with h | h
    · exact ⟨n, by omega, max_eq_right h⟩
    by_cases z : n = 0
    · subst n
      exact ⟨0, by omega, max_eq_right (abs_nonneg _)⟩
    obtain ⟨k, hk, e⟩ := ih (by omega)
    exact ⟨k, by omega, (max_eq_left h).trans e⟩

theorem CP.elimination_max (hn : 0 < n) (cp : CP A n) :
    IsGreatest {x : ℝ | ∃ k < n, ∃ i j : ℕ, k ≤ i ∧ i < n ∧ k ≤ j ∧ j < n ∧ x = |stage A k i j|}
      (peak A n) := by
  obtain ⟨k, hk, e⟩ := peak_attained A hn
  refine ⟨⟨k, hk, k, k, le_rfl, hk, le_rfl, hk, e⟩, ?_⟩
  rintro _ ⟨t, ht, i, j, hi, ui, hj, uj, rfl⟩
  exact ((cp t ht).2 i hi ui j hj uj).trans (peak_ge_pivot _ ht)

theorem Had.gram (h : Had A n) :
    leading A n * (leading A n)ᵀ = (n : ℝ) • (1 : SU.Sq n) := by
  ext i j
  simpa [leading, Matrix.mul_apply, Matrix.one_apply, mul_ite] using h.orthogonal i j

theorem Had.inverse (hn : 0 < n) (h : Had A n) :
    (leading A n)⁻¹ = (n : ℝ)⁻¹ • (leading A n)ᵀ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_smul, h.gram, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

theorem had_last_pivot {k : ℕ} (cp : CP A (k + 1)) (h : Had A (k + 1)) :
    |pivot A k| = ((k + 1 : ℕ) : ℝ) := by
  have e := congrArg abs (last_diagonal cp)
  have hn : 0 < k + 1 := Nat.succ_pos k
  rw [Had.inverse hn h, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_mul, abs_inv,
    abs_of_pos (by positivity : 0 < ((k + 1 : ℕ) : ℝ)), transpose_apply, abs_one,
    show |leading A (k + 1) (Fin.last k) (Fin.last k)| = 1 from (h.sign _ _).abs_eq_one,
    mul_one, ← div_eq_mul_inv] at e
  exact (div_eq_iff (by positivity)).mp e |>.trans (one_mul _)

theorem had_growth_min (hn : 0 < n) (cp : CP A n) (h : Had A n) : (n : ℝ) ≤ growth A n := by
  cases n with
  | zero => omega
  | succ k =>
    exact (had_last_pivot cp h).symm.le.trans (pivot_le_growth (had_first hn h) k (by omega))

theorem Had.normalized_orthogonal (hn : 0 < n) (h : Had A n) :
    let X := (√(n : ℝ))⁻¹ • leading A n
    Xᵀ * X = 1 := by
  intro X
  apply mul_eq_one_comm.mp
  unfold X
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    h.gram, smul_smul, smul_smul, ← sq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    inv_mul_cancel₀ (by positivity), one_smul]

theorem Had.condition_one (hn : 0 < n) (h : Had A n) :
    ‖leading A n‖ * ‖(leading A n)⁻¹‖ = 1 := by
  have b := SU.orthogonal_norm hn (Had.normalized_orthogonal hn h)
  rw [norm_smul, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul, div_eq_iff (by positivity),
    one_mul] at b
  rw [Had.inverse hn h, norm_smul, Real.norm_of_nonneg (by positivity), transpose_norm_eq, b,
    ← mul_assoc, mul_comm _ ((n : ℝ)⁻¹), mul_assoc, ← sq, Real.sq_sqrt (Nat.cast_nonneg _),
    inv_mul_cancel₀ (by positivity)]

/-- A permutation of a nonsingular matrix can always be put in CP order. -/
theorem pivoting_permutation (u : IsUnit (leading A n)) :
    ∃ p q : Equiv.Perm (Fin n), CP (reorder A p q) n := by
  let P := fun B : Mat => ∃ p q : Equiv.Perm (Fin n), B = reorder A p q
  have unit (B : Mat) (h : P B) : IsUnit (leading B n) := by
    obtain ⟨p, q, rfl⟩ := h
    have e : leading (reorder A p q) n = (leading A n).submatrix p q := by
      ext; simp [leading, reorder, permNat]
    rw [e]
    apply Matrix.isUnit_of_right_inverse (B := ((leading A n)⁻¹).submatrix q p)
    rw [Matrix.submatrix_mul_equiv, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp u)]
    simp
  have perm (B : Mat) (h : P B) (r s : Equiv.Perm (Fin n)) : P (reorder B r s) := by
    obtain ⟨p, q, rfl⟩ := h
    have e (x y : Equiv.Perm (Fin n)) (i : ℕ) : permNat y (permNat x i) = permNat (x.trans y) i := by
      by_cases hi : i < n <;> simp [permNat, hi]
    exact ⟨r.trans p, s.trans q, by funext i j; simp only [reorder, e]⟩
  have h : P A := ⟨Equiv.refl _, Equiv.refl _, by funext i j; simp [reorder, permNat]⟩
  obtain ⟨B, ⟨p, q, rfl⟩, cp, _⟩ := complete_order unit perm A (Nat.zero_le n) h (by intro i hi; omega)
  exact ⟨p, q, cp⟩

end HadamardBasics

end HadamardQuasipoly
