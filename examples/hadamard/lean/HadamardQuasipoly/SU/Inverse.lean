import HadamardQuasipoly.SU.Separation

/-!
# An inverse norm bound uniform over square submatrices
-/

noncomputable section

namespace HadamardQuasipoly.SU

/-!
## Inverses of submatrices of an orthogonal matrix

If the inverse has small Frobenius norm, many of its rows have small norm.
Each such row separates its own column from the span of the other columns.
-/

open Matrix Finset MeasureTheory Real
open scoped Matrix.L2OpNorm
variable {n m t : ℕ}

abbrev Triple (n : ℕ) := Indices n × Indices n × Indices n

def failure (n t : ℕ) (p : Triple n) : Set (O n) :=
  let I := p.1
  let J := p.2.1
  let T := p.2.2
  if J.card + t = I.card ∧ 2 * I.card ≤ n ∧ T.card = t ∧ Disjoint J T then
    separated I J T (512 * t / n)
  else ∅

def failures (n t : ℕ) := ⋃ p, failure n t p

theorem failures_prob (ht : 0 < t) (hs : n ≤ t * t) :
    prob (failures n t) ≤ (1 / 4 : ℝ) ^ n := by
  have b (p : Triple n) : prob (failure n t p) ≤ (1 / 32 : ℝ) ^ n := by
    unfold failure
    dsimp only
    split
    · rename_i h
      obtain ⟨dim, half, size, dis⟩ := h
      apply (separation_tail ht dim half size.le dis).trans
      rw [size]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
    · simp [prob]
  apply (prob_iUnion _ b).trans
  simp only [Triple, Indices, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_pow, ← mul_pow, ← mul_pow]
  norm_num

def frobSq {I J : Type*} [Fintype I] [Fintype J] (B : Matrix I J ℝ) :=
  ∑ i, ∑ j, B i j ^ 2

theorem frobSq_nonneg {I J : Type*} [Fintype I] [Fintype J] (B : Matrix I J ℝ) :
    0 ≤ frobSq B := by unfold frobSq; positivity

private theorem short_rows (A : Sq m) (ht : 0 < t) (size : 2 * t ≤ m)
    (bad : frobSq A < (m : ℝ) * n / (1024 * t)) :
    ∃ K : Indices m, K.card = t ∧ ∀ i ∈ K, ∑ j, A i j ^ 2 < (n : ℝ) / (512 * t) := by
  let r (i : Fin m) := ∑ j, A i j ^ 2
  let H := univ.filter (fun i => r i < (n : ℝ) / (512 * t))
  have enough : t ≤ H.card := by
    by_contra! small
    have h : (m : ℝ) ≤ 2 * (Hᶜ.card : ℝ) := by
      exact_mod_cast (show m ≤ 2 * Hᶜ.card by rw [card_compl, Fintype.card_fin]; omega)
    have c : ∑ _ ∈ Hᶜ, (n : ℝ) / (512 * t) ≤ ∑ i ∈ Hᶜ, r i := by
      apply sum_le_sum
      intro i hi
      exact le_of_not_gt fun e => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _, e⟩)
    have b := c.trans (sum_le_univ_sum_of_nonneg (fun i => by unfold r; positivity))
    rw [sum_const, nsmul_eq_mul] at b
    apply (not_le.mpr bad)
    apply le_trans _ b
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (n : ℝ) * t by positivity)]
  obtain ⟨K, hK, e⟩ := exists_subset_card_eq enough
  exact ⟨K, e, fun i hi => (mem_filter.mp (hK hi)).2⟩

private def imageEquiv (ρ : Fin m → Fin n) (hρ : Function.Injective ρ) :
    Fin m ≃ ↥(univ.image ρ) :=
  Equiv.ofBijective (fun i => ⟨ρ i, mem_image_of_mem _ (mem_univ i)⟩) (by
    constructor
    · intro x y h
      exact hρ (congrArg Subtype.val h)
    · intro i
      obtain ⟨j, _, h⟩ := mem_image.mp i.property
      exact ⟨j, Subtype.ext h⟩)

private theorem dual_rows (U : O n) (ρ κ : Fin m → Fin n) (hρ : Function.Injective ρ)
    (u : IsUnit (U.val.submatrix ρ κ)) :
    let I := univ.image ρ
    let A := (U.val.submatrix ρ κ)⁻¹
    ∃ Z : Fin m → I → ℝ, (∀ k, ∑ i, Z k i ^ 2 = ∑ j, A k j ^ 2) ∧
      ∀ k j, ∑ i, Z k i * U i (κ j) = if k = j then 1 else 0 := by
  intro I A
  let e := imageEquiv ρ hρ
  refine ⟨fun k i => A k (e.symm i), fun k => e.symm.sum_comp (fun j => A k j ^ 2), ?_⟩
  intro k j
  rw [← Equiv.sum_comp e (fun i => A k (e.symm i) * U i (κ j))]
  simp only [e.symm_apply_apply]
  change (A * U.val.submatrix ρ κ) k j = _
  rw [show A * U.val.submatrix ρ κ = 1 from Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp u), Matrix.one_apply]

private theorem dual_cut (U : O n) (I : Indices n) (D : Indices m) (κ : Fin m → Fin n)
    (hκ : Function.Injective κ) (k : Fin m) (z : I → ℝ)
    (hz : ∀ j, ∑ i, z i * U i (κ j) = if k = j then 1 else 0) (a : D.image κ → ℝ) :
    z ⬝ᵥ (cut I (D.image κ) U *ᵥ a) = if h : κ k ∈ D.image κ then a ⟨κ k, h⟩ else 0 := by
  rw [dotProduct_mulVec]
  have h (b : ↥(D.image κ)) : (z ᵥ* cut I (D.image κ) U) b =
      if κ k = b.val then 1 else 0 := by
    change (∑ i, z i * U i b.val) = _
    obtain ⟨j, _, hj⟩ := mem_image.mp b.property
    simp only [← hj, hz, hκ.eq_iff]
  unfold dotProduct
  simp only [h, ite_mul, one_mul, zero_mul]
  split
  · rename_i hb
    rw [sum_eq_single (⟨κ k, hb⟩ : ↥(D.image κ))]
    · simp
    · intro b _ hb'
      exact if_neg fun e => hb' (Subtype.ext e.symm)
    · simp
  · rename_i hb
    apply sum_eq_zero
    intro b _
    exact if_neg fun e : κ k = b.val => hb (e.symm ▸ b.property)

private theorem far_of_short {I : Type*} [Fintype I] (z v : I → ℝ) (e : z ⬝ᵥ v = 1)
    (h : ∑ i, z i ^ 2 < (n : ℝ) / (512 * t)) (hn : 0 < n) (ht : 0 < t) :
    512 * (t : ℝ) / n ≤ ∑ i, v i ^ 2 := by
  have a := sum_sq_le_sum_mul_sum_of_sq_eq_mul univ (fun i _ => sq_nonneg (z i))
    (fun i _ => sq_nonneg (v i)) (fun i _ => mul_pow _ _ 2)
  rw [show (∑ i, z i * v i) = 1 from e, one_pow] at a
  have b := a.trans (mul_le_mul_of_nonneg_right h.le (show 0 ≤ ∑ i, v i ^ 2 by positivity))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul, mul_comm (n : ℝ)] at b
  exact (div_le_iff₀ (by positivity)).mpr b

/-- Uniformity in the two injections lets us pivot the matrix after sampling it. -/
theorem inverse_submatrix {U : O n} (good : U ∉ failures n t)
    (ht : 0 < t) (size : 2 * t ≤ m) (half : 2 * m ≤ n)
    (ρ κ : Fin m → Fin n) (hρ : Function.Injective ρ) (hκ : Function.Injective κ)
    (u : IsUnit (U.val.submatrix ρ κ)) :
    (m : ℝ) * n / (1024 * t) ≤ frobSq (U.val.submatrix ρ κ)⁻¹ := by
  by_contra! bad
  obtain ⟨K, card, short⟩ := short_rows _ ht size bad
  let I := univ.image ρ
  let J := Kᶜ.image κ
  let T := K.image κ
  have ci : I.card = m := by rw [card_image_of_injective _ hρ, card_univ, Fintype.card_fin]
  have cj : J.card + t = I.card := by
    rw [ci, card_image_of_injective _ hκ, card_compl, Fintype.card_fin, card]
    omega
  have ct : T.card = t := (card_image_of_injective _ hκ).trans card
  have dis : Disjoint J T := by
    rw [disjoint_left]
    rintro _ hj hb
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hb
    obtain ⟨l, hl, he⟩ := mem_image.mp hj
    exact mem_compl.mp hl (hκ he ▸ hk)
  obtain ⟨Z, norms, dual⟩ := dual_rows U ρ κ hρ u
  apply good
  refine Set.mem_iUnion.mpr ⟨(I, J, T), ?_⟩
  change U ∈ if J.card + t = I.card ∧ 2 * I.card ≤ n ∧ T.card = t ∧ Disjoint J T then
    separated I J T (512 * t / n) else ∅
  rw [if_pos ⟨cj, ci.symm ▸ half, ct, dis⟩]
  constructor
  · apply gram_unit
    intro a b e
    ext i
    obtain ⟨k, _, hk⟩ := mem_image.mp i.property
    have eq := congrArg (fun v => Z k ⬝ᵥ v) e
    change Z k ⬝ᵥ (cut I J U *ᵥ a) = Z k ⬝ᵥ (cut I J U *ᵥ b) at eq
    have mem : κ k ∈ J := hk.symm ▸ i.property
    rw [dual_cut U I Kᶜ κ hκ k _ (dual k), dual_cut U I Kᶜ κ hκ k _ (dual k),
      dif_pos mem, dif_pos mem] at eq
    rwa [show i = ⟨κ k, mem⟩ from Subtype.ext hk.symm]
  · intro j hj a
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
    have notin : κ k ∉ J := fun h => disjoint_left.mp dis h hj
    apply far_of_short (Z k) (fun i => U i (κ k) - (cut I J U *ᵥ a) i) _
      ((norms k).trans_lt (short k hk)) (by omega) ht
    change Z k ⬝ᵥ ((fun i : I => U i (κ k)) - (cut I J U *ᵥ a)) = 1
    rw [dotProduct_sub, dual_cut U I Kᶜ κ hκ k _ (dual k), dif_neg notin, sub_zero]
    exact (dual k k).trans (if_pos rfl)

end HadamardQuasipoly.SU
