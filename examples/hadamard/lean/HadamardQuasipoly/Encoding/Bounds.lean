import HadamardQuasipoly.BlockInverse
import HadamardQuasipoly.Encoding.Chains

/-!
# Lemma 4. Inverse bounds for chains and the binary matrix
-/

noncomputable section

namespace HadamardQuasipoly

/-!
## Leading inverses of the chains

The running sum u starts again at zero
at each chain boundary, so one calculation covers a direct sum of chains.
-/

section ChainNorm

open Finset Matrix
open scoped Matrix.L2OpNorm

theorem sum_triples (f : ℕ → ℝ) (a : ℕ) :
    ∑ j ∈ range (3 * a), f j =
      ∑ b ∈ range a, (f (3 * b) + f (3 * b + 1) + f (3 * b + 2)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    ring

namespace Chain
variable (l k : ℕ) (z : ℕ → ℝ)

/-- The sum u from the previous gadget of the same chain. -/
def previous (l : ℕ) (z : ℕ → ℝ) (a : ℕ) :=
  ∑ b ∈ range a, if a / l = b / l then z (3 * b + 2) else 0

theorem previous_step (a : ℕ) :
    previous l z (a + 1) =
      if (a + 1) / l = a / l then previous l z a + z (3 * a + 2) else 0 := by
  unfold previous
  rw [sum_range_succ]
  by_cases h : (a + 1) / l = a / l
  · simp [h]
  · rw [if_neg h, if_neg h, add_zero]
    apply sum_eq_zero
    intro b hb
    have lt := Nat.div_le_div_right (c := l) (mem_range.mp hb).le
    have e : a / l ≤ (a + 1) / l := Nat.div_le_div_right (Nat.le_succ a)
    rw [if_neg (by omega)]

def applyChain (l k : ℕ) (z : ℕ → ℝ) (i : ℕ) :=
  ∑ j ∈ range k, chains l i j * z j

private theorem before (a : ℕ) {i : ℕ} (hi : i < 3) :
    applyChain l (3 * a) z (3 * a + i) = if i = 2 then previous l z a else 0 := by
  unfold applyChain previous
  rw [sum_triples]
  trans ∑ b ∈ range a, if i = 2 then (if a / l = b / l then z (3 * b + 2) else 0) else 0
  swap
  · rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
  apply sum_congr rfl
  intro b hb
  have h := mem_range.mp hb
  simp [chains, show (3 * a + i) / 3 = a by omega, show (3 * a + i) % 3 = i by omega,
    show (3 * b) / 3 = b by omega, show (3 * b + 1) / 3 = b by omega,
    show (3 * b + 2) / 3 = b by omega, show (3 * b) % 3 = 0 by omega,
    show (3 * b + 1) % 3 = 1 by omega, show (3 * b + 2) % 3 = 2 by omega, h.ne', h]
  split_ifs <;> simp_all

private theorem row_end {a i : ℕ} (hi : i < 3) (ha : 3 * (a + 1) ≤ k) :
    applyChain l k z (3 * a + i) = applyChain l (3 * a + 3) z (3 * a + i) := by
  unfold applyChain
  symm
  apply sum_subset (range_mono (by omega))
  intro j hj hj'
  have h : 3 * a + 3 ≤ j := Nat.le_of_not_gt (mt mem_range.mpr hj')
  unfold chains
  rw [if_neg (by omega), if_neg (by omega), zero_mul]

private theorem diag (a : ℕ) {i j : ℕ} (hi : i < 3) (hj : j < 3) :
    chains l (3 * a + i) (3 * a + j) = halfGadget 0 0 0 i j := by
  unfold chains
  rw [if_pos (by omega), show (3 * a + i) % 3 = i by omega, show (3 * a + j) % 3 = j by omega]

/-- The block row G zₐ + e₃ uₐ₋₁ = hₐ. -/
theorem rows {a : ℕ} (ha : 3 * (a + 1) ≤ k) :
    let h := applyChain l k z
    h (3 * a) = z (3 * a) + z (3 * a + 1) ∧
    h (3 * a + 1) = z (3 * a) + z (3 * a + 2) ∧
    h (3 * a + 2) = z (3 * a + 1) + z (3 * a + 2) + previous l z a := by
  have row (i : ℕ) (hi : i < 3) :
      applyChain l k z (3 * a + i) =
        (if i = 2 then previous l z a else 0) +
        halfGadget 0 0 0 i 0 * z (3 * a) + halfGadget 0 0 0 i 1 * z (3 * a + 1) +
        halfGadget 0 0 0 i 2 * z (3 * a + 2) := by
    rw [row_end l k z hi ha, ← before l z a hi]
    unfold applyChain
    erw [sum_range_succ, sum_range_succ, sum_range_succ, diag l a hi (j := 0) (by decide),
      diag l a hi (j := 1) (by decide), diag l a hi (j := 2) (by decide)]
  dsimp
  refine ⟨?_, ?_, ?_⟩
  · simpa [halfGadget] using row 0 (by decide)
  · simpa [halfGadget] using row 1 (by decide)
  · simpa [halfGadget, add_assoc, add_left_comm, add_comm] using row 2 (by decide)

private def energy (v : ℕ → ℝ) (a : ℕ) :=
  v (3 * a) ^ 2 + v (3 * a + 1) ^ 2 + v (3 * a + 2) ^ 2

open Real

private theorem energy_nn (v : ℕ → ℝ) (a : ℕ) : 0 ≤ energy v a := by
  unfold energy
  positivity

/-- Euclidean triangle inequality for a list of block norms.
The arguments f, g, h are the squared norms of the individual blocks. -/
private theorem sum_triangle {f g h : ℕ → ℝ} (nf : ∀ a, 0 ≤ f a)
    (ng : ∀ a, 0 ≤ g a) (nh : ∀ a, 0 ≤ h a) {b c : ℝ} (nb : 0 ≤ b) (nc : 0 ≤ c)
    {r : ℕ} (step : ∀ a < r, √(f a) ≤ b * √(g a) + c * √(h a)) :
    √(∑ a ∈ range r, f a) ≤ b * √(∑ a ∈ range r, g a) + c * √(∑ a ∈ range r, h a) := by
  have point (a : ℕ) (ha : a ∈ range r) :
      f a ≤ b ^ 2 * g a + c ^ 2 * h a + 2 * b * c * (√(g a) * √(h a)) := by
    have s := pow_le_pow_left₀ (sqrt_nonneg _) (step a (mem_range.mp ha)) 2
    rw [sq_sqrt (nf _), add_sq, mul_pow, mul_pow c, sq_sqrt (ng _), sq_sqrt (nh _)] at s
    linarith only [s]
  have bound := sum_le_sum point
  simp only [sum_add_distrib, ← Finset.mul_sum] at bound
  refine (sqrt_le_iff).mpr ⟨by positivity, ?_⟩
  rw [add_sq, mul_pow, mul_pow c, sq_sqrt (sum_nonneg fun _ _ => ng _),
    sq_sqrt (sum_nonneg fun _ _ => nh _)]
  linarith only [bound, mul_le_mul_of_nonneg_left
    (Real.sum_sqrt_mul_sqrt_le (range r) ng nh) (by positivity : 0 ≤ 2 * b * c)]

private def triple (x y z : ℝ) := euclid ![x, y, z]

private theorem triple_norm (x y z : ℝ) :
    ‖triple x y z‖ = √(x ^ 2 + y ^ 2 + z ^ 2) := by
  simp [triple, EuclideanSpace.norm_eq, euclid, Fin.sum_univ_succ, Real.norm_eq_abs, add_assoc]

/-- Here (p,q,r) = G⁻¹ h, g = (-1,1,1)/2 and r = gᵀ h. The squared
Gram identity gives ‖G⁻¹ h‖ ≤ ‖h‖, with equality for zero-sum h. -/
private theorem one_block (x y w u h₀ h₁ h₂ : ℝ) (e₀ : h₀ = x + y)
    (e₁ : h₁ = x + w) (e₂ : h₂ = y + w + u) :
    |u + w| ≤ 1 / 2 * |u| + √(3 / 4) * √(h₀ ^ 2 + h₁ ^ 2 + h₂ ^ 2) ∧
    √(x ^ 2 + y ^ 2 + w ^ 2) ≤ √(h₀ ^ 2 + h₁ ^ 2 + h₂ ^ 2) + √(3 / 4) * |u| := by
  let p := (h₀ + h₁ - h₂) / 2
  let q := (h₀ - h₁ + h₂) / 2
  let r := (-h₀ + h₁ + h₂) / 2
  have ex : x = p + u / 2 := by unfold p; linarith
  have ey : y = q - u / 2 := by unfold q; linarith
  have ew : w = r - u / 2 := by unfold r; linarith
  have gram : p ^ 2 + q ^ 2 + r ^ 2 + (p + q + r) ^ 2 = h₀ ^ 2 + h₁ ^ 2 + h₂ ^ 2 := by
    unfold p q r
    ring
  have inv : ‖triple p q r‖ ≤ √(h₀ ^ 2 + h₁ ^ 2 + h₂ ^ 2) := by
    rw [triple_norm]
    apply Real.sqrt_le_sqrt
    linarith [sq_nonneg (p + q + r)]
  constructor
  · rw [show u + w = u / 2 + r by linarith only [ew]]
    apply (abs_add_le _ _).trans
    apply add_le_add
    · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact le_of_eq (by ring)
    · apply le_of_sq_le_sq _ (by positivity)
      rw [sq_abs, mul_pow, sq_sqrt (by norm_num), sq_sqrt (by positivity)]
      unfold r
      nlinarith only [sq_nonneg (h₀ + h₁), sq_nonneg (h₀ + h₂), sq_nonneg (h₁ - h₂)]
  · have coeff : ‖triple (u / 2) (-u / 2) (-u / 2)‖ = √(3 / 4) * |u| := by
      rw [triple_norm, ← Real.sqrt_sq_eq_abs u, ← Real.sqrt_mul (by norm_num)]
      congr 1
      ring
    have e : triple x y w = triple p q r + triple (u / 2) (-u / 2) (-u / 2) := by
      ext i
      fin_cases i <;> simp [triple, euclid] <;> linarith
    rw [← triple_norm, e]
    exact (norm_add_le _ _).trans (add_le_add inv coeff.le)

private theorem block_bounds {a : ℕ} (ha : 3 * (a + 1) ≤ k) :
    let h := applyChain l k z
    √((previous l z (a + 1)) ^ 2) ≤ 1 / 2 * √((previous l z a) ^ 2) + √(3 / 4) * √(energy h a) ∧
    √(energy z a) ≤ 1 * √(energy h a) + √(3 / 4) * √((previous l z a) ^ 2) := by
  obtain ⟨e₀, e₁, e₂⟩ := rows l k z ha
  obtain ⟨r, s⟩ := one_block _ _ _ _ _ _ _ e₀ e₁ e₂
  simp only [Real.sqrt_sq_eq_abs, one_mul]
  refine ⟨?_, s⟩
  rw [previous_step]
  split
  · exact r
  · exact le_trans (by simp) r

/-- The sum u is reset to zero at the end of each chain. Summing the first
recurrence gives ‖u‖ ≤ ‖u‖/2 + ‖g‖ ‖h‖. -/
private theorem previous_norm {r : ℕ} (hr : 3 * r ≤ k) :
    √(∑ a ∈ range r, previous l z a ^ 2) ≤
      2 * √(3 / 4) * √(∑ a ∈ range r, energy (applyChain l k z) a) := by
  have step := sum_triangle (r := r)
    (fun a => sq_nonneg (previous l z (a + 1))) (fun a => sq_nonneg (previous l z a))
    (energy_nn (applyChain l k z)) (by norm_num : (0 : ℝ) ≤ 1 / 2) (sqrt_nonneg (3 / 4))
    (fun a ha => (block_bounds l k z (a := a) (by omega)).1)
  have shift : ∑ a ∈ range r, previous l z a ^ 2 ≤
      ∑ a ∈ range r, previous l z (a + 1) ^ 2 := by
    have e := sum_range_succ' (fun a => previous l z a ^ 2) r
    rw [sum_range_succ, show previous l z 0 = 0 by simp [previous],
      zero_pow (by decide : 2 ≠ 0), add_zero] at e
    linarith only [e, sq_nonneg (previous l z r)]
  linarith only [(Real.sqrt_le_sqrt shift).trans step]

/-- Now ‖z‖ ≤ ‖h‖ + ‖g‖ ‖u‖ ≤ (1 + 2 ‖g‖²) ‖h‖. -/
private theorem full_blocks {r : ℕ} (hr : 3 * r ≤ k) :
    ∑ i ∈ range (3 * r), (z i) ^ 2 ≤ 25 / 4 * ∑ i ∈ range (3 * r), (applyChain l k z i) ^ 2 := by
  let h := applyChain l k z
  have step := sum_triangle (r := r) (energy_nn z) (energy_nn h)
    (fun a => sq_nonneg (previous l z a)) zero_le_one (sqrt_nonneg (3 / 4))
    (fun a ha => (block_bounds l k z (a := a) (by omega)).2)
  have estimate : √(∑ a ∈ range r, energy z a) ≤ 5 / 2 * √(∑ a ∈ range r, energy h a) := by
    apply step.trans
    have b := mul_le_mul_of_nonneg_left (previous_norm l k z hr) (sqrt_nonneg (3 / 4))
    have g : √(3 / 4) ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
    dsimp [h]
    linarith only [b, congrArg (fun t => t * √(∑ a ∈ range r, energy (applyChain l k z) a)) g]
  have sq := pow_le_pow_left₀ (sqrt_nonneg _) estimate 2
  rw [sq_sqrt (sum_nonneg fun _ _ => energy_nn z _), mul_pow,
    sq_sqrt (sum_nonneg fun _ _ => energy_nn h _)] at sq
  rw [sum_triples, sum_triples]
  norm_num at sq
  exact sq

private theorem cut_one (a : ℕ) :
    applyChain l (3 * a + 1) z (3 * a) = z (3 * a) := by
  have e := before l z a (i := 0) (by decide)
  unfold applyChain at *
  erw [sum_range_succ, e, diag l a (i := 0) (j := 0) (by decide) (by decide)]
  norm_num [halfGadget]

private theorem cut_two (a : ℕ) :
    applyChain l (3 * a + 2) z (3 * a) = z (3 * a) + z (3 * a + 1) ∧
    applyChain l (3 * a + 2) z (3 * a + 1) = z (3 * a) := by
  have e := before l z a (i := 1) (by decide)
  have u := cut_one l z a
  unfold applyChain at *
  constructor
  · erw [sum_range_succ, u, diag l a (i := 0) (j := 1) (by decide) (by decide)]
    norm_num [halfGadget]
  · erw [sum_range_succ, sum_range_succ, e, diag l a (i := 1) (j := 1) (by decide) (by decide),
      diag l a (i := 1) (j := 0) (by decide) (by decide)]
    norm_num [halfGadget]

theorem energy_bound :
    ∑ i ∈ range k, (z i) ^ 2 ≤ 25 / 4 * ∑ i ∈ range k, (applyChain l k z i) ^ 2 := by
  obtain ⟨a, e|e|e⟩ : ∃ a, k = 3 * a ∨ k = 3 * a + 1 ∨ k = 3 * a + 2 := ⟨k / 3, by omega⟩
  · subst k
    exact full_blocks l _ z le_rfl
  · subst k
    have b := full_blocks l (3 * a + 1) z (r := a) (by omega)
    rw [sum_range_succ, sum_range_succ, cut_one]
    linarith only [b, sq_nonneg (z (3 * a))]
  · subst k
    have b := full_blocks l (3 * a + 2) z (r := a) (by omega)
    obtain ⟨e₀, e₁⟩ := cut_two l z a
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, e₀, e₁]
    have last : z (3 * a) ^ 2 + z (3 * a + 1) ^ 2 ≤
        2 ^ 2 * ((z (3 * a) + z (3 * a + 1)) ^ 2 + z (3 * a) ^ 2) := by
      nlinarith only [sq_nonneg (2 * z (3 * a) + z (3 * a + 1)),
        sq_nonneg (z (3 * a) + z (3 * a + 1)), sq_nonneg (z (3 * a))]
    linarith only [b, last, sq_nonneg (z (3 * a)), sq_nonneg (z (3 * a) + z (3 * a + 1))]

end Chain

/-- Every leading block of a direct sum of chains, including a partial gadget. -/
theorem chains_norm (l k : ℕ) (unit : IsUnit (leading (chains l) k)) :
    ‖(leading (chains l) k)⁻¹‖ ≤ 5 / 2 := by
  let M := leading (chains l) k
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  change ‖euclid (M⁻¹ *ᵥ x)‖ ≤ 5 / 2 * ‖x‖
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [mul_pow]
  simp only [EuclideanSpace.norm_eq]
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  change (∑ i, ‖(M⁻¹ *ᵥ x) i‖ ^ 2) ≤ _
  simp only [Real.norm_eq_abs, sq_abs]
  let z (i : ℕ) : ℝ := if h : i < k then (M⁻¹ *ᵥ x) ⟨i, h⟩ else 0
  have zs (i : Fin k) : z i = (M⁻¹ *ᵥ x) i := by simp [z, i.isLt]
  have hs (i : Fin k) : Chain.applyChain l k z i = x i := by
    unfold Chain.applyChain
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [zs]
    change (M *ᵥ (M⁻¹ *ᵥ x)) i = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp unit),
      Matrix.one_mulVec]
  have b := Chain.energy_bound l k z
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at b
  simpa only [zs, hs, show ((5 : ℝ) / 2) ^ 2 = 25 / 4 by norm_num] using b

end ChainNorm

/-! Norms of the rectangular borders in Lemma 4. -/

section ChainBorders

open Matrix Finset Real
open scoped Matrix.L2OpNorm

/-- The Frobenius norm bounds the spectral norm. -/
theorem norm_le_of_squares {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {R : ℝ} (hR : 0 ≤ R)
    (h : ∑ i, ∑ j, (A i j) ^ 2 ≤ R ^ 2) : ‖A‖ ≤ R := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hR
  intro x
  change ‖euclid (A *ᵥ x)‖ ≤ R * ‖x‖
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [mul_pow]
  simp only [EuclideanSpace.norm_eq]
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  change (∑ i : Fin m, ‖(A *ᵥ x) i‖ ^ 2) ≤ _
  simp only [Real.norm_eq_abs, sq_abs]
  apply le_trans _ (mul_le_mul_of_nonneg_right h (by positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  exact sum_sq_le_sum_mul_sum_of_sq_eq_mul univ (fun j _ => sq_nonneg (A i j))
    (fun j _ => sq_nonneg (x j)) (fun j _ => mul_pow (A i j) (x j) 2)

private theorem sum_chain_values {l : ℕ} (hl : 0 < l) (n : ℕ) (f : ℕ → ℝ) :
    ∑ b ∈ range (l * n), f (b / l) = l * ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, mul_add]
    congr 1
    calc
      _ = ∑ _ ∈ range l, f n := by
        apply sum_congr rfl
        intro a ha
        rw [Nat.add_comm, Nat.add_mul_div_left _ _ hl, Nat.div_eq_of_lt (mem_range.mp ha),
          Nat.zero_add]
      _ = _ := by simp [nsmul_eq_mul]

namespace Expansion
variable {C : Mat} {n l : ℕ} (d : Expansion C n l)

theorem head_norm (hl : 0 < l) {k : ℕ} (hk : k ≤ 3 * (l * n)) :
    ‖(leading d.binaryMatrix k)⁻¹‖ ≤ 5 / 2 := by
  have u := leading_unit d.binaryMatrix (k := k) (fun t ht =>
    ((d.chain_complete hl le_rfl) t (ht.trans_le hk)).1)
  have e : leading d.binaryMatrix k = leading (chains l) k := by
    ext i j
    simp only [leading, binaryMatrix, panel, if_pos (i.isLt.trans_le hk), if_pos (j.isLt.trans_le hk)]
  rw [e] at u ⊢
  exact chains_norm _ _ u

theorem right_norm (hl : 0 < l) {k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    ‖rightBorder d.binaryMatrix (3 * (l * n)) k‖ = √(l : ℝ) := by
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let X := rightBorder d.binaryMatrix (3 * (l * n)) k
  have e (i : Fin (3 * (l * n))) (j : Fin k) : X i j = chainRight l 0 i j := by
    simp [X, rightBorder, binaryMatrix, panel, i.isLt]
  have gram : Xᴴ * X = (l : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
    ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, star_trivial, e, Matrix.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range (fun a => chainRight l 0 a i * chainRight l 0 a j), sum_triples]
    let f : ℕ → ℝ := fun a => (if a = i then 1 else 0) * (if a = j then 1 else 0)
    trans ∑ b ∈ range (l * n), f (b / l)
    · apply sum_congr rfl
      intro b _
      simp [chainRight, f, taken, show (3 * b + 2) / 3 = b by omega, show (3 * b) % 3 = 0 by omega,
        show (3 * b + 1) % 3 = 1 by omega, show (3 * b + 2) % 3 = 2 by omega]
    · rw [sum_chain_values hl]
      simp [f, ite_mul, mem_range, i.isLt.trans_le hkn, j.isLt.trans_le hkn,
        Matrix.one_apply, Fin.ext_iff, eq_comm]
  symm
  apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) (norm_nonneg _)).mpr
  rw [← Matrix.l2_opNorm_conjTranspose_mul_self]
  change _ = ‖Xᴴ * X‖
  rw [gram, norm_smul, norm_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), mul_one]

theorem lower_norm {k : ℕ} (hkn : k ≤ n) :
    ‖lowerBorder d.binaryMatrix (3 * (l * n)) k‖ ≤ n * √(l : ℝ) := by
  let Y := lowerBorder d.binaryMatrix (3 * (l * n)) k
  have e (i : Fin k) (j : Fin (3 * (l * n))) : Y i j = chainLeft d.E l i j := by
    simp [Y, lowerBorder, binaryMatrix, panel, j.isLt]
  apply norm_le_of_squares _ (by positivity)
  change (∑ i, ∑ j, (Y i j) ^ 2) ≤ _
  have row (i : Fin k) : ∑ j, (Y i j) ^ 2 ≤ (l : ℝ) * n := by
    simp only [e]
    rw [Fin.sum_univ_eq_sum_range (fun j => (chainLeft d.E l i j) ^ 2), sum_triples]
    calc
      _ ≤ ∑ _ ∈ range (l * n), (1 : ℝ) := by
        apply sum_le_sum
        intro b _
        simp only [chainLeft, show (3 * b) % 3 = 0 by omega, show (3 * b + 1) % 3 = 1 by omega,
          show (3 * b + 2) % 3 = 2 by omega, show (3 * b + 2) / 3 = b by omega]
        rcases d.binary (b % l + 1) i (b / l) with h | h <;> norm_num [h]
      _ = _ := by simp
  apply (sum_le_sum (fun i _ => row i)).trans
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ (n : ℝ) * (l * n) := by gcongr
    _ = _ := by ring

end Expansion

end ChainBorders

/-! Lemma 4. The inverse estimates give an explicit constant in O(n l ψ(C)). -/

section Binary

open Matrix Real
open scoped Matrix.L2OpNorm

namespace Expansion
variable {C : Mat} {n l : ℕ} (d : Expansion C n l)

/-- Once all chains are gone, the Schur complement of a longer prefix is C_[j]. -/
theorem late_norm (hn : 0 < n) (hl : 0 < l) (cp : CP C n)
    {j : ℕ} (hj : 0 < j) (hjn : j < n) :
    ‖(leading d.binaryMatrix (3 * (l * n) + j))⁻¹‖ ≤
      5 / 2 + 49 / 4 * n * l * ‖(leading C j)⁻¹‖ := by
  let p := 3 * (l * n)
  let D := d.binaryMatrix
  let G := leading D p
  have e : leading (tail D p) j = leading C j := by
    ext i k
    exact d.binary_tail hl i (i.isLt.trans hjn) k (k.isLt.trans hjn)
  have u := leading_unit C (k := j) (fun i hi => (cp i (hi.trans hjn)).1)
  have b := sharp_prefix_inverse D p j hj
    (fun t ht => (d.chain_complete hl le_rfl t ht).1) (by rw [e]; exact u)
  dsimp only at b
  rw [e] at b
  have gi : ‖G⁻¹‖ ≤ 5 / 2 := d.head_norm hl le_rfl
  have L : 1 ≤ √(l : ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ l by exact_mod_cast hl)
  have nl : 1 ≤ (n : ℝ) * √(l : ℝ) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) L
  have outer (x : ℝ) (hx : 0 ≤ x) : √(1 + x ^ 2) ≤ x + 1 :=
    (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith⟩
  have left : √(1 + ‖G⁻¹ * rightBorder D p j‖ ^ 2) ≤ 7 / 2 * √(l : ℝ) := by
    apply (outer _ (norm_nonneg _)).trans
    have h := (Matrix.l2_opNorm_mul G⁻¹ (rightBorder D p j)).trans
      (mul_le_mul gi (d.right_norm hl hj hjn.le).le (norm_nonneg _) (by norm_num))
    linarith
  have right : √(1 + ‖lowerBorder D p j * G⁻¹‖ ^ 2) ≤ 7 / 2 * (n * √(l : ℝ)) := by
    apply (outer _ (norm_nonneg _)).trans
    have h := (Matrix.l2_opNorm_mul (lowerBorder D p j) G⁻¹).trans
      (mul_le_mul (d.lower_norm hjn.le) gi (norm_nonneg _) (by positivity))
    linarith
  apply b.trans
  calc
    _ ≤ 5 / 2 + (7 / 2 * √(l : ℝ)) * ‖(leading C j)⁻¹‖ * (7 / 2 * (n * √(l : ℝ))) := by
      exact add_le_add gi (mul_le_mul (mul_le_mul_of_nonneg_right left (norm_nonneg _))
        right (by positivity) (by positivity))
    _ = _ := by
      rw [show 49 / 4 * (n : ℝ) * l = 49 / 4 * n * (√(l : ℝ)) ^ 2 by rw [Real.sq_sqrt (by positivity)]]
      ring

theorem reciprocal_binary (hn : 0 < n) (hl : 0 < l) (cp : CP C n) (first : C 0 0 = 1)
    (k : ℕ) (hk : k < 3 * (l * n) + n) :
    1 ≤ psi C n * |pivot d.binaryMatrix k| := by
  by_cases h : k < 3 * (l * n)
  · exact one_le_mul_of_one_le_of_one_le (one_le_psi hn cp (by rw [first, abs_one]))
      (d.chain_min hl k h)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  rw [d.binary_pivot hl _ (by omega)]
  exact reciprocal_le_psi cp (by omega)

theorem binary_psi (hn : 0 < n) (hl : 0 < l) (cp : CP C n) (first : C 0 0 = 1) :
    psi d.binaryMatrix (3 * (l * n) + n) ≤ 13 * n * l * psi C n := by
  have N : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have L : 1 ≤ (l : ℝ) := by exact_mod_cast hl
  have nl := one_le_mul_of_one_le_of_one_le N L
  have cost : 7 / 2 ≤ 13 * (n : ℝ) * l := by nlinarith only [nl]
  apply psi_le (by omega) (d.binary_cp hl cp)
  intro k hk
  by_cases head : k ≤ 3 * (l * n)
  · have a := d.head_norm hl head
    have b := mul_le_mul_of_nonneg_left (d.reciprocal_binary hn hl cp first k hk)
      (show (0 : ℝ) ≤ 13 * n * l by positivity)
    nlinarith only [cost, a, b]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3 * (l * n) ≤ k)
  have hj : j < n := by omega
  rw [d.binary_pivot hl _ hj]
  have a := d.late_norm hn hl cp (by omega : 0 < j) hj
  have b := mul_le_mul_of_nonneg_left (psi_at cp _ hj) (show (0 : ℝ) ≤ 13 * n * l by positivity)
  nlinarith only [cost, a, b, show 0 ≤ (n : ℝ) * l * ‖(leading C j)⁻¹‖ by positivity]

end Expansion

/-- Lemma 4 (lem:binary) for every expansion of C in the prescribed form. -/
theorem binary {C : Mat} {n l : ℕ} (d : Expansion C n l) (hn : 0 < n) (hl : 0 < l)
    (cp : CP C n) (first : C 0 0 = 1) :
    let D := d.binaryMatrix
    (∀ i j, Binary (D i j)) ∧ CP D (3 * (l * n) + n) ∧
    (∀ i < n, ∀ j < n, tail D (3 * (l * n)) i j = C i j) ∧
    psi D (3 * (l * n) + n) ≤ 13 * n * l * psi C n :=
  ⟨d.binary_entries, d.binary_cp hl cp, d.binary_tail hl, d.binary_psi hn hl cp first⟩

end Binary

end HadamardQuasipoly
