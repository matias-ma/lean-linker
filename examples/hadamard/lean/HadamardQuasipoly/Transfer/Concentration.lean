import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Fintype
import HadamardQuasipoly.Basic

/-!
# Simultaneous control by one permutation of the outer columns
-/

noncomputable section

namespace HadamardQuasipoly

/-! Exponential moments for signs and for a uniformly random balanced subset. -/

section Concentration

open Finset Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def signedSum (w : ι → ℝ) (s : Finset ι) := (∑ i ∈ s, w i) - ∑ i ∈ sᶜ, w i

theorem sign_moment (w : ι → ℝ) (t : ℝ) :
    ∑ s : Finset ι, exp (t * signedSum w s) ≤
      2 ^ (Fintype.card ι) * exp (t ^ 2 * (∑ i, w i ^ 2) / 2) := by
  have expand (s : Finset ι) : exp (t * signedSum w s) =
      (∏ i ∈ s, exp (t * w i)) * ∏ i ∈ sᶜ, exp (-(t * w i)) := by
    simp [signedSum, ← Real.exp_sum, ← Real.exp_add, Finset.mul_sum, mul_sub, sub_eq_add_neg, mul_add]
  simp_rw [expand]
  rw [← Fintype.prod_add]
  calc
    _ ≤ ∏ i, (2 * exp ((t * w i) ^ 2 / 2)) := by
      apply prod_le_prod (fun _ _ => by positivity)
      intro i _
      have h := Real.cosh_le_exp_half_sq (t * w i)
      rw [Real.cosh_eq] at h
      linarith
    _ = _ := by
      rw [prod_mul_distrib, ← Real.exp_sum]; simp only [prod_const, card_univ]
      congr 2; simp [mul_pow, ← Finset.sum_div, ← Finset.mul_sum]

private theorem transitive_subsets {s u : Finset ι} (h : s.card = u.card) :
    ∃ e : Equiv.Perm ι, s.map e.toEmbedding = u := by
  classical
  let f : s ≃ u := Fintype.equivOfCardEq (by simpa using h)
  refine ⟨f.extendSubtype, Finset.eq_of_subset_of_card_le ?_ (by simpa using h.ge)⟩
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
  exact f.extendSubtype_mem j hj

private theorem orbit_sum {s u : Finset ι} (h : s.card = u.card) (f : Finset ι → ℝ) :
    ∑ ρ : Equiv.Perm ι, f (s.map ρ.toEmbedding) =
    ∑ ρ : Equiv.Perm ι, f (u.map ρ.toEmbedding) := by
  obtain ⟨e, rfl⟩ := transitive_subsets h
  symm
  simpa [Finset.map_map, Equiv.Perm.mul_def] using
    Equiv.sum_comp (Equiv.mulRight e) (fun ρ : Equiv.Perm ι => f (s.map ρ.toEmbedding))

/-- Averaging over the images of any fixed balanced vector is exactly uniform
on the balanced vectors. Both sides are unnormalized finite sums. -/
theorem balanced_average (s : Finset ι) (f : Finset ι → ℝ) :
    (Fintype.card ι).choose s.card * (∑ ρ : Equiv.Perm ι, f (s.map ρ.toEmbedding)) =
    Fintype.card (Equiv.Perm ι) * (∑ u ∈ univ.powersetCard s.card, f u) := by
  classical
  let layer := (univ : Finset ι).powersetCard s.card
  have shuffle (ρ : Equiv.Perm ι) : (∑ u ∈ layer, f (u.map ρ.toEmbedding)) = ∑ u ∈ layer, f u := by
    apply Finset.sum_bij (fun u _ => u.map ρ.toEmbedding)
    · intro u hu; simpa [layer, mem_powersetCard] using hu
    · intro u _ v _ huv; exact Finset.map_injective _ huv
    · intro u hu; refine ⟨u.map ρ.symm.toEmbedding, ?_, ?_⟩
      · simpa [layer, mem_powersetCard] using hu
      · ext x; simp
    · intros; rfl
  have eq : ∀ u ∈ layer, s.card = u.card := by
    intro u hu; exact ((mem_powersetCard.mp hu).2).symm
  calc
    _ = ∑ u ∈ layer, ∑ ρ : Equiv.Perm ι, f (s.map ρ.toEmbedding) := by
      simp [layer, nsmul_eq_mul]
    _ = ∑ u ∈ layer, ∑ ρ : Equiv.Perm ι, f (u.map ρ.toEmbedding) :=
      sum_congr rfl (fun u hu => orbit_sum (eq u hu) f)
    _ = _ := by rw [Finset.sum_comm]; simp [shuffle, nsmul_eq_mul, layer]

/-- Indicator of the two-sided tail. All probabilities below are written as
counts divided by the size of the corresponding finite sample space. -/
private def bad (t x : ℝ) : ℝ := if t ≤ |x| then 1 else 0

private theorem bad_nonneg (t x : ℝ) : 0 ≤ bad t x := by
  unfold bad
  split <;> norm_num

/-- Apply Markov's inequality to both exponential moments, with θ = t / r. -/
private theorem sign_tail (w : ι → ℝ) {t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    (variance : ∑ i, w i ^ 2 ≤ r) :
    ∑ u : Finset ι, bad t (signedSum w u) ≤
      2 ^ Fintype.card ι * (2 * exp (-(t ^ 2) / (2 * r))) := by
  let θ := t / r
  have θp : 0 < θ := div_pos ht hr
  have markov (x : ℝ) :
      exp (θ * t) * bad t x ≤ exp (θ * x) + exp (-θ * x) := by
    unfold bad
    split
    · rename_i h
      rw [mul_one]
      rcases le_abs.mp h with p | p
      · exact (exp_le_exp.mpr (by gcongr)).trans (le_add_of_nonneg_right (exp_pos _).le)
      · apply le_trans _ (le_add_of_nonneg_left (exp_pos _).le)
        rw [neg_mul, ← mul_neg]
        exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left p θp.le)
    · rw [mul_zero]
      positivity
  have moment (s : ℝ) :
      ∑ u : Finset ι, exp (s * signedSum w u) ≤
        2 ^ Fintype.card ι * exp (s ^ 2 * r / 2) := by
    apply (sign_moment w s).trans
    gcongr
  apply le_of_mul_le_mul_left _ (exp_pos (θ * t))
  rw [Finset.mul_sum]
  apply (sum_le_sum (fun u _ => markov (signedSum w u))).trans
  rw [sum_add_distrib]
  apply (add_le_add (moment θ) (moment (-θ))).trans
  rw [neg_sq]
  have e : exp (θ ^ 2 * r / 2) = exp (θ * t) * exp (-(t ^ 2) / (2 * r)) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [θ]
    field_simp
    ring
  rw [e]
  exact le_of_eq (by ring)

/-- Restrict the independent signs to sets of exactly half the coordinates.
The central binomial coefficient bounds the conditioning loss by |ι| + 1. -/
private theorem balanced_tail {b : ℕ} (ha : Fintype.card ι = 2 * b)
    (s : Finset ι) (hs : s.card = b) (w : ι → ℝ)
    {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (variance : ∑ i, w i ^ 2 ≤ r) :
    ∑ ρ : Equiv.Perm ι, bad t (signedSum w (s.map ρ.toEmbedding)) ≤
      Fintype.card (Equiv.Perm ι) * (2 * (Fintype.card ι + 1) * exp (-(t ^ 2) / (2 * r))) := by
  let f (u : Finset ι) := bad t (signedSum w u)
  have sub : ∑ u ∈ (univ : Finset ι).powersetCard s.card, f u ≤ ∑ u, f u :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => bad_nonneg _ _)
  have bound := sub.trans (sign_tail w ht hr variance)
  have mass : (2 : ℝ) ^ Fintype.card ι ≤
      (Fintype.card ι + 1 : ℝ) * ((Fintype.card ι).choose s.card : ℝ) := by
    rw [ha, hs, pow_mul]
    norm_num
    exact_mod_cast Nat.four_pow_le_two_mul_add_one_mul_central_binom b
  have hc : 0 < ((Fintype.card ι).choose s.card : ℝ) := by
    exact_mod_cast Nat.choose_pos (Finset.card_le_univ s)
  apply le_of_mul_le_mul_left _ hc
  rw [balanced_average s f]
  apply (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right mass (by positivity : 0 ≤ 2 * exp (-(t ^ 2) / (2 * r))))
    (Nat.cast_nonneg _)).trans
  exact le_of_eq (by ring)

/-- The union bound over all the tests leaves at least one good permutation. -/
theorem exists_good_permutation {τ : Type*} [Fintype τ]
    {b : ℕ} (ha : Fintype.card ι = 2 * b) (s : τ → Finset ι) (hs : ∀ q, (s q).card = b)
    (w : τ → ι → ℝ) {r t : ℝ} (ht : 0 < t) (hr : 0 < r)
    (variance : ∀ q, ∑ i, w q i ^ 2 ≤ r)
    (budget : Fintype.card τ * (2 * (Fintype.card ι + 1) * exp (-(t ^ 2) / (2 * r))) < 1) :
    ∃ ρ : Equiv.Perm ι, ∀ q, |signedSum (w q) ((s q).map ρ.toEmbedding)| < t := by
  classical
  let fail (ρ : Equiv.Perm ι) (q : τ) := bad t (signedSum (w q) ((s q).map ρ.toEmbedding))
  let P := (Fintype.card (Equiv.Perm ι) : ℝ)
  have hP : 0 < P := by dsimp [P]; exact_mod_cast Fintype.card_pos
  by_contra! hn
  have cover (ρ : Equiv.Perm ι) : 1 ≤ ∑ q, fail ρ q := by
    obtain ⟨q, hq⟩ := hn ρ
    apply le_trans _ (Finset.single_le_sum (f := fail ρ) (fun _ _ => bad_nonneg _ _) (mem_univ q))
    simp only [fail, bad, if_pos hq, le_refl]
  have count : P ≤ ∑ q, ∑ ρ, fail ρ q := by
    rw [Finset.sum_comm]
    simpa only [sum_const, card_univ, nsmul_eq_mul, mul_one] using
      (sum_le_sum (fun ρ _ => cover ρ) (s := univ))
  have total := count.trans (sum_le_sum (fun q _ =>
    balanced_tail ha (s q) (hs q) (w q) ht hr (variance q)))
  simp only [sum_const, card_univ, nsmul_eq_mul] at total
  nlinarith only [total, mul_lt_mul_of_pos_left budget hP]

end Concentration

/-! Balanced random permutations for Proposition 1. -/

section Permutation

open Finset Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def plusSet (f : ι → ℝ) := univ.filter (fun i => f i = 1)

private theorem sum_signs (f w : ι → ℝ) (hf : ∀ i, IsSign (f i)) :
    ∑ i, f i * w i = signedSum w (plusSet f) := by
  rw [← Finset.sum_add_sum_compl (plusSet f)]
  unfold signedSum
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · apply sum_congr rfl; intro i hi; simp [(mem_filter.mp hi).2]
  · apply sum_congr rfl; intro i hi
    rcases hf i with h | h
    · exact False.elim (Finset.mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _, h⟩))
    · simp [h]

theorem balanced_permutation {τ : Type*} [Fintype τ] [Nonempty ι]
    (f w : τ → ι → ℝ) (sign : ∀ q i, IsSign (f q i))
    (balanced : ∀ q, ∑ i, f q i = 0) {b : ℕ} (ha : Fintype.card ι = 2 * b)
    {r t : ℝ} (ht : 0 < t) (hr : 0 < r) (variance : ∀ q, ∑ i, (w q i) ^ 2 ≤ r)
    (budget : (Fintype.card τ : ℝ) * (2 * (Fintype.card ι + 1) * exp (-(t ^ 2) / (2 * r))) < 1) :
    ∃ perm : Equiv.Perm ι, ∀ q, |∑ i, f q (perm i) * w q i| < t := by
  have half (q : τ) : (plusSet (f q)).card = b := by
    have e := sum_signs (f q) (fun _ => 1) (sign q)
    simp [signedSum, balanced, Finset.card_compl] at e
    have c := Finset.card_le_univ (plusSet (f q))
    rw [Nat.cast_sub c] at e
    rw [ha, Nat.cast_mul, Nat.cast_ofNat] at e
    exact_mod_cast (by linarith : ((plusSet (f q)).card : ℝ) = b)
  obtain ⟨perm, good⟩ := exists_good_permutation ha (fun q => plusSet (f q)) half w ht hr variance budget
  refine ⟨perm.symm, fun q => ?_⟩
  rw [sum_signs _ _ (fun _ => sign _ _)]
  have he : plusSet (fun i => f q (perm.symm i)) = (plusSet (f q)).map perm.toEmbedding := by
    ext i; simp [plusSet]
  rw [he]; exact good q

end Permutation

/-!
## A single permutation of the outer columns (Section 2.5)

For each test only the indicated preparatory columns carry weight.
The bound uses precisely the threshold √(8s log(2N)) and at most N² tests.
-/

section Placement

open Finset Real

/-- At t = √(8 r log(2a)), the union bound is at most 1/(4a). -/
private theorem placement_threshold {a r : ℝ} (ha : 1 ≤ a) (hr : 0 < r) :
    let t := √(8 * r * log (2 * a))
    0 < t ∧ a ^ 2 * (2 * (a + 1) * exp (-(t ^ 2) / (2 * r))) ≤ 1 / (4 * a) ∧
      1 / (4 * a) < 1 := by
  intro t
  have ha' : 0 < a := by linarith
  have hlog : 0 < log (2 * a) := log_pos (by linarith)
  have t2 : t ^ 2 = 8 * r * log (2 * a) := Real.sq_sqrt (by positivity)
  refine ⟨Real.sqrt_pos.2 (by positivity), ?_, (div_lt_one (by positivity)).mpr (by linarith)⟩
  have e : exp (-(t ^ 2) / (2 * r)) = 1 / (2 * a) ^ 4 := by
    rw [neg_div, exp_neg, one_div, t2,
      show 8 * r * log (2 * a) / (2 * r) = log ((2 * a) ^ 4) by
        rw [log_pow]; push_cast; field_simp; ring, exp_log (by positivity)]
  rw [e, ← mul_div_assoc, mul_one, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right ha (pow_nonneg ha'.le 3)]

private theorem even_order {b : ℕ} {K : Fin b → Fin b → ℝ}
    (had : IsHadamard K) (hb : 1 < b) (o : Fin b) (first : ∀ v, K o v = 1) :
    ∃ a, Fintype.card (Fin b) = 2 * a := by
  letI : Nontrivial (Fin b) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa)
  obtain ⟨v, hv⟩ := exists_ne o
  let P := univ.filter (fun z => K v z = 1)
  have plus (z) : K v z = if z ∈ P then 1 else -1 := by
    rcases had.sign v z with h | h <;> norm_num [P, h]
  have eq : ∑ z, K v z = 0 := by
    simpa only [first, mul_one, if_neg hv] using had.orthogonal v o
  simp_rw [plus] at eq
  simp [sum_ite, card_compl] at eq
  have c := card_le_univ P
  have compl : univ.filter (fun z => z ∉ P) = Pᶜ := by ext z; simp
  rw [compl, Finset.card_compl] at eq
  simp only [Fintype.card_fin] at eq c ⊢
  rw [Nat.cast_sub c] at eq
  exact ⟨P.card, by exact_mod_cast (by linarith : (b : ℝ) = 2 * P.card)⟩

/-- One permutation works for every nonfirst row, inner row and fine label.
The sign of each summand is fixed before choosing the permutation. -/
theorem place_columns {b h N : ℕ} (hb : 1 < b) (hle : b ≤ N)
    {K : Fin b → Fin b → ℝ} (had : IsHadamard K) (o : Fin b) (first : ∀ v, K o v = 1)
    {τ : Type*} [Fintype τ] (count : Fintype.card τ ≤ N ^ 2)
    (row : τ → Fin b) (ne : ∀ q, row q ≠ o) (label : τ → Fin h ↪ Fin b)
    (w : τ → Fin h → ℝ) (sign : ∀ q i, IsSign (w q i)) :
    ∃ ρ : Equiv.Perm (Fin b), ∀ q,
      |∑ i, K (row q) (ρ (label q i)) * w q i| < sqrt (8 * ((h : ℝ) + 1) * log (2 * N)) := by
  classical
  letI : Nonempty (Fin b) := ⟨o⟩
  obtain ⟨a, even⟩ := even_order had hb o first
  let f (q : τ) (v : Fin b) := K (row q) v
  have balanced (q : τ) : ∑ v, f q v = 0 := by
    simpa only [f, first, mul_one, if_neg (ne q)] using had.orthogonal (row q) o
  let weights (q : τ) (v : Fin b) := ∑ i, if label q i = v then w q i else 0
  have sumEq (q : τ) (g : Fin b → ℝ) :
      (∑ v, g v * weights q v) = ∑ i, g (label q i) * w q i := by
    simp only [weights, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp
  have variance (q : τ) : ∑ v, weights q v ^ 2 ≤ (h : ℝ) + 1 := by
    simp_rw [sq, sumEq q (weights q)]
    have val (i : Fin h) : weights q (label q i) = w q i := by
      simp [weights, (label q).injective.eq_iff]
    simp [val, fun i => (sign q i).sq_eq]
  let r := (h : ℝ) + 1
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have thresh := placement_threshold hn (by dsimp [r]; positivity : 0 < r)
  have hr : 0 < r := by dsimp [r]; positivity
  have cb : (Fintype.card (Fin b) : ℝ) ≤ N := by simpa using (Nat.cast_le (α := ℝ)).mpr hle
  have ct : (Fintype.card τ : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast count
  obtain ⟨ρ, good⟩ := balanced_permutation f weights (fun _ _ => had.sign ..)
    balanced even thresh.1 hr variance
    (lt_of_le_of_lt (by gcongr) (thresh.2.1.trans_lt thresh.2.2))
  exact ⟨ρ, fun q => by simpa only [sumEq, f] using good q⟩

end Placement

end HadamardQuasipoly
