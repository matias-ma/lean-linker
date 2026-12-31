import HadamardQuasipoly.Transfer.Comparison
import HadamardQuasipoly.Transfer.Layout

/-!
# Proposition 1. Transfer to the prescribed Hadamard order
-/

noncomputable section

namespace HadamardQuasipoly.Transfer.Layout

/-!
## Eliminating the preparatory square

On the preparatory rows each column agrees with the corresponding
column in the signed Sylvester matrix. Clearing it either subtracts
one column or adds the other h columns of a group.
-/

section PlantElimination

variable {b h r m N : ℕ} {D : Design b h r m N} (L : Layout D)
  (perm : Equiv.Perm (Fin b))

/-- The labelled matrix in elimination order. -/
def H : Mat := orderedMatrix (D.raw perm) L.rows L.cols

theorem had : Had (L.H perm) N := ordered_hadamard (D.raw_had perm) L.rows L.cols

theorem entry (i j : Fin N) : L.H perm i j = D.raw perm (L.rows i) (L.cols j) := by
  simp [H, orderedMatrix]

private theorem prep_entry (i : Fin (h * r)) (j : Fin N) :
    L.H perm i j = inner D.a D.c (prep i) (L.cols j).2 := by
  let I : Fin N := ⟨i, by have := D.fits; have := i.isLt; omega⟩
  change L.H perm I j = _
  rw [entry, show L.rows I = _ from L.prepRows i, D.raw_preparatory]

theorem preparatory : PrefixCP (L.H perm) (h * r) N := by
  have dim : (h + 1) * r = 2 ^ (D.c + D.a) := by rw [pow_add, ← D.coarse, ← D.fine, Nat.mul_comm]
  have hn : h * r ≤ N := by have := D.fits; omega
  have hk : h * r ≤ 2 ^ (D.c + D.a) := by rw [← dim]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  apply walsh_prefix hk hn (fun _ => 1) (innerSign D.a h r)
    (fun _ => Or.inl rfl) (innerSign_sign D.a h r)
  · intro i hi j hj
    exact ((L.had perm).sign ⟨i, hi⟩ ⟨j, hj⟩).abs_eq_one.le
  · intro i hi j hj
    let I : Fin (h * r) := ⟨i, hi⟩
    let J : Fin (h * r) := ⟨j, hj⟩
    let v : Fin N := ⟨j, hj.trans_le hn⟩
    change L.H perm I v = signScale _ _ _ I J
    rw [prep_entry, show L.cols v = _ from L.prepCols J]
    simpa only [Design.locate, prep_index] using inner_eq D.coarse D.fine (prep I) (prep J)
  intro j _ hj
  let J : Fin N := ⟨j, hj⟩
  let z := (L.cols J).2
  have lt : (finProdFinEquiv z).val < 2 ^ (D.c + D.a) :=
    (finProdFinEquiv z).isLt.trans_eq dim
  refine ⟨_, lt, 1, Or.inr (Or.inl rfl), ?_⟩
  intro i hi
  let I : Fin (h * r) := ⟨i, hi⟩
  change L.H perm I J = 1 * signScale _ _ _ I _
  rw [prep_entry, one_mul]
  simpa only [prep_index] using inner_eq D.coarse D.fine (prep I) z

private theorem prep_col (i : Fin N) (e : Fin h) (y : Fin r) :
    L.H perm i (finProdFinEquiv (e, y)) = D.raw perm (L.rows i) (D.locate (e.castSucc, y)) := by
  let t := finProdFinEquiv (e, y)
  let j : Fin N := ⟨t, by have := t.isLt; have := D.fits; omega⟩
  change L.H perm i j = _
  rw [entry, show L.cols j = _ from L.prepCols t]
  simp [t]

/-- For a < s the designated column itself clears the entries above the cut. -/
theorem clear_early (i j : Fin N) (e : Fin h) (y : Fin r)
    (tag : (L.cols j).2 = (e.castSucc, y)) :
    stage (L.H perm) (h * r) i j = D.raw perm (L.rows i) (L.cols j) -
      D.raw perm (L.rows i) (D.locate (e.castSucc, y)) := by
  have hp (t : ℕ) (ht : t < h * r) := (L.preparatory perm t ht).1
  let t := finProdFinEquiv (e, y)
  have copy (u : ℕ) (hu : u < h * r) : L.H perm u j = 1 * L.H perm u t := by
    let I : Fin (h * r) := ⟨u, hu⟩
    let J : Fin N := ⟨t, by have := t.isLt; have := D.fits; omega⟩
    change L.H perm I j = 1 * L.H perm I J
    rw [prep_entry, prep_entry, show L.cols J = _ from L.prepCols t, tag, one_mul]
    simp [Design.locate, t]
  rw [clear_copy hp j t.isLt copy, one_mul, entry]
  exact congrArg _ (L.prep_col perm i e y)

/-- For a = s the combination to subtract has coefficient -1 at
each preparatory column with the same fine label. -/
theorem clear_last (i j : Fin N) (y : Fin r)
    (tag : (L.cols j).2 = (Fin.last h, y)) :
    stage (L.H perm) (h * r) i j = D.raw perm (L.rows i) (L.cols j) +
      ∑ e : Fin h, D.raw perm (L.rows i) (D.locate (e.castSucc, y)) := by
  have hp (t : ℕ) (ht : t < h * r) := (L.preparatory perm t ht).1
  let c (l : Fin (h * r)) : ℝ := if (finProdFinEquiv.symm l).2 = y then -1 else 0
  have dot (f : Fin (h * r) → ℝ) :
      (∑ l, c l * f l) = -∑ e : Fin h, f (finProdFinEquiv (e, y)) := by
    rw [← finProdFinEquiv.sum_comp (fun l => c l * f l), Fintype.sum_prod_type]
    simp only [c, Equiv.symm_apply_apply]
    simp [ite_mul]
  rw [schur_interpolation (L.H perm) j c hp, dot, sub_neg_eq_add, entry]
  · simp_rw [L.prep_col perm]
  intro u hu
  let I : Fin (h * r) := ⟨u, hu⟩
  let U := finProdFinEquiv.symm I
  have ix : prep I = (U.1.castSucc, U.2) := rfl
  have f (e : Fin h) : L.H perm I (finProdFinEquiv (e, y)) =
      inner D.a D.c (prep I) (e.castSucc, y) := by
    let t := finProdFinEquiv (e, y)
    let J : Fin N := ⟨t, by have := t.isLt; have := D.fits; omega⟩
    change L.H perm I J = _
    rw [prep_entry, show L.cols J = _ from L.prepCols t]
    simp [Design.locate, t]
  change L.H perm I j = ∑ l : Fin (h * r), c l * L.H perm I l
  rw [dot, prep_entry, tag]
  simp_rw [f, ix, inner_sum D.coarse, neg_neg]

end PlantElimination

/-! ## Entries of the Schur complement in Sections 2.4 and 2.5 -/

section PlantResidual

open Real

variable {b h r m N : ℕ} {D : Design b h r m N} (L : Layout D)
  (perm : Equiv.Perm (Fin b))

private def planted (D : Design b h r m N) (i : Fin m) : Fin N :=
  ⟨h * r + i, by have := D.fits; have := i.isLt; omega⟩

private def remaining (i : ℕ) (hi : i < N - h * r) : Fin N := ⟨h * r + i, by omega⟩

/-- Remaining columns from a block a < s yield differences of signs. -/
private theorem early_bound (i j : Fin N) (e : Fin h) (y : Fin r)
    (tag : (L.cols j).2 = (e.castSucc, y)) :
    |stage (L.H perm) (h * r) i j| ≤ 2 := by
  rw [L.clear_early perm i j e y tag]
  apply (abs_sub ..).trans
  rw [((D.raw_had perm).sign ..).abs_eq_one, ((D.raw_had perm).sign ..).abs_eq_one]
  norm_num

/-- The exact sum on a row (1,s,x) and a column (v,s,y). -/
private theorem last_entry (i j : Fin N) (x y : Fin r)
    (row : L.rows i = (D.o, Fin.last h, x)) (col : (L.cols j).2 = (Fin.last h, y)) :
    stage (L.H perm) (h * r) i j = sylvester D.c x y *
      (sigma D.T D.j₀ D.row D.col (D.nameOf (L.cols j).1) x +
        ∑ e : Fin h, sigma D.T D.j₀ D.row D.col (e.castSucc, y) x) := by
  rw [L.clear_last perm i j y col, row]
  simp only [D.raw_last, col, Design.locate, D.nameOf_slot, ← Finset.sum_mul]
  ring

private theorem unused_bound (i j : Fin N) (x y : Fin r)
    (row : L.rows i = (D.o, Fin.last h, x)) (col : (L.cols j).2 = (Fin.last h, y))
    (unused : (∀ t, x ≠ D.row t) ∨ (∀ t, y ≠ D.col t)) :
    |stage (L.H perm) (h * r) i j| ≤ 2 := by
  rw [L.last_entry perm i j x y row col, abs_mul,
    (show IsSign (sylvester D.c x y) from (sylvester_had D.fine).sign ..).abs_eq_one, one_mul]
  apply (abs_add_le ..).trans
  rw [(sigma_sign _ _ _ _ D.sign _ _).abs_eq_one]
  linarith [sigma_unused D.T D.j₀ D.row D.col h D.sign x y unused]

/-- The planted submatrix is magnified by s = h+1. -/
theorem planted_block : ∀ i < m, ∀ j < m,
    tail (L.H perm) (h * r) i j = ((h : ℝ) + 1) * D.T i j := by
  intro i hi j hj
  let I : Fin m := ⟨i, hi⟩
  let J : Fin m := ⟨j, hj⟩
  change stage (L.H perm) (h * r) (planted D I) (planted D J) = ((h : ℝ) + 1) * D.T I J
  have tag : L.cols (planted D J) = D.locate (Fin.last h, D.col J) := L.plantCols J
  rw [L.last_entry perm (planted D I) _ _ _ (L.plantRows I) (congrArg Prod.snd tag), tag]
  simp only [Design.locate, D.nameOf_slot, D.ones, sigma_planted, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- On the planted rows either the column is small, or it is a
combination of two columns with coefficient sum at most s. -/
theorem planted_columns {M : ℝ} (hM : 2 ≤ M) :
    ColumnCondition (tail (L.H perm) (h * r)) D.T m (N - h * r) ((h : ℝ) + 1) M := by
  intro j hj
  let J : Fin N := remaining j hj
  let y := (L.cols J).2.2
  rcases Fin.eq_castSucc_or_eq_last (L.cols J).2.1 with ⟨e, he⟩ | he
  · left
    intro i hi
    exact (L.early_bound perm (planted D ⟨i, hi⟩) J e y (Prod.ext he rfl)).trans hM
  have tag : (L.cols J).2 = (Fin.last h, y) := Prod.ext he rfl
  by_cases hit : ∃ u, D.col u = y
  · obtain ⟨u, hu⟩ := hit
    rw [← hu] at tag
    obtain ⟨v, ε, hε, copy⟩ := sigma_column D.T D.j₀ D.row D.col (D.nameOf (L.cols J).1)
    obtain ⟨ξ, hξ, sum⟩ := two_columns D.T h u v hε
    refine Or.inr ⟨ξ, hξ, ?_⟩
    intro i hi
    let I : Fin m := ⟨i, hi⟩
    change stage (L.H perm) (h * r) (planted D I) J = _
    rw [L.last_entry perm (planted D I) _ _ _ (L.plantRows I) tag, D.ones, one_mul,
      copy I, sigma_sum, add_comm]
    exact sum i
  left
  intro i hi
  exact (L.unused_bound perm (planted D ⟨i, hi⟩) J _ y (L.plantRows _) tag
    (Or.inr (fun t eq => hit ⟨t, eq.symm⟩))).trans hM

/-- On the first outer block row, a row after the cut which is not
planted must be a row (1,s,x) with x outside the prescribed list. -/
private theorem other_row (i : ℕ) (hi : i < N - h * r) (hm : m ≤ i)
    (top : (L.rows (remaining i hi)).1 = D.o) :
    ∃ x : Fin r, L.rows (remaining i hi) = (D.o, Fin.last h, x) ∧ ∀ t, x ≠ D.row t := by
  let I : Fin N := remaining i hi
  let x := (L.rows I).2.2
  rcases Fin.eq_castSucc_or_eq_last (L.rows I).2.1 with ⟨e, he⟩ | he
  · let t := finProdFinEquiv (e, x)
    have eq : L.rows I = (D.o, prep t) := by
      rw [show prep t = _ from prep_pair e x]
      exact Prod.ext top (Prod.ext he rfl)
    have val := congrArg Fin.val (L.rows.injective (eq.trans (L.prepRows t).symm))
    change h * r + i = t.val at val
    have := t.isLt
    omega
  have eq : L.rows I = (D.o, Fin.last h, x) := Prod.ext top (Prod.ext he rfl)
  refine ⟨x, eq, ?_⟩
  intro t ht
  rw [ht] at eq
  have val := congrArg Fin.val (L.rows.injective (eq.trans (L.plantRows t).symm))
  change h * r + i = h * r + t.val at val
  have := t.isLt
  omega

theorem below_planted (good : D.GoodPlacement perm)
    (two : 2 ≤ 1 + sqrt (8 * ((h : ℝ) + 1) * log (2 * N))) :
    ∀ i < N - h * r, m ≤ i → ∀ j < N - h * r, |tail (L.H perm) (h * r) i j| ≤
      1 + sqrt (8 * ((h : ℝ) + 1) * log (2 * N)) := by
  intro i hi hm j hj
  let I : Fin N := remaining i hi
  let J : Fin N := remaining j hj
  let y := (L.cols J).2.2
  change |stage (L.H perm) (h * r) I J| ≤ _
  rcases Fin.eq_castSucc_or_eq_last (L.cols J).2.1 with ⟨e, he⟩ | he
  · exact (L.early_bound perm I J e y (Prod.ext he rfl)).trans two
  have tag : (L.cols J).2 = (Fin.last h, y) := Prod.ext he rfl
  by_cases top : (L.rows I).1 = D.o
  · obtain ⟨x, hx, unused⟩ := L.other_row i hi hm top
    exact (L.unused_bound perm I J x y hx tag (Or.inl unused)).trans two
  rw [L.clear_last perm I J y tag]
  apply (abs_add_le ..).trans
  rw [((D.raw_had perm).sign ..).abs_eq_one]
  exact add_le_add le_rfl (good (L.rows I).1 top (L.rows I).2 y).le

end PlantResidual

end HadamardQuasipoly.Transfer.Layout

namespace HadamardQuasipoly

/-! ## Proposition 1. Transfer to a prescribed Hadamard order -/

section Transfer

open Real

/-- The signed block and all its signed pivots survive completion of
the pivot ordering. In particular, their magnitudes agree. -/
def Planted (H T : Mat) (N d m : ℕ) (s : ℝ) : Prop :=
  d + m ≤ N ∧
  (∀ i < m, ∀ j < m, tail H d i j = s * T i j) ∧
  (∀ k < m, pivot H (d + k) = s * pivot T k) ∧
  s * growth T m ≤ growth H N

namespace Transfer

private theorem finish {N m d : ℕ} {T H : Mat} {s : ℝ}
    (hm : 0 < m) (size : d + m ≤ N) (hs : 0 < s) (sign : SignMatrix T m)
    (had : Had H N) (prep : PrefixCP H d N) (sel : PrefixCP (tail H d) m (N - d))
    (block : ∀ i < m, ∀ j < m, tail H d i j = s * T i j) :
    ∃ B, Had B N ∧ CP B N ∧ Planted B T N d m s := by
  obtain ⟨B, hB, pB, pres⟩ := complete_block H (by omega) size had (prep.append sel)
  have eq (i : ℕ) (hi : i < m) (j : ℕ) (hj : j < m) : tail B d i j = s * T i j := by
    have e := scaled_block_stages B H one_ne_zero
      (fun u hu v hv => (pres u hu v hv).trans (one_mul _).symm) (by omega : d ≤ d + m)
      (d + i) (by omega) (d + j) (by omega)
    rw [one_mul] at e
    exact e.trans (block i hi j hj)
  have piv (k : ℕ) (hk : k < m) : pivot B (d + k) = s * pivot T k := by
    rw [← pivot_tail]
    exact scaled_block_stages _ _ hs.ne' eq hk.le k hk k hk
  refine ⟨B, hB, pB, size, eq, piv, ?_⟩
  have first : |B 0 0| = 1 := (hB.sign ⟨0, by omega⟩ ⟨0, by omega⟩).abs_eq_one
  rw [growth, growth, first, (sign 0 hm 0 hm).abs_eq_one, div_one, div_one]
  suffices ∀ k ≤ m, s * peak T k ≤ peak B N from this m le_rfl
  intro k
  induction k with
  | zero => intro; simpa [peak] using peak_nonneg B N
  | succ k ih =>
    intro hk
    rw [peak, mul_max_of_nonneg _ _ hs.le]
    refine max_le (ih (by omega)) ?_
    have e := peak_ge_pivot B (show d + k < N by omega)
    rwa [piv k (by omega), abs_mul, abs_of_pos hs] at e

/-- The two numerical inequalities needed in the comparison lemma.
Here R = m ψ(T). -/
private theorem budget_bounds {s R n : ℝ} (hn : 1 ≤ n) (hsn : s ≤ n) (hR : 1 ≤ R)
    (budget : 16 * R ^ 2 * log (2 * n) ≤ s) :
    1 < s ∧ 2 ≤ 1 + sqrt (8 * s * log (2 * n)) ∧ (1 + sqrt (8 * s * log (2 * n))) * R ≤ s := by
  have h2 : 1 / 2 ≤ log 2 := by
    have e := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at e
    exact e
  have half := h2.trans (log_le_log (by norm_num) (by linarith : (2 : ℝ) ≤ 2 * n))
  have r2 : 1 ≤ R ^ 2 := by nlinarith
  have big : 8 ≤ s := by
    nlinarith only [budget, mul_le_mul_of_nonneg_left half (sq_nonneg R), r2]
  have sp : 0 < s := by linarith
  have lp : 0 < log (2 * n) := by linarith
  have sq := sq_sqrt (show 0 ≤ 8 * s * log (2 * n) by positivity)
  have pos := sqrt_nonneg (8 * s * log (2 * n))
  refine ⟨by linarith, ?_, ?_⟩
  · nlinarith only [sq, pos, big, mul_le_mul_of_nonneg_left half sp.le]
  have l1 : 1 ≤ log (2 * n) := by
    rw [log_mul (by norm_num) (by linarith)]
    linarith [log_le_log (by norm_num) (show (2 : ℝ) ≤ n by linarith)]
  have rle : R ≤ s / 16 := by
    nlinarith only [hR, sq_nonneg (R - 1), budget, mul_le_mul_of_nonneg_left l1 (sq_nonneg R)]
  have small : (sqrt (8 * s * log (2 * n)) * R) ^ 2 ≤ (s / sqrt 2) ^ 2 := by
    rw [mul_pow, sq, div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith only [mul_le_mul_of_nonneg_right budget sp.le]
  have e := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) small
  have rt : (4 : ℝ) / 3 ≤ sqrt 2 := by
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg (2 : ℝ)]
  have le : s / sqrt 2 ≤ 3 * s / 4 := (div_le_iff₀ (by positivity)).2
    (by nlinarith only [mul_le_mul_of_nonneg_right rt sp.le])
  linarith

end Transfer

/-- Proposition 1 (prop:transfer). N = bsq² and the cut is (s−1)q².
The order and scale constraints are those of the manuscript. -/
theorem transfer {m s q b : ℕ} (hm : 0 < m) (T : Mat) (cp : CP T m)
    (sign : SignMatrix T m) (hs : ∃ a : ℕ, s = 2 ^ a) (hq : ∃ c : ℕ, q = 2 ^ c)
    (mq : m ≤ q) (K : Mat) (had : Had K b) (wide : s * q ^ 2 ≤ b)
    (budget : 16 * (m : ℝ) ^ 2 * psi T m ^ 2 * log (2 * ((b * s * q ^ 2 : ℕ) : ℝ)) ≤ s) :
    ∃ H, Had H (b * s * q ^ 2) ∧ CP H (b * s * q ^ 2) ∧
      Planted H T (b * s * q ^ 2) ((s - 1) * q ^ 2) m s := by
  obtain ⟨a, ha⟩ := hs
  obtain ⟨c, hc⟩ := hq
  have sp : 0 < s := by rw [ha]; positivity
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero sp.ne'
  change h + 1 = 2 ^ a at ha
  have qp := hm.trans_le mq
  have qb : q ≤ q ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ qp
  have bp : 0 < b := (Nat.mul_pos sp (by positivity : 0 < q ^ 2)).trans_le wide
  let N := b * (h + 1) * q ^ 2
  have np : 0 < N := Nat.mul_pos (Nat.mul_pos bp sp) (by positivity)
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have ψ := one_le_psi hm cp (sign 0 hm 0 hm).abs_eq_one
  have R1 : 1 ≤ m * psi T m := one_le_mul_of_one_le_of_one_le m1 ψ
  have budget' : 16 * ((m : ℝ) * psi T m) ^ 2 * log (2 * N) ≤ (h : ℝ) + 1 := by
    rw [mul_pow, ← mul_assoc]
    simpa only [N, Nat.cast_succ] using budget
  have sn : h + 1 ≤ N := (Nat.le_mul_of_pos_left _ bp).trans
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < q ^ 2))
  obtain ⟨large, two, cost⟩ := Transfer.budget_bounds (by exact_mod_cast np : (1 : ℝ) ≤ N)
    (by exact_mod_cast sn) R1 budget'
  have bh : 1 < b := by
    have e : 1 < h + 1 := by exact_mod_cast large
    exact e.trans_le ((Nat.le_mul_of_pos_right _ (by positivity : 0 < q ^ 2)).trans wide)
  have fits : h * (q * q) + m ≤ N := by
    apply le_trans _ (Nat.le_mul_of_pos_left ((h + 1) * q ^ 2) bp |>.trans_eq
      (by dsimp [N]; ring : b * ((h + 1) * q ^ 2) = N))
    rw [sq, Nat.add_mul, one_mul]
    exact Nat.add_le_add_left (by simpa [sq] using mq.trans qb) _
  let o : Fin b := ⟨0, bp⟩
  let D : Transfer.Design b h (q * q) m N := {
    a := a, c := c + c, coarse := ha, fine := by rw [pow_add, hc]
    wide := by simpa [sq] using wide
    size := by dsimp [N]; ring
    fits := fits
    T := T, sign := sign, j₀ := ⟨0, hm⟩
    row := Transfer.pointRows mq qp, col := Transfer.pointCols mq qp
    ones := Transfer.ones mq qp hc
    K := fun u v => K u v * K o v
    had := had.normalize o, o := o, first := fun v => (had.sign o v).sq_eq }
  obtain ⟨L⟩ := D.layout
  obtain ⟨perm, good⟩ := D.exists_placement bh
  have block := L.planted_block perm
  have sel := compare_pivots hm (by omega : m ≤ N - h * (q * q)) cp sign (by positivity)
    (by linarith : 0 < 1 + sqrt (8 * ((h : ℝ) + 1) * log (2 * N)))
    (by rwa [mul_assoc]) block (L.planted_columns perm two) (L.below_planted perm good two)
  have e := Transfer.finish hm fits (by positivity) sign (L.had perm) (L.preparatory perm) sel.1 block
  simpa only [N, Nat.add_sub_cancel, Nat.cast_succ, sq] using e

end Transfer

end HadamardQuasipoly
