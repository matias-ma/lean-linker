import Mathlib.Data.Fintype.Sum
import HadamardQuasipoly.Transfer.Concentration
import HadamardQuasipoly.Transfer.Sylvester

/-!
# The Sylvester factors and the signed Hadamard construction
-/

noncomputable section

namespace HadamardQuasipoly

/-!
## The two Sylvester factors

The preparatory block has `h = s - 1` block rows, each of size `r = q²`.
The last row of the first factor is normalized by column signs.
-/

section Inner

theorem IsHadamard.normalize {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : ι → ι → ℝ} (had : IsHadamard W) (o : ι) :
    IsHadamard (fun i j => W i j * W o j) := by
  constructor
  · exact fun i j => (had.sign i j).mul (had.sign o j)
  · intro i j
    have e (x : ι) : W i x * W o x * (W j x * W o x) = W i x * W j x := by
      calc
        _ = W i x * W j x * (W o x * W o x) := by ring
        _ = _ := by rw [(had.sign o x).sq_eq, mul_one]
    simpa only [e] using had.orthogonal i j

theorem sylvester_had {n t : ℕ} (hn : n = 2 ^ t) : Had (sylvester t) n := by
  subst n
  let e := (index t).symm
  have lab (i : Fin (2 ^ t)) : label t i = e i := by simp [label, e, Nat.mod_eq_of_lt i.isLt]
  constructor
  · exact fun _ _ => (walsh_hadamard t).sign ..
  · intro i j
    simp only [sylvester, lab]
    rw [e.sum_comp (fun k => walsh (e i) k * walsh (e j) k),
      (walsh_hadamard t).orthogonal]
    simp only [e.injective.eq_iff, Fintype.card_congr (index t)]

/-- Lexicographic product rule for the Sylvester matrices. -/
theorem sylvester_product {a c s r : ℕ} (hs : s = 2 ^ a) (hr : r = 2 ^ c)
    (x y : Fin s × Fin r) :
    sylvester (c + a) (finProdFinEquiv x) (finProdFinEquiv y) =
      sylvester a x.1 y.1 * sylvester c x.2 y.2 := by
  subst s r
  have split (z : Fin (2 ^ a) × Fin (2 ^ c)) :
      label (c + a) (finProdFinEquiv z) = (splitCube a c).symm (label a z.1, label c z.2) := by
    apply (index (c + a)).injective
    apply Fin.ext
    rw [index_label ((finProdFinEquiv z).isLt.trans_eq (by rw [pow_add, Nat.mul_comm])),
      index_join, index_label z.1.isLt, index_label z.2.isLt]
    change z.2.val + 2 ^ c * z.1.val = _
    ring
  rw [sylvester, split, split, walsh_join]
  rfl

namespace Transfer

abbrev Axis (h r : ℕ) := Fin (h + 1) × Fin r

variable {h r : ℕ}

/-- W = ŵₛ ⊗ Wᵣ, with r = q². -/
def inner (a c : ℕ) (x y : Axis h r) : ℝ :=
  (sylvester a x.1 y.1 * sylvester a (Fin.last h) y.1) * sylvester c x.2 y.2

theorem inner_had {a c : ℕ} (hs : h + 1 = 2 ^ a) (hr : r = 2 ^ c) :
    IsHadamard (inner (h := h) (r := r) a c) :=
  tensor_hadamard ((sylvester_had hs).normalize (Fin.last h)) (sylvester_had hr)

theorem inner_last {a c : ℕ} (hs : h + 1 = 2 ^ a) (x : Fin r) (y : Axis h r) :
    inner a c (Fin.last h, x) y = sylvester c x y.2 := by
  have g : IsSign (sylvester a (Fin.last h) y.1) := (sylvester_had hs).sign ..
  simp only [inner, g.sq_eq, one_mul]

/-- Equation (zerosum) restricted to the first h columns of the coarse factor. -/
theorem inner_sum {a c : ℕ} (hs : h + 1 = 2 ^ a) (e : Fin h) (x y : Fin r) :
    (∑ i : Fin h, inner a c (e.castSucc, x) (i.castSucc, y)) =
      -inner a c (e.castSucc, x) (Fin.last h, y) := by
  have orth := (sylvester_had hs).orthogonal e.castSucc (Fin.last h)
  rw [if_neg (Fin.castSucc_ne_last e), Fin.sum_univ_castSucc] at orth
  simp only [inner, ← Finset.sum_mul]
  rw [eq_neg_of_add_eq_zero_left orth, neg_mul]

/-- Column signs on the unmodified Sylvester matrix of order sr. -/
def innerSign (a h r j : ℕ) : ℝ :=
  if hj : j < (h + 1) * r then
    sylvester a (Fin.last h) (finProdFinEquiv.symm (⟨j, hj⟩ : Fin ((h + 1) * r))).1
  else 1

theorem innerSign_sign (a h r j : ℕ) : IsSign (innerSign a h r j) := by
  unfold innerSign
  split
  · exact (walsh_hadamard _).sign ..
  exact Or.inl rfl

theorem inner_eq {a c : ℕ} (hs : h + 1 = 2 ^ a) (hr : r = 2 ^ c) (x y : Axis h r) :
    inner a c x y = signScale (sylvester (c + a)) (fun _ => 1) (innerSign a h r)
      (finProdFinEquiv x) (finProdFinEquiv y) := by
  simp only [signScale, innerSign, dif_pos (finProdFinEquiv y).isLt, Fin.eta,
    Equiv.symm_apply_apply, sylvester_product hs hr, inner]
  ring

/-- xᵢ = (1,i), yⱼ = (j,1) in the paper's one-based coordinates. -/
def pointRows {m q : ℕ} (h : m ≤ q) (hq : 0 < q) : Fin m ↪ Fin (q * q) :=
  ⟨fun i => finProdFinEquiv (⟨0, hq⟩, i.castLE h),
    fun _ _ e => Fin.ext (congrArg (fun z : Fin q × Fin q => z.2.val) (finProdFinEquiv.injective e))⟩

def pointCols {m q : ℕ} (h : m ≤ q) (hq : 0 < q) : Fin m ↪ Fin (q * q) :=
  ⟨fun i => finProdFinEquiv (i.castLE h, ⟨0, hq⟩),
    fun _ _ e => Fin.ext (congrArg (fun z : Fin q × Fin q => z.1.val) (finProdFinEquiv.injective e))⟩

private theorem first_label (a : ℕ) : label a 0 = zeroLabel a := by
  have e (t : ℕ) : (index t (zeroLabel t)).val = 0 := by
    induction t with
    | zero => rfl
    | succ t ih => simp [zeroLabel, ih]
  exact (index a).injective (Fin.ext ((index_label (by positivity : 0 < 2 ^ a)).trans (e a).symm))

theorem ones {m q b : ℕ} (h : m ≤ q) (hq : 0 < q) (eq : q = 2 ^ b) (i j : Fin m) :
    sylvester (b + b) (pointRows h hq i) (pointCols h hq j) = 1 := by
  change sylvester (b + b) (finProdFinEquiv ((⟨0, hq⟩ : Fin q), i.castLE h))
    (finProdFinEquiv (j.castLE h, (⟨0, hq⟩ : Fin q))) = 1
  rw [sylvester_product eq eq]
  simp [sylvester, first_label, walsh_symm (zeroLabel b)]

end Transfer

end Inner

end HadamardQuasipoly

namespace HadamardQuasipoly.Transfer

/-!
## Block columns and elimination order

An axis index (e,x) enumerates the rows or columns in an inner copy.
The selected location for the column f_{a,y} is (slot(a,y),a,y).
-/

section Ordering

open Finset

def outerPhase {O ι : Type*} (K : O → O → ℝ) (W f : ι → ι → ℝ) (z : O → ι) (i j : O × ι) : ℝ :=
  K i.1 j.1 * f i.2 (z j.1) * W i.2 j.2

theorem outerPhase_hadamard {O ι : Type*} [Fintype O] [DecidableEq O]
    {K : O → O → ℝ} (hK : IsHadamard K) [Fintype ι] [DecidableEq ι]
    {W f : ι → ι → ℝ} (hW : IsHadamard W) (hf : ∀ x z, IsSign (f x z))
    (z : O → ι) : IsHadamard (outerPhase K W f z) := by
  constructor
  · intro i j
    exact ((hK.sign _ _).mul (hf _ _)).mul (hW.sign _ _)
  · rintro ⟨u, x⟩ ⟨u', x'⟩
    rw [Fintype.sum_prod_type]
    simp only [outerPhase]
    simp_rw [show ∀ v y, K u v * f x (z v) * W x y *
        (K u' v * f x' (z v) * W x' y) =
        (K u v * K u' v * (f x (z v) * f x' (z v))) *
          (W x y * W x' y) by intros; ring, ← Finset.mul_sum, hW.orthogonal]
    by_cases hx : x = x'
    · subst x'
      simp only [if_pos rfl, fun v => (hf x (z v)).sq_eq, mul_one]
      rw [← Finset.sum_mul, hK.orthogonal]
      by_cases hu : u = u' <;> simp [hu, Fintype.card_prod, mul_comm]
    · simp [hx]

private theorem extend_outer_prefix {X : Type*} [Fintype X] [Nonempty X] {N k : ℕ}
    (card : Fintype.card X = N) (hk : k ≤ N) (f : Fin k ↪ X) :
    ∃ e : Fin N ≃ X, ∀ i : Fin k, e (i.castLE hk) = f i := by
  classical
  let F (i : Fin N) : X := if hi : i.val < k then f ⟨i.val, hi⟩ else Classical.arbitrary X
  let S := univ.filter (fun i : Fin N => i.val < k)
  have inj : Set.InjOn F S := by
    intro i hi j hj eq
    have ib := (mem_filter.mp hi).2
    have jb := (mem_filter.mp hj).2
    simp only [F, dif_pos ib, dif_pos jb] at eq
    exact Fin.ext (congrArg (fun z : Fin k => z.val) (f.injective eq))
  obtain ⟨e, h⟩ := Finset.exists_equiv_extend_of_card_eq (t := univ)
    (by simpa using card.symm : Fintype.card (Fin N) = (univ : Finset X).card)
    (s := S) (f := F) (by simp) inj
  refine ⟨e.trans (⟨Subtype.val, fun x => ⟨x, mem_univ x⟩, fun _ => rfl, fun _ => rfl⟩ :
    ↥(univ : Finset X) ≃ X), fun i => ?_⟩
  change (e (i.castLE hk)).val = _
  rw [h _ (by simp [S, i.isLt])]; simp [F, i.isLt]

def orderedMatrix {X : Type*} {N : ℕ} (A : X → X → ℝ) (r c : Fin N ≃ X) : Mat := fun i j =>
  if hi : i < N then if hj : j < N then A (r ⟨i, hi⟩) (c ⟨j, hj⟩) else 0 else 0

theorem ordered_hadamard {X : Type*} [Fintype X] [DecidableEq X] {N : ℕ} {A : X → X → ℝ}
    (had : IsHadamard A) (r c : Fin N ≃ X) : Had (orderedMatrix A r c) N := by
  constructor
  · intro i j; simpa [orderedMatrix, i.isLt, j.isLt] using had.sign (r i) (c j)
  · intro i j
    have entry (i j : Fin N) : orderedMatrix A r c i j = A (r i) (c j) := by
      simp [orderedMatrix, i.isLt, j.isLt]
    simp_rw [entry]
    rw [c.sum_comp (fun z => A (r i) z * A (r j) z), had.orthogonal]
    simp only [r.injective.eq_iff, ← Fintype.card_congr c]

variable {b h r m N : ℕ}

abbrev Location (b h r : ℕ) := Fin b × Axis h r

/-- Enumeration of the preparatory indices by their first two inner coordinates. -/
def prep (t : Fin (h * r)) : Axis h r :=
  let z := finProdFinEquiv.symm t
  (z.1.castSucc, z.2)

@[simp] theorem prep_pair (a : Fin h) (y : Fin r) :
    prep (finProdFinEquiv (a, y)) = (a.castSucc, y) := by simp [prep]

@[simp] theorem prep_index (t : Fin (h * r)) :
    (finProdFinEquiv (prep t)).val = t.val := by
  change (finProdFinEquiv (finProdFinEquiv.symm t)).val = t.val
  rw [Equiv.apply_symm_apply]

theorem prep_ne (i : Fin (h * r)) : (prep i).1 ≠ Fin.last h :=
  Fin.castSucc_ne_last _

/-- Enumerate all preparatory labels followed by the m planted labels. -/
def startList (X : Fin m ↪ Fin r) : Fin (h * r + m) ↪ Axis h r :=
  let f : Fin (h * r) ⊕ Fin m → Axis h r :=
    Sum.elim prep (fun i => (Fin.last h, X i))
  have inj : Function.Injective f := by
    intro i j eq
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        have e := congrArg (fun z : Axis h r => (finProdFinEquiv z).val)
          (show prep i = prep j from eq)
        exact congrArg Sum.inl (Fin.ext (by simpa only [prep_index] using e))
      | inr j => exact False.elim (prep_ne i (congrArg Prod.fst eq))
    | inr i =>
      cases j with
      | inl j => exact False.elim (prep_ne j (congrArg Prod.fst eq.symm))
      | inr j => exact congrArg Sum.inr (X.injective (congrArg Prod.snd eq))
  finSumFinEquiv.symm.toEmbedding.trans ⟨f, inj⟩

@[simp] theorem start_prep (X : Fin m ↪ Fin r) (t : Fin (h * r)) :
    startList X (t.castAdd m) = prep t := by
  simp [startList, finSumFinEquiv_symm_apply_castAdd]

@[simp] theorem start_point (X : Fin m ↪ Fin r) (t : Fin m) :
    startList X (t.natAdd (h * r)) = (Fin.last h, X t) := by
  simp [startList, finSumFinEquiv_symm_apply_natAdd]

/-- The rest of either enumeration is arbitrary. -/
theorem order_axis (size : N = b * ((h + 1) * r)) (hN : h * r + m ≤ N)
    (X : Fin m ↪ Fin r) (f : Axis h r ↪ Location b h r) (o : Location b h r) :
    ∃ ord : Fin N ≃ Location b h r,
      (∀ i : Fin (h * r), ord ⟨i, by have := i.isLt; omega⟩ = f (prep i)) ∧
      (∀ i : Fin m, ord ⟨h * r + i, by have := i.isLt; omega⟩ = f (Fin.last h, X i)) := by
  letI : Nonempty (Location b h r) := ⟨o⟩
  have card : Fintype.card (Location b h r) = N := by simp [Location, Axis, size]
  obtain ⟨ord, ord_eq⟩ := extend_outer_prefix card hN ((startList X).trans f)
  refine ⟨ord, fun i => ?_, fun i => ?_⟩
  · exact (ord_eq (i.castAdd m)).trans (congrArg f (start_prep X i))
  · exact (ord_eq (i.natAdd (h * r))).trans (congrArg f (start_point X i))

/-- A distinct outer column for each inner label. -/
def slot (wide : (h + 1) * r ≤ b) : Axis h r ↪ Fin b :=
  finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb wide)

def tag (_wide : (h + 1) * r ≤ b) (defaultLabel : Axis h r) (v : Fin b) : Axis h r :=
  if hv : v.val < (h + 1) * r then finProdFinEquiv.symm ⟨v.val, hv⟩ else defaultLabel

@[simp] theorem tag_slot (wide : (h + 1) * r ≤ b) (z t : Axis h r) :
    tag wide z (slot wide t) = t := by
  have eq : (slot wide t).val = (finProdFinEquiv t).val := rfl
  simp only [tag, eq, dif_pos (finProdFinEquiv t).isLt, Fin.eta, Equiv.symm_apply_apply]

/-- Applying one outer permutation does not change the Hadamard identity. -/
theorem permute_columns {K : Fin b → Fin b → ℝ} (had : IsHadamard K)
    (ρ : Equiv.Perm (Fin b)) : IsHadamard (fun u v => K u (ρ v)) := by
  constructor
  · exact fun _ _ => had.sign ..
  · intro i j
    exact (Equiv.sum_comp ρ (fun z => K i z * K j z)).trans (had.orthogonal i j)

end Ordering

/-!
## Choosing the signs on the last block row

The two lookups identify the points xᵢ and yⱼ of the all-ones submatrix.
The exponent in the alternating sign is the one-based column number.
-/

section PlantSigns

open scoped Classical

def labelLookup {J F : Type*} (lab : J ↪ F) (z : F) : Option J :=
  if h : ∃ j, lab j = z then some h.choose else none

@[simp] theorem lookup_label {J F : Type*} (lab : J ↪ F) (j : J) :
    labelLookup lab (lab j) = some j := by
  have h : ∃ k, lab k = lab j := ⟨j, rfl⟩
  simp [labelLookup, h, lab.injective h.choose_spec]

theorem label_of_lookup {J F : Type*} {lab : J ↪ F} {z : F} {j : J}
    (h : labelLookup lab z = some j) : lab j = z := by
  unfold labelLookup at h; split at h
  · rename_i eq; exact Option.some.inj h ▸ eq.choose_spec
  · contradiction

private def alt (i : ℕ) : ℝ := (-1 : ℝ) ^ (i + 1)

private theorem alt_sign (i : ℕ) : IsSign (alt i) := by
  induction i with
  | zero => exact Or.inr (by simp [alt])
  | succ i ih =>
    rw [show alt (i + 1) = alt i * (-1) by simp [alt, pow_succ]]
    exact ih.mul (Or.inr rfl)

private theorem alternating (h : ℕ) : |∑ i : Fin h, alt i| ≤ 1 := by
  have formula (n : ℕ) : (∑ i : Fin n, alt i) = ((-1 : ℝ) ^ n - 1) / 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      change (∑ i : Fin n, alt i) + alt n = _
      rw [ih, alt, pow_succ]
      ring
  rw [formula]
  have e : |(-1 : ℝ) ^ h| = 1 := by simp
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_sub ((-1 : ℝ) ^ h) 1, abs_one (α := ℝ)]

variable {m r h : ℕ} (T : Mat) (j₀ : Fin m) (row col : Fin m ↪ Fin r)

/-- Equation (signs). For the unlabelled copies the default label will be (s,y₁). -/
def sigma (z : Axis h r) (x : Fin r) : ℝ :=
  match labelLookup row x with
  | some i =>
    match labelLookup col z.2 with
    | some j => T i j
    | none => alt z.1 * T i j₀
  | none => alt z.1

theorem sigma_sign (sign : SignMatrix T m) (z : Axis h r) (x : Fin r) :
    IsSign (sigma T j₀ row col z x) := by
  unfold sigma
  split
  · split
    · exact sign _ (Fin.isLt _) _ (Fin.isLt _)
    exact (alt_sign _).mul (sign _ (Fin.isLt _) _ j₀.isLt)
  exact alt_sign _

@[simp] theorem sigma_planted (i j : Fin m) (u : Fin (h + 1)) :
    sigma T j₀ row col (u, col j) (row i) = T i j := by
  simp [sigma]

theorem sigma_column (z : Axis h r) : ∃ j : Fin m, ∃ ε : ℝ, IsSign ε ∧
    ∀ i : Fin m, sigma T j₀ row col z (row i) = ε * T i j := by
  cases hz : labelLookup col z.2 with
  | none => exact ⟨j₀, alt z.1, alt_sign _, fun i => by simp [sigma, hz]⟩
  | some j => exact ⟨j, 1, Or.inl rfl, fun i => by simp [sigma, hz]⟩

theorem sigma_sum (h : ℕ) (i j : Fin m) :
    (∑ u : Fin h, sigma T j₀ row col (u.castSucc, col j) (row i)) = h * T i j := by
  simp [nsmul_eq_mul]

theorem sigma_unused (h : ℕ) (sign : SignMatrix T m) (x y : Fin r)
    (unused : (∀ i, x ≠ row i) ∨ (∀ j, y ≠ col j)) :
    |∑ u : Fin h, sigma T j₀ row col (u.castSucc, y) x| ≤ 1 := by
  cases hx : labelLookup row x with
  | none => simpa only [sigma, hx, Fin.coe_castSucc] using alternating h
  | some i =>
    have hy : labelLookup col y = none := by
      cases h' : labelLookup col y with
      | none => rfl
      | some j =>
        rcases unused with hr | hc
        · exact False.elim (hr i (label_of_lookup hx).symm)
        exact False.elim (hc j (label_of_lookup h').symm)
    simp only [sigma, hx, hy, Fin.coe_castSucc, ← Finset.sum_mul, abs_mul,
      (sign i i.isLt j₀ j₀.isLt).abs_eq_one, mul_one]
    exact alternating h

/-- Coefficients (s−1)eⱼ + εeⱼ' on the planted rows. The two indices may coincide. -/
theorem two_columns (h : ℕ) (j j' : Fin m) {ε : ℝ} (he : IsSign ε) :
    ∃ ξ : Fin m → ℝ, (∑ t, |ξ t|) ≤ (h : ℝ) + 1 ∧ ∀ i : ℕ,
      h * T i j + ε * T i j' = ∑ t, ξ t * T i t := by
  let u (t : Fin m) := if t = j then (h : ℝ) else 0
  let v (t : Fin m) := if t = j' then ε else 0
  refine ⟨fun t => u t + v t, ?_, ?_⟩
  · apply (Finset.sum_le_sum (s := Finset.univ) (fun t _ => abs_add_le (u t) (v t))).trans
    rw [Finset.sum_add_distrib]
    simp [u, v, apply_ite abs, he.abs_eq_one]
  intro i
  simp [u, v, add_mul, Finset.sum_add_distrib, ite_mul]

end PlantSigns

/-!
## The Hadamard construction in Section 2.3

A design fixes the labels and signs. A layout places the prescribed
rows and columns first. The only remaining choice is the permutation
of the columns of K, which leaves the preparatory rows unchanged.
-/

section Design

open Real

structure Design (b h r m N : ℕ) where
  a : ℕ
  c : ℕ
  coarse : h + 1 = 2 ^ a
  fine : r = 2 ^ c
  wide : (h + 1) * r ≤ b
  size : N = b * ((h + 1) * r)
  fits : h * r + m ≤ N
  T : Mat
  sign : SignMatrix T m
  j₀ : Fin m
  row : Fin m ↪ Fin r
  col : Fin m ↪ Fin r
  ones : ∀ i j, sylvester c (row i) (col j) = 1
  K : Fin b → Fin b → ℝ
  had : IsHadamard K
  o : Fin b
  first : ∀ v, K o v = 1

variable {b h r m N : ℕ}

namespace Design
variable (D : Design b h r m N)

/-- The preferred outer column for a label. -/
def locate (z : Axis h r) : Location b h r := (slot D.wide z, z)

/-- The label corresponding to an arbitrary outer column. -/
def nameOf (v : Fin b) := tag D.wide (Fin.last h, D.col D.j₀) v

@[simp] theorem nameOf_slot (z : Axis h r) : D.nameOf (slot D.wide z) = z :=
  tag_slot ..

/-- Change only the last block row. -/
def rowSign (x z : Axis h r) : ℝ :=
  if x.1 = Fin.last h then sigma D.T D.j₀ D.row D.col z x.2 else 1

theorem rowSign_sign (x z : Axis h r) : IsSign (D.rowSign x z) := by
  unfold rowSign
  split
  · exact sigma_sign _ _ _ _ D.sign _ _
  exact Or.inl rfl

/-- Entry of the selected column f_{a,y} on the first outer block row. -/
def selected (x z : Axis h r) := D.rowSign x z * inner D.a D.c x z

theorem selected_sign (x z : Axis h r) : IsSign (D.selected x z) :=
  (D.rowSign_sign x z).mul ((inner_had D.coarse D.fine).sign x z)

@[simp] theorem selected_last (x : Fin r) (z : Axis h r) :
    D.selected (Fin.last h, x) z =
      sigma D.T D.j₀ D.row D.col z x * sylvester D.c x z.2 := by
  simp [selected, rowSign, inner_last D.coarse]

/-- Equation (H) before putting the selected columns first. -/
def raw (perm : Equiv.Perm (Fin b)) : Location b h r → Location b h r → ℝ :=
  outerPhase (fun u v => D.K u (perm v)) (inner D.a D.c) D.rowSign D.nameOf

theorem raw_had (perm : Equiv.Perm (Fin b)) : IsHadamard (D.raw perm) :=
  outerPhase_hadamard (permute_columns D.had perm) (inner_had D.coarse D.fine)
    D.rowSign_sign D.nameOf

theorem raw_selected (perm : Equiv.Perm (Fin b)) (i : Location b h r) (z : Axis h r) :
    D.raw perm i (D.locate z) = D.K i.1 (perm (slot D.wide z)) * D.selected i.2 z := by
  simp only [raw, outerPhase, locate, nameOf_slot, selected, mul_assoc]

theorem raw_preparatory (perm : Equiv.Perm (Fin b)) (i : Fin (h * r)) (j : Location b h r) :
    D.raw perm (D.o, prep i) j = inner D.a D.c (prep i) j.2 := by
  simp only [raw, outerPhase, D.first, rowSign, if_neg (prep_ne i), one_mul]

theorem raw_last (perm : Equiv.Perm (Fin b)) (x : Fin r) (j : Location b h r) :
    D.raw perm (D.o, Fin.last h, x) j =
      sigma D.T D.j₀ D.row D.col (D.nameOf j.1) x * sylvester D.c x j.2.2 := by
  simp [raw, outerPhase, D.first, rowSign, inner_last D.coarse]

/-- The exact simultaneous bounds on the sums of the preparatory columns. -/
def GoodPlacement (perm : Equiv.Perm (Fin b)) : Prop :=
  ∀ u, u ≠ D.o → ∀ x : Axis h r, ∀ y : Fin r,
    |∑ i : Fin h, D.raw perm (u, x) (D.locate (i.castSucc, y))| <
      sqrt (8 * ((h : ℝ) + 1) * log (2 * N))

theorem exists_placement (hb : 1 < b) : ∃ perm, D.GoodPlacement perm := by
  let Test := {u : Fin b // u ≠ D.o} × Axis h r × Fin r
  let rowOf (q : Test) := q.1.val
  let names (q : Test) (i : Fin h) : Axis h r := (i.castSucc, q.2.2)
  let labels (q : Test) : Fin h ↪ Fin b :=
    ⟨fun i => slot D.wide (names q i), fun _ _ e =>
      Fin.ext (congrArg (fun x : Axis h r => x.1.val) ((slot D.wide).injective e))⟩
  have rp : 0 < r := by rw [D.fine]; positivity
  have bN : b ≤ N := by rw [D.size]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have rN : r ≤ N := (Nat.le_mul_of_pos_left r (by omega : 0 < h + 1)).trans (D.wide.trans bN)
  have count : Fintype.card Test ≤ N ^ 2 := by
    have outer : Fintype.card {u : Fin b // u ≠ D.o} ≤ b := by
      simp
    simp only [Test, Axis, Fintype.card_prod, Fintype.card_fin, ← Nat.mul_assoc, sq]
    apply Nat.mul_le_mul _ rN
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ outer).trans_eq D.size.symm
  obtain ⟨perm, hperm⟩ := place_columns hb bN D.had D.o D.first count rowOf
    (fun q => q.1.property) labels (fun q i => D.selected q.2.1 (names q i))
    (fun _ _ => D.selected_sign _ _)
  refine ⟨perm, ?_⟩
  intro u hu x y
  simp only [D.raw_selected]
  exact hperm (⟨u, hu⟩, x, y)

end Design

/-- The two enumerations send the designated prefix to the exact paper labels. -/
structure Layout (D : Design b h r m N) where
  rows : Fin N ≃ Location b h r
  cols : Fin N ≃ Location b h r
  prepRows : ∀ t : Fin (h * r), rows ⟨t, by have := t.isLt; have := D.fits; omega⟩ = (D.o, prep t)
  prepCols : ∀ t : Fin (h * r), cols ⟨t, by have := t.isLt; have := D.fits; omega⟩ = D.locate (prep t)
  plantRows : ∀ i : Fin m, rows ⟨h * r + i, by have := i.isLt; have := D.fits; omega⟩ =
    (D.o, Fin.last h, D.row i)
  plantCols : ∀ j : Fin m, cols ⟨h * r + j, by have := j.isLt; have := D.fits; omega⟩ =
    D.locate (Fin.last h, D.col j)

theorem Design.layout (D : Design b h r m N) : Nonempty (Layout D) := by
  let z := D.locate (Fin.last h, D.col D.j₀)
  obtain ⟨rows, pr, sr⟩ := order_axis D.size D.fits D.row
    ⟨fun x => (D.o, x), fun _ _ e => congrArg Prod.snd e⟩ z
  obtain ⟨cols, pc, sc⟩ := order_axis D.size D.fits D.col
    ⟨D.locate, fun _ _ e => congrArg Prod.snd e⟩ z
  exact ⟨⟨rows, cols, pr, pc, sr, sc⟩⟩

end Design

end HadamardQuasipoly.Transfer
