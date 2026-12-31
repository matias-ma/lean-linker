import Mathlib.Logic.Equiv.Fin.Basic
import HadamardQuasipoly.Elimination

/-!
# Lemma 2. Complete pivots of a bordered Sylvester matrix
-/

noncomputable section

namespace HadamardQuasipoly

/-! Walsh matrices stored with the high bit first. -/

def Cube : ℕ → Type
  | 0 => Unit
  | n + 1 => Bool × Cube n

instance cubeFin : (n : ℕ) → Fintype (Cube n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => letI := cubeFin n; inferInstanceAs (Fintype (Bool × Cube n))

instance cubeEq : (n : ℕ) → DecidableEq (Cube n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 => letI := cubeEq n; inferInstanceAs (DecidableEq (Bool × Cube n))

def walsh : {n : ℕ} → Cube n → Cube n → ℝ
  | 0, _, _ => 1
  | _ + 1, (u, x), (v, y) => W₂ u v * walsh x y

theorem walsh_hadamard : ∀ n, IsHadamard (@walsh n)
  | 0 => by
    constructor
    · intros; exact Or.inl rfl
    · intro i j; change (∑ _ : Unit, (1 : ℝ) * 1) = if (i : Unit) = j then (Fintype.card Unit : ℝ) else 0
      have h : i = j := @Subsingleton.elim Unit _ i j
      simp [h]
  | n + 1 => tensor_hadamard W₂_hadamard (walsh_hadamard n)

/-! The zero Walsh label and symmetry. -/

def zeroLabel : (n : ℕ) → Cube n
  | 0 => ()
  | n + 1 => (false, zeroLabel n)

theorem walsh_symm : ∀ {n} (x y : Cube n), walsh x y = walsh y x
  | 0, _, _ => rfl
  | _ + 1, (b, x), (c, y) => by cases b <;> cases c <;> simp [walsh, W₂, walsh_symm x y]

@[simp] theorem walsh_zero : ∀ {n} (x : Cube n), walsh x (zeroLabel n) = 1
  | 0, _ => rfl
  | _ + 1, (b, x) => by cases b <;> simp [walsh, zeroLabel, W₂, walsh_zero x]

/-! Indices in the Sylvester order. -/

def index : (n : ℕ) → Cube n ≃ Fin (2 ^ n)
  | 0 => finOneEquiv.symm
  | n + 1 => ((finTwoEquiv.symm.prodCongr (index n)).trans finProdFinEquiv).trans
      (finCongr (by rw [pow_succ, Nat.mul_comm]))

@[simp] theorem index_false {n : ℕ} (x : Cube n) :
    ((index (n + 1) (false, x)).val) = (index n x).val := by
  change (index n x).val + 2 ^ n * 0 = _
  simp

@[simp] theorem index_true {n : ℕ} (x : Cube n) :
    ((index (n + 1) (true, x)).val) = (index n x).val + 2 ^ n := by
  change (index n x).val + 2 ^ n * 1 = _
  simp

def label (n i : ℕ) : Cube n := (index n).symm ⟨i % 2 ^ n, Nat.mod_lt _ (by positivity)⟩

@[simp] theorem label_index {n : ℕ} (x : Cube n) : label n (index n x) = x := by
  simp [label, Nat.mod_eq_of_lt (index n x).isLt]

theorem index_label {n i : ℕ} (hi : i < 2 ^ n) : (index n (label n i)).val = i := by
  simp [label, Nat.mod_eq_of_lt hi]

/-! Effect of row and column signs on elimination. -/

def signScale (A : Mat) (u v : ℕ → ℝ) : Mat := fun i j => u i * A i j * v j

theorem stage_signScale (A : Mat) (u v : ℕ → ℝ) (hu : ∀ i, IsSign (u i)) (hv : ∀ j, IsSign (v j))
    (k i j : ℕ) : stage (signScale A u v) k i j = u i * stage A k i j * v j := by
  induction k generalizing i j with
  | zero => rfl
  | succ k ih =>
    simp only [stage, update, ih]
    rcases hu k with h | h <;> rcases hv k with g | g <;> rw [h, g] <;> ring_nf

private theorem sign_abs {x : ℝ} (h : IsSign x) : |x| = 1 := by rcases h with rfl | rfl <;> norm_num

theorem stage_signScale_abs (A : Mat) (u v : ℕ → ℝ) (hu : ∀ i, IsSign (u i)) (hv : ∀ j, IsSign (v j))
    (k i j : ℕ) : |stage (signScale A u v) k i j| = |stage A k i j| := by
  simp [stage_signScale A u v hu hv, abs_mul, sign_abs (hu i), sign_abs (hv j)]

/-! Splitting the Sylvester order into its two factors. -/

/-- The high a bits precede the low b bits. -/
def splitCube : (a b : ℕ) → Cube (b + a) ≃ Cube a × Cube b
  | 0, _ => (Equiv.punitProd _).symm
  | a + 1, b => ((Equiv.refl Bool).prodCongr (splitCube a b)).trans (Equiv.prodAssoc ..).symm

theorem walsh_join : ∀ {a b : ℕ} (x y : Cube a × Cube b),
    walsh ((splitCube a b).symm x) ((splitCube a b).symm y) = walsh x.1 y.1 * walsh x.2 y.2
  | 0, _, ((), x), ((), y) => by change walsh x y = 1 * walsh x y; simp
  | a + 1, b, ((i, x), u), ((j, y), v) => by
    change W₂ i j * walsh ((splitCube a b).symm (x, u)) ((splitCube a b).symm (y, v)) =
      (W₂ i j * walsh x y) * walsh u v
    rw [walsh_join]; ring

theorem index_join : ∀ {a b : ℕ} (x : Cube a) (y : Cube b),
    (index (b + a) ((splitCube a b).symm (x, y))).val = (index a x).val * 2 ^ b + (index b y).val
  | 0, _, (), y => by change _ = 0 * 2 ^ _ + _; simp; rfl
  | a + 1, b, (i, x), y => by
    change (index ((b + a) + 1) (i, (splitCube a b).symm (x, y))).val = _
    cases i <;> simp [index_join, pow_add, Nat.add_mul]
    ring

/-!
At a split into two halves, clearing the first half turns a signed
copy into either zero or a signed copy in the smaller problem.
-/

/-- The Sylvester matrix of order `2^a` in lexicographic order. -/
def sylvester (a : ℕ) : Mat := fun i j => walsh (label a i) (label a j)

private theorem low_label {a i : ℕ} (hi : i < 2 ^ a) :
    label (a + 1) i = (false, label a i) := by
  apply (index (a + 1)).injective
  apply Fin.ext
  rw [index_label (show i < 2 ^ (a + 1) by rw [pow_succ]; omega),
    index_false, index_label hi]

private theorem high_label {a i : ℕ} (hi : i < 2 ^ a) :
    label (a + 1) (2 ^ a + i) = (true, label a i) := by
  apply (index (a + 1)).injective
  apply Fin.ext
  rw [index_label (show 2 ^ a + i < 2 ^ (a + 1) by rw [pow_succ]; omega),
    index_true, index_label hi, Nat.add_comm]

private theorem tl {a i j : ℕ} (hi : i < 2 ^ a) (hj : j < 2 ^ a) :
    sylvester (a + 1) i j = sylvester a i j := by
  simp [sylvester, low_label hi, low_label hj, walsh, W₂]

private theorem tr_half {a i j : ℕ} (hi : i < 2 ^ a) (hj : j < 2 ^ a) :
    sylvester (a + 1) i (2 ^ a + j) = sylvester a i j := by
  simp [sylvester, low_label hi, high_label hj, walsh, W₂]

private theorem bl {a i j : ℕ} (hi : i < 2 ^ a) (hj : j < 2 ^ a) :
    sylvester (a + 1) (2 ^ a + i) j = sylvester a i j := by
  simp [sylvester, high_label hi, low_label hj, walsh, W₂]

private theorem br {a i j : ℕ} (hi : i < 2 ^ a) (hj : j < 2 ^ a) :
    sylvester (a + 1) (2 ^ a + i) (2 ^ a + j) = -sylvester a i j := by
  simp [sylvester, high_label hi, high_label hj, walsh, W₂]

/-- Allowed restrictions of columns to the leading `k` rows. -/
def RestrictedColumn (X W : Mat) (k n j : ℕ) : Prop :=
  ∃ b < n, ∃ c : ℝ, (c = 0 ∨ IsSign c) ∧ ∀ i < k, X i j = c * W i b

private theorem half_column {a k l j : ℕ} {X : Mat}
    (h : RestrictedColumn X (sylvester (a + 1)) k (2 ^ (a + 1)) j)
    (hl : l ≤ k) (hn : l ≤ 2 ^ a) : RestrictedColumn X (sylvester a) l (2 ^ a) j := by
  obtain ⟨b, hb, c, hc, copy⟩ := h
  by_cases left : b < 2 ^ a
  · exact ⟨b, left, c, hc, fun i hi => by rw [copy i (hi.trans_le hl), tl (hi.trans_le hn) left]⟩
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt left)
  have lt : b < 2 ^ a := by rw [pow_succ] at hb; omega
  exact ⟨b, lt, c, hc, fun i hi => by rw [copy i (hi.trans_le hl), tr_half (hi.trans_le hn) lt]⟩

/-- The normalized Schur complement after the first half. -/
private def halfTail (X : Mat) (n : ℕ) : Mat := fun i j => -tail X n i j / 2

private theorem halfTail_entry {X : Mat} {a k N : ℕ}
    (h : PrefixCP X (2 ^ a) N) (hk : 2 ^ a ≤ k)
    (block : ∀ i < k, ∀ j < k, X i j = sylvester (a + 1) i j)
    (j : ℕ) {b : ℕ} (hb : b < 2 ^ a) {c : ℝ}
    (copy : ∀ i < 2 ^ a, X i (2 ^ a + j) = c * sylvester a i b) (i : ℕ) :
    halfTail X (2 ^ a) i j = (c * X (2 ^ a + i) b - X (2 ^ a + i) (2 ^ a + j)) / 2 := by
  have eq (u : ℕ) (hu : u < 2 ^ a) : X u (2 ^ a + j) = c * X u b := by
    rw [copy u hu, block u (hu.trans_le hk) b (hb.trans_le hk), tl hu hb]
  unfold halfTail tail
  rw [clear_copy (fun t ht => (h t ht).1) _ hb eq, neg_sub]

private theorem sylvester_prefix (a : ℕ) {X : Mat} {N k : ℕ}
    (hk : k ≤ 2 ^ a) (hN : k ≤ N)
    (entries : ∀ i < N, ∀ j < N, |X i j| ≤ 1)
    (block : ∀ i < k, ∀ j < k, X i j = sylvester a i j)
    (cols : ∀ j < N, RestrictedColumn X (sylvester a) k (2 ^ a) j) :
    PrefixCP X k N := by
  induction a generalizing X N k with
  | zero =>
    intro t ht
    have zero : t = 0 := by simp only [pow_zero] at hk; omega
    subst t
    have e : pivot X 0 = 1 := block 0 ht 0 ht
    rw [e, abs_one]
    exact ⟨one_ne_zero, fun i _ hi j _ hj => entries i hi j hj⟩
  | succ a ih =>
    have first (l : ℕ) (hl : l ≤ k) (hn : l ≤ 2 ^ a) : PrefixCP X l N := by
      apply ih hn (hl.trans hN) entries
      · intro i hi j hj
        rw [block i (hi.trans_le hl) j (hj.trans_le hl), tl (hi.trans_le hn) (hj.trans_le hn)]
      exact fun j hj => half_column (cols j hj) hl hn
    by_cases small : k ≤ 2 ^ a
    · exact first k le_rfl small
    have nk : 2 ^ a ≤ k := by omega
    have prep := first (2 ^ a) nk le_rfl
    rw [pow_succ] at hk
    let Y := halfTail X (2 ^ a)
    have bound (i : ℕ) (hi : i < N - 2 ^ a) (j : ℕ) (hj : j < N - 2 ^ a) : |Y i j| ≤ 1 := by
      obtain ⟨b, hb, c, hc, copy⟩ := half_column (cols (2 ^ a + j) (by omega)) nk le_rfl
      rw [show Y i j = _ from halfTail_entry prep nk block j hb copy i, abs_div]
      have cl : |c| ≤ 1 := by rcases hc with rfl | hc; simp; exact hc.abs_eq_one.le
      have m := mul_le_mul cl (entries (2 ^ a + i) (by omega) b (by omega)) (abs_nonneg _) zero_le_one
      have tri := abs_sub (c * X (2 ^ a + i) b) (X (2 ^ a + i) (2 ^ a + j))
      rw [abs_mul] at tri
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [entries (2 ^ a + i) (by omega) (2 ^ a + j) (by omega)]
    have lead (i : ℕ) (hi : i < k - 2 ^ a) (j : ℕ) (hj : j < k - 2 ^ a) :
        Y i j = sylvester a i j := by
      have hi' : i < 2 ^ a := by omega
      have hj' : j < 2 ^ a := by omega
      have copy (u : ℕ) (hu : u < 2 ^ a) : X u (2 ^ a + j) = 1 * sylvester a u j := by
        rw [block u (by omega) _ (by omega), tr_half hu hj', one_mul]
      rw [show Y i j = _ from halfTail_entry prep nk block j hj' copy i,
        block _ (by omega) j (by omega), bl hi' hj',
        block _ (by omega) _ (by omega), br hi' hj']
      ring
    have pattern (j : ℕ) (hj : j < N - 2 ^ a) : RestrictedColumn Y (sylvester a) (k - 2 ^ a) (2 ^ a) j := by
      obtain ⟨b, hb, c, hc, copy⟩ := cols (2 ^ a + j) (by omega)
      by_cases left : b < 2 ^ a
      · have e (u : ℕ) (hu : u < 2 ^ a) : X u (2 ^ a + j) = c * sylvester a u b := by
          rw [copy u (by omega), tl hu left]
        refine ⟨b, left, 0, Or.inl rfl, ?_⟩
        intro i hi
        rw [show Y i j = _ from halfTail_entry prep nk block j left e i,
          block _ (by omega) _ (by omega), copy _ (by omega)]
        ring
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt left)
      rw [pow_succ] at hb
      have lt : b < 2 ^ a := by omega
      have e (u : ℕ) (hu : u < 2 ^ a) : X u (2 ^ a + j) = c * sylvester a u b := by
        rw [copy u (by omega), tr_half hu lt]
      refine ⟨b, lt, c, hc, ?_⟩
      intro i hi
      have hi' : i < 2 ^ a := by omega
      rw [show Y i j = _ from halfTail_entry prep nk block j lt e i,
        block _ (by omega) _ (by omega), bl hi' lt, copy _ (by omega), br hi' lt]
      ring
    have second := ih (by omega : k - 2 ^ a ≤ 2 ^ a) (by omega) bound lead pattern
    have scaled : PrefixCP (tail X (2 ^ a)) (k - 2 ^ a) (N - 2 ^ a) := by
      apply second.scale (by omega) (by norm_num : (-2 : ℝ) ≠ 0)
      intro i _ j _
      dsimp [Y, halfTail]
      ring
    simpa only [Nat.add_sub_of_le nk] using prep.append scaled

/-- Lemma 2 (lem:walsh), including zero columns and arbitrary diagonal signs. -/
theorem walsh_prefix {a k N : ℕ} (hk : k ≤ 2 ^ a) (hN : k ≤ N)
    (u v : ℕ → ℝ) (hu : ∀ i, IsSign (u i)) (hv : ∀ j, IsSign (v j))
    (X : Mat) (entries : ∀ i < N, ∀ j < N, |X i j| ≤ 1)
    (block : ∀ i < k, ∀ j < k, X i j = signScale (sylvester a) u v i j)
    (cols : ∀ j, k ≤ j → j < N → RestrictedColumn X (signScale (sylvester a) u v) k (2 ^ a) j) :
    PrefixCP X k N := by
  let B := signScale X u v
  have bound (i : ℕ) (hi : i < N) (j : ℕ) (hj : j < N) : |B i j| ≤ 1 := by
    simpa [B, signScale, abs_mul, (hu i).abs_eq_one, (hv j).abs_eq_one] using entries i hi j hj
  have lead (i : ℕ) (hi : i < k) (j : ℕ) (hj : j < k) : B i j = sylvester a i j := by
    dsimp [B, signScale]
    rw [block i hi j hj]
    dsimp [signScale]
    rcases hu i with h | h <;> rcases hv j with g | g <;> rw [h, g] <;> ring
  have pattern (j : ℕ) (hj : j < N) : RestrictedColumn B (sylvester a) k (2 ^ a) j := by
    rcases lt_or_ge j k with left | right
    · exact ⟨j, left.trans_le hk, 1, Or.inr (Or.inl rfl), fun i hi => by rw [lead i hi j left, one_mul]⟩
    obtain ⟨b, hb, c, hc, copy⟩ := cols j right hj
    refine ⟨b, hb, c * v b * v j, ?_, ?_⟩
    · rcases hc with rfl | hc
      · exact Or.inl (by ring)
      exact Or.inr ((hc.mul (hv b)).mul (hv j))
    intro i hi
    dsimp [B, signScale]
    rw [copy i hi]
    dsimp [signScale]
    rcases hu i with h | h <;> rw [h] <;> ring
  have h := sylvester_prefix a hk hN bound lead pattern
  intro t ht
  have absEq := stage_signScale_abs X u v hu hv
  have nz := abs_pos.mpr (h t ht).1
  rw [pivot, show |stage B t t t| = _ from absEq t t t] at nz
  refine ⟨abs_pos.mp nz, ?_⟩
  intro i hi hin j hj hjn
  simpa only [B, pivot, absEq] using (h t ht).2 i hi hin j hj hjn

end HadamardQuasipoly
