import HadamardQuasipoly.Theorem

/-!
# Growth Factor of Completely Pivoted Hadamard Matrices

The eight numbered statements in manuscript order. Each proof specializes
one result of the construction. Indices start at zero, so the magnitude
of pivot number k+1 in the paper is |pivot A k|. The suprema in the
definitions below are attained on the stated domains.
-/

noncomputable section
namespace HadamardQuasipoly.Paper

open Filter Real Matrix
open scoped Matrix.L2OpNorm

def entryMax (A : Mat) (n : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ i j : Fin n, x = |A i j|}

def g (A : Mat) (n : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ k < n, x = |pivot A k|} / entryMax A n

def Gamma (N : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ H, CP H N ∧ Had H N ∧ x = g H N}

variable {A : Mat} {n : ℕ}

theorem had_iff : Had A n ↔ SignMatrix A n ∧
    leading A n * (leading A n)ᵀ = (n : ℝ) • (1 : SU.Sq n) := by
  constructor
  · intro h
    exact ⟨fun i hi j hj => h.sign ⟨i, hi⟩ ⟨j, hj⟩, h.gram⟩
  rintro ⟨sign, gram⟩
  refine ⟨fun i j => sign i i.isLt j j.isLt, fun i j => ?_⟩
  simpa [leading, Matrix.mul_apply, Matrix.one_apply, mul_ite] using
    congrArg (fun M : SU.Sq n => M i j) gram

theorem entryMax_eq (hn : 0 < n) (cp : CP A n) : entryMax A n = |A 0 0| :=
  (CP.initial_max hn cp).csSup_eq

theorem g_eq (hn : 0 < n) (cp : CP A n) : g A n = growth A n := by
  have top : IsGreatest {x : ℝ | ∃ k < n, x = |pivot A k|} (peak A n) := by
    refine ⟨peak_attained A hn, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    exact peak_ge_pivot A hk
  rw [g, top.csSup_eq, entryMax_eq hn cp, growth]

theorem Gamma_eq (h : HadamardOrder n) : Gamma n = gammaHad n := by
  apply IsGreatest.csSup_eq
  obtain ⟨H, cp, had, e⟩ := gammaHad_attained h
  refine ⟨⟨H, cp, had, e.trans (g_eq h.1 cp).symm⟩, ?_⟩
  rintro _ ⟨K, c, u, rfl⟩
  exact witness_le h.1 ⟨K, c, u, (g_eq h.1 c).le⟩

/-- Theorem 1 (thm:main), p. 1. -/
theorem main : ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ h d : ℕ,
    HadamardOrder h → N = h * 2 ^ d → h ≤ 2 ^ d →
    (N : ℝ) ^ (logb 2 N / 4096 - C * log (log (N : ℝ))) ≤ Gamma N := by
  obtain ⟨C, N₀, bound⟩ := hadamard_growth
  refine ⟨C, N₀, fun N hN h d hh eq hd => ?_⟩
  have eligible : Eligible N := ⟨h, d, hh, eq, hd⟩
  rw [Gamma_eq eligible.order, show logb 2 N / 4096 = 1 / 4096 * logb 2 N by ring]
  exact bound N hN h d hh eq hd

/-- Proposition 1 (prop:transfer), p. 3. -/
theorem transfer {m s q b : ℕ} (hm : 0 < m) (T : Mat) (cp : CP T m)
    (sign : SignMatrix T m) (hs : ∃ a : ℕ, s = 2 ^ a) (hq : ∃ a : ℕ, q = 2 ^ a)
    (mq : m ≤ q) (K : Mat) (had : Had K b) (wide : s * q ^ 2 ≤ b)
    (budget : 16 * (m : ℝ) ^ 2 * psi T m ^ 2 * log (2 * ((b * s * q ^ 2 : ℕ) : ℝ)) ≤ s) :
    let N := b * s * q ^ 2
    let cut := (s - 1) * q ^ 2
    ∃ H, CP H N ∧ Had H N ∧ cut + m ≤ N ∧
      (∀ i < m, ∀ j < m, tail H cut i j = s * T i j) ∧
      (∀ k < m, |pivot H (cut + k)| = s * |pivot T k|) ∧ s * g T m ≤ g H N := by
  obtain ⟨H, u, c, size, block, piv, gain⟩ :=
    HadamardQuasipoly.transfer hm T cp sign hs hq mq K had wide budget
  refine ⟨H, c, u, size, block, fun k hk => ?_, ?_⟩
  · rw [piv k hk, abs_mul, Nat.abs_cast]
  · rw [g_eq hm cp, g_eq (by omega) c]
    exact gain

/-- Lemma 1 (lem:compare), p. 3. -/
theorem compare_pivots {m N : ℕ} (hm : 0 < m) (size : m ≤ N) {T S : Mat}
    (cp : CP T m) (sign : SignMatrix T m) {s M : ℝ} (hs : 0 < s) (hM : 0 < M)
    (cost : M * m * psi T m ≤ s) (block : ∀ i < m, ∀ j < m, S i j = s * T i j)
    (cols : ∀ j < N, (∀ i < m, |S i j| ≤ M) ∨
      ∃ ξ : Fin m → ℝ, (∑ a, |ξ a|) ≤ s ∧ ∀ i < m, S i j = ∑ a : Fin m, T i a * ξ a)
    (below : ∀ i < N, m ≤ i → ∀ j < N, |S i j| ≤ M) :
    PrefixCP S m N ∧ ∀ k < m, |pivot S k| = s * |pivot T k| := by
  have cond : ColumnCondition S T m N s M := by
    intro j hj
    rcases cols j hj with small | ⟨ξ, norm, eq⟩
    · exact Or.inl small
    exact Or.inr ⟨ξ, norm, fun i hi => by simpa only [mul_comm] using eq i hi⟩
  obtain ⟨c, piv⟩ := HadamardQuasipoly.compare_pivots hm size cp sign hs hM cost block cond below
  exact ⟨c, fun k hk => by rw [piv k hk, abs_mul, abs_of_pos hs]⟩

/-- Lemma 2 (lem:walsh), p. 4. Only signs inside the Sylvester square matter. -/
theorem walsh_prefix {a k N : ℕ} (hk : k ≤ 2 ^ a) (hN : k ≤ N)
    (u v : ℕ → ℝ) (hu : ∀ i < 2 ^ a, IsSign (u i)) (hv : ∀ j < 2 ^ a, IsSign (v j))
    (X : Mat) (entries : ∀ i < N, ∀ j < N, |X i j| ≤ 1)
    (block : ∀ i < k, ∀ j < k, X i j = u i * sylvester a i j * v j)
    (cols : ∀ j, k ≤ j → j < N → RestrictedColumn X (signScale (sylvester a) u v) k (2 ^ a) j) :
    PrefixCP X k N := by
  let extend (f : ℕ → ℝ) (i : ℕ) := if i < 2 ^ a then f i else 1
  have signs (f : ℕ → ℝ) (h : ∀ i < 2 ^ a, IsSign (f i)) (i : ℕ) : IsSign (extend f i) := by
    unfold extend
    split
    · exact h i ‹_›
    exact Or.inl rfl
  apply HadamardQuasipoly.walsh_prefix hk hN _ _ (signs u hu) (signs v hv) X entries
  · intro i hi j hj
    simpa [signScale, extend, hi.trans_le hk, hj.trans_le hk] using block i hi j hj
  intro j hj hN'
  obtain ⟨b, hb, c, hc, e⟩ := cols j hj hN'
  exact ⟨b, hb, c, hc, fun i hi => by
    simpa [signScale, extend, hi.trans_le hk, hb] using e i hi⟩

/-- Proposition 2 (prop:sign), p. 8. -/
theorem sign_encoding : ∀ᶠ n : ℕ in atTop, ∀ A : Mat,
    CP A n → entryMax A n = 1 → psi A n ≤ n →
    let ℓ := ⌈(logb 2 n) ^ 2⌉₊
    let m := 3 * (3 * ℓ + 1) * n + 1
    ∃ T, CP T m ∧ SignMatrix T m ∧ g A n ≤ g T m ∧ psi T m ≤ (m : ℝ) ^ 2 := by
  filter_upwards [HadamardQuasipoly.sign_encoding, eventually_gt_atTop 0] with n enc hn
  intro A cp norm bound
  obtain ⟨T, c, sign, gain, cost⟩ := enc A cp ((entryMax_eq hn cp).symm.trans norm) bound
  refine ⟨T, c, sign, ?_, cost⟩
  exact (g_eq hn cp).le.trans (gain.trans_eq (g_eq (signOrder_pos n) c).symm)

/-- Lemma 3 (lem:rounding), p. 8. -/
theorem rounding : ∀ᶠ n : ℕ in atTop, ∀ A : Mat,
    CP A n → entryMax A n = 1 → psi A n ≤ n →
    let ℓ := ⌈(logb 2 n) ^ 2⌉₊
    ∃ C, CP C n ∧ (∀ i < n, ∀ j < n, -1 < C i j ∧ C i j ≤ 1 ∧
      ∃ z : ℤ, C i j = (z : ℝ) / 2 ^ ℓ) ∧ C 0 0 = 1 ∧
      (∀ k < n, |pivot A k| / 2 ≤ |pivot C k|) ∧
      (∀ k, 1 ≤ k → k < n → ‖(leading C k)⁻¹‖ ≤ 4 * ‖(leading A k)⁻¹‖) ∧
      g A n / 2 ≤ g C n ∧ psi C n ≤ 8 * psi A n ∧ 8 * psi A n ≤ 8 * (n : ℝ) := by
  filter_upwards [HadamardQuasipoly.rounding, eventually_gt_atTop 0] with n roundA hn
  intro A cp norm bound
  obtain ⟨C, c, grid, first, piv, inv, gain, cost⟩ :=
    roundA A cp ((entryMax_eq hn cp).symm.trans norm) bound
  refine ⟨C, c, grid, first, fun k hk => ?_, fun k _ hk => inv k hk, ?_, cost⟩
  · linarith only [piv k hk]
  · rwa [g_eq hn cp, g_eq hn c]

/-- Lemma 4 (lem:binary), p. 10. The constant 13 works uniformly. -/
theorem binary {C : Mat} {ℓ : ℕ} (d : Expansion C n ℓ) (hn : 0 < n) (hl : 0 < ℓ)
    (cp : CP C n) (first : C 0 0 = 1) :
    let D := d.binaryMatrix
    CP D ((3 * ℓ + 1) * n) ∧
    (∀ i < n, ∀ j < n, tail D (3 * ℓ * n) i j = C i j) ∧
    psi D ((3 * ℓ + 1) * n) ≤ 13 * n * ℓ * psi C n := by
  obtain ⟨_, c, eq, cost⟩ := HadamardQuasipoly.binary d hn hl cp first
  simp only [add_mul, one_mul, mul_assoc]
  exact ⟨c, eq, by simpa only [mul_assoc] using cost⟩

/-- Proposition 3 (prop:real), p. 12. The logarithmic loss has constant 7. -/
theorem real_sources : ∀ᶠ n₀ : ℕ in atTop, (∃ a : ℕ, n₀ = 2 ^ a) →
    ∃ A : ℕ → Mat,
      (∀ i : ℕ, let n := 4 ^ i * n₀
        CP (A i) n ∧ entryMax (A i) n = 1 ∧ psi (A i) n ≤ n) ∧
      ∀ᶠ i : ℕ in atTop, let n := 4 ^ i * n₀
        (n : ℝ) ^ (1 / 16 * logb 2 n - 7 * log (log (n : ℝ))) ≤ g (A i) n := by
  filter_upwards [HadamardQuasipoly.real_sources] with n₀ choose
  intro dyadic
  obtain ⟨A, tower, all, gain⟩ := choose dyadic
  refine ⟨A, fun i => ?_, ?_⟩
  · obtain ⟨cp, first, bound, _⟩ := all i
    exact ⟨cp, (entryMax_eq (tower.large i).positive cp).trans first, bound⟩
  filter_upwards [gain] with i hi
  exact hi.trans_eq (g_eq (tower.large i).positive (all i).1).symm

end HadamardQuasipoly.Paper
