import ChompSets

/-!
# P-positions with a small hook core

Explicit replies show that the boards needed for the equality theorem are P-positions.
-/

namespace ChompSet

/-- Closes the side goals of `not_PP_F` and `PP_F_of`: linear arithmetic, membership of a cell in
`F`, and equality of two boards of the form `F`. -/
macro "chomp_side" : tactic =>
  `(tactic| first
    | omega
    | (rw [mem_F]; omega)
    | (intro x y; simp only [mem_F]; omega))

/-- Two-row boards `(m+3, m+2)`. -/
lemma PP_twoRow (m : ℕ) : PP (F (m + 2) 1 (m + 1) 1) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    apply PP_F_of
    intro i j hp h0
    rw [mem_F] at hp
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · by_cases h1 : j = 1
      · refine ⟨0, 1, 0, 0, ?_, not_PP_F 1 0 0 0 0 0 (PP_hook 0) ?_ ?_ ?_⟩ <;> chomp_side
      by_cases h2 : j = 2
      · refine ⟨1, 1, 1, 1, ?_, not_PP_F 1 1 1 1 0 0 (PP_hook 1) ?_ ?_ ?_⟩ <;> chomp_side
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
        refine ⟨k + 2, 1, k + 2, 1, ?_,
          not_PP_F 1 (k + 2) (k + 2) 1 (k + 1) 1 (ih k (by omega)) ?_ ?_ ?_⟩ <;> chomp_side
    · by_cases h1 : j = 0
      · refine ⟨m + 2, 0, 0, 0, ?_, not_PP_F 0 1 0 0 0 0 (PP_hook 0) ?_ ?_ ?_⟩ <;> chomp_side
      by_cases h2 : j = 1
      · refine ⟨m + 2, 1, 0, 0, ?_, not_PP_F 0 2 1 1 0 0 (PP_hook 1) ?_ ?_ ?_⟩ <;> chomp_side
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
        refine ⟨m + 2, 1, k + 1, 1, ?_,
          not_PP_F 0 (k + 3) (k + 2) 1 (k + 1) 1 (ih k (by omega)) ?_ ?_ ?_⟩ <;> chomp_side

/-- Core `(1)`: the boards `(a+1, 2, 1^a)` with `a` odd. -/
lemma PP_core1 (a : ℕ) (ha : a % 2 = 1) : PP (F a (a + 1) 1 1) := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    apply PP_F_of
    intro i j hp h0
    rw [mem_F] at hp
    have hc : (i = 0 ∧ 1 ≤ j ∧ j ≤ a) ∨ (j = 0 ∧ 1 ≤ i ∧ i ≤ a + 1) ∨ (i = 1 ∧ j = 1) := by
      omega
    rcases hc with ⟨rfl, hj, hj'⟩ | ⟨rfl, hi, hi'⟩ | ⟨rfl, rfl⟩
    · by_cases h1 : j = 1
      · refine ⟨0, a + 1, 0, 0, ?_, not_PP_F 1 0 0 0 0 0 (PP_hook 0) ?_ ?_ ?_⟩ <;> chomp_side
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      by_cases h2 : k % 2 = 1
      · refine ⟨k, a + 1, 1, 1, ?_,
          not_PP_F (k + 2) 0 k (k + 1) 1 1 (ih k (by omega) h2) ?_ ?_ ?_⟩ <;> chomp_side
      · obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
        refine ⟨l + 1, a + 1, 1, 1, ?_,
          not_PP_F (l + 1) 0 (l + 1) l 1 1 (PP_F_swap (ih l (by omega) (by omega)))
            ?_ ?_ ?_⟩ <;> chomp_side
    · by_cases h1 : i = 1
      · refine ⟨a, 0, 0, 0, ?_, not_PP_F 0 1 0 0 0 0 (PP_hook 0) ?_ ?_ ?_⟩ <;> chomp_side
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      by_cases h3 : k = a
      · refine ⟨a, a, 1, 1, ?_, not_PP_F 1 1 a a 0 0 (PP_hook a) ?_ ?_ ?_⟩ <;> chomp_side
      by_cases h2 : k % 2 = 1
      · refine ⟨a, k, 1, 1, ?_,
          not_PP_F 0 (k + 2) (k + 1) k 1 1 (PP_F_swap (ih k (by omega) h2)) ?_ ?_ ?_⟩ <;> chomp_side
      · obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
        refine ⟨a, l + 1, 1, 1, ?_,
          not_PP_F 0 (l + 1) l (l + 1) 1 1 (ih l (by omega) (by omega)) ?_ ?_ ?_⟩ <;> chomp_side
    · refine ⟨a, a + 1, 0, 0, ?_, not_PP_F (a + 1) 0 a a 0 0 (PP_hook a) ?_ ?_ ?_⟩ <;> chomp_side

/-- Core `(1)`: the boards `(a+2, 2, 1^(a-1))` with `a` odd. -/
lemma PP_core1' (a : ℕ) (ha : a % 2 = 1) : PP (F (a + 1) a 1 1) := PP_F_swap (PP_core1 a ha)

/-- The board `(3,3,1,1)`. -/
lemma PP_3311 : PP (F 2 3 2 1) := by
  apply PP_F_of
  intro i j hp h0
  rw [mem_F] at hp
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 0) ∨
      (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · refine ⟨0, 3, 0, 0, ?_, not_PP_F 1 0 0 0 0 0 (PP_hook 0) ?_ ?_ ?_⟩ <;> chomp_side
  · refine ⟨1, 3, 1, 1, ?_, not_PP_F 3 0 1 2 1 1 (PP_core1 1 rfl) ?_ ?_ ?_⟩ <;> chomp_side
  · refine ⟨2, 0, 0, 0, ?_, not_PP_F 0 1 0 0 0 0 (PP_hook 0) ?_ ?_ ?_⟩ <;> chomp_side
  · refine ⟨2, 1, 2, 1, ?_, not_PP_F 1 2 2 1 1 1 (PP_core1' 1 rfl) ?_ ?_ ?_⟩ <;> chomp_side
  · refine ⟨2, 2, 2, 1, ?_, not_PP_F 1 1 2 2 0 0 (PP_hook 2) ?_ ?_ ?_⟩ <;> chomp_side
  · refine ⟨2, 3, 0, 0, ?_, not_PP_F 3 0 2 2 0 0 (PP_hook 2) ?_ ?_ ?_⟩ <;> chomp_side
  · refine ⟨2, 3, 1, 1, ?_, not_PP_F 2 0 2 1 1 1 (PP_core1' 1 rfl) ?_ ?_ ?_⟩ <;> chomp_side

/-- Core `(2)` with a first row that is short compared with the first column: there is a bite to a
P-position, namely to `F k b' 2 1` with a smaller `b'`.  Used in the induction for `PP_core2`. -/
lemma core2_shortRow {A : ℕ}
    (ih : ∀ m < A, 4 ≤ m → m % 2 = 0 → PP (F m (m + 1) 2 1) ∧ PP (F (m + 1) m 2 1))
    {k b : ℕ} (hk : 2 ≤ k) (hkA : k < A) (hA : A % 2 = 0) (hb : A ≤ b) (hA4 : 4 ≤ A) :
    ¬ PP (F k b 2 1) := by
  by_cases h2 : k = 2
  · subst h2
    refine not_PP_F 4 0 2 3 2 1 PP_3311 ?_ ?_ ?_ <;> chomp_side
  by_cases h3 : k = 3
  · subst h3
    refine not_PP_F 2 0 3 1 2 1 (PP_twoRow 1) ?_ ?_ ?_ <;> chomp_side
  by_cases he : k % 2 = 0
  · refine not_PP_F (k + 2) 0 k (k + 1) 2 1 (ih k hkA (by omega) he).1 ?_ ?_ ?_ <;> chomp_side
  · obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    refine not_PP_F (l + 1) 0 (l + 1) l 2 1 (ih l (by omega) (by omega) (by omega)).2
      ?_ ?_ ?_ <;> chomp_side

/-- Core `(2)` with a first column that is short compared with the first row: there is a bite to a
P-position in the first row.  Used in the induction for `PP_core2`. -/
lemma core2_shortCol {A : ℕ}
    (ih : ∀ m < A, 4 ≤ m → m % 2 = 0 → PP (F m (m + 1) 2 1) ∧ PP (F (m + 1) m 2 1))
    {k a : ℕ} (hk : 1 ≤ k) (hka : k + 2 ≤ a) (hkA : k < A) (ha : 4 ≤ a) :
    ¬ PP (F a k 2 1) := by
  by_cases h1 : k = 1
  · subst h1
    refine not_PP_F 0 4 3 1 2 1 (PP_twoRow 1) ?_ ?_ ?_ <;> chomp_side
  by_cases h2 : k = 2
  · subst h2
    refine not_PP_F 0 2 1 2 1 1 (PP_core1 1 rfl) ?_ ?_ ?_ <;> chomp_side
  by_cases h3 : k = 3
  · subst h3
    refine not_PP_F 0 3 2 3 2 1 PP_3311 ?_ ?_ ?_ <;> chomp_side
  by_cases he : k % 2 = 0
  · refine not_PP_F 0 (k + 2) (k + 1) k 2 1 (ih k hkA (by omega) he).2 ?_ ?_ ?_ <;> chomp_side
  · obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    refine not_PP_F 0 (l + 1) l (l + 1) 2 1 (ih l (by omega) (by omega) (by omega)).1
      ?_ ?_ ?_ <;> chomp_side

/-- Core `(2)`: for even `A ≥ 4` the boards `(A+1, 3, 1^A)` and `(A+2, 3, 1^(A-1))` are P. -/
lemma PP_core2 (A : ℕ) (hA4 : 4 ≤ A) (hA : A % 2 = 0) :
    PP (F A (A + 1) 2 1) ∧ PP (F (A + 1) A 2 1) := by
  induction A using Nat.strong_induction_on with
  | _ A ih =>
    obtain ⟨B, rfl⟩ : ∃ B, A = B + 1 := ⟨A - 1, by omega⟩
    constructor
    · apply PP_F_of
      intro i j hp h0
      rw [mem_F] at hp
      have hc : (i = 0 ∧ 1 ≤ j ∧ j ≤ B + 1) ∨ (j = 0 ∧ 1 ≤ i ∧ i ≤ B + 2) ∨ (i = 1 ∧ j = 1) ∨
        (i = 1 ∧ j = 2) := by omega
      rcases hc with ⟨rfl, hj, hj'⟩ | ⟨rfl, hi, hi'⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · by_cases h1 : j = 1
        · refine ⟨0, B + 2, 0, 0, ?_, not_PP_F 1 0 0 0 0 0 (PP_hook 0) ?_ ?_ ?_⟩ <;> chomp_side
        by_cases h2 : j = 2
        · refine ⟨1, B + 2, 1, 1, ?_, not_PP_F 3 0 1 2 1 1 (PP_core1 1 rfl) ?_ ?_ ?_⟩ <;> chomp_side
        refine ⟨j - 1, B + 2, 2, 1, ?_, core2_shortRow ih (by omega) (by omega) hA (by omega) hA4⟩
        chomp_side
      · by_cases h1 : i = 1
        · refine ⟨B + 1, 0, 0, 0, ?_, not_PP_F 0 1 0 0 0 0 (PP_hook 0) ?_ ?_ ?_⟩ <;> chomp_side
        by_cases h2 : i = B + 2
        · refine ⟨B + 1, B + 1, 2, 1, ?_,
            not_PP_F 1 1 (B + 1) (B + 1) 0 0 (PP_hook _) ?_ ?_ ?_⟩ <;> chomp_side
        by_cases h3 : i = B + 1
        · refine ⟨B + 1, B, 2, 1, ?_,
            not_PP_F 1 2 (B + 1) B 1 1 (PP_core1' B (by omega)) ?_ ?_ ?_⟩ <;> chomp_side
        refine ⟨B + 1, i - 1, 2, 1, ?_, core2_shortCol ih (by omega) (by omega) (by omega) hA4⟩
        chomp_side
      · refine ⟨B + 1, B + 2, 0, 0, ?_,
          not_PP_F (B + 2) 0 (B + 1) (B + 1) 0 0 (PP_hook _) ?_ ?_ ?_⟩ <;> chomp_side
      · refine ⟨B + 1, B + 2, 1, 1, ?_,
          not_PP_F (B + 1) 0 (B + 1) B 1 1 (PP_core1' B (by omega)) ?_ ?_ ?_⟩ <;> chomp_side
    · apply PP_F_of
      intro i j hp h0
      rw [mem_F] at hp
      have hc : (i = 0 ∧ 1 ≤ j ∧ j ≤ B + 2) ∨ (j = 0 ∧ 1 ≤ i ∧ i ≤ B + 1) ∨ (i = 1 ∧ j = 1) ∨
        (i = 1 ∧ j = 2) := by omega
      rcases hc with ⟨rfl, hj, hj'⟩ | ⟨rfl, hi, hi'⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · by_cases h1 : j = 1
        · refine ⟨0, B + 1, 0, 0, ?_, not_PP_F 1 0 0 0 0 0 (PP_hook 0) ?_ ?_ ?_⟩ <;> chomp_side
        by_cases h2 : j = 2
        · refine ⟨1, B + 1, 1, 1, ?_, not_PP_F 3 0 1 2 1 1 (PP_core1 1 rfl) ?_ ?_ ?_⟩ <;> chomp_side
        by_cases h3 : j = B + 2
        · refine ⟨B + 1, B + 1, 2, 1, ?_,
            not_PP_F 1 1 (B + 1) (B + 1) 0 0 (PP_hook _) ?_ ?_ ?_⟩ <;> chomp_side
        refine ⟨j - 1, B + 1, 2, 1, ?_, core2_shortRow ih (by omega) (by omega) hA (by omega) hA4⟩
        chomp_side
      · by_cases h1 : i = 1
        · refine ⟨B + 2, 0, 0, 0, ?_, not_PP_F 0 1 0 0 0 0 (PP_hook 0) ?_ ?_ ?_⟩ <;> chomp_side
        refine ⟨B + 2, i - 1, 2, 1, ?_,
          core2_shortCol ih (by omega) (by omega) (by omega) (by omega)⟩
        chomp_side
      · refine ⟨B + 2, B + 1, 0, 0, ?_,
          not_PP_F 0 (B + 2) (B + 1) (B + 1) 0 0 (PP_hook _) ?_ ?_ ?_⟩ <;> chomp_side
      · refine ⟨B + 2, B + 1, 1, 1, ?_,
          not_PP_F 0 (B + 1) B (B + 1) 1 1 (PP_core1 B (by omega)) ?_ ?_ ?_⟩ <;> chomp_side

end ChompSet
