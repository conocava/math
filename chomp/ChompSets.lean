import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Image
import Mathlib.Tactic

/-!
# Chomp on finite sets of cells

A position is a finite set of cells `(row, column)`, 0-based, with the poison cell at `(0,0)`.
In this model transposition is just swapping coordinates.  This file contains the game, the
transposition lemma, and the P-positions that are needed for the equality theorem.
-/

namespace ChompSet

abbrev Cells := Finset (ℕ × ℕ)

/-- Bite at the cell `p`: keep the cells in an earlier row or an earlier column. -/
def bite (S : Cells) (p : ℕ × ℕ) : Cells := S.filter (fun q => q.1 < p.1 ∨ q.2 < p.2)

lemma mem_bite {S : Cells} {p q : ℕ × ℕ} : q ∈ bite S p ↔ q ∈ S ∧ (q.1 < p.1 ∨ q.2 < p.2) := by
  simp [bite]

lemma bite_subset (S : Cells) (p : ℕ × ℕ) : bite S p ⊆ S := Finset.filter_subset _ _

lemma card_bite_lt {S : Cells} {p : ℕ × ℕ} (hp : p ∈ S) : (bite S p).card < S.card := by
  apply Finset.card_lt_card
  refine ⟨bite_subset S p, fun h => ?_⟩
  have := mem_bite.mp (h hp)
  omega

/-- P-positions: no bite at a cell other than the poison leads to a P-position. -/
def PP (S : Cells) : Prop := ∀ p, ∀ _ : p ∈ S, p ≠ (0, 0) → ¬ PP (bite S p)
termination_by S.card
decreasing_by exact card_bite_lt ‹_›

lemma PP_iff (S : Cells) : PP S ↔ ∀ p ∈ S, p ≠ (0, 0) → ¬ PP (bite S p) := by
  rw [PP]

/-- A position with a bite to a P-position is not a P-position. -/
lemma not_PP_of_bite {S : Cells} (p : ℕ × ℕ) (hp : p ∈ S) (h0 : p ≠ (0, 0))
    (h : PP (bite S p)) : ¬ PP S := fun hS => (PP_iff S).mp hS p hp h0 h

lemma exists_reply {S : Cells} (h : ¬ PP S) : ∃ p ∈ S, p ≠ (0, 0) ∧ PP (bite S p) := by
  rw [PP_iff] at h
  push Not at h
  exact h

/-! ## Transposition -/

/-- The transposed position. -/
def tr (S : Cells) : Cells := S.image Prod.swap

lemma mem_tr {S : Cells} {p : ℕ × ℕ} : p ∈ tr S ↔ (p.2, p.1) ∈ S := by
  obtain ⟨i, j⟩ := p
  simp [tr]

lemma tr_tr (S : Cells) : tr (tr S) = S := by
  ext ⟨i, j⟩
  simp [mem_tr]

lemma card_tr (S : Cells) : (tr S).card = S.card :=
  Finset.card_image_of_injective _ Prod.swap_injective

lemma tr_bite (S : Cells) (i j : ℕ) : tr (bite S (i, j)) = bite (tr S) (j, i) := by
  ext ⟨x, y⟩
  simp only [mem_tr, mem_bite]
  tauto

lemma PP_tr_aux : ∀ (n : ℕ) (S : Cells), S.card ≤ n → PP S → PP (tr S) := by
  intro n
  induction n with
  | zero =>
      intro S hS h
      have : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst this
      rw [PP_iff]
      intro p hp
      simp [mem_tr] at hp
  | succ n ih =>
      intro S hS h
      rw [PP_iff]
      rintro ⟨i, j⟩ hp h0 hP
      have hp' : (j, i) ∈ S := mem_tr.mp hp
      have hlt := card_bite_lt hp'
      have hlt' := card_bite_lt hp
      rw [card_tr] at hlt'
      have h1 := ih _ (by omega) hP
      rw [← tr_bite, tr_tr] at h1
      refine (PP_iff S).mp h (j, i) hp' ?_ h1
      intro he
      apply h0
      simp only [Prod.mk.injEq] at he ⊢
      exact ⟨he.2, he.1⟩

/-- Transposition preserves P-positions. -/
lemma PP_tr (S : Cells) : PP (tr S) ↔ PP S := by
  constructor
  · intro h
    have := PP_tr_aux _ _ le_rfl h
    rwa [tr_tr] at this
  · exact PP_tr_aux _ _ le_rfl

/-! ## Boards whose core is a hook -/

/-- The board with first row `0..a`, first column `0..b`, and in the interior the cells
`(1,1..c)` and `(1..d,1)`. -/
def F (a b c d : ℕ) : Cells :=
  ((Finset.range (a + b + c + d + 2)) ×ˢ (Finset.range (a + b + c + d + 2))).filter
    (fun q => (q.1 = 0 ∧ q.2 ≤ a) ∨ (q.2 = 0 ∧ q.1 ≤ b) ∨ (q.1 = 1 ∧ 1 ≤ q.2 ∧ q.2 ≤ c) ∨
      (q.2 = 1 ∧ 1 ≤ q.1 ∧ q.1 ≤ d))

lemma mem_F {a b c d i j : ℕ} : (i, j) ∈ F a b c d ↔
    (i = 0 ∧ j ≤ a) ∨ (j = 0 ∧ i ≤ b) ∨ (i = 1 ∧ 1 ≤ j ∧ j ≤ c) ∨ (j = 1 ∧ 1 ≤ i ∧ i ≤ d) := by
  simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

lemma tr_F (a b c d : ℕ) : tr (F a b c d) = F b a d c := by
  ext ⟨i, j⟩
  simp only [mem_tr, mem_F]
  omega

lemma PP_F_swap {a b c d : ℕ} (h : PP (F a b c d)) : PP (F b a d c) := by
  rw [← tr_F]
  exact (PP_tr _).mpr h

/-- `F a b c d` is not P if a bite at one of its cells gives a P-position `F a' b' c' d'`. -/
lemma not_PP_F {a b c d : ℕ} (i j a' b' c' d' : ℕ) (h : PP (F a' b' c' d'))
    (hp : (i, j) ∈ F a b c d) (h0 : i ≠ 0 ∨ j ≠ 0)
    (he : ∀ x y, ((x, y) ∈ F a b c d ∧ (x < i ∨ y < j)) ↔ (x, y) ∈ F a' b' c' d') :
    ¬ PP (F a b c d) := by
  apply not_PP_of_bite (i, j) hp (by simp only [ne_eq, Prod.mk.injEq]; omega)
  have : bite (F a b c d) (i, j) = F a' b' c' d' := by
    ext ⟨x, y⟩
    rw [mem_bite]
    exact he x y
  rwa [this]

/-- To show that `F a b c d` is P, bite and give the shape of the result. -/
lemma PP_F_of {a b c d : ℕ}
    (h : ∀ i j, (i, j) ∈ F a b c d → (i ≠ 0 ∨ j ≠ 0) → ∃ a' b' c' d',
      (∀ x y, ((x, y) ∈ F a b c d ∧ (x < i ∨ y < j)) ↔ (x, y) ∈ F a' b' c' d') ∧
      ¬ PP (F a' b' c' d')) : PP (F a b c d) := by
  rw [PP_iff]
  rintro ⟨i, j⟩ hp h0
  obtain ⟨a', b', c', d', he, hn⟩ := h i j hp (by simp only [ne_eq, Prod.mk.injEq] at h0; omega)
  have : bite (F a b c d) (i, j) = F a' b' c' d' := by
    ext ⟨x, y⟩
    rw [mem_bite]
    exact he x y
  rwa [this]

/-- Hooks `(a+1, 1^a)`. -/
lemma PP_hook (a : ℕ) : PP (F a a 0 0) := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    apply PP_F_of
    intro i j hp h0
    rw [mem_F] at hp
    rcases Nat.eq_zero_or_pos i with hi | hi
    · subst hi
      refine ⟨j - 1, a, 0, 0, ?_, ?_⟩
      · intro x y; simp only [mem_F]; omega
      · refine not_PP_F j 0 (j-1) (j-1) 0 0 (ih _ (by omega)) ?_ ?_ ?_
        · rw [mem_F]; omega
        · omega
        · intro x y; simp only [mem_F]; omega
    · have hj : j = 0 := by omega
      subst hj
      refine ⟨a, i - 1, 0, 0, ?_, ?_⟩
      · intro x y; simp only [mem_F]; omega
      · refine not_PP_F 0 i (i-1) (i-1) 0 0 (ih _ (by omega)) ?_ ?_ ?_
        · rw [mem_F]; omega
        · omega
        · intro x y; simp only [mem_F]; omega

end ChompSet
