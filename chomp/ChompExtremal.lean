import ChompFamilies

/-!
# The lower bound `n ≥ 2R - 1` and its equality case, on sets of cells

If a P-position `S` has `b + 2` rows, bite off the last row and answer.  The answer is a P-position
with `b + 1` rows that has at least two cells fewer than `S`.  This gives the bound, and in the case
of equality `S` arises from an extremal P-position with one row less by adding a last row of length
one and one further cell.  Following the few possible places of this cell gives the classification.
-/

namespace ChompSet

/-- Ferrers condition: `S` is closed under going to smaller rows and columns. -/
def Lower (S : Cells) : Prop :=
  ∀ i j i' j' : ℕ, (i, j) ∈ S → i' ≤ i → j' ≤ j → (i', j') ∈ S

lemma Lower.bite {S : Cells} (h : Lower S) (p : ℕ × ℕ) : Lower (bite S p) := by
  intro i j i' j' hm hi hj
  rw [mem_bite] at hm ⊢
  refine ⟨h i j i' j' hm.1 hi hj, ?_⟩
  have := hm.2
  simp only at this ⊢
  omega

lemma Lower.tr {S : Cells} (h : Lower S) : Lower (tr S) := by
  intro i j i' j' hm hi hj
  rw [mem_tr] at hm ⊢
  exact h j i j' i' hm hj hi

/-- The extremal boards with at least as many rows as columns. -/
def Extremal (b : ℕ) (S : Cells) : Prop :=
  S = F b b 0 0 ∨ (∃ a, a % 2 = 1 ∧ b = a + 1 ∧ S = F a (a + 1) 1 1) ∨
    (∃ s, 2 ≤ s ∧ b = s + 1 ∧ S = F 1 (s + 1) 1 s)

/-- One step of the classification: add the last row of length one and one cell `(i,j)`. -/
lemma extremal_step {b i j : ℕ} {S T : Cells} (hS : Lower S) (hP : PP S) (hT : Extremal b T)
    (hj : 1 ≤ j) (hn : (i, j) ∉ T) (hi : i ≤ b)
    (h : ∀ x y, (x, y) ∈ S ↔ ((x, y) ∈ T ∨ (x = b + 1 ∧ y = 0) ∨ (x = i ∧ y = j))) :
    Extremal (b + 1) S := by
  have hij : (i, j) ∈ S := (h i j).mpr (by simp)
  -- the neighbours of the new cell belong to `T`
  have hleft : (i, j - 1) ∈ T ∨ (i = b + 1 ∧ j - 1 = 0) ∨ (i = i ∧ j - 1 = j) :=
    (h _ _).mp (hS i j i (j - 1) hij le_rfl (by omega))
  have hup : (i - 1, j) ∈ T ∨ (i - 1 = b + 1 ∧ j = 0) ∨ (i - 1 = i ∧ j = j) :=
    (h _ _).mp (hS i j (i - 1) j hij (by omega) le_rfl)
  -- identify `S` with a board `F`
  have hF : ∀ a' b' c' d', (∀ x y, ((x, y) ∈ T ∨ (x = b + 1 ∧ y = 0) ∨ (x = i ∧ y = j)) ↔
      (x, y) ∈ F a' b' c' d') → S = F a' b' c' d' := by
    intro a' b' c' d' he
    ext ⟨x, y⟩
    rw [h, he]
  rcases hT with rfl | ⟨a, ha, rfl, rfl⟩ | ⟨s, hs, rfl, rfl⟩
  · -- `T` is the hook `F b b 0 0`
    rw [mem_F] at hn hleft hup
    have hc : (i = 0 ∧ j = b + 1) ∨ (i = 1 ∧ j = 1 ∧ 1 ≤ b) := by omega
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hb⟩
    · left
      apply hF
      intro x y; simp only [mem_F]; omega
    · have hSF : S = F b (b + 1) 1 1 := by
        apply hF
        intro x y; simp only [mem_F]; omega
      by_cases ho : b % 2 = 1
      · right; left
        exact ⟨b, ho, rfl, hSF⟩
      · exfalso
        obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
        rw [hSF] at hP
        refine not_PP_F (c + 1) 0 (c + 1) c 1 1 (PP_core1' c (by omega)) ?_ ?_ ?_ hP <;> chomp_side
  · -- `T` is `F a (a+1) 1 1` with `a` odd
    rw [mem_F] at hn hleft hup
    have hc : (i = 0 ∧ j = a + 1) ∨ (i = 1 ∧ j = 2 ∧ 2 ≤ a) ∨ (i = 2 ∧ j = 1) := by omega
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hb⟩ | ⟨rfl, rfl⟩
    · exfalso
      have hSF : S = F (a + 1) (a + 2) 1 1 := by
        apply hF
        intro x y; simp only [mem_F]; omega
      rw [hSF] at hP
      refine not_PP_F (a + 1) 0 (a + 1) a 1 1 (PP_core1' a ha) ?_ ?_ ?_ hP <;> chomp_side
    · exfalso
      have hSF : S = F a (a + 2) 2 1 := by
        apply hF
        intro x y; simp only [mem_F]; omega
      rw [hSF] at hP
      by_cases h3 : a = 3
      · subst h3
        refine not_PP_F 2 0 3 1 2 1 (PP_twoRow 1) ?_ ?_ ?_ hP <;> chomp_side
      · obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
        refine not_PP_F (c + 1) 0 (c + 1) c 2 1 (PP_core2 c (by omega) (by omega)).2
          ?_ ?_ ?_ hP <;> chomp_side
    · have hSF : S = F a (a + 2) 1 2 := by
        apply hF
        intro x y; simp only [mem_F]; omega
      by_cases h1 : a = 1
      · subst h1
        right; right
        exact ⟨2, le_rfl, rfl, hSF⟩
      exfalso
      rw [hSF] at hP
      by_cases h3 : a = 3
      · subst h3
        refine not_PP_F 3 0 3 2 1 2 (PP_F_swap PP_3311) ?_ ?_ ?_ hP <;> chomp_side
      · obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
        refine not_PP_F (c + 1) 0 (c + 1) c 1 2 (PP_F_swap (PP_core2 c (by omega) (by omega)).1)
          ?_ ?_ ?_ hP <;> chomp_side
  · -- `T` is `F 1 (s+1) 1 s` with `s ≥ 2`
    rw [mem_F] at hn hleft hup
    have hc : (i = 0 ∧ j = 2) ∨ (i = s + 1 ∧ j = 1) := by omega
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exfalso
      have hSF : S = F 2 (s + 2) 1 s := by
        apply hF
        intro x y; simp only [mem_F]; omega
      rw [hSF] at hP
      refine not_PP_F 2 0 2 1 1 1 (PP_core1' 1 rfl) ?_ ?_ ?_ hP <;> chomp_side
    · right; right
      refine ⟨s + 1, by omega, rfl, ?_⟩
      apply hF
      intro x y; simp only [mem_F]; omega

/-- A P-position with `b + 1` rows has at least `2 b + 1` cells, and equality holds only for the
boards in `Extremal b`. -/
theorem row_bound (b : ℕ) : ∀ S : Cells, Lower S → PP S → (b, 0) ∈ S → (b + 1, 0) ∉ S →
    2 * b + 1 ≤ S.card ∧ (S.card = 2 * b + 1 → Extremal b S) := by
  induction b with
  | zero =>
      intro S hS hP h0 h1
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨_, h0⟩
      refine ⟨by omega, fun hc => Or.inl ?_⟩
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
      subst hp
      rw [Finset.mem_singleton] at h0
      subst h0
      ext ⟨x, y⟩
      rw [mem_F, Finset.mem_singleton, Prod.mk.injEq]
      omega
  | succ b ih =>
      intro S hS hP h0 h1
      have hrow : ∀ x y, (x, y) ∈ S → x ≤ b + 1 := by
        intro x y hxy
        by_contra hx
        exact h1 (hS x y (b + 1 + 1) 0 hxy (by omega) (by omega))
      have hN := (PP_iff S).mp hP (b + 1, 0) h0 (by simp)
      obtain ⟨⟨i, j⟩, hp, hp0, hPT⟩ := exists_reply hN
      rw [mem_bite] at hp
      obtain ⟨hpS, hpi⟩ := hp
      simp only at hpi
      have hi : i ≤ b := by omega
      have hj : 1 ≤ j := by
        by_contra hj
        have hj : j = 0 := by omega
        subst hj
        have : bite (bite S (b + 1, 0)) (i, 0) = bite S (i, 0) := by
          ext ⟨x, y⟩
          simp only [mem_bite]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h3⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
        rw [this] at hPT
        exact (PP_iff S).mp hP (i, 0) hpS hp0 hPT
      set T := bite (bite S (b + 1, 0)) (i, j) with hTdef
      have hTmem : ∀ x y, (x, y) ∈ T ↔ (x, y) ∈ S ∧ x ≤ b ∧ (x < i ∨ y < j) := by
        intro x y
        rw [hTdef, mem_bite, mem_bite]
        simp only
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by omega, h3⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
      have hTl : Lower T := (hS.bite _).bite _
      have hb0 : (b, 0) ∈ T := (hTmem _ _).mpr ⟨hS _ _ b 0 h0 (by omega) le_rfl, le_rfl, by omega⟩
      have hb1 : (b + 1, 0) ∉ T := by rw [hTmem]; omega
      obtain ⟨hle, heq⟩ := ih T hTl hPT hb0 hb1
      -- `T` together with the two bitten cells lies in `S`
      have hn : (i, j) ∉ T := by rw [hTmem]; omega
      have hn' : (b + 1, 0) ∉ insert (i, j) T := by
        rw [Finset.mem_insert, Prod.mk.injEq]
        rintro (h | h)
        · omega
        · exact hb1 h
      have hsub : insert (b + 1, 0) (insert (i, j) T) ⊆ S := by
        intro q hq
        obtain ⟨x, y⟩ := q
        rw [Finset.mem_insert, Finset.mem_insert] at hq
        rcases hq with h | h | h
        · rw [h]; exact h0
        · rw [h]; exact hpS
        · exact ((hTmem _ _).mp h).1
      have hcard : (insert (b + 1, 0) (insert (i, j) T)).card = T.card + 2 := by
        rw [Finset.card_insert_of_notMem hn', Finset.card_insert_of_notMem hn]
      have hle2 := Finset.card_le_card hsub
      refine ⟨by omega, fun hc => ?_⟩
      have hSeq : insert (b + 1, 0) (insert (i, j) T) = S :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      refine extremal_step hS hP (heq (by omega)) hj hn hi ?_
      intro x y
      rw [← hSeq, Finset.mem_insert, Finset.mem_insert, Prod.mk.injEq, Prod.mk.injEq]
      tauto

/-- Both bounds together: a P-position with `b + 1` rows and `a + 1` columns has at least
`2 max(a,b) + 1` cells; in the case of equality it or its transpose is extremal. -/
theorem max_bound {S : Cells} {a b : ℕ} (hS : Lower S) (hP : PP S)
    (hb : (b, 0) ∈ S) (hb' : (b + 1, 0) ∉ S) (ha : (0, a) ∈ S) (ha' : (0, a + 1) ∉ S) :
    2 * max a b + 1 ≤ S.card ∧
      (S.card = 2 * max a b + 1 → Extremal b S ∨ Extremal a (tr S)) := by
  obtain ⟨h1, h1'⟩ := row_bound b S hS hP hb hb'
  obtain ⟨h2, h2'⟩ := row_bound a (tr S) hS.tr ((PP_tr S).mpr hP)
    (mem_tr.mpr ha) (fun h => ha' (mem_tr.mp h))
  rw [card_tr] at h2 h2'
  refine ⟨by omega, fun h => ?_⟩
  rcases le_total a b with hab | hab
  · left; exact h1' (by omega)
  · right; exact h2' (by omega)

end ChompSet
