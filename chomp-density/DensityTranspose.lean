import ChompCertificates

/-!
# Transposition of Chomp boards

`colLens b` (the list of column lengths, defined in `ChompCertificates`) is the transposed
board.  We show that transposition is an involution on valid boards which maps moves to
moves, hence preserves P-positions.
-/

namespace Chomp

lemma row_antitone {b : Board} (h : b.Pairwise (fun x y => y ≤ x)) {i j : ℕ} (hij : i ≤ j) :
    row b j ≤ row b i := by
  by_cases hj : j < b.length
  · rcases Nat.lt_or_eq_of_le hij with h1 | rfl
    · rw [row_eq_getElem hj, row_eq_getElem (h1.trans hj)]
      exact List.pairwise_iff_getElem.mp h i j (h1.trans hj) hj h1
    · exact le_rfl
  · rw [row_zero_of_len_le (not_lt.mp hj)]; exact Nat.zero_le _

lemma pairwise_of_row {b : Board} (h : ∀ i j, i ≤ j → row b j ≤ row b i) :
    b.Pairwise (fun x y => y ≤ x) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [← row_eq_getElem hj, ← row_eq_getElem hi]
  exact h i j hij.le

lemma Cstat_eq_row (b : Board) : Cstat b = row b 0 := by
  cases b <;> simp [Cstat, row]

/-- Cell `(i, j)` lies in column `i` iff it lies in row `j`. -/
lemma lt_colLen {b : Board} (h : b.Pairwise (fun x y => y ≤ x)) :
    ∀ i j, j < colLen b i ↔ i < row b j := by
  induction b with
  | nil => intro i j; simp [colLen, row]
  | cons x xs ih =>
      intro i j
      have hxs := (List.pairwise_cons.mp h).2
      by_cases hi : i < x
      · rw [colLen_cons_of_lt x xs i hi]
        cases j with
        | zero => simp [row, hi]
        | succ j =>
            have h1 : row (x :: xs) (j + 1) = row xs j := by simp [row]
            rw [h1, ← ih hxs i j]; omega
      · have h0 : colLen (x :: xs) i = 0 := by
          apply colLen_eq_zero_of_le
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · omega
          · have := (List.pairwise_cons.mp h).1 y hy; omega
        have h1 := row_antitone h (Nat.zero_le j)
        have h2 : row (x :: xs) 0 = x := by simp [row]
        rw [h0]; omega

lemma lt_row_colLens {b : Board} (h : b.Pairwise (fun x y => y ≤ x)) (i j : ℕ) :
    j < row (colLens b) i ↔ i < row b j := by
  rw [← lt_colLen h]
  by_cases hi : i < Cstat b
  · have hl : i < (colLens b).length := by rwa [colLens_length]
    rw [row_eq_getElem hl]; simp [colLens]
  · have h0 : ¬ j < colLen b i := by
      rw [lt_colLen h]
      have := row_antitone h (Nat.zero_le j)
      rw [Cstat_eq_row] at hi; omega
    rw [row_zero_of_len_le (by rw [colLens_length]; omega)]
    simpa using h0

lemma valid_colLens {b : Board} (h : Valid b) : Valid (colLens b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have h1 := colLens_length b
    have h2 := Cstat_pos_of_valid h
    rw [h0] at h1; simp at h1; omega
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact colLen_pos_of_lt_C h (List.mem_range.mp hj)
  · apply pairwise_of_row
    intro i j hij
    by_contra hc
    have h1 := (lt_row_colLens h.2.2 j _).mp (not_le.mp hc)
    have h2 := (lt_row_colLens h.2.2 i _).mpr (lt_of_le_of_lt hij h1)
    exact lt_irrefl _ h2

lemma colLens_colLens {b : Board} (h : Valid b) : colLens (colLens b) = b := by
  have h1 := valid_colLens h
  refine eq_of_row_eq (valid_colLens h1).2.1 h.2.1 fun k => ?_
  refine eq_of_forall_lt_iff fun c => ?_
  rw [lt_row_colLens h1.2.2, lt_row_colLens h.2.2]

lemma Rstat_colLens (b : Board) : Rstat (colLens b) = Cstat b := colLens_length b

lemma Cstat_colLens {b : Board} (h : Valid b) : Cstat (colLens b) = Rstat b := by
  rw [← Rstat_colLens, colLens_colLens h]

lemma move_cond {b q : Board} {i c : ℕ} (hm : move b i c = some q) :
    i < b.length ∧ c < row b i ∧ ¬ (i = 0 ∧ c = 0) := by
  by_contra hc
  unfold row at hc
  rw [move, dite_eq_right hc] at hm
  cases hm

lemma exists_move {b : Board} {i c : ℕ} (h : i < b.length ∧ c < row b i ∧ ¬ (i = 0 ∧ c = 0)) :
    ∃ q, move b i c = some q := by
  unfold row at h
  rw [move, dite_eq_left h]; exact ⟨_, rfl⟩

lemma valid_move {b q : Board} (hb : Valid b) {i c : ℕ} (hm : move b i c = some q) :
    Valid q := by
  obtain ⟨h1, h2, h3⟩ := move_cond hm
  have hr := row_move hb.2.1 hm
  refine ⟨?_, positive_move hb.2.1 hm, ?_⟩
  · rintro rfl
    have h0 := hr 0
    have h4 := row_antitone hb.2.2 (Nat.zero_le i)
    have h5 : row ([] : Board) 0 = 0 := by simp [row]
    rw [h5] at h0
    split_ifs at h0 <;> omega
  · apply pairwise_of_row
    intro k l hkl
    have h4 := row_antitone hb.2.2 hkl
    rw [hr k, hr l]
    split_ifs <;> omega

/-- Transposition maps the bite at `(i, c)` to the bite at `(c, i)`. -/
lemma move_colLens {b q : Board} (hb : Valid b) {i c : ℕ} (hm : move b i c = some q) :
    move (colLens b) c i = some (colLens q) := by
  obtain ⟨h1, h2, h3⟩ := move_cond hm
  have hq := valid_move hb hm
  have hT := valid_colLens hb
  have h4 := row_antitone hb.2.2 (Nat.zero_le i)
  obtain ⟨r, hr⟩ := exists_move (b := colLens b) (i := c) (c := i)
    ⟨by rw [colLens_length, Cstat_eq_row]; omega, (lt_row_colLens hb.2.2 _ _).mpr h2, by omega⟩
  rw [hr]
  congr 1
  refine eq_of_row_eq (positive_move hT.2.1 hr) (valid_colLens hq).2.1 fun k => ?_
  refine eq_of_forall_lt_iff fun l => ?_
  rw [lt_row_colLens hq.2.2, row_move hT.2.1 hr, row_move hb.2.1 hm]
  have h5 := lt_row_colLens hb.2.2 k l
  split_ifs <;> omega

/-- Transposition preserves P-positions. -/
theorem isP_colLens {b : Board} (hb : Valid b) : IsP (colLens b) ↔ IsP b := by
  induction hn : size b using Nat.strong_induction_on generalizing b with
  | _ n ih =>
    subst hn
    constructor
    · intro h
      rw [isP_iff_moves]
      intro i c q hm hq
      have hv := valid_move hb hm
      have hlt := move_mem_options_sum_lt b q (move_mem_options hm)
      exact (isP_iff_moves _).mp h c i _ (move_colLens hb hm) ((ih _ hlt hv rfl).mpr hq)
    · intro h
      rw [isP_iff_moves]
      intro i c q hm hq
      have hT := valid_colLens hb
      have hv := valid_move hT hm
      have hm' := move_colLens hT hm
      rw [colLens_colLens hb] at hm'
      have hlt := move_mem_options_sum_lt b _ (move_mem_options hm')
      refine (isP_iff_moves _).mp h c i _ hm' ((ih _ hlt (valid_colLens hv) rfl).mp ?_)
      rwa [colLens_colLens hv]

end Chomp
