import ChompCertificates
import ChompExtremal

/-!
# Equality in the Chomp lower bound

This file formalizes Theorem `thm:equality` of `papers/chomp/chomp.tex` for the list model of Chomp
in `ChompCertificates.lean` (`Board`, `move`, `IsP`, `Valid`, `Nstat`, `Rstat`, `Cstat`, `row`).

* `Chomp.isP_iff_PP`: a list board is a P-position iff its set of cells is one.
* `Chomp.equality_classification`: a P-position has `n = 2 max(R,C) - 1` iff it is in the list.
* `Chomp.strict_bound`: if the second row has at least 3 and the third at least 2 cells, then
  `n ≥ 2 max(R,C)`.
* `Chomp.isP_family_*`: all listed boards are P-positions.

The proof differs from the one in the paper: it does not use the hook-section bijection, the mex
recurrence, the closed formula or Lemma `lem:band` (these are not formalized here).
See `ChompExtremal.lean` for the idea.
-/

namespace Chomp

open ChompSet

/-! ## The set of cells of a list board -/

/-- The cells `(i,j)` of a board: row `i`, column `j`, both 0-based. -/
def cells (b : Board) : Finset (ℕ × ℕ) :=
  (cookieSet b).map (Equiv.sigmaEquivProd ℕ ℕ).toEmbedding

lemma mem_cells {b : Board} {i j : ℕ} : (i, j) ∈ cells b ↔ j < row b i := by
  unfold cells cookieSet
  rw [Finset.mem_map_equiv]
  simp only [Equiv.sigmaEquivProd_symm_apply, Finset.mem_sigma, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    by_contra hi
    rw [row_zero_of_len_le (by omega)] at h
    omega

lemma card_cells (b : Board) : (cells b).card = Nstat b := by
  unfold cells
  rw [Finset.card_map, card_cookieSet]
  rfl

lemma cells_injective {b q : Board} (hb : Positive b) (hq : Positive q)
    (h : cells b = cells q) : b = q := by
  apply eq_of_row_eq hb hq
  intro k
  have h1 : ∀ j, j < row b k ↔ j < row q k := by
    intro j
    rw [← mem_cells, ← mem_cells, h]
  have h2 := h1 (row b k)
  have h3 := h1 (row q k)
  omega

lemma cells_move {b q : Board} (hb : Positive b) {i c : ℕ} (hm : move b i c = some q) :
    cells q = bite (cells b) (i, c) := by
  ext ⟨x, y⟩
  rw [mem_bite, mem_cells, mem_cells, row_move hb hm]
  simp only
  split_ifs with h <;> omega

lemma move_isSome_iff {b : Board} {i c : ℕ} :
    (∃ q, move b i c = some q) ↔ (i, c) ∈ cells b ∧ (i, c) ≠ (0, 0) := by
  rw [mem_cells, ne_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hm⟩
    by_contra hc
    rw [move, dite_eq_right] at hm
    · cases hm
    · rintro ⟨h1, h2, h3⟩
      exact hc ⟨h2, h3⟩
  · rintro ⟨h1, h2⟩
    have hlen : i < b.length := by
      by_contra hi
      rw [row_zero_of_len_le (by omega)] at h1
      omega
    rw [move, dite_eq_left ⟨hlen, h1, h2⟩]
    exact ⟨_, rfl⟩

lemma isP_iff_PP_aux : ∀ (n : ℕ) (b : Board), size b ≤ n → Positive b →
    (IsP b ↔ PP (cells b)) := by
  intro n
  induction n with
  | zero =>
      intro b hs hb
      have hlen := length_le_sum_of_positive hb
      have hnil : b = [] := by
        apply List.eq_nil_of_length_eq_zero
        unfold size at hs
        omega
      subst hnil
      rw [isP_iff, PP_iff]
      constructor
      · rintro - ⟨i, j⟩ hp
        rw [mem_cells] at hp
        simp [row] at hp
      · intro _ q hq
        simp [options] at hq
  | succ n ih =>
      intro b hs hb
      rw [isP_iff_moves, PP_iff]
      constructor
      · rintro h ⟨i, c⟩ hp h0 hP
        obtain ⟨q, hm⟩ := move_isSome_iff.mpr ⟨hp, h0⟩
        have hlt := move_mem_options_sum_lt b q (move_mem_options hm)
        rw [← cells_move hb hm, ← ih q (by omega) (positive_move hb hm)] at hP
        exact h i c q hm hP
      · intro h i c q hm hP
        obtain ⟨hp, h0⟩ := move_isSome_iff.mp ⟨q, hm⟩
        have hlt := move_mem_options_sum_lt b q (move_mem_options hm)
        rw [ih q (by omega) (positive_move hb hm), cells_move hb hm] at hP
        exact h (i, c) hp h0 hP

/-- The list model and the set model have the same P-positions. -/
theorem isP_iff_PP {b : Board} (hb : Positive b) : IsP b ↔ PP (cells b) :=
  isP_iff_PP_aux _ b le_rfl hb

lemma row_antitone {b : Board} (hv : Valid b) {i k : ℕ} (hik : i ≤ k) : row b k ≤ row b i := by
  rcases Nat.lt_or_ge k b.length with hk | hk
  · rcases Nat.eq_or_lt_of_le hik with rfl | hlt
    · exact le_rfl
    · rw [row_eq_getElem hk, row_eq_getElem (by omega : i < b.length)]
      exact List.pairwise_iff_getElem.mp hv.2.2 i k (by omega) hk hlt
  · rw [row_zero_of_len_le hk]
    omega

lemma lower_cells {b : Board} (hv : Valid b) : Lower (cells b) := by
  intro i j i' j' h hi hj
  rw [mem_cells] at h ⊢
  have := row_antitone hv hi
  omega

/-! ## The five families -/

lemma row_cons_zero (x : ℕ) (l : Board) : row (x :: l) 0 = x := by simp [row]

lemma row_cons_succ (x : ℕ) (l : Board) (k : ℕ) : row (x :: l) (k + 1) = row l k := by simp [row]

lemma row_replicate (n x k : ℕ) : row (List.replicate n x) k = if k < n then x else 0 := by
  unfold row
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> simp

lemma row_nil (k : ℕ) : row [] k = 0 := by simp [row]

lemma row_L (m k : ℕ) : row (m :: List.replicate (m - 1) 1) k =
    if k = 0 then m else if k < m then 1 else 0 := by
  cases k with
  | zero => simp [row_cons_zero]
  | succ k =>
      rw [row_cons_succ, row_replicate]
      repeat' split
      all_goals omega

lemma row_two (x y k : ℕ) : row [x, y] k = if k = 0 then x else if k = 1 then y else 0 := by
  rcases k with _ | _ | k <;> simp [row_cons_zero, row_cons_succ, row_nil]

lemma row_twos (m k : ℕ) : row (List.replicate m 2 ++ [1]) k =
    if k < m then 2 else if k = m then 1 else 0 := by
  rw [row_append, List.length_replicate, row_replicate]
  by_cases h : k < m
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right h]
    by_cases h' : k = m
    · subst h'; simp [row_cons_zero]
    · obtain ⟨l, hl⟩ : ∃ l, k - m = l + 1 := ⟨k - m - 1, by omega⟩
      rw [hl, row_cons_succ, row_nil, ite_eq_right h']

lemma row_core1 (x n k : ℕ) : row (x :: 2 :: List.replicate n 1) k =
    if k = 0 then x else if k = 1 then 2 else if k < n + 2 then 1 else 0 := by
  rcases k with _ | _ | k
  · simp [row_cons_zero]
  · simp [row_cons_zero, row_cons_succ]
  · rw [row_cons_succ, row_cons_succ, row_replicate]
    repeat' split
    all_goals omega

lemma cells_L {m : ℕ} (hm : 1 ≤ m) :
    cells (m :: List.replicate (m - 1) 1) = F (m - 1) (m - 1) 0 0 := by
  ext ⟨x, y⟩
  rw [mem_cells, mem_F, row_L]
  split_ifs <;> omega

/-- `(m+1,m)` for `m ≥ 2`. -/
lemma cells_twoRow {m : ℕ} (hm : 2 ≤ m) : cells [m + 1, m] = F m 1 (m - 1) 1 := by
  ext ⟨x, y⟩
  rw [mem_cells, mem_F, row_two]
  split_ifs <;> omega

lemma cells_twoRow_one : cells [1 + 1, 1] = F 1 1 0 0 := by
  ext ⟨x, y⟩
  rw [mem_cells, mem_F, row_two]
  split_ifs <;> omega

/-- `(2^m,1)` for `m ≥ 2`. -/
lemma cells_twos {m : ℕ} (hm : 2 ≤ m) :
    cells (List.replicate m 2 ++ [1]) = F 1 m 1 (m - 1) := by
  ext ⟨x, y⟩
  rw [mem_cells, mem_F, row_twos]
  split_ifs <;> omega

lemma cells_core1 {k : ℕ} (hk : 1 ≤ k) :
    cells (2 * k :: 2 :: List.replicate (2 * k - 1) 1) = F (2 * k - 1) (2 * k) 1 1 := by
  ext ⟨x, y⟩
  rw [mem_cells, mem_F, row_core1]
  split_ifs <;> omega

lemma cells_core1' {k : ℕ} (hk : 1 ≤ k) :
    cells ((2 * k + 1) :: 2 :: List.replicate (2 * k - 2) 1) = F (2 * k) (2 * k - 1) 1 1 := by
  ext ⟨x, y⟩
  rw [mem_cells, mem_F, row_core1]
  split_ifs <;> omega

lemma positive_L {m : ℕ} (hm : 1 ≤ m) : Positive (m :: List.replicate (m - 1) 1) := by
  intro x hx
  rw [List.mem_cons, List.mem_replicate] at hx
  omega

lemma positive_twoRow {m : ℕ} (hm : 1 ≤ m) : Positive [m + 1, m] := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  omega

lemma positive_twos (m : ℕ) : Positive (List.replicate m 2 ++ [1]) := by
  intro x hx
  rw [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
  omega

lemma positive_core1 {x n : ℕ} (hx : 1 ≤ x) : Positive (x :: 2 :: List.replicate n 1) := by
  intro y hy
  rw [List.mem_cons, List.mem_cons, List.mem_replicate] at hy
  omega

/-- The hooks `(m, 1^(m-1))` are P-positions. -/
theorem isP_family_hook {m : ℕ} (hm : 1 ≤ m) : IsP (m :: List.replicate (m - 1) 1) := isP_L m hm

/-- The two-row boards `(m+1, m)` are P-positions. -/
theorem isP_family_twoRow {m : ℕ} (hm : 1 ≤ m) : IsP [m + 1, m] := isP_two_row m hm

/-- The transposes `(2^m, 1)` of `(m+1, m)` are P-positions. -/
theorem isP_family_twoCol {m : ℕ} (hm : 1 ≤ m) : IsP (List.replicate m 2 ++ [1]) := by
  by_cases h1 : m = 1
  · subst h1
    exact isP_two_row 1 le_rfl
  · obtain ⟨l, rfl⟩ : ∃ l, m = l + 2 := ⟨m - 2, by omega⟩
    rw [isP_iff_PP (positive_twos _), cells_twos (by omega)]
    exact PP_F_swap (PP_twoRow l)

/-- The boards `(2k, 2, 1^(2k-1))` are P-positions. -/
theorem isP_family_core {k : ℕ} (hk : 1 ≤ k) :
    IsP (2 * k :: 2 :: List.replicate (2 * k - 1) 1) := by
  rw [isP_iff_PP (positive_core1 (by omega)), cells_core1 hk]
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  exact PP_core1 (2 * l + 1) (by omega)

/-- The transposes `(2k+1, 2, 1^(2k-2))` of `(2k, 2, 1^(2k-1))` are P-positions. -/
theorem isP_family_coreT {k : ℕ} (hk : 1 ≤ k) :
    IsP ((2 * k + 1) :: 2 :: List.replicate (2 * k - 2) 1) := by
  rw [isP_iff_PP (positive_core1 (by omega)), cells_core1' hk]
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  exact PP_core1' (2 * l + 1) (by omega)

/-- The second board of each pair in the classification is the transpose of the first. -/
theorem cells_twos_eq_tr {m : ℕ} (hm : 1 ≤ m) :
    cells (List.replicate m 2 ++ [1]) = tr (cells [m + 1, m]) := by
  ext ⟨x, y⟩
  rw [mem_tr, mem_cells, mem_cells, row_twos, row_two]
  simp only
  split_ifs <;> omega

theorem cells_coreT_eq_tr {k : ℕ} (hk : 1 ≤ k) :
    cells ((2 * k + 1) :: 2 :: List.replicate (2 * k - 2) 1) =
      tr (cells (2 * k :: 2 :: List.replicate (2 * k - 1) 1)) := by
  rw [cells_core1 hk, cells_core1' hk, tr_F]

/-! ## The equality theorem -/

/-- For P-positions: `n = 2 max(R,C) - 1` iff the board is `(m,1^(m-1))`, `(m+1,m)`,
`(2k,2,1^(2k-1))`, or the transpose of one of these. -/
theorem equality_classification {b : Board} (hv : Valid b) (hP : IsP b) :
    Nstat b + 1 = 2 * max (Rstat b) (Cstat b) ↔
      (∃ m, 1 ≤ m ∧ b = m :: List.replicate (m-1) 1) ∨
      (∃ m, 1 ≤ m ∧ (b = [m+1, m] ∨ b = List.replicate m 2 ++ [1])) ∨
      (∃ k, 1 ≤ k ∧ (b = 2*k :: 2 :: List.replicate (2*k-1) 1 ∨
        b = (2*k+1) :: 2 :: List.replicate (2*k-2) 1)) := by
  constructor
  · intro hn
    have hpos := hv.2.1
    have hPP := (isP_iff_PP hpos).mp hP
    have hR : 1 ≤ b.length := List.length_pos_iff.mpr hv.1
    have hr0 : row b 0 = Cstat b := by
      unfold row Cstat
      cases b <;> simp
    have hC : 1 ≤ Cstat b := Cstat_pos_of_valid hv
    have hrpos : ∀ i, i < b.length → 0 < row b i := by
      intro i hi
      rw [row_eq_getElem hi]
      exact hpos _ (List.getElem_mem hi)
    obtain ⟨B, hB⟩ : ∃ B, b.length = B + 1 := ⟨b.length - 1, by omega⟩
    obtain ⟨A, hA⟩ : ∃ A, Cstat b = A + 1 := ⟨Cstat b - 1, by omega⟩
    have hmax := (max_bound (a := A) (b := B) (lower_cells hv) hPP
      (mem_cells.mpr (hrpos _ (by omega)))
      (by rw [mem_cells, row_zero_of_len_le (by omega)]; omega)
      (by rw [mem_cells]; omega) (by rw [mem_cells]; omega)).2
      (by rw [card_cells]; unfold Rstat at hn; omega)
    rcases hmax with h | h
    · rcases h with h | ⟨a, ha, hBa, h⟩ | ⟨s, hs, hBs, h⟩
      · left
        refine ⟨B + 1, by omega, cells_injective hpos (positive_L (by omega)) ?_⟩
        rw [h, cells_L (by omega)]; rfl
      · right; right
        obtain ⟨l, rfl⟩ : ∃ l, a = 2 * l + 1 := ⟨a / 2, by omega⟩
        refine ⟨l + 1, by omega, Or.inl (cells_injective hpos (positive_core1 (by omega)) ?_)⟩
        rw [h, cells_core1 (by omega)]; rfl
      · right; left
        refine ⟨s + 1, by omega, Or.inr (cells_injective hpos (positive_twos _) ?_)⟩
        rw [h, cells_twos (by omega)]; rfl
    · rcases h with h | ⟨a, ha, hBa, h⟩ | ⟨s, hs, hBs, h⟩
      · left
        refine ⟨A + 1, by omega, cells_injective hpos (positive_L (by omega)) ?_⟩
        rw [← tr_tr (cells b), h, tr_F, cells_L (by omega)]; rfl
      · right; right
        obtain ⟨l, rfl⟩ : ∃ l, a = 2 * l + 1 := ⟨a / 2, by omega⟩
        refine ⟨l + 1, by omega, Or.inr (cells_injective hpos (positive_core1 (by omega)) ?_)⟩
        rw [← tr_tr (cells b), h, tr_F, cells_core1' (by omega)]; rfl
      · right; left
        refine ⟨s + 1, by omega, Or.inl (cells_injective hpos (positive_twoRow (by omega)) ?_)⟩
        rw [← tr_tr (cells b), h, tr_F, cells_twoRow (by omega)]; rfl
  · unfold Nstat Rstat Cstat
    rintro (⟨m, hm, rfl⟩ | ⟨m, hm, rfl | rfl⟩ | ⟨k, hk, rfl | rfl⟩)
    · simp only [List.sum_cons, List.sum_replicate, List.length_cons, List.length_replicate,
        List.headD_cons, smul_eq_mul]
      omega
    · simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, List.headD_cons]
      omega
    · obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
      simp only [List.sum_append, List.sum_replicate, List.length_append, List.length_replicate,
        List.replicate_succ, List.cons_append, List.headD_cons, List.sum_cons, List.sum_nil,
        List.length_cons, List.length_nil, smul_eq_mul]
      omega
    · simp only [List.sum_cons, List.sum_replicate, List.length_cons, List.length_replicate,
        List.headD_cons, smul_eq_mul]
      omega
    · simp only [List.sum_cons, List.sum_replicate, List.length_cons, List.length_replicate,
        List.headD_cons, smul_eq_mul]
      omega

/-- If a P-position has at least 3 cells in the second and at least 2 cells in the third row,
then `n ≥ 2 max(R,C)`. -/
theorem strict_bound {b : Board} (hv : Valid b) (hP : IsP b) (h2 : 3 ≤ row b 1)
    (h3 : 2 ≤ row b 2) : 2 * max (Rstat b) (Cstat b) ≤ Nstat b := by
  by_contra hlt
  have h1 := row_lower_bound hv hP
  have h1' := column_lower_bound hv hP
  have hr0 : row b 0 = Cstat b := by
    unfold row Cstat
    cases b <;> simp
  have heq : Nstat b + 1 = 2 * max (Rstat b) (Cstat b) := by
    unfold Nstat Rstat at *
    unfold size at *
    omega
  rcases (equality_classification hv hP).mp heq with
    ⟨m, hm, rfl⟩ | ⟨m, hm, rfl | rfl⟩ | ⟨k, hk, rfl | rfl⟩
  · rw [row_L] at h2; split_ifs at h2 <;> omega
  · rw [row_two] at h3; simp at h3
  · rw [row_twos] at h2; split_ifs at h2 <;> omega
  · rw [row_core1] at h2; simp at h2
  · rw [row_core1] at h2; simp at h2

end Chomp

#print axioms Chomp.equality_classification
#print axioms Chomp.strict_bound
#print axioms Chomp.isP_family_hook
#print axioms Chomp.isP_family_twoRow
#print axioms Chomp.isP_family_twoCol
#print axioms Chomp.isP_family_core
#print axioms Chomp.isP_family_coreT
#print axioms Chomp.isP_iff_PP
