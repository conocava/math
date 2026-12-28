import Mathlib.Data.List.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

namespace Chomp




abbrev Board := List Nat

/-- Number of cookies. -/
def size (b : Board) : Nat := b.sum

/-- Legal move: eat the cookie in row `i` (0-based, bottom row is 0), keeping `c` columns
in rows `i` and above.  The poison cookie is at `(0,0)`, so `(i,c)=(0,0)` is illegal.
The resulting board drops empty rows. -/
def move (b : Board) (i c : Nat) : Option Board :=
  if h : i < b.length ∧ c < b.getD i 0 ∧ ¬ (i = 0 ∧ c = 0) then
    let pref := b.take i
    let tail := (b.drop i).map (fun x => min x c)
    some (pref ++ tail.filter (fun x => 0 < x))
  else none

/-- All options of a board. -/
def options (b : Board) : List Board :=
  (List.range b.length).flatMap fun i =>
    (List.range (b.getD i 0)).filterMap fun c =>
      if i = 0 ∧ c = 0 then none else move b i c

lemma sum_map_min_filter_le (tail : List Nat) (c : Nat) :
    ((tail.map (fun x => min x c)).filter (fun x => 0 < x)).sum ≤ tail.sum := by
  induction tail with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.filter_cons]
      by_cases h : 0 < min x c
      · simp [h]
        have hx : min x c ≤ x := Nat.min_le_left x c
        omega
      · simp [h]
        omega

lemma sum_map_min_filter_lt (tail : List Nat) (c : Nat) (x : Nat) (xs : List Nat)
    (htail : tail = x :: xs) (hxc : c < x) :
    (((x :: xs).map (fun y => min y c)).filter (fun y => 0 < y)).sum < (x :: xs).sum := by
  subst htail
  simp only [List.map_cons, List.filter_cons]
  have h1 : min x c = c := Nat.min_eq_right (Nat.le_of_lt hxc)
  have hrest : ((xs.map (fun y => min y c)).filter (fun y => 0 < y)).sum ≤ xs.sum :=
    sum_map_min_filter_le xs c
  by_cases hc : 0 < c
  · simp [h1, hc]
    omega
  · have hc0 : c = 0 := Nat.eq_zero_of_not_pos hc
    simp [h1, hc0]
    omega

lemma sum_take_add_sum_drop (b : Board) (i : Nat) :
    (b.take i).sum + (b.drop i).sum = b.sum := by
  induction b generalizing i with
  | nil => simp
  | cons x xs ih =>
      cases i with
      | zero => simp
      | succ i =>
          simp only [List.take_succ_cons, List.drop_succ_cons, List.sum_cons]
          have := ih i
          omega

lemma move_mem_options_sum_lt (b q : Board) (hq : q ∈ options b) : size q < size b := by
  unfold options at hq
  rw [List.mem_flatMap] at hq
  obtain ⟨i, hi, hq⟩ := hq
  rw [List.mem_filterMap] at hq
  obtain ⟨c, hc, hmove⟩ := hq
  have hi' : i < b.length := List.mem_range.mp hi
  have hc' : c < b.getD i 0 := List.mem_range.mp hc
  by_cases hp : i = 0 ∧ c = 0
  · simp [hp] at hmove
  · have hcond : i < b.length ∧ c < b.getD i 0 ∧ ¬ (i = 0 ∧ c = 0) := ⟨hi', hc', hp⟩
    rw [move] at hmove
    rw [dif_pos hcond] at hmove
    rw [if_neg hp] at hmove
    simp only [Option.some.injEq] at hmove
    subst hmove
    unfold size
    rw [← sum_take_add_sum_drop b i]
    rw [List.sum_append]
    have hdrop : b.drop i = b[i] :: b.drop (i + 1) := List.drop_eq_getElem_cons hi'
    have hget : b[i] = b.getD i 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    have hcb : c < b[i] := by omega
    have hlt := sum_map_min_filter_lt (b.drop i) c b[i] (b.drop (i+1)) hdrop hcb
    rw [← hdrop] at hlt
    omega

lemma move_mem_options {b q : Board} {i c : Nat} (h : move b i c = some q) :
    q ∈ options b := by
  have hcond : i < b.length ∧ c < b.getD i 0 ∧ ¬ (i = 0 ∧ c = 0) := by
    by_contra hc
    rw [move, dif_neg hc] at h
    cases h
  unfold options
  rw [List.mem_flatMap]
  refine ⟨i, List.mem_range.mpr hcond.1, ?_⟩
  rw [List.mem_filterMap]
  refine ⟨c, List.mem_range.mpr hcond.2.1, ?_⟩
  rw [if_neg hcond.2.2]
  exact h





/-- Computable P-position predicate (P iff no option is P). -/
def Pbool (b : Board) : Bool :=
  (options b).attach.all (fun q => ! Pbool q.1)
termination_by size b
decreasing_by
  exact move_mem_options_sum_lt b q.1 q.2

def IsP (b : Board) : Prop := Pbool b = true

lemma isP_iff (b : Board) : IsP b ↔ ∀ q ∈ options b, ¬ IsP q := by
  unfold IsP
  rw [Pbool]
  simp only [List.all_eq_true, Bool.not_eq_true']
  constructor
  · intro h q hq hqP
    have hmem : (⟨q, hq⟩ : {x // x ∈ options b}) ∈ (options b).attach := List.mem_attach (options b) ⟨q, hq⟩
    have := h ⟨q, hq⟩ hmem
    rw [hqP] at this
    exact Bool.noConfusion this
  · intro h q hq
    by_cases hqP : Pbool q.1 = true
    · exact absurd hqP (h q.1 q.2)
    · simpa using hqP

lemma exists_option_isP_of_not_isP (b : Board) (h : ¬ IsP b) :
    ∃ q ∈ options b, IsP q := by
  unfold IsP at h
  rw [Pbool] at h
  simp only [List.all_eq_true, Bool.not_eq_true'] at h
  push Not at h
  obtain ⟨q, hq, hpq⟩ := h
  exact ⟨q.1, q.2, by simpa [IsP] using hpq⟩




-- Statistics from Bradford et al. (JAIR 2020)
def Nstat (b : Board) : Nat := b.sum
def Rstat (b : Board) : Nat := b.length
def Cstat (b : Board) : Nat := b.headD 0
def Drstat (b : Board) : Nat := b.dedup.length
def prodr (b : Board) : Nat := b.prod
def sqstat (b : Board) : Nat := Int.natAbs ((Rstat b : Int) - (Cstat b : Int))
def rlast (b : Board) : Nat := b.getLastD 0




lemma mem_options_iff_move {b q : Board} : q ∈ options b ↔ ∃ i c, move b i c = some q := by
  constructor
  · intro h
    unfold options at h
    rw [List.mem_flatMap] at h
    obtain ⟨i, hi, h⟩ := h
    rw [List.mem_filterMap] at h
    obtain ⟨c, hc, hval⟩ := h
    by_cases hp : i = 0 ∧ c = 0
    · rw [if_pos hp] at hval
      cases hval
    · rw [if_neg hp] at hval
      exact ⟨i, c, hval⟩
  · rintro ⟨i, c, h⟩
    exact move_mem_options h

lemma isP_iff_moves (b : Board) :
    IsP b ↔ ∀ i c q, move b i c = some q → ¬ IsP q := by
  rw [isP_iff]
  constructor
  · intro h i c q hm
    exact h q (mem_options_iff_move.mpr ⟨i, c, hm⟩)
  · intro h q hq
    obtain ⟨i, c, hm⟩ := mem_options_iff_move.mp hq
    exact h i c q hm

lemma not_isP_of_move_to_isP {q r : Board} (hm : ∃ i c, move q i c = some r) (hr : IsP r) :
    ¬ IsP q := by
  intro hq
  obtain ⟨i, c, hm⟩ := hm
  exact (isP_iff q).mp hq r (move_mem_options hm) hr

lemma isP_one : IsP [1] := by
  rw [isP_iff_moves]
  intro i c q hm
  have hcond : i < [1].length ∧ c < [1].getD i 0 ∧ ¬ (i = 0 ∧ c = 0) := by
    by_contra hc
    rw [move, dif_neg hc] at hm
    cases hm
  have hi : i = 0 := by
    have := hcond.1; simp at this; omega
  subst hi
  have hc1 : c < 1 := by simpa using hcond.2.1
  have hc0 : c = 0 := by omega
  subst hc0
  exact False.elim (hcond.2.2 ⟨rfl, rfl⟩)

lemma move_one_one_zero : move [1, 1] 1 0 = some [1] := by decide


lemma filter_pos_map_min_zero (l : List Nat) :
    (l.map (fun x => min x 0)).filter (fun x => 0 < x) = [] := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      have hx : min x 0 = 0 := Nat.min_eq_right (Nat.zero_le x)
      simp [hx, ih]

lemma move_single_zero_one (n : Nat) (hn : 1 ≤ n) : move [n + 1] 0 1 = some [1] := by
  have h1 : 1 < n + 1 := by omega
  have hnot : ¬ (0 = 0 ∧ 1 = 0) := by omega
  simp [move, h1, hnot]

lemma move_cc_self (c : Nat) (hc : 2 ≤ c) :
    move [c, c] 1 (c - 1) = some [c, c - 1] := by
  have h1c : 1 < c := by omega
  have h2 : c - 1 < ([c, c]).getD 1 0 := by simp; omega
  have hnot : ¬ (1 = 0 ∧ c - 1 = 0) := by omega
  have hpos : 0 < c - 1 := by omega
  have hmin1 : min c (c - 1) = c - 1 := Nat.min_eq_right (by omega)
  rw [move]
  have hcond : 1 < ([c, c]).length ∧ c - 1 < ([c, c]).getD 1 0 ∧ ¬ (1 = 0 ∧ c - 1 = 0) :=
    ⟨by simp, h2, hnot⟩
  rw [dif_pos hcond]
  simp [List.map, List.filter, h1c, hpos, hmin1]

lemma move_np1_c (n c : Nat) (hc1 : 1 ≤ c) (hcn : c ≤ n - 1) :
    move [n + 1, c] 0 (c + 1) = some [c + 1, c] := by
  have h2 : c + 1 < ([n + 1, c]).getD 0 0 := by simp; omega
  have hnot : ¬ (0 = 0 ∧ c + 1 = 0) := by omega
  have hmin1 : min (n + 1) (c + 1) = c + 1 := Nat.min_eq_right (by omega)
  have hmin2 : min c (c + 1) = c := Nat.min_eq_left (by omega)
  rw [move]
  have hcond : 0 < ([n + 1, c]).length ∧ c + 1 < ([n + 1, c]).getD 0 0 ∧
      ¬ (0 = 0 ∧ c + 1 = 0) := ⟨by simp, h2, hnot⟩
  rw [dif_pos hcond]
  have hcpos : 0 < c := by omega
  simp [List.map, List.filter, hmin1, hmin2, hcpos]

lemma move_L_head {n c : Nat} (hc1 : 1 ≤ c) (hcn : c < n) :
    move (n :: List.replicate (n - 1) 1) 0 c = some (c :: List.replicate (n - 1) 1) := by
  have hcond : 0 < (n :: List.replicate (n - 1) 1).length ∧
      c < (n :: List.replicate (n - 1) 1).getD 0 0 ∧ ¬ (0 = 0 ∧ c = 0) := by
    refine ⟨by simp, ?_, by omega⟩
    simpa using hcn
  rw [move, dif_pos hcond]
  have hmin1 : min n c = c := Nat.min_eq_right (by omega)
  have hrep : ((List.replicate (n - 1) 1).map (fun x => min x c)).filter (fun x => 0 < x) =
      List.replicate (n - 1) 1 := by
    have hm : min 1 c = 1 := Nat.min_eq_left hc1
    have hmap : ∀ k, (List.replicate k 1).map (fun x => min x c) = List.replicate k 1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk =>
          rw [List.replicate_succ, List.map_cons, ihk, hm]
    have hthis := hmap (n - 1)
    rw [hthis]
    apply List.filter_eq_self.mpr
    intro x hx
    simp at hx ⊢
    omega
  have hcpos : 0 < c := by omega
  have hm : min 1 c = 1 := Nat.min_eq_left hc1
  simp [List.map, List.filter, hmin1, hrep, hcpos, hm]

lemma getD_L (n i : Nat) (hi1 : 1 ≤ i) (hin : i < n) :
    (n :: List.replicate (n - 1) 1).getD i 0 = 1 := by
  rw [List.getD_eq_getElem?_getD]
  have hlt : i < (n :: List.replicate (n - 1) 1).length := by simp; omega
  rw [List.getElem?_eq_getElem hlt]
  cases i with
  | zero => omega
  | succ k => simp

lemma move_L_row {n i : Nat} (hi1 : 1 ≤ i) (hin : i < n) :
    move (n :: List.replicate (n - 1) 1) i 0 =
      some (n :: List.replicate (i - 1) 1) := by
  have hget := getD_L n i hi1 hin
  have hcond : i < (n :: List.replicate (n - 1) 1).length ∧
      0 < (n :: List.replicate (n - 1) 1).getD i 0 ∧ ¬ (i = 0 ∧ 0 = 0) := by
    refine ⟨?_, ?_, by omega⟩
    · simp; omega
    · rw [hget]; omega
  rw [move, dif_pos hcond]
  dsimp only
  have hprefix : (n :: List.replicate (n - 1) 1).take i = n :: List.replicate (i - 1) 1 := by
    cases i with
    | zero => omega
    | succ k =>
        rw [List.take_succ_cons]
        congr 1
        rw [List.take_replicate]
        congr 1
        omega
  have htail : (List.filter (fun x => decide (0 < x))
      (List.map (fun x => min x 0) (List.drop i (n :: List.replicate (n - 1) 1)))) = [] :=
    filter_pos_map_min_zero _
  rw [hprefix, htail]
  simp


lemma getD_cons_replicate (a n i : Nat) (hi : i < n) :
    (a :: List.replicate (n - 1) 1).getD i 0 = if i = 0 then a else 1 := by
  rw [List.getD_eq_getElem?_getD]
  have hlt : i < (a :: List.replicate (n - 1) 1).length := by simp; omega
  rw [List.getElem?_eq_getElem hlt]
  cases i with
  | zero => simp
  | succ k => simp

lemma move_after_head {n c : Nat} (hc1 : 1 ≤ c) (hcn : c < n) :
    move (c :: List.replicate (n - 1) 1) c 0 =
      some (c :: List.replicate (c - 1) 1) := by
  have hget := getD_cons_replicate c n c hcn
  have hne : c ≠ 0 := by omega
  have hcond : c < (c :: List.replicate (n - 1) 1).length ∧
      0 < (c :: List.replicate (n - 1) 1).getD c 0 ∧ ¬ (c = 0 ∧ 0 = 0) := by
    refine ⟨by simp; omega, ?_, by omega⟩
    rw [hget]; simp [hne]
  rw [move, dif_pos hcond]
  dsimp only
  have hprefix : (c :: List.replicate (n - 1) 1).take c = c :: List.replicate (c - 1) 1 := by
    cases c with
    | zero => omega
    | succ k =>
        rw [List.take_succ_cons]
        congr 1
        rw [List.take_replicate]
        congr 1
        omega
  have htail : (List.filter (fun x => decide (0 < x))
      (List.map (fun x => min x 0) (List.drop c (c :: List.replicate (n - 1) 1)))) = [] :=
    filter_pos_map_min_zero _
  rw [hprefix, htail]
  simp

lemma move_head_trunc_rep {n i : Nat} (hi1 : 1 ≤ i) (hin : i < n) :
    move (n :: List.replicate (i - 1) 1) 0 i =
      some (i :: List.replicate (i - 1) 1) := by
  have hcond : 0 < (n :: List.replicate (i - 1) 1).length ∧
      i < (n :: List.replicate (i - 1) 1).getD 0 0 ∧ ¬ (0 = 0 ∧ i = 0) := by
    refine ⟨by simp, ?_, by omega⟩
    simpa using hin
  rw [move, dif_pos hcond]
  have hmin1 : min n i = i := Nat.min_eq_right (by omega)
  have hrep : ((List.replicate (i - 1) 1).map (fun x => min x i)).filter (fun x => 0 < x) =
      List.replicate (i - 1) 1 := by
    have hm : min 1 i = 1 := Nat.min_eq_left hi1
    have hmap : ∀ k, (List.replicate k 1).map (fun x => min x i) = List.replicate k 1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk =>
          rw [List.replicate_succ, List.map_cons, ihk, hm]
    rw [hmap (i - 1)]
    apply List.filter_eq_self.mpr
    intro x hx
    simp at hx ⊢
    omega
  have hi0 : 0 < i := by omega
  have hm : min 1 i = 1 := Nat.min_eq_left hi1
  simp [List.map, List.filter, hmin1, hrep, hi0, hm]

lemma isP_L (n : Nat) (hn : 1 ≤ n) : IsP (n :: List.replicate (n - 1) 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [isP_iff_moves]
    intro i c q hm
    have hcond : i < (n :: List.replicate (n - 1) 1).length ∧
        c < (n :: List.replicate (n - 1) 1).getD i 0 ∧ ¬ (i = 0 ∧ c = 0) := by
      by_contra hc
      rw [move, dif_neg hc] at hm
      cases hm
    by_cases hi0 : i = 0
    · subst hi0
      have hc1 : 1 ≤ c := by have := hcond.2.2; omega
      have hcn : c < n := by
        have := hcond.2.1
        simpa using this
      have hq : q = c :: List.replicate (n - 1) 1 := by
        have hm' := hm
        rw [move_L_head hc1 hcn] at hm'
        exact (Option.some.inj hm').symm
      subst hq
      have hcle : c ≤ n - 1 := by omega
      have hlt : c < n := hcn
      have hP : IsP (c :: List.replicate (c - 1) 1) := ih c hlt hc1
      have hmove : move (c :: List.replicate (n - 1) 1) c 0 =
          some (c :: List.replicate (c - 1) 1) :=
        move_after_head hc1 hlt
      exact not_isP_of_move_to_isP ⟨c, 0, hmove⟩ hP
    · have hi1 : 1 ≤ i := by omega
      have hin : i < n := by
        have := hcond.1; simp at this; omega
      have hci : c = 0 := by
        have hget := getD_L n i hi1 hin
        have := hcond.2.1
        rw [hget] at this
        omega
      subst hci
      have hq : q = n :: List.replicate (i - 1) 1 := by
        have hm' := hm
        rw [move_L_row hi1 hin] at hm'
        exact (Option.some.inj hm').symm
      subst hq
      have hilt : i < n := hin
      have hP : IsP (i :: List.replicate (i - 1) 1) := ih i hilt hi1
      have hmove : move (n :: List.replicate (i - 1) 1) 0 i =
          some (i :: List.replicate (i - 1) 1) :=
        move_head_trunc_rep hi1 hilt
      exact not_isP_of_move_to_isP ⟨0, i, hmove⟩ hP

lemma isP_two_row (n : Nat) (hn : 1 ≤ n) : IsP [n + 1, n] := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [isP_iff_moves]
    intro i c q hm
    have hcond : i < ([n + 1, n]).length ∧ c < ([n + 1, n]).getD i 0 ∧ ¬ (i = 0 ∧ c = 0) := by
      by_contra hc
      rw [move, dif_neg hc] at hm
      cases hm
    have hi : i = 0 ∨ i = 1 := by
      have := hcond.1; simp at this; omega
    rcases hi with rfl | rfl
    · -- i = 0
      have hcpos : 1 ≤ c := by
        have := hcond.2.2; omega
      have hcle : c ≤ n := by
        have := hcond.2.1; simp at this; omega
      have hcpos0 : 0 < c := by omega
      have hq : q = [c, c] := by
        rw [move, dif_pos hcond] at hm
        have hmin1 : min (n + 1) c = c := Nat.min_eq_right (by omega)
        have hmin2 : min n c = c := Nat.min_eq_right (by omega)
        simp [List.map, List.filter, hmin1, hmin2, hcpos0] at hm
        exact hm.symm
      subst hq
      by_cases hc1 : c = 1
      · subst hc1
        exact not_isP_of_move_to_isP ⟨1, 0, move_one_one_zero⟩ isP_one
      · have hc2 : 2 ≤ c := by omega
        have hlt : c - 1 < n := by omega
        have hc1' : 1 ≤ c - 1 := by omega
        have hP : IsP [c, c - 1] := by
          have := ih (c - 1) hlt hc1'
          simpa [Nat.sub_add_cancel (by omega : 1 ≤ c)] using this
        exact not_isP_of_move_to_isP ⟨1, c - 1, move_cc_self c hc2⟩ hP
    · -- i = 1
      have hclt : c < n := by
        have := hcond.2.1; simpa using this
      have hq : q = [n + 1] ∨ (1 ≤ c ∧ q = [n + 1, c]) := by
        rw [move, dif_pos hcond] at hm
        by_cases hc0 : c = 0
        · subst hc0
          simp [List.map, List.filter] at hm
          left
          exact hm.symm
        · have hcpos : 1 ≤ c := by omega
          have hcpos0 : 0 < c := by omega
          have hmin : min n c = c := Nat.min_eq_right (by omega)
          simp [List.map, List.filter, hcpos0, hmin] at hm
          right
          exact ⟨hcpos, hm.symm⟩
      rcases hq with hq | ⟨hcpos, hq⟩
      · subst hq
        exact not_isP_of_move_to_isP ⟨0, 1, move_single_zero_one n hn⟩ isP_one
      · subst hq
        have hlt : c < n := by omega
        have hP : IsP [c + 1, c] := ih c hlt hcpos
        exact not_isP_of_move_to_isP ⟨0, c + 1, move_np1_c n c hcpos (by omega)⟩ hP






def row (b : Board) (k : Nat) : Nat := b.getD k 0

def Positive (b : Board) : Prop := ∀ x ∈ b, 0 < x

def Valid (b : Board) : Prop := b ≠ [] ∧ Positive b ∧ b.Pairwise (fun x y => y ≤ x)

def truncate (b : Board) (a : Nat) : Board :=
  (b.map (fun x => min x a)).filter (fun x => 0 < x)

lemma truncate_of_pos {b : Board} {a : Nat} (hb : Positive b) (ha : 0 < a) :
    truncate b a = b.map (fun x => min x a) := by
  unfold truncate
  apply List.filter_eq_self.mpr
  intro x hx
  simp at hx ⊢
  obtain ⟨y, hy, rfl⟩ := hx
  have := hb y hy
  omega

lemma row_take (b : Board) (i k : Nat) :
    row (b.take i) k = if k < i then row b k else 0 := by
  unfold row
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rw [List.getElem?_take]
  by_cases hk : k < i <;> simp [hk]

lemma row_drop (b : Board) (i k : Nat) :
    row (b.drop i) k = row b (i + k) := by
  unfold row
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

lemma row_map_min (b : Board) (c k : Nat) :
    row (b.map (fun x => min x c)) k = min (row b k) c := by
  unfold row
  simpa using (List.getD_map (f := fun x => min x c) (d := 0) (l := b) (n := k))

lemma row_append (b q : Board) (k : Nat) :
    row (b ++ q) k = if k < b.length then row b k else row q (k - b.length) := by
  unfold row
  by_cases hk : k < b.length
  · rw [if_pos hk, List.getD_append _ _ _ _ hk]
  · rw [if_neg hk, List.getD_append_right _ _ _ _ (by omega)]

lemma row_truncate {b : Board} {a : Nat} (hb : Positive b) (ha : 0 < a) (k : Nat) :
    row (truncate b a) k = min (row b k) a := by
  rw [truncate_of_pos hb ha]
  exact row_map_min b a k

lemma row_zero_of_len_le {b : Board} {k : Nat} (h : b.length ≤ k) : row b k = 0 := by
  unfold row
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  simp

lemma row_eq_getElem {b : Board} {k : Nat} (h : k < b.length) : row b k = b[k] := by
  unfold row
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  simp

lemma move_head_truncate {b : Board} {a : Nat} (hb : Positive b) (ha : 0 < a)
    (haC : a < row b 0) : move b 0 a = some (truncate b a) := by
  have hlen : 0 < b.length := by
    by_contra h
    have h0 : b.length = 0 := by omega
    have : row b 0 = 0 := by unfold row; simp [h0]
    omega
  have hget : b.getD 0 0 = row b 0 := rfl
  have hcond : 0 < b.length ∧ a < b.getD 0 0 ∧ ¬ (0 = 0 ∧ a = 0) := by
    refine ⟨hlen, ?_, by omega⟩
    rw [hget]; exact haC
  rw [move, dif_pos hcond]
  dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append]
  rw [truncate_of_pos hb ha]
  congr 1
  have hfilt : (b.map (fun x => min x a)).filter (fun x => 0 < x) =
      b.map (fun x => min x a) := by
    apply List.filter_eq_self.mpr
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simpa using (lt_min (hb y hy) ha)
  exact hfilt

lemma row_move {b q : Board} (hb : Positive b) {i c : Nat} (hm : move b i c = some q) (k : Nat) :
    row q k = if k < i then row b k else min (row b k) c := by
  have hcond : i < b.length ∧ c < b.getD i 0 ∧ ¬ (i = 0 ∧ c = 0) := by
    by_contra hc
    rw [move, dif_neg hc] at hm
    cases hm
  rw [move, dif_pos hcond] at hm
  dsimp only at hm
  have hq : q = b.take i ++ ((b.drop i).map (fun x => min x c)).filter (fun x => 0 < x) :=
    (Option.some.inj hm).symm
  subst hq
  by_cases hc0 : c = 0
  · subst hc0
    have hfilter : ((b.drop i).map (fun x => min x 0)).filter (fun x => 0 < x) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      simp at hx
    rw [hfilter, List.append_nil]
    simp [row_take]
  · have hcpos : 0 < c := by omega
    have hfilter : ((b.drop i).map (fun x => min x c)).filter (fun x => 0 < x) =
        (b.drop i).map (fun x => min x c) := by
      apply List.filter_eq_self.mpr
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have hypos : 0 < y := hb y (List.mem_of_mem_drop hy)
      simpa using (lt_min hypos hcpos)
    rw [hfilter, row_append]
    have htake_len : (b.take i).length = i := by simp; omega
    by_cases hk : k < i
    · rw [if_pos hk]
      have hklt : k < (b.take i).length := by omega
      rw [if_pos hklt, row_take, if_pos hk]
    · rw [if_neg hk]
      have hkge : ¬ k < (b.take i).length := by omega
      rw [if_neg hkge, row_map_min, row_drop, htake_len]
      have hksub : i + (k - i) = k := by omega
      rw [hksub]

lemma positive_truncate {b : Board} {a : Nat} (hb : Positive b) (ha : 0 < a) :
    Positive (truncate b a) := by
  rw [truncate_of_pos hb ha]
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact lt_min (hb y hy) ha

lemma positive_move {b q : Board} (hb : Positive b) {i c : Nat} (hm : move b i c = some q) :
    Positive q := by
  have hcond : i < b.length ∧ c < b.getD i 0 ∧ ¬ (i = 0 ∧ c = 0) := by
    by_contra hc
    rw [move, dif_neg hc] at hm
    cases hm
  rw [move, dif_pos hcond] at hm
  dsimp only at hm
  have hq : q = b.take i ++ ((b.drop i).map (fun x => min x c)).filter (fun x => 0 < x) :=
    (Option.some.inj hm).symm
  subst hq
  intro x hx
  rw [List.mem_append] at hx
  rcases hx with hx | hx
  · exact hb x (List.mem_of_mem_take hx)
  · rw [List.mem_filter] at hx
    simpa using hx.2

lemma length_ge_of_move {b q : Board} {i c : Nat} (hm : move b i c = some q) :
    i ≤ q.length := by
  have hcond : i < b.length ∧ c < b.getD i 0 ∧ ¬ (i = 0 ∧ c = 0) := by
    by_contra hc
    rw [move, dif_neg hc] at hm
    cases hm
  rw [move, dif_pos hcond] at hm
  dsimp only at hm
  have hq : q = b.take i ++ ((b.drop i).map (fun x => min x c)).filter (fun x => 0 < x) :=
    (Option.some.inj hm).symm
  subst hq
  simp only [List.length_append, List.length_take]
  omega

lemma eq_of_row_eq {b q : Board} (hb : Positive b) (hq : Positive q)
    (h : ∀ k, row b k = row q k) : b = q := by
  have hle : ∀ {x y : Board}, Positive x → Positive y → (∀ k, row x k = row y k) →
      y.length ≤ x.length := by
    intro x y hx hy hxy
    by_contra hnot
    have hlt : x.length < y.length := by omega
    have hrx : row x x.length = 0 := row_zero_of_len_le (le_refl _)
    have hry : row y x.length = y[x.length] := row_eq_getElem hlt
    have hypos : 0 < row y x.length := by
      rw [hry]
      exact hy y[x.length] (List.getElem_mem hlt)
    have := hxy x.length
    omega
  have hlen1 : q.length ≤ b.length := hle hb hq h
  have hlen2 : b.length ≤ q.length := hle hq hb (fun k => (h k).symm)
  apply List.ext_getElem
  · omega
  · intro k hk hkq
    have hbval := row_eq_getElem (b := b) hk
    have hqval := row_eq_getElem (b := q) hkq
    have := h k
    rw [hbval, hqval] at this
    exact this

lemma move_move_truncate {b q1 q2 : Board} {a1 a2 i c : Nat}
    (hb : Positive b) (ha1 : 0 < a1) (ha12 : a1 < a2) (ha2C : a2 < row b 0)
    (hi : 1 ≤ i) (hc : c < a1)
    (hm1 : move (truncate b a1) i c = some q1)
    (hm2 : move (truncate b a2) i c = some q2) :
    move q2 0 a1 = some q1 := by
  have ha2 : 0 < a2 := by omega
  have hb1 : Positive (truncate b a1) := positive_truncate hb ha1
  have hb2 : Positive (truncate b a2) := positive_truncate hb ha2
  have hq1pos : Positive q1 := positive_move hb1 hm1
  have hq2pos : Positive q2 := positive_move hb2 hm2
  have hq2len : i ≤ q2.length := length_ge_of_move hm2
  have hrow20 : row q2 0 = a2 := by
    rw [row_move hb2 hm2 0]
    have h0i : 0 < i := by omega
    rw [if_pos h0i, row_truncate hb ha2 0]
    exact Nat.min_eq_right (by omega)
  have hcond2 : 0 < q2.length ∧ a1 < q2.getD 0 0 ∧ ¬ (0 = 0 ∧ a1 = 0) := by
    refine ⟨by omega, ?_, by omega⟩
    have : q2.getD 0 0 = row q2 0 := rfl
    omega
  obtain ⟨R, hR⟩ : ∃ R, move q2 0 a1 = some R := by
    have : (move q2 0 a1).isSome := by
      rw [move, dif_pos hcond2]
      rfl
    exact Option.isSome_iff_exists.mp this
  have hRpos : Positive R := positive_move hq2pos hR
  have hq1R : q1 = R := by
    apply eq_of_row_eq hq1pos hRpos
    intro k
    rw [row_move hb1 hm1 k, row_move hq2pos hR k]
    have hz : ¬ k < 0 := by omega
    rw [if_neg hz]
    have hq2row := row_move hb2 hm2 k
    rw [hq2row, row_truncate hb ha1 k, row_truncate hb ha2 k]
    by_cases hk : k < i
    · simp [hk]
      omega
    · simp [hk]
      omega
  rw [hq1R]
  exact hR





lemma sum_range_row (b : Board) :
    (∑ i ∈ Finset.range b.length, row b i) = size b := by
  induction b with
  | nil => simp [size, row]
  | cons x xs ih =>
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [row, List.getD_cons_succ, List.getD_cons_zero, size, List.sum_cons]
      have hih : (∑ k ∈ Finset.range xs.length, xs.getD k 0) = xs.sum := by
        simpa [row, size] using ih
      rw [hih]
      omega

lemma size_eq_head_add_tail {b : Board} (hne : b ≠ []) :
    size b = row b 0 + size b.tail := by
  cases b with
  | nil => contradiction
  | cons x xs =>
      simp [size, row, List.tail, List.sum_cons]

lemma size_tail_eq {b : Board} (hne : b ≠ []) :
    size b.tail = size b - row b 0 := by
  have h := size_eq_head_add_tail hne
  omega

lemma length_le_sum_of_positive {b : Board} (hb : Positive b) : b.length ≤ b.sum := by
  induction b with
  | nil => simp
  | cons x xs ih =>
      have hx : 0 < x := hb x (by simp)
      have htail : Positive xs := fun y hy => hb y (by simp [hy])
      have := ih htail
      simp only [List.length_cons, List.sum_cons]
      omega

lemma size_map_sub_one {b : Board} (hb : Positive b) :
    size (b.map (fun x => x - 1)) = size b - b.length := by
  induction b with
  | nil => simp [size]
  | cons x xs ih =>
      have hx : 0 < x := hb x (by simp)
      have htail : Positive xs := by
        intro y hy
        exact hb y (by simp [hy])
      have ih' : (xs.map (fun x => x - 1)).sum = xs.sum - xs.length := ih htail
      have hsum := length_le_sum_of_positive htail
      show (x - 1) + (xs.map (fun x => x - 1)).sum = (x + xs.sum) - (xs.length + 1)
      omega

def cookieSet (b : Board) : Finset ((i : Nat) × Nat) :=
  Finset.sigma (Finset.range b.length) (fun i => Finset.range (row b i))

lemma card_cookieSet (b : Board) : (cookieSet b).card = size b := by
  unfold cookieSet
  rw [Finset.card_sigma]
  have hsum : (∑ i ∈ Finset.range b.length, (Finset.range (row b i)).card) =
      ∑ i ∈ Finset.range b.length, row b i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp
  rw [hsum]
  exact sum_range_row b

lemma row_tail (b : Board) (k : Nat) : row b.tail k = row b (k + 1) := by
  cases b with
  | nil => simp [row]
  | cons x xs => simp [row, List.getD]


lemma truncate_truncate {b : Board} {a c : Nat} (hb : Positive b) (hc : 0 < c) (hca : c ≤ a) :
    truncate (truncate b a) c = truncate b c := by
  have ha : 0 < a := by omega
  have hba : Positive (truncate b a) := positive_truncate hb ha
  apply eq_of_row_eq (positive_truncate hba hc) (positive_truncate hb hc)
  intro k
  rw [row_truncate hba hc k, row_truncate hb ha k, row_truncate hb hc k]
  omega

lemma exists_col_reply {b : Board} (hb : Positive b) (hP : IsP b) {a : Nat}
    (ha : 0 < a) (haC : a < row b 0) :
    ∃ (i c : Nat), ∃ Q : Board, 1 ≤ i ∧ c < a ∧ c < row b i ∧ i < b.length ∧
      move (truncate b a) i c = some Q ∧ IsP Q := by
  have hbPa : Positive (truncate b a) := positive_truncate hb ha
  have hlenPa : (truncate b a).length = b.length := by
    rw [truncate_of_pos hb ha]
    simp
  have hrowPa0 : row (truncate b a) 0 = a := by
    rw [row_truncate hb ha 0]
    exact Nat.min_eq_right (le_of_lt haC)
  have hmovePa : move b 0 a = some (truncate b a) := move_head_truncate hb ha haC
  have hnotP : ¬ IsP (truncate b a) := by
    intro hPaP
    exact (isP_iff_moves b).mp hP 0 a (truncate b a) hmovePa hPaP
  obtain ⟨Q, hQmem, hQP⟩ := exists_option_isP_of_not_isP (truncate b a) hnotP
  obtain ⟨i, c, hmQ⟩ := mem_options_iff_move.mp hQmem
  have hcond : i < (truncate b a).length ∧ c < (truncate b a).getD i 0 ∧ ¬ (i = 0 ∧ c = 0) := by
    by_contra hc'
    rw [move, dif_neg hc'] at hmQ
    cases hmQ
  have hc_rowPa : c < row (truncate b a) i := by
    simpa [row] using hcond.2.1
  have hca : c < a := by
    rw [row_truncate hb ha i] at hc_rowPa
    exact lt_of_lt_of_le hc_rowPa (Nat.min_le_right _ _)
  have hi_le_R : i ≤ b.length := by
    rw [← hlenPa]
    exact Nat.le_of_lt hcond.1
  have hi1 : 1 ≤ i := by
    by_contra hnot
    have hi0 : i = 0 := by omega
    subst hi0
    have hcpos : 0 < c := by
      have := hcond.2.2
      omega
    have hmovePa0c : move (truncate b a) 0 c = some (truncate (truncate b a) c) :=
      move_head_truncate hbPa hcpos (by rw [hrowPa0]; exact hca)
    have hQeq : Q = truncate (truncate b a) c := by
      have := hmQ
      rw [hmovePa0c] at this
      exact (Option.some.inj this).symm
    have htr := truncate_truncate hb hcpos (le_of_lt hca)
    have hmove_bc : move b 0 c = some (truncate b c) :=
      move_head_truncate hb hcpos (by omega)
    have hQopt : Q ∈ options b := by
      rw [hQeq, htr]
      exact move_mem_options hmove_bc
    exact (isP_iff_moves b).mp hP 0 c Q (by rw [hQeq, htr]; exact hmove_bc) hQP
  have hcrow : c < row b i := by
    rw [row_truncate hb ha i] at hc_rowPa
    exact lt_of_lt_of_le hc_rowPa (Nat.min_le_left _ _)
  exact ⟨i, c, Q, hi1, hca, hcrow, lt_of_le_of_ne hi_le_R (by omega), hmQ, hQP⟩

def ColGood (b : Board) (k : Nat) (t : Nat × Nat × Board) : Prop :=
  let i := t.1
  let c := t.2.1
  let Q := t.2.2
  1 ≤ i ∧ c < k + 1 ∧ c < row b i ∧ i < b.length ∧
    move (truncate b (k + 1)) i c = some Q ∧ IsP Q

lemma exists_colTuple {b : Board} (hb : Positive b) (hP : IsP b) {k : Nat}
    (hk : k < row b 0 - 1) : ∃ t, ColGood b k t := by
  have ha : 0 < k + 1 := by omega
  have haC : k + 1 < row b 0 := by omega
  obtain ⟨i, c, Q, hi, hca, hcr, hiR, hm, hQ⟩ := exists_col_reply hb hP ha haC
  exact ⟨(i, c, Q), hi, hca, hcr, hiR, hm, hQ⟩

noncomputable def colTuple (b : Board) (hb : Positive b) (hP : IsP b) (k : Nat) :
    Nat × Nat × Board :=
  if hk : k < row b 0 - 1 then Classical.choose (exists_colTuple hb hP hk) else (0, 0, [])

lemma colTuple_spec {b : Board} (hb : Positive b) (hP : IsP b) {k : Nat}
    (hk : k < row b 0 - 1) :
    1 ≤ (colTuple b hb hP k).1 ∧
      (colTuple b hb hP k).2.1 < k + 1 ∧
      (colTuple b hb hP k).2.1 < row b (colTuple b hb hP k).1 ∧
      (colTuple b hb hP k).1 < b.length ∧
      move (truncate b (k + 1)) (colTuple b hb hP k).1 (colTuple b hb hP k).2.1 =
        some (colTuple b hb hP k).2.2 ∧
      IsP (colTuple b hb hP k).2.2 := by
  unfold colTuple
  rw [dif_pos hk]
  exact Classical.choose_spec (exists_colTuple hb hP hk)

lemma column_lower_bound {b : Board} (hvalid : Valid b) (hP : IsP b) :
    2 * row b 0 ≤ size b + 1 := by
  rcases hvalid with ⟨hne, hpos, _⟩
  classical
  let domain : Finset Nat := Finset.range (row b 0 - 1)
  let f : Nat → ((i : Nat) × Nat) := fun k =>
    if hk : k ∈ domain then
      let t := colTuple b hpos hP k
      ⟨t.1 - 1, t.2.1⟩
    else ⟨0, 0⟩
  have hf_mem : ∀ k ∈ domain, f k ∈ cookieSet b.tail := by
    intro k hk
    have hk' : k < row b 0 - 1 := Finset.mem_range.mp hk
    have hspec := colTuple_spec hpos hP (k := k) hk'
    rcases hspec with ⟨hi1, hca, hcr, hiR, hm, hQP⟩
    have hfval : f k = ⟨(colTuple b hpos hP k).1 - 1, (colTuple b hpos hP k).2.1⟩ := by
      simp [f, hk]
    rw [hfval]
    simp only [cookieSet, Finset.mem_sigma, Finset.mem_range]
    constructor
    · have htail_len : b.tail.length = b.length - 1 := by
        cases b with
        | nil => contradiction
        | cons x xs => simp
      omega
    · rw [row_tail]
      have hidx : ((colTuple b hpos hP k).1 - 1) + 1 = (colTuple b hpos hP k).1 := by omega
      rw [hidx]
      exact hcr
  have hcontra : ∀ {p q : Nat} (hpq : p < q) (hpk : p < row b 0 - 1) (hqk : q < row b 0 - 1),
      (colTuple b hpos hP p).1 = (colTuple b hpos hP q).1 →
      (colTuple b hpos hP p).2.1 = (colTuple b hpos hP q).2.1 → False := by
    intro p q hpq hpk hqk hii hcc
    have sp := colTuple_spec hpos hP (k := p) hpk
    have sq := colTuple_spec hpos hP (k := q) hqk
    rcases sp with ⟨hip1, hcp, hcrp, hiRp, hmp, hQPp⟩
    rcases sq with ⟨hiq1, hcq, hcrq, hiRq, hmq, hQPq⟩
    have hqr : move (truncate b (q + 1)) (colTuple b hpos hP p).1
        (colTuple b hpos hP p).2.1 = some (colTuple b hpos hP q).2.2 := by
      rw [← hii, ← hcc] at hmq
      exact hmq
    have hcomp := move_move_truncate (b := b) (q1 := (colTuple b hpos hP p).2.2)
      (q2 := (colTuple b hpos hP q).2.2) (a1 := p + 1) (a2 := q + 1)
      (i := (colTuple b hpos hP p).1) (c := (colTuple b hpos hP p).2.1)
      hpos (by omega) (by omega) (by omega) hip1 hcp hmp hqr
    have hQpopt : (colTuple b hpos hP p).2.2 ∈ options (colTuple b hpos hP q).2.2 :=
      mem_options_iff_move.mpr ⟨0, p + 1, hcomp⟩
    exact (isP_iff (colTuple b hpos hP q).2.2).mp hQPq
      (colTuple b hpos hP p).2.2 hQpopt hQPp
  have hf_inj : Set.InjOn f ↑domain := by
    intro k1 hk1 k2 hk2 heq
    by_contra hne
    have hk1' : k1 < row b 0 - 1 := Finset.mem_range.mp (by simpa [domain] using hk1)
    have hk2' : k2 < row b 0 - 1 := Finset.mem_range.mp (by simpa [domain] using hk2)
    have hk1mem : k1 ∈ domain := by simpa using hk1
    have hk2mem : k2 ∈ domain := by simpa using hk2
    have hf1 : f k1 = ⟨(colTuple b hpos hP k1).1 - 1, (colTuple b hpos hP k1).2.1⟩ := by
      simp [f, hk1mem]
    have hf2 : f k2 = ⟨(colTuple b hpos hP k2).1 - 1, (colTuple b hpos hP k2).2.1⟩ := by
      simp [f, hk2mem]
    rw [hf1, hf2] at heq
    have hi_sub : (colTuple b hpos hP k1).1 - 1 = (colTuple b hpos hP k2).1 - 1 := by
      simpa using congrArg Sigma.fst heq
    have hc_eq : (colTuple b hpos hP k1).2.1 = (colTuple b hpos hP k2).2.1 := by
      simpa using congrArg Sigma.snd heq
    have hi1pos := (colTuple_spec hpos hP (k := k1) hk1').1
    have hi2pos := (colTuple_spec hpos hP (k := k2) hk2').1
    have hii : (colTuple b hpos hP k1).1 = (colTuple b hpos hP k2).1 := by omega
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hcontra hlt hk1' hk2' hii hc_eq
    · exact hcontra hgt hk2' hk1' hii.symm hc_eq.symm
  have hcard := Finset.card_le_card_of_injOn f hf_mem hf_inj
  have hdomain : domain.card = row b 0 - 1 := by simp [domain]
  rw [hdomain, card_cookieSet, size_tail_eq hne] at hcard
  have hsize := size_eq_head_add_tail hne
  omega






lemma positive_take {b : Board} (hb : Positive b) (a : Nat) : Positive (b.take a) := by
  intro x hx
  exact hb x (List.mem_of_mem_take hx)

lemma length_take_eq {b : Board} {a : Nat} (ha : a ≤ b.length) :
    (b.take a).length = a := by
  simp [List.length_take, Nat.min_eq_left ha]

lemma move_take_zero {b : Board} (hb : Positive b) {a : Nat} (ha1 : 1 ≤ a) (haR : a < b.length) :
    move b a 0 = some (b.take a) := by
  have hrow : 0 < row b a := by
    rw [row_eq_getElem haR]
    exact hb b[a] (List.getElem_mem haR)
  have hcond : a < b.length ∧ 0 < b.getD a 0 ∧ ¬ (a = 0 ∧ 0 = 0) := by
    refine ⟨haR, ?_, by omega⟩
    simpa [row] using hrow
  rw [move, dif_pos hcond]
  dsimp only
  have htail : (List.filter (fun x => decide (0 < x))
      (List.map (fun x => min x 0) (List.drop a b))) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    simp at hx
  rw [htail, List.append_nil]

lemma move_take_i_zero {b : Board} (hb : Positive b) {a i : Nat}
    (hi1 : 1 ≤ i) (hia : i < a) (haR : a ≤ b.length) (hiR : i < b.length) :
    move (b.take a) i 0 = some (b.take i) := by
  have hlen : i < (b.take a).length := by
    rw [length_take_eq haR]
    exact hia
  have hrow : 0 < row (b.take a) i := by
    rw [row_eq_getElem hlen]
    have hbi : row b i = (b.take a)[i] := by
      rw [row_eq_getElem hiR]
      rw [List.getElem_take]
    rw [← hbi, row_eq_getElem hiR]
    exact hb b[i] (List.getElem_mem hiR)
  have hcond : i < (b.take a).length ∧ 0 < (b.take a).getD i 0 ∧ ¬ (i = 0 ∧ 0 = 0) := by
    refine ⟨hlen, ?_, by omega⟩
    simpa [row] using hrow
  rw [move, dif_pos hcond]
  dsimp only
  have hpref : (b.take a).take i = b.take i := by
    rw [List.take_take, Nat.min_eq_left (le_of_lt hia)]
  have htail : (List.filter (fun x => decide (0 < x))
      (List.map (fun x => min x 0) (List.drop i (b.take a)))) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    simp at hx
  rw [hpref, htail, List.append_nil]

lemma length_eq_of_move_pos {b q : Board} (hb : Positive b) {i c : Nat} (hc : 0 < c)
    (hm : move b i c = some q) : q.length = b.length := by
  have hcond : i < b.length ∧ c < b.getD i 0 ∧ ¬ (i = 0 ∧ c = 0) := by
    by_contra hc'
    rw [move, dif_neg hc'] at hm
    cases hm
  rw [move, dif_pos hcond] at hm
  dsimp only at hm
  have hq : q = b.take i ++ ((b.drop i).map (fun x => min x c)).filter (fun x => 0 < x) :=
    (Option.some.inj hm).symm
  subst hq
  have hfilter : ((b.drop i).map (fun x => min x c)).filter (fun x => 0 < x) =
      (b.drop i).map (fun x => min x c) := by
    apply List.filter_eq_self.mpr
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hypos : 0 < y := hb y (List.mem_of_mem_drop hy)
    simpa using lt_min hypos hc
  rw [hfilter, List.length_append, List.length_take, List.length_map, List.length_drop]
  omega

lemma exists_row_reply {b : Board} (hb : Positive b) (hP : IsP b) {a : Nat}
    (ha1 : 1 ≤ a) (haR : a < b.length) :
    ∃ (i c : Nat), ∃ Q : Board, i < a ∧ 1 ≤ c ∧ c < row b i ∧ i < b.length ∧
      move (b.take a) i c = some Q ∧ IsP Q := by
  have hba : Positive (b.take a) := positive_take hb a
  have hlenPa : (b.take a).length = a := length_take_eq (le_of_lt haR)
  have hmovePa : move b a 0 = some (b.take a) := move_take_zero hb ha1 haR
  have hnotP : ¬ IsP (b.take a) := by
    intro hPaP
    exact (isP_iff_moves b).mp hP a 0 (b.take a) hmovePa hPaP
  obtain ⟨Q, hQmem, hQP⟩ := exists_option_isP_of_not_isP (b.take a) hnotP
  obtain ⟨i, c, hmQ⟩ := mem_options_iff_move.mp hQmem
  have hcond : i < (b.take a).length ∧ c < (b.take a).getD i 0 ∧ ¬ (i = 0 ∧ c = 0) := by
    by_contra hc'
    rw [move, dif_neg hc'] at hmQ
    cases hmQ
  have hi_a : i < a := by simpa [hlenPa] using hcond.1
  have hiR : i < b.length := by omega
  have hc_rowPa : c < row (b.take a) i := by simpa [row] using hcond.2.1
  have hcrow : c < row b i := by
    rw [row_take, if_pos hi_a] at hc_rowPa
    exact hc_rowPa
  have hc1 : 1 ≤ c := by
    by_contra hnot
    have hc0 : c = 0 := by omega
    subst hc0
    have hi1 : 1 ≤ i := by
      have := hcond.2.2
      omega
    have hmoveQ : move (b.take a) i 0 = some (b.take i) :=
      move_take_i_zero hb hi1 hi_a (le_of_lt haR) hiR
    have hQeq : Q = b.take i := by
      have := hmQ
      rw [hmoveQ] at this
      exact (Option.some.inj this).symm
    have hmove_b : move b i 0 = some (b.take i) := move_take_zero hb hi1 hiR
    have hQopt : Q ∈ options b := by
      rw [hQeq]
      exact move_mem_options hmove_b
    exact (isP_iff_moves b).mp hP i 0 Q (by rw [hQeq]; exact hmove_b) hQP
  exact ⟨i, c, Q, hi_a, hc1, hcrow, hiR, hmQ, hQP⟩

lemma row_map_sub_one {b : Board} (hb : Positive b) {i : Nat} (hi : i < b.length) :
    row (b.map (fun x => x - 1)) i = row b i - 1 := by
  unfold row
  simpa using (List.getD_map (f := fun x => x - 1) (d := 0) (l := b) (n := i))

lemma move_move_prefix {b q1 q2 : Board} {a1 a2 i c : Nat}
    (hb : Positive b) (ha1 : 1 ≤ a1) (ha12 : a1 < a2) (ha2R : a2 < b.length)
    (hia1 : i < a1) (hc1 : 1 ≤ c)
    (hm1 : move (b.take a1) i c = some q1)
    (hm2 : move (b.take a2) i c = some q2) :
    move q2 a1 0 = some q1 := by
  have hb1 := positive_take hb a1
  have hb2 := positive_take hb a2
  have hq1pos : Positive q1 := positive_move hb1 hm1
  have hq2pos : Positive q2 := positive_move hb2 hm2
  have hcpos : 0 < c := by omega
  have hq2len : q2.length = (b.take a2).length := length_eq_of_move_pos hb2 hcpos hm2
  have hq2len' : q2.length = a2 := by
    rw [hq2len, length_take_eq (le_of_lt ha2R)]
  have hrowq2 : row q2 a1 = min (row b a1) c := by
    rw [row_move hb2 hm2 a1]
    have hnot : ¬ a1 < i := by omega
    rw [if_neg hnot, row_take, if_pos (by omega : a1 < a2)]
  have hrowb_a1 : 0 < row b a1 := by
    rw [row_eq_getElem (by omega : a1 < b.length)]
    exact hb b[a1] (List.getElem_mem (by omega : a1 < b.length))
  have hrowq2pos : 0 < row q2 a1 := by
    rw [hrowq2]
    exact lt_min hrowb_a1 hcpos
  have hcond2 : a1 < q2.length ∧ 0 < q2.getD a1 0 ∧ ¬ (a1 = 0 ∧ 0 = 0) := by
    refine ⟨by omega, ?_, by omega⟩
    simpa [row] using hrowq2pos
  obtain ⟨R, hR⟩ : ∃ R, move q2 a1 0 = some R := by
    have : (move q2 a1 0).isSome := by
      rw [move, dif_pos hcond2]
      rfl
    exact Option.isSome_iff_exists.mp this
  have hRpos : Positive R := positive_move hq2pos hR
  have hq1R : q1 = R := by
    apply eq_of_row_eq hq1pos hRpos
    intro k
    rw [row_move hb1 hm1 k, row_move hq2pos hR k]
    have hq2row := row_move hb2 hm2 k
    rw [hq2row]
    by_cases hki : k < i
    · have hk1 : k < a1 := by omega
      have hk2 : k < a2 := by omega
      simp [hki, hk1, hk2, row_take]
    · by_cases hk1 : k < a1
      · have hk2 : k < a2 := by omega
        simp [hki, hk1, hk2, row_take]
      · simp [hki, hk1, row_take]
  rw [hq1R]
  exact hR

def RowGood (b : Board) (k : Nat) (t : Nat × Nat × Board) : Prop :=
  let i := t.1
  let c := t.2.1
  let Q := t.2.2
  i < k + 1 ∧ 1 ≤ c ∧ c < row b i ∧ i < b.length ∧
    move (b.take (k + 1)) i c = some Q ∧ IsP Q

lemma exists_rowTuple {b : Board} (hb : Positive b) (hP : IsP b) {k : Nat}
    (hk : k < b.length - 1) : ∃ t, RowGood b k t := by
  have ha1 : 1 ≤ k + 1 := by omega
  have haR : k + 1 < b.length := by omega
  obtain ⟨i, c, Q, hi, hc1, hcr, hiR, hm, hQ⟩ := exists_row_reply hb hP ha1 haR
  exact ⟨(i, c, Q), hi, hc1, hcr, hiR, hm, hQ⟩

noncomputable def rowTuple (b : Board) (hb : Positive b) (hP : IsP b) (k : Nat) :
    Nat × Nat × Board :=
  if hk : k < b.length - 1 then Classical.choose (exists_rowTuple hb hP hk) else (0, 0, [])

lemma rowTuple_spec {b : Board} (hb : Positive b) (hP : IsP b) {k : Nat}
    (hk : k < b.length - 1) :
    (rowTuple b hb hP k).1 < k + 1 ∧
      1 ≤ (rowTuple b hb hP k).2.1 ∧
      (rowTuple b hb hP k).2.1 < row b (rowTuple b hb hP k).1 ∧
      (rowTuple b hb hP k).1 < b.length ∧
      move (b.take (k + 1)) (rowTuple b hb hP k).1 (rowTuple b hb hP k).2.1 =
        some (rowTuple b hb hP k).2.2 ∧
      IsP (rowTuple b hb hP k).2.2 := by
  unfold rowTuple
  rw [dif_pos hk]
  exact Classical.choose_spec (exists_rowTuple hb hP hk)

lemma row_lower_bound {b : Board} (hvalid : Valid b) (hP : IsP b) :
    2 * b.length ≤ size b + 1 := by
  rcases hvalid with ⟨hne, hpos, _⟩
  classical
  let domain : Finset Nat := Finset.range (b.length - 1)
  let f : Nat → ((i : Nat) × Nat) := fun k =>
    if hk : k ∈ domain then
      let t := rowTuple b hpos hP k
      ⟨t.1, t.2.1 - 1⟩
    else ⟨0, 0⟩
  have hf_mem : ∀ k ∈ domain, f k ∈ cookieSet (b.map (fun x => x - 1)) := by
    intro k hk
    have hk' : k < b.length - 1 := Finset.mem_range.mp hk
    have hspec := rowTuple_spec hpos hP (k := k) hk'
    rcases hspec with ⟨hia, hc1, hcr, hiR, hm, hQP⟩
    have hfval : f k = ⟨(rowTuple b hpos hP k).1, (rowTuple b hpos hP k).2.1 - 1⟩ := by
      simp [f, hk]
    rw [hfval]
    simp only [cookieSet, Finset.mem_sigma, Finset.mem_range]
    constructor
    · simpa using hiR
    · rw [row_map_sub_one hpos hiR]
      omega
  have hcontra : ∀ {p q : Nat} (hpq : p < q) (hpk : p < b.length - 1) (hqk : q < b.length - 1),
      (rowTuple b hpos hP p).1 = (rowTuple b hpos hP q).1 →
      (rowTuple b hpos hP p).2.1 = (rowTuple b hpos hP q).2.1 → False := by
    intro p q hpq hpk hqk hii hcc
    have sp := rowTuple_spec hpos hP (k := p) hpk
    have sq := rowTuple_spec hpos hP (k := q) hqk
    rcases sp with ⟨hipa, hic1, hicr, hiRp, hmp, hQPp⟩
    rcases sq with ⟨hiqa, hiqc1, hiqcr, hiRq, hmq, hQPq⟩
    have hqr : move (b.take (q + 1)) (rowTuple b hpos hP p).1
        (rowTuple b hpos hP p).2.1 = some (rowTuple b hpos hP q).2.2 := by
      rw [← hii, ← hcc] at hmq
      exact hmq
    have hcomp := move_move_prefix (b := b) (q1 := (rowTuple b hpos hP p).2.2)
      (q2 := (rowTuple b hpos hP q).2.2) (a1 := p + 1) (a2 := q + 1)
      (i := (rowTuple b hpos hP p).1) (c := (rowTuple b hpos hP p).2.1)
      hpos (by omega) (by omega) (by omega) hipa hic1 hmp hqr
    have hQpopt : (rowTuple b hpos hP p).2.2 ∈ options (rowTuple b hpos hP q).2.2 :=
      mem_options_iff_move.mpr ⟨p + 1, 0, hcomp⟩
    exact (isP_iff (rowTuple b hpos hP q).2.2).mp hQPq
      (rowTuple b hpos hP p).2.2 hQpopt hQPp
  have hf_inj : Set.InjOn f ↑domain := by
    intro k1 hk1 k2 hk2 heq
    by_contra hne
    have hk1' : k1 < b.length - 1 := Finset.mem_range.mp (by simpa [domain] using hk1)
    have hk2' : k2 < b.length - 1 := Finset.mem_range.mp (by simpa [domain] using hk2)
    have hk1mem : k1 ∈ domain := by simpa using hk1
    have hk2mem : k2 ∈ domain := by simpa using hk2
    have hf1 : f k1 = ⟨(rowTuple b hpos hP k1).1, (rowTuple b hpos hP k1).2.1 - 1⟩ := by
      simp [f, hk1mem]
    have hf2 : f k2 = ⟨(rowTuple b hpos hP k2).1, (rowTuple b hpos hP k2).2.1 - 1⟩ := by
      simp [f, hk2mem]
    rw [hf1, hf2] at heq
    have hii : (rowTuple b hpos hP k1).1 = (rowTuple b hpos hP k2).1 := by
      simpa using congrArg Sigma.fst heq
    have hc_sub : (rowTuple b hpos hP k1).2.1 - 1 = (rowTuple b hpos hP k2).2.1 - 1 := by
      simpa using congrArg Sigma.snd heq
    have hc1pos := (rowTuple_spec hpos hP (k := k1) hk1').2.1
    have hc2pos := (rowTuple_spec hpos hP (k := k2) hk2').2.1
    have hcc : (rowTuple b hpos hP k1).2.1 = (rowTuple b hpos hP k2).2.1 := by omega
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hcontra hlt hk1' hk2' hii hcc
    · exact hcontra hgt hk2' hk1' hii.symm hcc.symm
  have hcard := Finset.card_le_card_of_injOn f hf_mem hf_inj
  have hdomain : domain.card = b.length - 1 := by simp [domain]
  rw [hdomain, card_cookieSet, size_map_sub_one hpos] at hcard
  have hlenpos : 1 ≤ b.length := by
    cases b with
    | nil => contradiction
    | cons x xs => simp
  unfold size at hcard ⊢
  have hsumlen : b.length ≤ List.sum b := length_le_sum_of_positive hpos
  change 2 * b.length ≤ List.sum b + 1
  omega






lemma one_le_prod_of_positive {b : Board} (hb : Positive b) : 1 ≤ b.prod := by
  induction b with
  | nil => simp
  | cons x xs ih =>
      have hx : 1 ≤ x := hb x (by simp)
      have htail : Positive xs := fun y hy => hb y (by simp [hy])
      have := ih htail
      rw [List.prod_cons]
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)

lemma prod_ge_one_add_sum_sub_one {b : Board} (hb : Positive b) :
    1 + (b.map (fun x => x - 1)).sum ≤ b.prod := by
  induction b with
  | nil => simp
  | cons x xs ih =>
      have hx : 0 < x := hb x (by simp)
      have htail : Positive xs := fun y hy => hb y (by simp [hy])
      have ih' := ih htail
      rw [List.map_cons, List.sum_cons, List.prod_cons]
      have hmul : 1 + ((x - 1) + (xs.map (fun x => x - 1)).sum) =
          x + (xs.map (fun x => x - 1)).sum := by omega
      rw [hmul]
      have hxsprod : x * xs.prod ≥ x * (1 + (xs.map (fun x => x - 1)).sum) :=
        Nat.mul_le_mul_left x ih'
      have hxsum : x * (1 + (xs.map (fun x => x - 1)).sum) =
          x + x * (xs.map (fun x => x - 1)).sum := by ring
      have hle2 : (xs.map (fun x => x - 1)).sum ≤ x * (xs.map (fun x => x - 1)).sum :=
        Nat.le_mul_of_pos_left _ hx
      omega

lemma prodr_ge_R {b : Board} (hvalid : Valid b) (hP : IsP b) :
    Rstat b ≤ prodr b := by
  rcases hvalid with ⟨hne, hpos, hni⟩
  have hval : Valid b := ⟨hne, hpos, hni⟩
  have hprod := prod_ge_one_add_sum_sub_one hpos
  have hsum : (b.map (fun x => x - 1)).sum = size b - b.length := by
    simpa [size] using size_map_sub_one hpos
  rw [hsum] at hprod
  have hlb := row_lower_bound hval hP
  change b.length ≤ b.prod
  omega

lemma prodr_ge_C {b : Board} (hvalid : Valid b) : Cstat b ≤ prodr b := by
  rcases hvalid with ⟨hne, hpos, _⟩
  cases b with
  | nil => contradiction
  | cons x xs =>
      have hx : 1 ≤ x := hpos x (by simp)
      have htail : Positive xs := fun y hy => hpos y (by simp [hy])
      have hprod_tail : 1 ≤ xs.prod := one_le_prod_of_positive htail
      have hgoal : Cstat (x :: xs) = x := by simp [Cstat]
      rw [hgoal]
      change x ≤ x * xs.prod
      calc x = x * 1 := (Nat.mul_one x).symm
        _ ≤ x * xs.prod := Nat.mul_le_mul_left x hprod_tail

lemma le_two_pow : ∀ n : Nat, n ≤ 2 ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      cases n with
      | zero => simp
      | succ k =>
          calc k + 2 ≤ 2 * (k + 1) := by omega
            _ ≤ 2 * 2 ^ (k + 1) := Nat.mul_le_mul_left 2 ih
            _ = 2 ^ (k + 2) := by ring

lemma prod_le_two_pow {b : Board} (hb : Positive b) : b.prod ≤ 2 ^ b.sum := by
  induction b with
  | nil => simp
  | cons x xs ih =>
      have hx : 0 < x := hb x (by simp)
      have htail : Positive xs := fun y hy => hb y (by simp [hy])
      have ih' := ih htail
      have hxle : x ≤ 2 ^ x := le_two_pow x
      rw [List.sum_cons, List.prod_cons]
      calc x * xs.prod ≤ 2 ^ x * 2 ^ xs.sum := Nat.mul_le_mul hxle ih'
        _ = 2 ^ (x + xs.sum) := by rw [← pow_add]

theorem conj47_proved {b : Board} (hvalid : Valid b) (hP : IsP b) :
    Rstat b ≤ prodr b :=
  prodr_ge_R hvalid hP

theorem conj29_proved {b : Board} (hvalid : Valid b) (hP : IsP b) :
    Rstat b * Cstat b ≤ (prodr b) ^ 2 := by
  have hR := prodr_ge_R hvalid hP
  have hC := prodr_ge_C hvalid
  calc Rstat b * Cstat b ≤ prodr b * prodr b := Nat.mul_le_mul hR hC
    _ = (prodr b) ^ 2 := by ring

lemma isP_single_one {b : Board} (hvalid : Valid b) (hP : IsP b) (hR : Rstat b = 1) :
    b = [1] := by
  rcases hvalid with ⟨hne, hpos, _⟩
  cases b with
  | nil => contradiction
  | cons x xs =>
      have hxs : xs = [] := by
        cases xs with
        | nil => rfl
        | cons y ys =>
            simp [Rstat] at hR
      subst hxs
      have hxpos : 0 < x := hpos x (by simp)
      have hxeq : x = 1 := by
        by_contra hne1
        have hx2 : 2 ≤ x := by omega
        have hcond : 0 < [x].length ∧ 1 < [x].getD 0 0 ∧ ¬ (0 = 0 ∧ 1 = 0) := by
          refine ⟨by simp, ?_, by omega⟩
          simp
          omega
        have hmove : move [x] 0 1 = some [1] := by
          rw [move, dif_pos hcond]
          dsimp only
          have hmin : min x 1 = 1 := Nat.min_eq_right (by omega : 1 ≤ x)
          simp [hmin]
        have hopt : [1] ∈ options [x] := move_mem_options hmove
        exact (isP_iff [x]).mp hP [1] hopt isP_one
      subst hxeq
      rfl

theorem conj55_proved {b : Board} (hvalid : Valid b) (hP : IsP b) :
    prodr b ≤ (Rstat b) ^ (Nstat b) := by
  rcases hvalid with ⟨hne, hpos, hni⟩
  by_cases hR1 : Rstat b = 1
  · have hb : b = [1] := isP_single_one ⟨hne, hpos, hni⟩ hP hR1
    subst hb
    norm_num [prodr, Rstat, Nstat]
  · have hRpos : 1 ≤ Rstat b := by
      cases b with
      | nil => contradiction
      | cons x xs => simp [Rstat]
    have hR2 : 2 ≤ Rstat b := by omega
    have hprod := prod_le_two_pow hpos
    have hpow : 2 ^ Nstat b ≤ (Rstat b) ^ Nstat b :=
      Nat.pow_le_pow_left hR2 (Nstat b)
    change b.prod ≤ (Rstat b) ^ (Nstat b)
    calc b.prod ≤ 2 ^ b.sum := hprod
      _ = 2 ^ Nstat b := rfl
      _ ≤ (Rstat b) ^ Nstat b := hpow

lemma map_min_one_eq_replicate {b : Board} (hb : Positive b) :
    b.map (fun x => min x 1) = List.replicate b.length 1 := by
  induction b with
  | nil => rfl
  | cons x xs ih =>
      have hx : 1 ≤ x := hb x (by simp)
      have htail : Positive xs := fun y hy => hb y (by simp [hy])
      rw [List.map_cons, ih htail, List.length_cons, List.replicate_succ]
      rw [Nat.min_eq_right hx]

lemma eq_replicate_one_of_forall_eq_one {b : Board} (h : ∀ x ∈ b, x = 1) :
    b = List.replicate b.length 1 := by
  induction b with
  | nil => rfl
  | cons x xs ih =>
      have hx : x = 1 := h x (by simp)
      have htail : ∀ y ∈ xs, y = 1 := fun y hy => h y (by simp [hy])
      have hstep2 : 1 :: xs = 1 :: List.replicate xs.length 1 := congrArg (fun l : Board => 1 :: l) (ih htail)
      have hstep3 : List.replicate (x :: xs).length 1 = 1 :: List.replicate xs.length 1 := by
        rw [List.length_cons, List.replicate_succ]
      calc x :: xs = 1 :: xs := by rw [hx]
        _ = 1 :: List.replicate xs.length 1 := hstep2
        _ = List.replicate (x :: xs).length 1 := hstep3.symm

lemma eq_L_of_square_isP {b : Board} (hvalid : Valid b) (hP : IsP b)
    (hsq : Rstat b = Cstat b) :
    b = Cstat b :: List.replicate (Cstat b - 1) 1 := by
  rcases hvalid with ⟨hne, hpos, hni⟩
  cases b with
  | nil => contradiction
  | cons x xs =>
      have hlen : xs.length + 1 = x := by
        simpa [Rstat, Cstat] using hsq
      have hxpos : 0 < x := hpos x (by simp)
      have htailpos : Positive xs := fun y hy => hpos y (by simp [hy])
      have htail_one : ∀ y ∈ xs, y = 1 := by
        cases xs with
        | nil => simp
        | cons y ys =>
            have hlen' : (y :: ys).length + 1 = x := hlen
            simp at hlen'
            have hypos : 0 < y := htailpos y (by simp)
            have hyspos : Positive ys := fun z hz => htailpos z (by simp [hz])
            have hnoninc_tail : (y :: ys).Pairwise (fun a b => b ≤ a) := (List.pairwise_cons.mp hni).2
            have hnoninc_y : (y :: ys).Pairwise (fun a b => b ≤ a) := hnoninc_tail
            have hy_le : ∀ z ∈ ys, z ≤ y := by
              intro z hz
              have := (List.pairwise_cons.mp hnoninc_y).1 z hz
              exact this
            have hy1 : y = 1 := by
              by_contra hyne
              have hy2 : 2 ≤ y := by omega
              have hget : 1 < (x :: y :: ys).getD 1 0 := by
                simp [List.getD]
                omega
              have hcond : 1 < (x :: y :: ys).length ∧
                  1 < (x :: y :: ys).getD 1 0 ∧ ¬ (1 = 0 ∧ 1 = 0) := by
                refine ⟨by simp, hget, by omega⟩
              have hmove : move (x :: y :: ys) 1 1 =
                  some (x :: List.replicate ((y :: ys).length) 1) := by
                rw [move, dif_pos hcond]
                dsimp only
                have hpref : (x :: y :: ys).take 1 = [x] := rfl
                have htailmap : ((y :: ys).map (fun t => min t 1)).filter (fun t => 0 < t) =
                    List.replicate (y :: ys).length 1 := by
                  have hmap : (y :: ys).map (fun t => min t 1) = List.replicate (y :: ys).length 1 :=
                    map_min_one_eq_replicate htailpos
                  rw [hmap]
                  apply List.filter_eq_self.mpr
                  intro t ht
                  simp at ht ⊢
                  omega
                rw [show (x :: y :: ys).drop 1 = y :: ys by rfl, hpref, htailmap]
                simp
              have hlen_xs : (y :: ys).length = x - 1 := by omega
              have hL : x :: List.replicate ((y :: ys).length) 1 =
                  x :: List.replicate (x - 1) 1 := by rw [hlen_xs]
              have hmove' : move (x :: y :: ys) 1 1 =
                  some (x :: List.replicate (x - 1) 1) := by
                rw [hmove, hL]
              have hLpos : IsP (x :: List.replicate (x - 1) 1) := isP_L x (by omega)
              have hopt : (x :: List.replicate (x - 1) 1) ∈ options (x :: y :: ys) :=
                move_mem_options hmove'
              have hnot : ¬ IsP (x :: List.replicate (x - 1) 1) :=
                (isP_iff (x :: y :: ys)).mp hP _ hopt
              exact hnot hLpos
            subst hy1
            have hys_one : ∀ z ∈ ys, z = 1 := by
              intro z hz
              have hle := hy_le z hz
              have hzp : 0 < z := hyspos z hz
              omega
            intro z hz
            rcases List.mem_cons.mp hz with rfl | hz'
            · rfl
            · exact hys_one z hz'
      have hxs : xs = List.replicate xs.length 1 := eq_replicate_one_of_forall_eq_one htail_one
      rw [hxs]
      have hx_eq : Cstat (x :: List.replicate xs.length 1) = x := by simp [Cstat]
      rw [hx_eq]
      have hlen2 : xs.length = x - 1 := by omega
      rw [hlen2]

def rhoIn (b : Board) : ℚ :=
  ((Nstat b : ℚ) - ((Rstat b : ℚ) + (Cstat b : ℚ) - 1)) / (Nstat b : ℚ)

lemma Nstat_pos_of_valid {b : Board} (hvalid : Valid b) : 0 < (Nstat b : ℚ) := by
  rcases hvalid with ⟨hne, hpos, _⟩
  have hNpos : 0 < Nstat b := by
    cases b with
    | nil => contradiction
    | cons x xs =>
        have hx : 0 < x := hpos x (by simp)
        have htail : Positive xs := fun y hy => hpos y (by simp [hy])
        have hsum : 0 ≤ xs.sum := Nat.zero_le _
        simp [Nstat, List.sum_cons]
        omega
  exact_mod_cast hNpos

theorem conj38_proved {b : Board} (hvalid : Valid b) (hP : IsP b) :
    (sqstat b : ℚ) ≥ rhoIn b := by
  rcases hvalid with ⟨hne, hpos, hni⟩
  by_cases hsq : Rstat b = Cstat b
  · have hL := eq_L_of_square_isP ⟨hne, hpos, hni⟩ hP hsq
    have hCpos : 1 ≤ Cstat b := by
      cases b with
      | nil => contradiction
      | cons x xs =>
          have hx : 0 < x := hpos x (by simp)
          simp [Cstat]
          omega
    have hN : Nstat b = Rstat b + Cstat b - 1 := by
      have hR : Rstat b = Cstat b := hsq
      rw [hR]
      rw [hL]
      simp [Nstat, Rstat, Cstat, List.sum_cons, List.sum_replicate]
      omega
    have hsqstat : sqstat b = 0 := by simp [sqstat, hsq]
    have hrho : rhoIn b = 0 := by
      unfold rhoIn
      have hq : (Nstat b : ℚ) = (Rstat b : ℚ) + (Cstat b : ℚ) - 1 := by
        calc (Nstat b : ℚ) = ((Rstat b + Cstat b - 1 : Nat) : ℚ) := by exact_mod_cast hN
          _ = (Rstat b : ℚ) + (Cstat b : ℚ) - 1 := by
              have h1 : 1 ≤ Rstat b + Cstat b := by omega
              rw [Nat.cast_sub h1]
              push_cast
              ring
      rw [hq]
      ring
    rw [hsqstat, hrho]
    norm_num
  · have hsq1 : 1 ≤ sqstat b := by
      unfold sqstat
      have hneI : ((Rstat b : Int) - (Cstat b : Int)) ≠ 0 := by omega
      have hpos : 0 < Int.natAbs ((Rstat b : Int) - (Cstat b : Int)) :=
        Int.natAbs_pos.mpr hneI
      omega 
    have hrho_lt1 : rhoIn b < 1 := by
      unfold rhoIn
      have hNpos := Nstat_pos_of_valid ⟨hne, hpos, hni⟩
      have hRC : 1 ≤ (Rstat b : ℚ) + (Cstat b : ℚ) - 1 := by
        have hR1 : 1 ≤ Rstat b := by
          cases b with
          | nil => contradiction
          | cons x xs => simp [Rstat]
        have hC1 : 1 ≤ Cstat b := by
          cases b with
          | nil => contradiction
          | cons x xs =>
              have hx : 0 < x := hpos x (by simp)
              simp [Cstat]
              omega
        have hRq : (1:ℚ) ≤ Rstat b := by exact_mod_cast hR1
        have hCq : (1:ℚ) ≤ Cstat b := by exact_mod_cast hC1
        linarith
      rw [div_lt_iff₀ hNpos]
      linarith
    have hsq1q : (1 : ℚ) ≤ sqstat b := by exact_mod_cast hsq1
    linarith





def colLen (b : Board) (j : Nat) : Nat := (b.filter (fun x => j < x)).length

lemma colLen_cons_of_lt (x : Nat) (xs : Board) (j : Nat) (hj : j < x) :
    colLen (x :: xs) j = 1 + colLen xs j := by
  unfold colLen
  simp [hj, Nat.add_comm]

lemma colLen_eq_zero_of_le {b : Board} {j : Nat} (h : ∀ y ∈ b, y ≤ j) :
    colLen b j = 0 := by
  unfold colLen
  have hempty : b.filter (fun x => j < x) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    rw [List.mem_filter] at hx
    have := h x hx.1
    simp at hx
    omega
  rw [hempty]
  rfl

lemma list_range_map_sum (f : Nat → Nat) (n : Nat) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp [List.map, Finset.sum_range_succ, List.sum_cons]

lemma list_range_map_prod (f : Nat → Nat) (n : Nat) :
    ((List.range n).map f).prod = ∏ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih]
      simp [List.map, Finset.prod_range_succ, List.prod_cons]

lemma sum_colLen_range_aux (b : Board) (hnoninc : b.Pairwise (fun x y => y ≤ x))
    (X : Nat) (hX : ∀ y ∈ b, y ≤ X) :
    (∑ j ∈ Finset.range X, colLen b j) = b.sum := by
  induction b generalizing X with
  | nil => simp [colLen]
  | cons x xs ih =>
      have hcons := List.pairwise_cons.mp hnoninc
      have hxs_le : ∀ y ∈ xs, y ≤ x := hcons.1
      have hnoninc_tail := hcons.2
      have hxX : x ≤ X := hX x (by simp)
      -- split range X at x
      have hsplit : (∑ j ∈ Finset.range X, colLen (x :: xs) j) =
          (∑ j ∈ Finset.range x, colLen (x :: xs) j) +
          (∑ k ∈ Finset.range (X - x), colLen (x :: xs) (x + k)) := by
        have hsumadd := Finset.sum_range_add (fun j => colLen (x :: xs) j) x (X - x)
        have hXeq : x + (X - x) = X := by omega
        rw [hXeq] at hsumadd
        exact hsumadd
      rw [hsplit]
      have hsecond : (∑ k ∈ Finset.range (X - x), colLen (x :: xs) (x + k)) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        apply colLen_eq_zero_of_le
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · omega
        · have := hxs_le y hy'
          omega
      rw [hsecond, Nat.add_zero]
      have hfirst : (∑ j ∈ Finset.range x, colLen (x :: xs) j) = x + ∑ j ∈ Finset.range x, colLen xs j := by
        have hcongr : ∀ j ∈ Finset.range x, colLen (x :: xs) j = 1 + colLen xs j := by
          intro j hj
          exact colLen_cons_of_lt x xs j (Finset.mem_range.mp hj)
        calc (∑ j ∈ Finset.range x, colLen (x :: xs) j)
            = ∑ j ∈ Finset.range x, (1 + colLen xs j) := Finset.sum_congr rfl hcongr
          _ = (∑ j ∈ Finset.range x, (1 : Nat)) + ∑ j ∈ Finset.range x, colLen xs j :=
              Finset.sum_add_distrib
          _ = x + ∑ j ∈ Finset.range x, colLen xs j := by simp
      rw [hfirst]
      have hIH := ih hnoninc_tail x hxs_le
      rw [hIH]
      simp [List.sum_cons, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

lemma sum_colLen_range {b : Board} (hvalid : Valid b) :
    (∑ j ∈ Finset.range (Cstat b), colLen b j) = Nstat b := by
  rcases hvalid with ⟨hne, hpos, hni⟩
  cases b with
  | nil => contradiction
  | cons x xs =>
      have hX : ∀ y ∈ x :: xs, y ≤ x := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact le_refl y
        · exact (List.pairwise_cons.mp hni).1 y hy'
      have := sum_colLen_range_aux (x :: xs) hni x hX
      simpa [Cstat, Nstat] using this

lemma colLen_zero_eq_R {b : Board} (hvalid : Valid b) : colLen b 0 = Rstat b := by
  rcases hvalid with ⟨hne, hpos, _⟩
  unfold colLen Rstat
  have hfilter : b.filter (fun x => 0 < x) = b := by
    apply List.filter_eq_self.mpr
    intro x hx
    simpa using hpos x hx
  rw [hfilter]

lemma colLen_pos_of_lt_C {b : Board} (hvalid : Valid b) {j : Nat} (hj : j < Cstat b) :
    1 ≤ colLen b j := by
  rcases hvalid with ⟨hne, hpos, _⟩
  cases b with
  | nil => contradiction
  | cons x xs =>
      unfold colLen
      have hjs : j < x := by simpa [Cstat] using hj
      have hmem : x ∈ List.filter (fun y => j < y) (x :: xs) := by
        rw [List.mem_filter]
        exact ⟨by simp, by simpa using hjs⟩
      exact List.length_pos_of_mem hmem





def colLens (b : Board) : List Nat := (List.range (Cstat b)).map (colLen b)


def colProdb (b : Board) : Nat := (colLens b).prod

lemma colLens_sum {b : Board} (hvalid : Valid b) : (colLens b).sum = Nstat b := by
  unfold colLens
  rw [list_range_map_sum]
  exact sum_colLen_range hvalid

lemma colLens_eq_cons {b : Board} (hC : 1 ≤ Cstat b) :
    colLens b = colLen b 0 ::
      ((List.range (Cstat b - 1)).map (fun k => colLen b (k + 1))) := by
  unfold colLens
  have hCeq : Cstat b = (Cstat b - 1) + 1 := by omega
  have h1 : (List.range (Cstat b)).map (colLen b) =
      (List.range ((Cstat b - 1) + 1)).map (colLen b) :=
    congrArg (fun n => (List.range n).map (colLen b)) hCeq
  have h2 : (List.range ((Cstat b - 1) + 1)).map (colLen b) =
      colLen b 0 :: ((List.range (Cstat b - 1)).map (fun k => colLen b (k + 1))) := by
    rw [List.range_succ_eq_map, List.map_cons]
    congr 1
    rw [List.map_map]
    simp [Function.comp_def]
  exact h1.trans h2

lemma colLens_length (b : Board) : (colLens b).length = Cstat b := by
  simp [colLens]

lemma Cstat_pos_of_valid {b : Board} (hvalid : Valid b) : 1 ≤ Cstat b := by
  rcases hvalid with ⟨hne, hpos, _⟩
  cases b with
  | nil => contradiction
  | cons x xs =>
      have hx : 0 < x := hpos x (by simp)
      simp [Cstat]
      omega

lemma tailLens_positive {b : Board} (hvalid : Valid b) :
    Positive ((List.range (Cstat b - 1)).map (fun k => colLen b (k + 1))) := by
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨k, hk, rfl⟩ := hx
  have hk' : k < Cstat b - 1 := Finset.mem_range.mp hk
  apply colLen_pos_of_lt_C hvalid
  omega

lemma tailLens_sum {b : Board} (hvalid : Valid b) :
    ((List.range (Cstat b - 1)).map (fun k => colLen b (k + 1))).sum =
      Nstat b - Rstat b := by
  have hC := Cstat_pos_of_valid hvalid
  have hsum := colLens_sum hvalid
  rw [colLens_eq_cons hC, List.sum_cons, colLen_zero_eq_R hvalid] at hsum
  omega

lemma sqstat_eq (b : Board) :
    sqstat b = if Rstat b ≤ Cstat b then Cstat b - Rstat b else Rstat b - Cstat b := by
  unfold sqstat
  by_cases h : Rstat b ≤ Cstat b
  · rw [if_pos h]
    have h' := Int.ofNat_sub h
    have hcast : ((Rstat b : Int) - (Cstat b : Int)) = -((Cstat b - Rstat b : Nat) : Int) := by
      omega
    rw [hcast]
    simp
  · rw [if_neg h]
    have hle : Cstat b ≤ Rstat b := le_of_not_ge h
    have h' := Int.ofNat_sub hle
    have hcast : ((Rstat b : Int) - (Cstat b : Int)) = ((Rstat b - Cstat b : Nat) : Int) := by
      omega
    rw [hcast]
    simp

lemma arith_tail (N R C : Nat) (hC : 1 ≤ C) (h : R + C - 1 ≤ N) :
    (N + 2) - (R + C) = 1 + ((N - R) - (C - 1)) := by
  omega

theorem conj64_proved {b : Board} (hvalid : Valid b) (hP : IsP b) :
    (sqstat b + 1) * Rstat b ≤ colProdb b := by
  have hC : Cstat b = row b 0 := by
    cases b with
    | nil => exact (hvalid.1 rfl).elim
    | cons x xs => simp [Cstat, row]
  have hCpos := Cstat_pos_of_valid hvalid
  let tailLens := (List.range (Cstat b - 1)).map (fun k => colLen b (k + 1))
  have htailpos : Positive tailLens := tailLens_positive hvalid
  have htailprod := prod_ge_one_add_sum_sub_one htailpos
  have hsumsub : (tailLens.map (fun x => x - 1)).sum = tailLens.sum - tailLens.length := by
    simpa [size, tailLens] using size_map_sub_one htailpos
  have htailsum : tailLens.sum = Nstat b - Rstat b := tailLens_sum hvalid
  have htaillen : tailLens.length = Cstat b - 1 := by simp [tailLens]
  rw [hsumsub, htailsum, htaillen] at htailprod
  have hprod_eq : colProdb b = Rstat b * tailLens.prod := by
    unfold colProdb
    change (colLens b).prod = Rstat b * tailLens.prod
    rw [colLens_eq_cons hCpos, List.prod_cons, colLen_zero_eq_R hvalid]
  have hCbound := column_lower_bound hvalid hP
  have hRbound := row_lower_bound hvalid hP
  have hCb : 2 * row b 0 ≤ b.sum + 1 := by simpa [size] using hCbound
  have hRb : 2 * b.length ≤ b.sum + 1 := by simpa [size] using hRbound
  have hNge : Rstat b + Cstat b - 1 ≤ Nstat b := by
    rw [hC]
    change b.length + row b 0 - 1 ≤ b.sum
    omega
  have htarget : sqstat b + 1 ≤ (Nstat b + 2) - (Rstat b + Cstat b) := by
    rw [sqstat_eq b, hC]
    by_cases hle : Rstat b ≤ row b 0
    · rw [if_pos hle]
      simp only [Rstat, Nstat] at *
      omega
    · rw [if_neg hle]
      simp only [Rstat, Nstat] at *
      omega
  have htailge : (Nstat b + 2) - (Rstat b + Cstat b) ≤ tailLens.prod := by
    generalize hNdef : Nstat b = N at htailprod hNge ⊢
    generalize hRdef : Rstat b = R at htailprod hNge ⊢
    generalize hCdef : Cstat b = C at htailprod hNge hCpos ⊢
    have hCpos' : 1 ≤ C := hCdef ▸ hCpos
    have h1 : (N + 2) - (R + C) = 1 + ((N - R) - (C - 1)) :=
      arith_tail N R C hCpos' hNge
    rw [h1]
    exact htailprod
  have hmul : (sqstat b + 1) * Rstat b ≤ ((Nstat b + 2) - (Rstat b + Cstat b)) * Rstat b :=
    Nat.mul_le_mul_right (Rstat b) htarget
  have hmul2 : ((Nstat b + 2) - (Rstat b + Cstat b)) * Rstat b ≤ tailLens.prod * Rstat b :=
    Nat.mul_le_mul_right (Rstat b) htailge
  rw [hprod_eq]
  calc (sqstat b + 1) * Rstat b
      ≤ ((Nstat b + 2) - (Rstat b + Cstat b)) * Rstat b := hmul
    _ ≤ tailLens.prod * Rstat b := hmul2
    _ = Rstat b * tailLens.prod := Nat.mul_comm _ _





def certData : List (Board × List (Nat × Nat × Board)) := [
  ([5, 5, 5, 5, 5, 5, 4, 4], [
    (1, 0, [1]), (7, 1, [2, 2, 2, 2, 2, 2, 2, 1]), (4, 1, [3, 3, 3, 3, 1, 1, 1, 1]), (3, 1, [4, 4, 4, 1, 1, 1, 1, 1]), (0, 1, [1]), (5, 0, [5, 1, 1, 1, 1]), (5, 1, [5, 2, 2, 2, 2, 1, 1, 1]), (5, 2, [5, 3, 3, 3, 3, 2, 2, 2]), 
    (2, 0, [5, 4]), (1, 4, [5, 4]), (7, 0, [5, 5, 1, 1, 1, 1, 1]), (3, 1, [5, 5, 2, 1, 1, 1, 1, 1]), (3, 0, [5, 5, 3]), (4, 2, [5, 5, 4, 4, 2, 2, 2, 2]), (2, 3, [5, 5, 3]), (0, 4, [4, 4, 4, 1, 1, 1, 1, 1]), 
    (4, 1, [5, 5, 5, 2, 1, 1, 1, 1]), (4, 2, [5, 5, 5, 3, 2, 2, 2, 2]), (7, 3, [5, 5, 5, 4, 4, 4, 4, 3]), (2, 2, [5, 5, 2, 2]), (0, 3, [3, 3, 3, 3, 1, 1, 1, 1]), (2, 4, [5, 5, 4, 4, 2, 2, 2, 2]), (6, 2, [5, 5, 5, 5, 3, 3, 2, 2]), 
    (6, 3, [5, 5, 5, 5, 4, 4, 3, 3]), (1, 1, [5, 1, 1, 1, 1]), (1, 2, [5, 2, 2, 2, 2, 1, 1, 1]), (1, 3, [5, 3, 3, 3, 3, 2, 2, 2]), (7, 2, [5, 5, 5, 5, 5, 3, 3, 2]), (6, 1, [5, 5, 5, 5, 5, 4, 1, 1]), (3, 2, [5, 5, 5, 2, 2, 2]), 
    (5, 4, [5, 5, 5, 5, 5, 4, 1, 1]), (4, 3, [5, 5, 5, 5, 3, 3, 2, 2]), (4, 4, [5, 5, 5, 5, 4, 4, 3, 3]), (2, 1, [5, 5, 1, 1, 1, 1, 1]), (0, 2, [2, 2, 2, 2, 2, 2, 2, 1]), (4, 4, [5, 5, 5, 5, 4, 4, 4, 2]), (3, 4, [5, 5, 5, 4, 4, 4, 4, 3]), 
  ]),
  ([5, 5, 5, 5, 4, 4, 4, 2], [
    (1, 0, [1]), (7, 1, [2, 2, 2, 2, 2, 2, 2, 1]), (4, 1, [3, 3, 3, 3, 1, 1, 1, 1]), (3, 1, [4, 4, 4, 1, 1, 1, 1, 1]), (0, 1, [1]), (5, 0, [5, 1, 1, 1, 1]), (5, 1, [5, 2, 2, 2, 2, 1, 1, 1]), (5, 2, [5, 3, 3, 3, 3, 2, 2, 2]), 
    (2, 0, [5, 4]), (1, 4, [5, 4]), (7, 0, [5, 5, 1, 1, 1, 1, 1]), (3, 1, [5, 5, 2, 1, 1, 1, 1, 1]), (3, 0, [5, 5, 3]), (4, 2, [5, 5, 4, 4, 2, 2, 2, 2]), (2, 3, [5, 5, 3]), (0, 4, [4, 4, 4, 1, 1, 1, 1, 1]), 
    (4, 1, [5, 5, 5, 2, 1, 1, 1, 1]), (4, 2, [5, 5, 5, 3, 2, 2, 2, 2]), (6, 3, [5, 5, 5, 4, 4, 4, 3, 2]), (2, 2, [5, 5, 2, 2]), (0, 3, [3, 3, 3, 3, 1, 1, 1, 1]), (2, 4, [5, 5, 4, 4, 2, 2, 2, 2]), (6, 2, [5, 5, 5, 5, 3, 3, 2, 2]), 
    (1, 1, [5, 1, 1, 1, 1]), (1, 2, [5, 2, 2, 2, 2, 1, 1, 1]), (1, 3, [5, 3, 3, 3, 3, 2, 2, 2]), (6, 1, [5, 5, 5, 5, 4, 3, 1, 1]), (3, 2, [5, 5, 5, 2, 2, 2]), (5, 3, [5, 5, 5, 5, 4, 3, 1, 1]), (4, 3, [5, 5, 5, 5, 3, 3, 2, 2]), 
    (3, 4, [5, 5, 5, 4, 4, 4, 3, 2]), (2, 1, [5, 5, 1, 1, 1, 1, 1]), (0, 2, [2, 2, 2, 2, 2, 2, 2, 1]), 
  ]),
  ([5, 5, 5, 5, 4, 4, 3, 3], [
    (1, 0, [1]), (7, 1, [2, 2, 2, 2, 2, 2, 2, 1]), (4, 1, [3, 3, 3, 3, 1, 1, 1, 1]), (3, 1, [4, 4, 4, 1, 1, 1, 1, 1]), (0, 1, [1]), (5, 0, [5, 1, 1, 1, 1]), (5, 1, [5, 2, 2, 2, 2, 1, 1, 1]), (5, 2, [5, 3, 3, 3, 3, 2, 2, 2]), 
    (2, 0, [5, 4]), (1, 4, [5, 4]), (7, 0, [5, 5, 1, 1, 1, 1, 1]), (3, 1, [5, 5, 2, 1, 1, 1, 1, 1]), (3, 0, [5, 5, 3]), (4, 2, [5, 5, 4, 4, 2, 2, 2, 2]), (2, 3, [5, 5, 3]), (0, 4, [4, 4, 4, 1, 1, 1, 1, 1]), 
    (4, 1, [5, 5, 5, 2, 1, 1, 1, 1]), (4, 2, [5, 5, 5, 3, 2, 2, 2, 2]), (7, 2, [5, 5, 5, 4, 4, 4, 3, 2]), (2, 2, [5, 5, 2, 2]), (0, 3, [3, 3, 3, 3, 1, 1, 1, 1]), (2, 4, [5, 5, 4, 4, 2, 2, 2, 2]), (6, 2, [5, 5, 5, 5, 3, 3, 2, 2]), 
    (1, 1, [5, 1, 1, 1, 1]), (1, 2, [5, 2, 2, 2, 2, 1, 1, 1]), (1, 3, [5, 3, 3, 3, 3, 2, 2, 2]), (6, 1, [5, 5, 5, 5, 4, 3, 1, 1]), (3, 2, [5, 5, 5, 2, 2, 2]), (5, 3, [5, 5, 5, 5, 4, 3, 1, 1]), (4, 3, [5, 5, 5, 5, 3, 3, 2, 2]), 
    (2, 1, [5, 5, 1, 1, 1, 1, 1]), (0, 2, [2, 2, 2, 2, 2, 2, 2, 1]), (3, 4, [5, 5, 5, 4, 4, 4, 3, 2]), 
  ]),
  ([5, 5, 5, 4, 4, 4, 4, 3], [
    (1, 0, [1]), (7, 1, [2, 2, 2, 2, 2, 2, 2, 1]), (4, 1, [3, 3, 3, 3, 1, 1, 1, 1]), (3, 1, [4, 4, 4, 1, 1, 1, 1, 1]), (0, 1, [1]), (5, 0, [5, 1, 1, 1, 1]), (5, 1, [5, 2, 2, 2, 2, 1, 1, 1]), (5, 2, [5, 3, 3, 3, 3, 2, 2, 2]), 
    (2, 0, [5, 4]), (1, 4, [5, 4]), (7, 0, [5, 5, 1, 1, 1, 1, 1]), (3, 1, [5, 5, 2, 1, 1, 1, 1, 1]), (3, 0, [5, 5, 3]), (4, 2, [5, 5, 4, 4, 2, 2, 2, 2]), (2, 3, [5, 5, 3]), (0, 4, [4, 4, 4, 1, 1, 1, 1, 1]), 
    (4, 1, [5, 5, 5, 2, 1, 1, 1, 1]), (4, 2, [5, 5, 5, 3, 2, 2, 2, 2]), (2, 2, [5, 5, 2, 2]), (0, 3, [3, 3, 3, 3, 1, 1, 1, 1]), (2, 4, [5, 5, 4, 4, 2, 2, 2, 2]), (6, 1, [5, 5, 5, 4, 3, 3, 1, 1]), (1, 1, [5, 1, 1, 1, 1]), 
    (1, 2, [5, 2, 2, 2, 2, 1, 1, 1]), (1, 3, [5, 3, 3, 3, 3, 2, 2, 2]), (6, 2, [5, 5, 5, 4, 4, 3, 2, 2]), (3, 2, [5, 5, 5, 2, 2, 2]), (4, 3, [5, 5, 5, 4, 3, 3, 1, 1]), (5, 3, [5, 5, 5, 4, 4, 3, 2, 2]), (7, 2, [5, 5, 5, 4, 4, 4, 3, 2]), 
    (2, 1, [5, 5, 1, 1, 1, 1, 1]), (0, 2, [2, 2, 2, 2, 2, 2, 2, 1]), (6, 3, [5, 5, 5, 4, 4, 4, 3, 2]), 
  ]),
  ([5, 5, 5, 5, 5, 3, 3, 2], [
    (1, 0, [1]), (7, 1, [2, 2, 2, 2, 2, 2, 2, 1]), (4, 1, [3, 3, 3, 3, 1, 1, 1, 1]), (3, 1, [4, 4, 4, 1, 1, 1, 1, 1]), (0, 1, [1]), (5, 0, [5, 1, 1, 1, 1]), (5, 1, [5, 2, 2, 2, 2, 1, 1, 1]), (5, 2, [5, 3, 3, 3, 3, 2, 2, 2]), 
    (2, 0, [5, 4]), (1, 4, [5, 4]), (7, 0, [5, 5, 1, 1, 1, 1, 1]), (3, 1, [5, 5, 2, 1, 1, 1, 1, 1]), (3, 0, [5, 5, 3]), (4, 2, [5, 5, 4, 4, 2, 2, 2, 2]), (2, 3, [5, 5, 3]), (0, 4, [4, 4, 4, 1, 1, 1, 1, 1]), 
    (4, 1, [5, 5, 5, 2, 1, 1, 1, 1]), (4, 2, [5, 5, 5, 3, 2, 2, 2, 2]), (6, 2, [5, 5, 5, 4, 4, 3, 2, 2]), (2, 2, [5, 5, 2, 2]), (0, 3, [3, 3, 3, 3, 1, 1, 1, 1]), (2, 4, [5, 5, 4, 4, 2, 2, 2, 2]), (6, 2, [5, 5, 5, 5, 3, 3, 2, 2]), 
    (6, 1, [5, 5, 5, 5, 4, 3, 1, 1]), (1, 1, [5, 1, 1, 1, 1]), (1, 2, [5, 2, 2, 2, 2, 1, 1, 1]), (1, 3, [5, 3, 3, 3, 3, 2, 2, 2]), (2, 4, [5, 5, 4, 4, 4, 3]), (4, 4, [5, 5, 5, 5, 4, 3, 1, 1]), (3, 4, [5, 5, 5, 4, 4, 3, 2, 2]), 
    (2, 1, [5, 5, 1, 1, 1, 1, 1]), (0, 2, [2, 2, 2, 2, 2, 2, 2, 1]), 
  ]),
  ([5, 5, 5, 4, 4, 4, 3, 2], [
    (1, 0, [1]), (7, 1, [2, 2, 2, 2, 2, 2, 2, 1]), (4, 1, [3, 3, 3, 3, 1, 1, 1, 1]), (3, 1, [4, 4, 4, 1, 1, 1, 1, 1]), (0, 1, [1]), (5, 0, [5, 1, 1, 1, 1]), (5, 1, [5, 2, 2, 2, 2, 1, 1, 1]), (5, 2, [5, 3, 3, 3, 3, 2, 2, 2]), 
    (2, 0, [5, 4]), (1, 4, [5, 4]), (7, 0, [5, 5, 1, 1, 1, 1, 1]), (3, 1, [5, 5, 2, 1, 1, 1, 1, 1]), (3, 0, [5, 5, 3]), (4, 2, [5, 5, 4, 4, 2, 2, 2, 2]), (2, 3, [5, 5, 3]), (0, 4, [4, 4, 4, 1, 1, 1, 1, 1]), 
    (4, 1, [5, 5, 5, 2, 1, 1, 1, 1]), (4, 2, [5, 5, 5, 3, 2, 2, 2, 2]), (2, 2, [5, 5, 2, 2]), (0, 3, [3, 3, 3, 3, 1, 1, 1, 1]), (2, 4, [5, 5, 4, 4, 2, 2, 2, 2]), (6, 1, [5, 5, 5, 4, 3, 3, 1, 1]), (1, 1, [5, 1, 1, 1, 1]), 
    (1, 2, [5, 2, 2, 2, 2, 1, 1, 1]), (1, 3, [5, 3, 3, 3, 3, 2, 2, 2]), (6, 2, [5, 5, 5, 4, 4, 3, 2, 2]), (3, 2, [5, 5, 5, 2, 2, 2]), (4, 3, [5, 5, 5, 4, 3, 3, 1, 1]), (5, 3, [5, 5, 5, 4, 4, 3, 2, 2]), (2, 1, [5, 5, 1, 1, 1, 1, 1]), 
    (0, 2, [2, 2, 2, 2, 2, 2, 2, 1]), 
  ]),
  ([5, 5, 5, 5, 5, 4, 1, 1], [
    (1, 0, [1]), (7, 0, [2, 2, 2, 2, 2, 2, 1]), (2, 2, [3, 3, 2, 2, 2, 2, 1, 1]), (3, 1, [4, 4, 4, 1, 1, 1, 1, 1]), (0, 1, [1]), (5, 0, [5, 1, 1, 1, 1]), (5, 1, [5, 2, 2, 2, 2, 1, 1, 1]), (4, 2, [5, 3, 3, 3, 2, 2, 1, 1]), (2, 0, [5, 4]), 
    (1, 4, [5, 4]), (7, 0, [5, 5, 1, 1, 1, 1, 1]), (0, 3, [3, 3, 2, 2, 2, 2, 1, 1]), (3, 0, [5, 5, 3]), (3, 2, [5, 5, 4, 2, 2, 2, 1, 1]), (2, 3, [5, 5, 3]), (0, 4, [4, 4, 4, 1, 1, 1, 1, 1]), (2, 4, [5, 5, 4, 2, 2, 2, 1, 1]), 
    (5, 2, [5, 5, 5, 3, 3, 2, 1, 1]), (4, 3, [5, 5, 5, 4, 3, 3, 1, 1]), (2, 2, [5, 5, 2, 2]), (0, 3, [3, 3, 3, 3, 1, 1, 1, 1]), (1, 3, [5, 3, 3, 3, 2, 2, 1, 1]), (3, 4, [5, 5, 5, 4, 3, 3, 1, 1]), (5, 3, [5, 5, 5, 5, 4, 3, 1, 1]), 
    (1, 1, [5, 1, 1, 1, 1]), (1, 2, [5, 2, 2, 2, 2, 1, 1, 1]), (3, 3, [5, 5, 5, 3, 3, 2, 1, 1]), (4, 4, [5, 5, 5, 5, 4, 3, 1, 1]), (3, 2, [5, 5, 5, 2, 2, 2]), (0, 2, [2, 2, 2, 2, 2, 2, 1]), 
  ]),
  ([5, 5, 5, 5, 3, 3, 2, 2], [
    (1, 0, [1]), (7, 1, [2, 2, 2, 2, 2, 2, 2, 1]), (4, 1, [3, 3, 3, 3, 1, 1, 1, 1]), (3, 1, [4, 4, 4, 1, 1, 1, 1, 1]), (0, 1, [1]), (5, 0, [5, 1, 1, 1, 1]), (5, 1, [5, 2, 2, 2, 2, 1, 1, 1]), (5, 2, [5, 3, 3, 3, 3, 2, 2, 2]), 
    (2, 0, [5, 4]), (1, 4, [5, 4]), (7, 0, [5, 5, 1, 1, 1, 1, 1]), (3, 1, [5, 5, 2, 1, 1, 1, 1, 1]), (3, 0, [5, 5, 3]), (3, 3, [5, 5, 4, 3, 3, 3, 2, 2]), (2, 3, [5, 5, 3]), (0, 4, [4, 4, 4, 1, 1, 1, 1, 1]), 
    (4, 1, [5, 5, 5, 2, 1, 1, 1, 1]), (2, 4, [5, 5, 4, 3, 3, 3, 2, 2]), (6, 1, [5, 5, 5, 4, 3, 3, 1, 1]), (2, 2, [5, 5, 2, 2]), (0, 3, [3, 3, 3, 3, 1, 1, 1, 1]), (2, 4, [5, 5, 4, 4, 2, 2, 2, 2]), (1, 1, [5, 1, 1, 1, 1]), 
    (1, 2, [5, 2, 2, 2, 2, 1, 1, 1]), (1, 3, [5, 3, 3, 3, 3, 2, 2, 2]), (3, 2, [5, 5, 5, 2, 2, 2]), (3, 4, [5, 5, 5, 4, 3, 3, 1, 1]), (2, 1, [5, 5, 1, 1, 1, 1, 1]), (0, 2, [2, 2, 2, 2, 2, 2, 2, 1]), 
  ]),
  ([5, 5, 5, 4, 4, 3, 2, 2], [
    (1, 0, [1]), (7, 1, [2, 2, 2, 2, 2, 2, 2, 1]), (4, 1, [3, 3, 3, 3, 1, 1, 1, 1]), (3, 1, [4, 4, 4, 1, 1, 1, 1, 1]), (0, 1, [1]), (5, 0, [5, 1, 1, 1, 1]), (5, 1, [5, 2, 2, 2, 2, 1, 1, 1]), (5, 2, [5, 3, 3, 3, 3, 2, 2, 2]), 
    (2, 0, [5, 4]), (1, 4, [5, 4]), (7, 0, [5, 5, 1, 1, 1, 1, 1]), (3, 1, [5, 5, 2, 1, 1, 1, 1, 1]), (3, 0, [5, 5, 3]), (3, 3, [5, 5, 4, 3, 3, 3, 2, 2]), (2, 3, [5, 5, 3]), (0, 4, [4, 4, 4, 1, 1, 1, 1, 1]), 
    (4, 1, [5, 5, 5, 2, 1, 1, 1, 1]), (2, 4, [5, 5, 4, 3, 3, 3, 2, 2]), (2, 2, [5, 5, 2, 2]), (0, 3, [3, 3, 3, 3, 1, 1, 1, 1]), (2, 4, [5, 5, 4, 4, 2, 2, 2, 2]), (6, 1, [5, 5, 5, 4, 3, 3, 1, 1]), (1, 1, [5, 1, 1, 1, 1]), 
    (1, 2, [5, 2, 2, 2, 2, 1, 1, 1]), (1, 3, [5, 3, 3, 3, 3, 2, 2, 2]), (2, 4, [5, 5, 4, 4, 4, 3]), (4, 3, [5, 5, 5, 4, 3, 3, 1, 1]), (2, 1, [5, 5, 1, 1, 1, 1, 1]), (0, 2, [2, 2, 2, 2, 2, 2, 2, 1]), 
  ]),
  ([5, 5, 5, 5, 4, 3, 1, 1], [
    (1, 0, [1]), (7, 0, [2, 2, 2, 2, 2, 2, 1]), (2, 2, [3, 3, 2, 2, 2, 2, 1, 1]), (3, 1, [4, 4, 4, 1, 1, 1, 1, 1]), (0, 1, [1]), (5, 0, [5, 1, 1, 1, 1]), (5, 1, [5, 2, 2, 2, 2, 1, 1, 1]), (4, 2, [5, 3, 3, 3, 2, 2, 1, 1]), (2, 0, [5, 4]), 
    (1, 4, [5, 4]), (7, 0, [5, 5, 1, 1, 1, 1, 1]), (0, 3, [3, 3, 2, 2, 2, 2, 1, 1]), (3, 0, [5, 5, 3]), (3, 2, [5, 5, 4, 2, 2, 2, 1, 1]), (2, 3, [5, 5, 3]), (0, 4, [4, 4, 4, 1, 1, 1, 1, 1]), (2, 4, [5, 5, 4, 2, 2, 2, 1, 1]), 
    (5, 2, [5, 5, 5, 3, 3, 2, 1, 1]), (4, 3, [5, 5, 5, 4, 3, 3, 1, 1]), (2, 2, [5, 5, 2, 2]), (0, 3, [3, 3, 3, 3, 1, 1, 1, 1]), (1, 3, [5, 3, 3, 3, 2, 2, 1, 1]), (3, 4, [5, 5, 5, 4, 3, 3, 1, 1]), (1, 1, [5, 1, 1, 1, 1]), 
    (1, 2, [5, 2, 2, 2, 2, 1, 1, 1]), (3, 3, [5, 5, 5, 3, 3, 2, 1, 1]), (2, 4, [5, 5, 4, 4, 4, 3]), (0, 2, [2, 2, 2, 2, 2, 2, 1]), 
  ]),
  ([5, 5, 5, 4, 3, 3, 1, 1], [
    (1, 0, [1]), (7, 0, [2, 2, 2, 2, 2, 2, 1]), (2, 2, [3, 3, 2, 2, 2, 2, 1, 1]), (3, 1, [4, 4, 4, 1, 1, 1, 1, 1]), (0, 1, [1]), (5, 0, [5, 1, 1, 1, 1]), (5, 1, [5, 2, 2, 2, 2, 1, 1, 1]), (4, 2, [5, 3, 3, 3, 2, 2, 1, 1]), (2, 0, [5, 4]), 
    (1, 4, [5, 4]), (7, 0, [5, 5, 1, 1, 1, 1, 1]), (0, 3, [3, 3, 2, 2, 2, 2, 1, 1]), (3, 0, [5, 5, 3]), (3, 2, [5, 5, 4, 2, 2, 2, 1, 1]), (2, 3, [5, 5, 3]), (0, 4, [4, 4, 4, 1, 1, 1, 1, 1]), (2, 4, [5, 5, 4, 2, 2, 2, 1, 1]), 
    (5, 2, [5, 5, 5, 3, 3, 2, 1, 1]), (2, 2, [5, 5, 2, 2]), (0, 3, [3, 3, 3, 3, 1, 1, 1, 1]), (1, 3, [5, 3, 3, 3, 2, 2, 1, 1]), (1, 1, [5, 1, 1, 1, 1]), (1, 2, [5, 2, 2, 2, 2, 1, 1, 1]), (3, 3, [5, 5, 5, 3, 3, 2, 1, 1]), 
    (3, 2, [5, 5, 5, 2, 2, 2]), (0, 2, [2, 2, 2, 2, 2, 2, 1]), 
  ]),
  ([5, 5, 4, 3, 3, 3, 2, 2], [
    (1, 0, [1]), (7, 1, [2, 2, 2, 2, 2, 2, 2, 1]), (4, 1, [3, 3, 3, 3, 1, 1, 1, 1]), (3, 1, [4, 4, 4, 1, 1, 1, 1, 1]), (0, 1, [1]), (5, 0, [5, 1, 1, 1, 1]), (5, 1, [5, 2, 2, 2, 2, 1, 1, 1]), (5, 2, [5, 3, 3, 3, 3, 2, 2, 2]), 
    (2, 0, [5, 4]), (1, 4, [5, 4]), (7, 0, [5, 5, 1, 1, 1, 1, 1]), (3, 1, [5, 5, 2, 1, 1, 1, 1, 1]), (3, 0, [5, 5, 3]), (2, 3, [5, 5, 3]), (0, 4, [4, 4, 4, 1, 1, 1, 1, 1]), (6, 1, [5, 5, 4, 2, 2, 2, 1, 1]), (2, 2, [5, 5, 2, 2]), 
    (0, 3, [3, 3, 3, 3, 1, 1, 1, 1]), (6, 0, [5, 5, 4, 3, 2, 2]), (1, 1, [5, 1, 1, 1, 1]), (1, 2, [5, 2, 2, 2, 2, 1, 1, 1]), (1, 3, [5, 3, 3, 3, 3, 2, 2, 2]), (4, 2, [5, 5, 4, 3, 2, 2]), (3, 2, [5, 5, 4, 2, 2, 2, 1, 1]), 
    (2, 1, [5, 5, 1, 1, 1, 1, 1]), (0, 2, [2, 2, 2, 2, 2, 2, 2, 1]), 
  ]),
  ([5, 5, 5, 3, 2, 2, 2, 2], [
    (1, 0, [1]), (7, 1, [2, 2, 2, 2, 2, 2, 2, 1]), (4, 1, [3, 3, 3, 3, 1, 1, 1, 1]), (3, 1, [4, 4, 4, 1, 1, 1, 1, 1]), (0, 1, [1]), (5, 0, [5, 1, 1, 1, 1]), (5, 1, [5, 2, 2, 2, 2, 1, 1, 1]), (6, 1, [5, 3, 3, 3, 2, 2, 1, 1]), 
    (2, 0, [5, 4]), (1, 4, [5, 4]), (7, 0, [5, 5, 1, 1, 1, 1, 1]), (3, 1, [5, 5, 2, 1, 1, 1, 1, 1]), (3, 0, [5, 5, 3]), (6, 0, [5, 5, 4, 3, 2, 2]), (2, 3, [5, 5, 3]), (0, 4, [4, 4, 4, 1, 1, 1, 1, 1]), (4, 1, [5, 5, 5, 2, 1, 1, 1, 1]), 
    (2, 2, [5, 5, 2, 2]), (0, 3, [3, 3, 3, 3, 1, 1, 1, 1]), (1, 1, [5, 1, 1, 1, 1]), (1, 2, [5, 2, 2, 2, 2, 1, 1, 1]), (2, 4, [5, 5, 4, 3, 2, 2]), (1, 3, [5, 3, 3, 3, 2, 2, 1, 1]), (0, 3, [3, 3, 3, 3, 2, 2, 2]), 
    (0, 2, [2, 2, 2, 2, 2, 2, 2, 1]), 
  ]),
  ([5, 5, 4, 4, 2, 2, 2, 2], [
    (1, 0, [1]), (7, 1, [2, 2, 2, 2, 2, 2, 2, 1]), (4, 1, [3, 3, 3, 3, 1, 1, 1, 1]), (3, 1, [4, 4, 4, 1, 1, 1, 1, 1]), (0, 1, [1]), (5, 0, [5, 1, 1, 1, 1]), (5, 1, [5, 2, 2, 2, 2, 1, 1, 1]), (6, 1, [5, 3, 3, 3, 2, 2, 1, 1]), 
    (2, 0, [5, 4]), (1, 4, [5, 4]), (7, 0, [5, 5, 1, 1, 1, 1, 1]), (3, 1, [5, 5, 2, 1, 1, 1, 1, 1]), (3, 0, [5, 5, 3]), (2, 3, [5, 5, 3]), (0, 4, [4, 4, 4, 1, 1, 1, 1, 1]), (6, 1, [5, 5, 4, 2, 2, 2, 1, 1]), (6, 0, [5, 5, 4, 3, 2, 2]), 
    (2, 2, [5, 5, 2, 2]), (0, 3, [3, 3, 3, 3, 1, 1, 1, 1]), (1, 1, [5, 1, 1, 1, 1]), (1, 2, [5, 2, 2, 2, 2, 1, 1, 1]), (3, 3, [5, 5, 4, 3, 2, 2]), (1, 3, [5, 3, 3, 3, 2, 2, 1, 1]), (0, 3, [3, 3, 3, 3, 2, 2, 2]), 
    (0, 2, [2, 2, 2, 2, 2, 2, 2, 1]), 
  ]),
  ([5, 5, 5, 3, 3, 2, 1, 1], [
    (1, 0, [1]), (7, 0, [2, 2, 2, 2, 2, 2, 1]), (2, 2, [3, 3, 2, 2, 2, 2, 1, 1]), (3, 1, [4, 4, 4, 1, 1, 1, 1, 1]), (0, 1, [1]), (5, 0, [5, 1, 1, 1, 1]), (5, 1, [5, 2, 2, 2, 2, 1, 1, 1]), (4, 2, [5, 3, 3, 3, 2, 2, 1, 1]), (2, 0, [5, 4]), 
    (1, 4, [5, 4]), (7, 0, [5, 5, 1, 1, 1, 1, 1]), (0, 3, [3, 3, 2, 2, 2, 2, 1, 1]), (3, 0, [5, 5, 3]), (3, 2, [5, 5, 4, 2, 2, 2, 1, 1]), (2, 3, [5, 5, 3]), (0, 4, [4, 4, 4, 1, 1, 1, 1, 1]), (2, 4, [5, 5, 4, 2, 2, 2, 1, 1]), 
    (2, 2, [5, 5, 2, 2]), (0, 3, [3, 3, 3, 3, 1, 1, 1, 1]), (1, 3, [5, 3, 3, 3, 2, 2, 1, 1]), (1, 1, [5, 1, 1, 1, 1]), (1, 2, [5, 2, 2, 2, 2, 1, 1, 1]), (3, 2, [5, 5, 5, 2, 2, 2]), (0, 2, [2, 2, 2, 2, 2, 2, 1]), 
  ]),
  ([5, 5, 4, 4, 4, 3], [
    (1, 0, [1]), (5, 1, [2, 2, 2, 2, 2, 1]), (3, 1, [3, 3, 3, 1, 1, 1]), (2, 1, [4, 4, 1, 1, 1, 1]), (0, 1, [1]), (5, 0, [5, 1, 1, 1, 1]), (3, 1, [5, 2, 2, 1, 1, 1]), (2, 1, [5, 3, 1, 1, 1, 1]), (2, 0, [5, 4]), (1, 4, [5, 4]), 
    (0, 4, [4, 4, 1, 1, 1, 1]), (4, 0, [5, 5, 2, 2]), (3, 0, [5, 5, 3]), (2, 3, [5, 5, 3]), (0, 3, [3, 3, 3, 1, 1, 1]), (4, 1, [5, 5, 4, 2, 1, 1]), (4, 2, [5, 5, 4, 3, 2, 2]), (2, 2, [5, 5, 2, 2]), (3, 2, [5, 5, 4, 2, 1, 1]), 
    (3, 3, [5, 5, 4, 3, 2, 2]), (5, 2, [5, 5, 4, 4, 3, 2]), (1, 1, [5, 1, 1, 1, 1]), (0, 2, [2, 2, 2, 2, 2, 1]), (4, 3, [5, 5, 4, 4, 3, 2]), 
  ]),
  ([5, 3, 3, 3, 3, 2, 2, 2], [
    (1, 0, [1]), (7, 1, [2, 2, 2, 2, 2, 2, 2, 1]), (4, 1, [3, 3, 3, 3, 1, 1, 1, 1]), (2, 0, [4, 3]), (0, 1, [1]), (5, 0, [5, 1, 1, 1, 1]), (5, 1, [5, 2, 2, 2, 2, 1, 1, 1]), (0, 4, [4, 3]), (6, 0, [5, 3, 1, 1, 1, 1]), (3, 0, [5, 3, 2]), 
    (2, 2, [5, 3, 2]), (7, 0, [5, 3, 3, 1, 1, 1, 1]), (4, 0, [5, 3, 3, 2]), (3, 2, [5, 3, 3, 2]), (0, 3, [3, 3, 3, 3, 1, 1, 1, 1]), (6, 1, [5, 3, 3, 3, 2, 2, 1, 1]), (1, 1, [5, 1, 1, 1, 1]), (1, 2, [5, 2, 2, 2, 2, 1, 1, 1]), 
    (2, 1, [5, 3, 1, 1, 1, 1]), (4, 2, [5, 3, 3, 3, 2, 2, 1, 1]), (3, 1, [5, 3, 3, 1, 1, 1, 1]), (0, 2, [2, 2, 2, 2, 2, 2, 2, 1]), 
  ]),
  ([5, 5, 4, 4, 3, 2], [
    (1, 0, [1]), (5, 1, [2, 2, 2, 2, 2, 1]), (3, 1, [3, 3, 3, 1, 1, 1]), (2, 1, [4, 4, 1, 1, 1, 1]), (0, 1, [1]), (5, 0, [5, 1, 1, 1, 1]), (3, 1, [5, 2, 2, 1, 1, 1]), (2, 1, [5, 3, 1, 1, 1, 1]), (2, 0, [5, 4]), (1, 4, [5, 4]), 
    (0, 4, [4, 4, 1, 1, 1, 1]), (4, 0, [5, 5, 2, 2]), (3, 0, [5, 5, 3]), (2, 3, [5, 5, 3]), (0, 3, [3, 3, 3, 1, 1, 1]), (4, 1, [5, 5, 4, 2, 1, 1]), (4, 2, [5, 5, 4, 3, 2, 2]), (2, 2, [5, 5, 2, 2]), (3, 2, [5, 5, 4, 2, 1, 1]), 
    (3, 3, [5, 5, 4, 3, 2, 2]), (1, 1, [5, 1, 1, 1, 1]), (0, 2, [2, 2, 2, 2, 2, 1]), 
  ]),
  ([5, 5, 4, 2, 2, 2, 1, 1], [
    (1, 0, [1]), (7, 0, [2, 2, 2, 2, 2, 2, 1]), (2, 2, [3, 3, 2, 2, 2, 2, 1, 1]), (2, 3, [4, 4, 3, 2, 2, 2, 1, 1]), (0, 1, [1]), (5, 0, [5, 1, 1, 1, 1]), (5, 1, [5, 2, 2, 2, 2, 1, 1, 1]), (4, 0, [5, 3, 3, 2]), (2, 0, [5, 4]), 
    (1, 4, [5, 4]), (7, 0, [5, 5, 1, 1, 1, 1, 1]), (0, 3, [3, 3, 2, 2, 2, 2, 1, 1]), (0, 4, [4, 4, 3, 2, 2, 2, 1, 1]), (2, 3, [5, 5, 3]), (0, 4, [4, 4, 4, 1, 1, 1, 1, 1]), (1, 3, [5, 3, 3, 2]), (6, 0, [5, 5, 4, 2, 1, 1]), 
    (0, 3, [3, 3, 3, 2, 2]), (1, 2, [5, 2, 2, 2, 2, 1, 1, 1]), (4, 1, [5, 5, 4, 2, 1, 1]), (0, 2, [2, 2, 2, 2, 2, 2, 1]), 
  ]),
  ([5, 5, 5, 2, 1, 1, 1, 1], [
    (1, 0, [1]), (5, 0, [2, 2, 2, 2, 1]), (7, 0, [3, 3, 3, 2, 1, 1, 1]), (2, 2, [4, 4, 2, 2, 1, 1, 1, 1]), (0, 1, [1]), (5, 0, [5, 1, 1, 1, 1]), (7, 0, [5, 2, 2, 2, 1, 1, 1]), (4, 0, [5, 3, 3, 2]), (2, 0, [5, 4]), (1, 4, [5, 4]), 
    (7, 0, [5, 5, 1, 1, 1, 1, 1]), (0, 4, [4, 4, 2, 2, 1, 1, 1, 1]), (3, 0, [5, 5, 3]), (6, 0, [5, 5, 4, 2, 1, 1]), (2, 3, [5, 5, 3]), (0, 4, [4, 4, 4, 1, 1, 1, 1, 1]), (1, 3, [5, 3, 3, 2]), (0, 2, [2, 2, 2, 2, 1]), 
    (2, 4, [5, 5, 4, 2, 1, 1]), (0, 3, [3, 3, 3, 2, 1, 1, 1]), 
  ]),
  ([5, 5, 5, 2, 2, 2], [
    (1, 0, [1]), (5, 1, [2, 2, 2, 2, 2, 1]), (3, 1, [3, 3, 3, 1, 1, 1]), (2, 1, [4, 4, 1, 1, 1, 1]), (0, 1, [1]), (5, 0, [5, 1, 1, 1, 1]), (3, 1, [5, 2, 2, 1, 1, 1]), (2, 1, [5, 3, 1, 1, 1, 1]), (2, 0, [5, 4]), (1, 4, [5, 4]), 
    (0, 4, [4, 4, 1, 1, 1, 1]), (4, 0, [5, 5, 2, 2]), (3, 0, [5, 5, 3]), (4, 1, [5, 5, 4, 2, 1, 1]), (2, 3, [5, 5, 3]), (0, 3, [3, 3, 3, 1, 1, 1]), (1, 3, [5, 3, 3, 2]), (2, 4, [5, 5, 4, 2, 1, 1]), (0, 3, [3, 3, 3, 2, 2]), 
    (0, 2, [2, 2, 2, 2, 2, 1]), 
  ]),
  ([5, 5, 4, 3, 2, 2], [
    (1, 0, [1]), (5, 1, [2, 2, 2, 2, 2, 1]), (3, 1, [3, 3, 3, 1, 1, 1]), (2, 1, [4, 4, 1, 1, 1, 1]), (0, 1, [1]), (5, 0, [5, 1, 1, 1, 1]), (3, 1, [5, 2, 2, 1, 1, 1]), (2, 1, [5, 3, 1, 1, 1, 1]), (2, 0, [5, 4]), (1, 4, [5, 4]), 
    (0, 4, [4, 4, 1, 1, 1, 1]), (4, 0, [5, 5, 2, 2]), (3, 0, [5, 5, 3]), (2, 3, [5, 5, 3]), (0, 3, [3, 3, 3, 1, 1, 1]), (4, 1, [5, 5, 4, 2, 1, 1]), (2, 2, [5, 5, 2, 2]), (3, 2, [5, 5, 4, 2, 1, 1]), (1, 1, [5, 1, 1, 1, 1]), 
    (0, 2, [2, 2, 2, 2, 2, 1]), 
  ]),
  ([5, 3, 3, 3, 2, 2, 1, 1], [
    (1, 0, [1]), (7, 0, [2, 2, 2, 2, 2, 2, 1]), (2, 2, [3, 3, 2, 2, 2, 2, 1, 1]), (2, 0, [4, 3]), (0, 1, [1]), (5, 0, [5, 1, 1, 1, 1]), (5, 1, [5, 2, 2, 2, 2, 1, 1, 1]), (0, 4, [4, 3]), (6, 0, [5, 3, 1, 1, 1, 1]), 
    (0, 3, [3, 3, 2, 2, 2, 2, 1, 1]), (2, 2, [5, 3, 2]), (7, 0, [5, 3, 3, 1, 1, 1, 1]), (4, 0, [5, 3, 3, 2]), (3, 2, [5, 3, 3, 2]), (0, 3, [3, 3, 3, 3, 1, 1, 1, 1]), (1, 1, [5, 1, 1, 1, 1]), (1, 2, [5, 2, 2, 2, 2, 1, 1, 1]), 
    (2, 1, [5, 3, 1, 1, 1, 1]), (0, 2, [2, 2, 2, 2, 2, 2, 1]), 
  ]),
  ([4, 4, 3, 2, 2, 2, 1, 1], [
    (1, 0, [1]), (7, 0, [2, 2, 2, 2, 2, 2, 1]), (2, 2, [3, 3, 2, 2, 2, 2, 1, 1]), (0, 1, [1]), (4, 0, [4, 1, 1, 1]), (3, 0, [4, 2, 2]), (2, 0, [4, 3]), (1, 3, [4, 3]), (6, 0, [4, 4, 1, 1, 1, 1]), (0, 3, [3, 3, 2, 2, 2, 2, 1, 1]), 
    (1, 2, [4, 2, 2]), (5, 0, [4, 4, 3, 1, 1]), (1, 1, [4, 1, 1, 1]), (2, 2, [4, 4, 2, 2, 1, 1, 1, 1]), (0, 3, [3, 3, 3, 2, 2]), (7, 0, [4, 4, 3, 2, 2, 1, 1]), (2, 1, [4, 4, 1, 1, 1, 1]), (0, 2, [2, 2, 2, 2, 2, 2, 1]), 
  ]),
  ([3, 3, 3, 3, 2, 2, 2], [
    (1, 0, [1]), (6, 1, [2, 2, 2, 2, 2, 2, 1]), (0, 1, [1]), (3, 0, [3, 1, 1]), (2, 0, [3, 2]), (1, 2, [3, 2]), (4, 0, [3, 3, 1, 1]), (5, 1, [3, 3, 2, 2, 2, 1, 1]), (1, 1, [3, 1, 1]), (6, 0, [3, 3, 3, 1, 1, 1]), 
    (4, 1, [3, 3, 3, 2, 1, 1, 1]), (2, 1, [3, 3, 1, 1]), (3, 2, [3, 3, 3, 2, 1, 1, 1]), (3, 2, [3, 3, 3, 2, 2]), (2, 2, [3, 3, 2, 2, 2, 1, 1]), (3, 1, [3, 3, 3, 1, 1, 1]), (0, 2, [2, 2, 2, 2, 2, 2, 1]), 
  ]),
  ([5, 5, 4, 2, 1, 1], [
    (1, 0, [1]), (5, 0, [2, 2, 2, 2, 1]), (2, 2, [3, 3, 2, 2, 1, 1]), (2, 1, [4, 4, 1, 1, 1, 1]), (0, 1, [1]), (5, 0, [5, 1, 1, 1, 1]), (3, 1, [5, 2, 2, 1, 1, 1]), (2, 1, [5, 3, 1, 1, 1, 1]), (2, 0, [5, 4]), (1, 4, [5, 4]), 
    (0, 4, [4, 4, 1, 1, 1, 1]), (0, 3, [3, 3, 2, 2, 1, 1]), (3, 0, [5, 5, 3]), (2, 3, [5, 5, 3]), (0, 3, [3, 3, 3, 1, 1, 1]), (1, 3, [5, 3, 3, 2]), (0, 2, [2, 2, 2, 2, 1]), 
  ]),
  ([5, 5, 2, 1, 1, 1, 1, 1], [
    (1, 0, [1]), (4, 0, [2, 2, 2, 1]), (5, 0, [3, 3, 2, 1, 1]), (7, 0, [4, 4, 2, 1, 1, 1, 1]), (0, 1, [1]), (5, 0, [5, 1, 1, 1, 1]), (6, 0, [5, 2, 2, 1, 1, 1]), (3, 0, [5, 3, 2]), (2, 0, [5, 4]), (1, 4, [5, 4]), 
    (7, 0, [5, 5, 1, 1, 1, 1, 1]), (1, 3, [5, 3, 2]), (0, 2, [2, 2, 2, 1]), (0, 3, [3, 3, 2, 1, 1]), (1, 2, [5, 2, 2, 1, 1, 1]), (0, 4, [4, 4, 2, 1, 1, 1, 1]), 
  ]),
  ([4, 4, 4, 1, 1, 1, 1, 1], [
    (1, 0, [1]), (4, 0, [2, 2, 2, 1]), (6, 0, [3, 3, 3, 1, 1, 1]), (0, 1, [1]), (4, 0, [4, 1, 1, 1]), (3, 0, [4, 2, 2]), (2, 0, [4, 3]), (1, 3, [4, 3]), (6, 0, [4, 4, 1, 1, 1, 1]), (7, 0, [4, 4, 2, 1, 1, 1, 1]), (5, 0, [4, 4, 3, 1, 1]), 
    (1, 2, [4, 2, 2]), (0, 2, [2, 2, 2, 1]), (2, 3, [4, 4, 3, 1, 1]), (0, 3, [3, 3, 3, 1, 1, 1]), (2, 2, [4, 4, 2, 1, 1, 1, 1]), 
  ]),
  ([4, 4, 3, 2, 2, 1, 1], [
    (1, 0, [1]), (6, 0, [2, 2, 2, 2, 2, 1]), (2, 2, [3, 3, 2, 2, 2, 1, 1]), (0, 1, [1]), (4, 0, [4, 1, 1, 1]), (3, 0, [4, 2, 2]), (2, 0, [4, 3]), (1, 3, [4, 3]), (6, 0, [4, 4, 1, 1, 1, 1]), (0, 3, [3, 3, 2, 2, 2, 1, 1]), (1, 2, [4, 2, 2]), 
    (2, 2, [4, 4, 2, 1, 1, 1, 1]), (1, 1, [4, 1, 1, 1]), (0, 3, [3, 3, 3, 2, 1, 1, 1]), (0, 3, [3, 3, 3, 2, 2]), (0, 2, [2, 2, 2, 2, 2, 1]), 
  ]),
  ([8, 4, 2, 1, 1, 1], [
    (1, 0, [1]), (4, 0, [2, 2, 2, 1]), (5, 0, [3, 3, 2, 1, 1]), (2, 1, [4, 4, 1, 1, 1, 1]), (1, 2, [5, 2, 2, 1, 1, 1]), (1, 1, [6, 1, 1, 1, 1, 1]), (1, 3, [7, 3, 2, 1, 1, 1]), (0, 1, [1]), (0, 6, [6, 1, 1, 1, 1, 1]), 
    (0, 5, [5, 2, 2, 1, 1, 1]), (0, 7, [7, 3, 2, 1, 1, 1]), (0, 5, [5, 4]), (0, 4, [4, 4, 1, 1, 1, 1]), (0, 6, [6, 4, 2]), (0, 2, [2, 2, 2, 1]), (0, 3, [3, 3, 2, 1, 1]), 
  ]),
  ([5, 2, 2, 2, 2, 1, 1, 1], [
    (1, 0, [1]), (6, 0, [2, 2, 2, 2, 2, 1]), (2, 0, [3, 2]), (3, 0, [4, 2, 2]), (0, 1, [1]), (5, 0, [5, 1, 1, 1, 1]), (0, 3, [3, 2]), (4, 0, [5, 2, 1, 1]), (0, 4, [4, 2, 2]), (6, 0, [5, 2, 2, 1, 1, 1]), (2, 1, [5, 2, 1, 1]), 
    (7, 0, [5, 2, 2, 2, 1, 1, 1]), (1, 1, [5, 1, 1, 1, 1]), (0, 2, [2, 2, 2, 2, 2, 1]), (4, 1, [5, 2, 2, 2, 1, 1, 1]), 
  ]),
  ([4, 4, 2, 2, 1, 1, 1, 1], [
    (1, 0, [1]), (5, 0, [2, 2, 2, 2, 1]), (6, 0, [3, 3, 2, 2, 1, 1]), (0, 1, [1]), (4, 0, [4, 1, 1, 1]), (3, 0, [4, 2, 2]), (2, 0, [4, 3]), (1, 3, [4, 3]), (6, 0, [4, 4, 1, 1, 1, 1]), (1, 2, [4, 2, 2]), (7, 0, [4, 4, 2, 1, 1, 1, 1]), 
    (1, 1, [4, 1, 1, 1]), (0, 2, [2, 2, 2, 2, 1]), (0, 3, [3, 3, 2, 2, 1, 1]), (3, 1, [4, 4, 2, 1, 1, 1, 1]), 
  ]),
  ([3, 3, 3, 3, 1, 1, 1, 1], [
    (1, 0, [1]), (5, 0, [2, 2, 2, 2, 1]), (0, 1, [1]), (3, 0, [3, 1, 1]), (2, 0, [3, 2]), (1, 2, [3, 2]), (4, 0, [3, 3, 1, 1]), (6, 0, [3, 3, 2, 2, 1, 1]), (1, 1, [3, 1, 1]), (6, 0, [3, 3, 3, 1, 1, 1]), (7, 0, [3, 3, 3, 2, 1, 1, 1]), 
    (2, 1, [3, 3, 1, 1]), (0, 2, [2, 2, 2, 2, 1]), (2, 2, [3, 3, 2, 2, 1, 1]), (3, 2, [3, 3, 3, 2, 1, 1, 1]), 
  ]),
  ([3, 3, 2, 2, 2, 2, 1, 1], [
    (1, 0, [1]), (7, 0, [2, 2, 2, 2, 2, 2, 1]), (0, 1, [1]), (3, 0, [3, 1, 1]), (2, 0, [3, 2]), (1, 2, [3, 2]), (4, 0, [3, 3, 1, 1]), (1, 1, [3, 1, 1]), (5, 0, [3, 3, 2, 1, 1]), (2, 1, [3, 3, 1, 1]), (6, 0, [3, 3, 2, 2, 1, 1]), 
    (3, 1, [3, 3, 2, 1, 1]), (7, 0, [3, 3, 2, 2, 2, 1, 1]), (4, 1, [3, 3, 2, 2, 1, 1]), (0, 2, [2, 2, 2, 2, 2, 2, 1]), 
  ]),
  ([2, 2, 2, 2, 2, 2, 2, 1], [
    (1, 0, [1]), (0, 1, [1]), (2, 0, [2, 1]), (1, 1, [2, 1]), (3, 0, [2, 2, 1]), (2, 1, [2, 2, 1]), (4, 0, [2, 2, 2, 1]), (3, 1, [2, 2, 2, 1]), (5, 0, [2, 2, 2, 2, 1]), (4, 1, [2, 2, 2, 2, 1]), (6, 0, [2, 2, 2, 2, 2, 1]), 
    (5, 1, [2, 2, 2, 2, 2, 1]), (7, 0, [2, 2, 2, 2, 2, 2, 1]), (6, 1, [2, 2, 2, 2, 2, 2, 1]), 
  ]),
  ([5, 5, 1, 1, 1, 1, 1], [
    (1, 0, [1]), (3, 0, [2, 2, 1]), (4, 0, [3, 3, 1, 1]), (6, 0, [4, 4, 1, 1, 1, 1]), (0, 1, [1]), (5, 0, [5, 1, 1, 1, 1]), (4, 0, [5, 2, 1, 1]), (6, 0, [5, 3, 1, 1, 1, 1]), (2, 0, [5, 4]), (1, 4, [5, 4]), (0, 2, [2, 2, 1]), 
    (0, 3, [3, 3, 1, 1]), (1, 1, [5, 1, 1, 1, 1]), (0, 4, [4, 4, 1, 1, 1, 1]), 
  ]),
  ([5, 3, 3, 1, 1, 1, 1], [
    (1, 0, [1]), (4, 0, [2, 2, 2, 1]), (6, 0, [3, 3, 3, 1, 1, 1]), (2, 0, [4, 3]), (0, 1, [1]), (5, 0, [5, 1, 1, 1, 1]), (6, 0, [5, 2, 2, 1, 1, 1]), (0, 4, [4, 3]), (6, 0, [5, 3, 1, 1, 1, 1]), (3, 0, [5, 3, 2]), (2, 2, [5, 3, 2]), 
    (0, 2, [2, 2, 2, 1]), (1, 1, [5, 1, 1, 1, 1]), (0, 3, [3, 3, 3, 1, 1, 1]), 
  ]),
  ([7, 3, 2, 1, 1, 1], [
    (1, 0, [1]), (4, 0, [2, 2, 2, 1]), (5, 0, [3, 3, 2, 1, 1]), (2, 0, [4, 3]), (1, 2, [5, 2, 2, 1, 1, 1]), (1, 1, [6, 1, 1, 1, 1, 1]), (0, 1, [1]), (0, 6, [6, 1, 1, 1, 1, 1]), (0, 5, [5, 2, 2, 1, 1, 1]), (0, 4, [4, 3]), 
    (0, 5, [5, 3, 1, 1, 1, 1]), (0, 5, [5, 3, 2]), (0, 2, [2, 2, 2, 1]), (0, 3, [3, 3, 2, 1, 1]), 
  ]),
  ([5, 2, 2, 2, 1, 1, 1], [
    (1, 0, [1]), (5, 0, [2, 2, 2, 2, 1]), (2, 0, [3, 2]), (3, 0, [4, 2, 2]), (0, 1, [1]), (5, 0, [5, 1, 1, 1, 1]), (0, 3, [3, 2]), (4, 0, [5, 2, 1, 1]), (0, 4, [4, 2, 2]), (6, 0, [5, 2, 2, 1, 1, 1]), (2, 1, [5, 2, 1, 1]), 
    (0, 2, [2, 2, 2, 2, 1]), (3, 1, [5, 2, 2, 1, 1, 1]), 
  ]),
  ([4, 4, 2, 1, 1, 1, 1], [
    (1, 0, [1]), (4, 0, [2, 2, 2, 1]), (5, 0, [3, 3, 2, 1, 1]), (0, 1, [1]), (4, 0, [4, 1, 1, 1]), (3, 0, [4, 2, 2]), (2, 0, [4, 3]), (1, 3, [4, 3]), (6, 0, [4, 4, 1, 1, 1, 1]), (1, 2, [4, 2, 2]), (0, 2, [2, 2, 2, 1]), 
    (0, 3, [3, 3, 2, 1, 1]), (2, 1, [4, 4, 1, 1, 1, 1]), 
  ]),
  ([3, 3, 3, 2, 1, 1, 1], [
    (1, 0, [1]), (5, 0, [2, 2, 2, 2, 1]), (0, 1, [1]), (3, 0, [3, 1, 1]), (2, 0, [3, 2]), (1, 2, [3, 2]), (4, 0, [3, 3, 1, 1]), (6, 0, [3, 3, 2, 2, 1, 1]), (1, 1, [3, 1, 1]), (6, 0, [3, 3, 3, 1, 1, 1]), (2, 1, [3, 3, 1, 1]), 
    (0, 2, [2, 2, 2, 2, 1]), (2, 2, [3, 3, 2, 2, 1, 1]), 
  ]),
  ([3, 3, 2, 2, 2, 1, 1], [
    (1, 0, [1]), (6, 0, [2, 2, 2, 2, 2, 1]), (0, 1, [1]), (3, 0, [3, 1, 1]), (2, 0, [3, 2]), (1, 2, [3, 2]), (4, 0, [3, 3, 1, 1]), (1, 1, [3, 1, 1]), (5, 0, [3, 3, 2, 1, 1]), (2, 1, [3, 3, 1, 1]), (6, 0, [3, 3, 2, 2, 1, 1]), 
    (3, 1, [3, 3, 2, 1, 1]), (0, 2, [2, 2, 2, 2, 2, 1]), 
  ]),
  ([5, 5, 2, 2], [
    (1, 0, [1]), (3, 1, [2, 2, 2, 1]), (2, 1, [3, 3, 1, 1]), (1, 1, [4, 1, 1, 1]), (0, 1, [1]), (0, 4, [4, 1, 1, 1]), (2, 1, [5, 2, 1, 1]), (3, 0, [5, 3, 2]), (2, 0, [5, 4]), (1, 4, [5, 4]), (0, 3, [3, 3, 1, 1]), (1, 3, [5, 3, 2]), 
    (0, 2, [2, 2, 2, 1]), 
  ]),
  ([2, 2, 2, 2, 2, 2, 1], [
    (1, 0, [1]), (0, 1, [1]), (2, 0, [2, 1]), (1, 1, [2, 1]), (3, 0, [2, 2, 1]), (2, 1, [2, 2, 1]), (4, 0, [2, 2, 2, 1]), (3, 1, [2, 2, 2, 1]), (5, 0, [2, 2, 2, 2, 1]), (4, 1, [2, 2, 2, 2, 1]), (6, 0, [2, 2, 2, 2, 2, 1]), 
    (5, 1, [2, 2, 2, 2, 2, 1]), 
  ]),
  ([4, 4, 3, 1, 1], [
    (1, 0, [1]), (4, 0, [2, 2, 2, 1]), (2, 2, [3, 3, 2, 1, 1]), (0, 1, [1]), (4, 0, [4, 1, 1, 1]), (2, 1, [4, 2, 1, 1, 1]), (2, 0, [4, 3]), (1, 3, [4, 3]), (1, 2, [4, 2, 1, 1, 1]), (0, 3, [3, 3, 2, 1, 1]), (1, 2, [4, 2, 2]), 
    (0, 2, [2, 2, 2, 1]), 
  ]),
  ([3, 3, 3, 2, 2], [
    (1, 0, [1]), (4, 1, [2, 2, 2, 2, 1]), (0, 1, [1]), (3, 0, [3, 1, 1]), (2, 0, [3, 2]), (1, 2, [3, 2]), (4, 0, [3, 3, 1, 1]), (3, 1, [3, 3, 2, 1, 1]), (1, 1, [3, 1, 1]), (2, 2, [3, 3, 2, 1, 1]), (2, 1, [3, 3, 1, 1]), 
    (0, 2, [2, 2, 2, 2, 1]), 
  ]),
  ([5, 3, 3, 2], [
    (1, 0, [1]), (3, 1, [2, 2, 2, 1]), (2, 1, [3, 3, 1, 1]), (1, 1, [4, 1, 1, 1]), (0, 1, [1]), (0, 4, [4, 1, 1, 1]), (2, 1, [5, 2, 1, 1]), (0, 4, [4, 3]), (0, 3, [3, 3, 1, 1]), (3, 0, [5, 3, 2]), (2, 2, [5, 3, 2]), (0, 2, [2, 2, 2, 1]), 
  ]),
  ([5, 5, 3], [
    (1, 0, [1]), (2, 1, [2, 2, 1]), (1, 1, [3, 1, 1]), (1, 2, [4, 2, 2]), (0, 1, [1]), (0, 3, [3, 1, 1]), (0, 4, [4, 2, 2]), (2, 2, [5, 3, 2]), (2, 0, [5, 4]), (1, 4, [5, 4]), (0, 2, [2, 2, 1]), (1, 3, [5, 3, 2]), 
  ]),
  ([5, 3, 1, 1, 1, 1], [
    (1, 0, [1]), (3, 0, [2, 2, 1]), (4, 0, [3, 3, 1, 1]), (2, 0, [4, 3]), (0, 1, [1]), (5, 0, [5, 1, 1, 1, 1]), (4, 0, [5, 2, 1, 1]), (0, 4, [4, 3]), (0, 2, [2, 2, 1]), (0, 3, [3, 3, 1, 1]), (1, 1, [5, 1, 1, 1, 1]), 
  ]),
  ([5, 2, 2, 1, 1, 1], [
    (1, 0, [1]), (4, 0, [2, 2, 2, 1]), (2, 0, [3, 2]), (3, 0, [4, 2, 2]), (0, 1, [1]), (5, 0, [5, 1, 1, 1, 1]), (0, 3, [3, 2]), (4, 0, [5, 2, 1, 1]), (0, 4, [4, 2, 2]), (0, 2, [2, 2, 2, 1]), (1, 1, [5, 1, 1, 1, 1]), 
  ]),
  ([4, 4, 1, 1, 1, 1], [
    (1, 0, [1]), (3, 0, [2, 2, 1]), (4, 0, [3, 3, 1, 1]), (0, 1, [1]), (4, 0, [4, 1, 1, 1]), (5, 0, [4, 2, 1, 1, 1]), (2, 0, [4, 3]), (1, 3, [4, 3]), (0, 2, [2, 2, 1]), (0, 3, [3, 3, 1, 1]), (1, 2, [4, 2, 1, 1, 1]), 
  ]),
  ([3, 3, 3, 1, 1, 1], [
    (1, 0, [1]), (4, 0, [2, 2, 2, 1]), (0, 1, [1]), (3, 0, [3, 1, 1]), (2, 0, [3, 2]), (1, 2, [3, 2]), (4, 0, [3, 3, 1, 1]), (5, 0, [3, 3, 2, 1, 1]), (1, 1, [3, 1, 1]), (0, 2, [2, 2, 2, 1]), (2, 2, [3, 3, 2, 1, 1]), 
  ]),
  ([3, 3, 2, 2, 1, 1], [
    (1, 0, [1]), (5, 0, [2, 2, 2, 2, 1]), (0, 1, [1]), (3, 0, [3, 1, 1]), (2, 0, [3, 2]), (1, 2, [3, 2]), (4, 0, [3, 3, 1, 1]), (1, 1, [3, 1, 1]), (5, 0, [3, 3, 2, 1, 1]), (2, 1, [3, 3, 1, 1]), (0, 2, [2, 2, 2, 2, 1]), 
  ]),
  ([6, 4, 2], [
    (1, 0, [1]), (2, 1, [2, 2, 1]), (1, 1, [3, 1, 1]), (1, 2, [4, 2, 2]), (1, 3, [5, 3, 2]), (0, 1, [1]), (0, 3, [3, 1, 1]), (0, 4, [4, 2, 2]), (0, 5, [5, 3, 2]), (0, 5, [5, 4]), (0, 2, [2, 2, 1]), 
  ]),
  ([6, 1, 1, 1, 1, 1], [
    (1, 0, [1]), (2, 0, [2, 1]), (3, 0, [3, 1, 1]), (4, 0, [4, 1, 1, 1]), (5, 0, [5, 1, 1, 1, 1]), (0, 1, [1]), (0, 2, [2, 1]), (0, 3, [3, 1, 1]), (0, 4, [4, 1, 1, 1]), (0, 5, [5, 1, 1, 1, 1]), 
  ]),
  ([2, 2, 2, 2, 2, 1], [
    (1, 0, [1]), (0, 1, [1]), (2, 0, [2, 1]), (1, 1, [2, 1]), (3, 0, [2, 2, 1]), (2, 1, [2, 2, 1]), (4, 0, [2, 2, 2, 1]), (3, 1, [2, 2, 2, 1]), (5, 0, [2, 2, 2, 2, 1]), (4, 1, [2, 2, 2, 2, 1]), 
  ]),
  ([3, 3, 2, 1, 1], [
    (1, 0, [1]), (4, 0, [2, 2, 2, 1]), (0, 1, [1]), (3, 0, [3, 1, 1]), (2, 0, [3, 2]), (1, 2, [3, 2]), (4, 0, [3, 3, 1, 1]), (1, 1, [3, 1, 1]), (0, 2, [2, 2, 2, 1]), 
  ]),
  ([5, 3, 2], [
    (1, 0, [1]), (2, 1, [2, 2, 1]), (1, 1, [3, 1, 1]), (1, 2, [4, 2, 2]), (0, 1, [1]), (0, 3, [3, 1, 1]), (0, 4, [4, 2, 2]), (0, 4, [4, 3]), (0, 2, [2, 2, 1]), 
  ]),
  ([5, 1, 1, 1, 1], [
    (1, 0, [1]), (2, 0, [2, 1]), (3, 0, [3, 1, 1]), (4, 0, [4, 1, 1, 1]), (0, 1, [1]), (0, 2, [2, 1]), (0, 3, [3, 1, 1]), (0, 4, [4, 1, 1, 1]), 
  ]),
  ([4, 2, 1, 1, 1], [
    (1, 0, [1]), (3, 0, [2, 2, 1]), (2, 0, [3, 2]), (0, 1, [1]), (4, 0, [4, 1, 1, 1]), (0, 3, [3, 2]), (0, 2, [2, 2, 1]), (1, 1, [4, 1, 1, 1]), 
  ]),
  ([2, 2, 2, 2, 1], [
    (1, 0, [1]), (0, 1, [1]), (2, 0, [2, 1]), (1, 1, [2, 1]), (3, 0, [2, 2, 1]), (2, 1, [2, 2, 1]), (4, 0, [2, 2, 2, 1]), (3, 1, [2, 2, 2, 1]), 
  ]),
  ([5, 2, 1, 1], [
    (1, 0, [1]), (3, 0, [2, 2, 1]), (2, 0, [3, 2]), (1, 1, [4, 1, 1, 1]), (0, 1, [1]), (0, 4, [4, 1, 1, 1]), (0, 3, [3, 2]), (0, 2, [2, 2, 1]), 
  ]),
  ([5, 4], [
    (1, 0, [1]), (1, 1, [2, 1]), (1, 2, [3, 2]), (1, 3, [4, 3]), (0, 1, [1]), (0, 2, [2, 1]), (0, 3, [3, 2]), (0, 4, [4, 3]), 
  ]),
  ([3, 3, 1, 1], [
    (1, 0, [1]), (3, 0, [2, 2, 1]), (0, 1, [1]), (3, 0, [3, 1, 1]), (2, 0, [3, 2]), (1, 2, [3, 2]), (0, 2, [2, 2, 1]), 
  ]),
  ([4, 2, 2], [
    (1, 0, [1]), (2, 1, [2, 2, 1]), (1, 1, [3, 1, 1]), (0, 1, [1]), (0, 3, [3, 1, 1]), (0, 3, [3, 2]), (0, 2, [2, 2, 1]), 
  ]),
  ([4, 1, 1, 1], [
    (1, 0, [1]), (2, 0, [2, 1]), (3, 0, [3, 1, 1]), (0, 1, [1]), (0, 2, [2, 1]), (0, 3, [3, 1, 1]), 
  ]),
  ([2, 2, 2, 1], [
    (1, 0, [1]), (0, 1, [1]), (2, 0, [2, 1]), (1, 1, [2, 1]), (3, 0, [2, 2, 1]), (2, 1, [2, 2, 1]), 
  ]),
  ([4, 3], [
    (1, 0, [1]), (1, 1, [2, 1]), (1, 2, [3, 2]), (0, 1, [1]), (0, 2, [2, 1]), (0, 3, [3, 2]), 
  ]),
  ([3, 1, 1], [
    (1, 0, [1]), (2, 0, [2, 1]), (0, 1, [1]), (0, 2, [2, 1]), 
  ]),
  ([2, 2, 1], [
    (1, 0, [1]), (0, 1, [1]), (2, 0, [2, 1]), (1, 1, [2, 1]), 
  ]),
  ([3, 2], [
    (1, 0, [1]), (1, 1, [2, 1]), (0, 1, [1]), (0, 2, [2, 1]), 
  ]),
  ([2, 1], [
    (1, 0, [1]), (0, 1, [1]), 
  ]),
  ([1], [
  ]),
]

def certS : List Board := certData.map (fun x => x.1)

def checkOne (S : List Board) (p : Board) (entries : List (Nat × Nat × Board)) : Bool :=
  let opts := options p
  opts.length == entries.length &&
  (List.zip opts entries).all (fun (q, e) =>
    match e with
    | (i, c, r) => (move q i c == some r) && S.contains r)

def certOk : Bool := certData.all (fun (p, entries) => checkOne certS p entries)

set_option maxHeartbeats 1500000 in
lemma certOk_true : certOk = true := by
  decide






-- Statistics from Bradford et al. (JAIR 2020)

lemma mem_zip_of_mem_left {α β : Type*} {l1 : List α} {l2 : List β} {a : α}
    (hlen : l1.length = l2.length) (ha : a ∈ l1) :
    ∃ b ∈ l2, (a, b) ∈ List.zip l1 l2 := by
  induction l1 generalizing l2 with
  | nil => simp at ha
  | cons x xs ih =>
      cases l2 with
      | nil => simp at hlen
      | cons y ys =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          rcases List.mem_cons.mp ha with rfl | hxs
          · exact ⟨y, by simp, by simp⟩
          · obtain ⟨b, hb, hzip⟩ := ih hlen hxs
            exact ⟨b, by simp [hb], by simp [hzip]⟩

lemma mem_right_of_mem_zip {α β : Type*} {l1 : List α} {l2 : List β} {a : α} {b : β}
    (h : (a, b) ∈ List.zip l1 l2) : b ∈ l2 := by
  induction l1 generalizing l2 with
  | nil => simp at h
  | cons x xs ih =>
      cases l2 with
      | nil => simp at h
      | cons y ys =>
          simp only [List.zip_cons_cons, List.mem_cons] at h
          rcases h with h | h
          · have hxy : a = x ∧ b = y := by simpa using h
            rw [hxy.2]; simp
          · exact List.mem_cons_of_mem y (ih h)

lemma checkOne_spec {S : List Board} {p : Board} {entries : List (Nat × Nat × Board)}
    (h : checkOne S p entries = true) :
    ∀ q ∈ options p, ∃ r ∈ S, r ∈ options q := by
  unfold checkOne at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hlenBool, hzipAll⟩ := h
  have hlen : (options p).length = entries.length := by
    have := hlenBool
    simpa using this
  intro q hq
  obtain ⟨e, he, hzip⟩ := mem_zip_of_mem_left hlen hq
  have hpred := List.all_eq_true.mp hzipAll (q, e) hzip
  obtain ⟨i, c, r⟩ := e
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hpred
  obtain ⟨hmove, hrS⟩ := hpred
  exact ⟨r, hrS, move_mem_options hmove⟩

lemma certS_spec : ∀ q ∈ certS, ∀ r : Board, r ∈ options q → ∃ s ∈ certS, s ∈ options r := by
  have hok := certOk_true
  unfold certOk at hok
  simp only [List.all_eq_true] at hok
  intro q hq r hr
  rw [certS] at hq
  rw [List.mem_map] at hq
  obtain ⟨⟨p, entries⟩, hpdata, hpq⟩ := hq
  subst hpq
  have hcheck : checkOne certS p entries = true := hok (p, entries) hpdata
  exact checkOne_spec hcheck r hr

lemma isP_of_certS {p : Board} (hp : p ∈ certS) : IsP p := by
  have H : ∀ n (p : Board), size p = n → p ∈ certS → IsP p := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro p hn hpS
      rw [isP_iff]
      intro q hq hqP
      obtain ⟨r, hrS, hrq⟩ := certS_spec p hpS q hq
      have hqr : size r < size q := move_mem_options_sum_lt q r hrq
      have hpq : size q < size p := move_mem_options_sum_lt p q hq
      have hrP : IsP r := ih (size r) (by omega) r rfl hrS
      exact (isP_iff q).mp hqP r hrq hrP
  exact H (size p) p rfl hp

-- The four finite counterexamples are P-positions.
theorem isP_5_3_3_2 : IsP [5, 3, 3, 2] := by
  apply isP_of_certS; decide

theorem isP_4_2_1_1_1 : IsP [4, 2, 1, 1, 1] := by
  apply isP_of_certS; decide

theorem isP_8_4_2_1_1_1 : IsP [8, 4, 2, 1, 1, 1] := by
  apply isP_of_certS; decide

theorem isP_5_5_5_5_5_5_4_4 : IsP [5, 5, 5, 5, 5, 5, 4, 4] := by
  apply isP_of_certS; decide

-- (101,100) is P by the general two-row theorem (isP_two_row 100).
theorem isP_101_100 : IsP [101, 100] := by
  have := isP_two_row 100 (by norm_num)
  norm_num at this ⊢
  exact this

-- Disproofs of the six published conjectures
theorem conj24_false :
    ¬ (Nstat [5, 3, 3, 2] ≤ 2 * Cstat [5, 3, 3, 2] + 2 * sqstat [5, 3, 3, 2]) := by
  simp [Nstat, Cstat, sqstat, Rstat]

theorem conj87_false :
    ¬ ((Nstat [5, 3, 3, 2] : ℚ) / (Cstat [5, 3, 3, 2] : ℚ) ≤
        (2 * sqstat [5, 3, 3, 2] : ℚ) / (Cstat [5, 3, 3, 2] : ℚ) + 2) := by
  simp [Nstat, Cstat, sqstat, Rstat]
  norm_num

theorem conj33_false :
    ¬ ((Drstat [101, 100] : ℝ) ≥ Real.log (Cstat [101, 100]) / Real.log 10) := by
  simp [Drstat, Cstat]
  have h10 : (0 : ℝ) < Real.log 10 := Real.log_pos (by norm_num)
  rw [lt_div_iff₀ h10]
  have hlog : Real.log ((10 : ℝ) ^ 2) < Real.log 101 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at hlog
  norm_num at hlog ⊢
  exact hlog

theorem conj36_false :
    ¬ ((Drstat [4, 2, 1, 1, 1] : ℚ) ≤
        (Nstat [4, 2, 1, 1, 1] : ℚ) / (Rstat [4, 2, 1, 1, 1] : ℚ) + 1) := by
  simp [Drstat, Nstat, Rstat]
  norm_num

theorem conj48_false :
    ¬ ((prodr [5, 5, 5, 5, 5, 5, 4, 4] : ℚ) ≥
        (Rstat [5, 5, 5, 5, 5, 5, 4, 4] : ℚ) *
          (rlast [5, 5, 5, 5, 5, 5, 4, 4] : ℚ) ^ (Rstat [5, 5, 5, 5, 5, 5, 4, 4] : ℕ) /
          (Drstat [5, 5, 5, 5, 5, 5, 4, 4] : ℚ)) := by
  simp [prodr, Rstat, rlast, Drstat]
  norm_num

theorem conj90_false :
    ¬ ((Nstat [8, 4, 2, 1, 1, 1] : ℚ) / (Rstat [8, 4, 2, 1, 1, 1] : ℚ) ≥
        -(((Rstat [8, 4, 2, 1, 1, 1] : ℚ) - (Drstat [8, 4, 2, 1, 1, 1] : ℚ)) / 2) +
          (Cstat [8, 4, 2, 1, 1, 1] : ℚ) / 2) := by
  simp [Nstat, Rstat, Drstat, Cstat]
  norm_num



end Chomp
