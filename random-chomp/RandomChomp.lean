/-
Random Chomp (Devlin--Trifonova): formalization of the finite rational
recurrence, universal bounds, exact equivalence of Conjectures 1.5/1.6
(Theorems B), and the exact closed form for all hook boards (Theorem C).

Scope warning: this file does NOT prove Conjecture 1.5 or Conjecture 1.6
unconditionally.  Theorem B proves their logical equivalence and derives the
explicit bound assuming Conjecture 1.5.  Theorem C proves both conjectures for
hook boards; the claim that balanced hooks minimize P globally is NOT proved
here and is explicitly only recorded as a finite computational observation /
conjecture elsewhere.  (Conjecture 1.6 is formalized for rational sequences
g,h : Nat → Q; the constructed witness g,h is rational, and the reverse
implication uses only 0 < g(n).)
-/

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace RandomChomp

/-! ## Boards, cells and random-Chomp recursion -/

/-- Total number of cells (sum of row lengths). -/
def total : List Nat → Nat
  | [] => 0
  | x :: xs => x + total xs

@[simp] theorem total_nil : total [] = 0 := rfl
@[simp] theorem total_cons (x : Nat) (xs : List Nat) :
    total (x :: xs) = x + total xs := rfl

theorem total_append (l₁ l₂ : List Nat) :
    total (l₁ ++ l₂) = total l₁ + total l₂ := by
  induction l₁ with
  | nil => simp
  | cons x xs ih => simp [total, ih, Nat.add_assoc]

/-- A Young diagram encoded by its nonincreasing positive row lengths. -/
def IsYoung (l : List Nat) : Prop :=
  (∀ x ∈ l, 0 < x) ∧ List.Pairwise (fun a b => b ≤ a) l

@[simp] theorem isYoung_nil : IsYoung [] := by
  simp [IsYoung]

/-- Subboard remaining after choosing cell `(i,j)`: delete all cells
`(i',j')` with `i' ≥ i` and `j' ≥ j`. -/
def subboard (l : List Nat) (i j : Nat) : List Nat :=
  (l.take i ++ (l.drop i).map (fun x => min x j)).filter (fun x => decide (0 < x))

/-- Non-poison options of a board, one entry per non-poison cell. -/
def optionsFrom (l : List Nat) : Nat → List Nat → List (List Nat)
  | i, [] => []
  | i, row :: rest =>
      let js := if i = 0 then
          (List.range (row - 1)).map (fun k => k + 1)
        else List.range row
      (js.map (fun j => subboard l i j)) ++ optionsFrom l (i + 1) rest

def options (l : List Nat) : List (List Nat) := optionsFrom l 0 l

/-- Sum of a list of rational numbers. -/
def sumRat : List ℚ → ℚ
  | [] => 0
  | x :: xs => x + sumRat xs

@[simp] theorem sumRat_nil : sumRat [] = 0 := rfl
@[simp] theorem sumRat_cons (x : ℚ) (xs : List ℚ) :
    sumRat (x :: xs) = x + sumRat xs := rfl

/-- Fuel-indexed version of the finite random-Chomp probability recursion. -/
def Pseq : Nat → List Nat → ℚ
  | 0, _ => 0
  | fuel + 1, l =>
      if l = [] then 0 else
        1 / (total l : ℚ) *
          sumRat ((options l).map (fun b => 1 - Pseq fuel b))

/-- Random-Chomp win probability of the first player on board `l`. -/
def P (l : List Nat) : ℚ := Pseq (total l) l

/-- Deficit from one half. -/
def Delta (l : List Nat) : ℚ := 1 / 2 - P l

/-! ## Basic lemmas for the recursion -/

theorem total_filter_pos_le (l : List Nat) :
    total (l.filter (fun x => decide (0 < x))) ≤ total l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      by_cases hx : 0 < x
      · simp [List.filter, hx, ih]
      · simp [List.filter, hx, ih]
        omega

theorem total_map_min_le (l : List Nat) (j : Nat) :
    total (l.map (fun x => min x j)) ≤ total l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      have hmin : min x j ≤ x := Nat.min_le_left x j
      simp [total, ih]
      omega

theorem total_map_min_lt_of_head {row : Nat} {rest : List Nat} {j : Nat}
    (hj : j < row) :
    total ((row :: rest).map (fun x => min x j)) < total (row :: rest) := by
  simp only [List.map_cons, total_cons]
  have hmin : min row j < row := by
    have hle : min row j ≤ j := Nat.min_le_right row j
    omega
  have hrest := total_map_min_le rest j
  omega

theorem total_subboard_lt {l : List Nat} (hl : IsYoung l)
    {i j : Nat} (hi : i < l.length) (hj : j < l.getD i 0) :
    total (subboard l i j) < total l := by
  let pre := l.take i
  let suf := l.drop i
  have hsplit : l = pre ++ suf := (List.take_append_drop i l).symm
  have hfil : total (subboard l i j) ≤
      total (pre ++ suf.map (fun x => min x j)) := by
    unfold subboard
    exact total_filter_pos_le _
  have hsum : total (pre ++ suf.map (fun x => min x j)) =
      total pre + total (suf.map (fun x => min x j)) := total_append _ _
  have htotal : total l = total pre + total suf := by
    rw [hsplit, total_append]
  have hsuf_len : 0 < suf.length := by
    simp only [suf, List.length_drop]
    have : i < l.length := hi
    omega
  cases hsu : suf with
  | nil =>
      rw [hsu] at hsuf_len
      simp at hsuf_len
  | cons row rest =>
      have hrow : row = l[i] := by
        have hlen : 0 < (List.drop i l).length := by simpa [suf, hsu] using hsuf_len
        have hget : (List.drop i l)[0]'(by simpa using hlen) = l[i]'(hi) := by
          simpa using (List.getElem_drop (xs := l) (i := i) (j := 0) (h := by
            simpa [List.length_drop] using hlen))
        simpa [suf, hsu] using hget
      have hgetD : l.getD i 0 = l[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        rfl
      have hgetDrow : l.getD i 0 = row := by
        rw [hgetD]
        exact hrow.symm
      have hjrow : j < row := by
        rwa [hgetDrow] at hj
      have hlt := total_map_min_lt_of_head (rest := rest) (j := j) hjrow
      have hsufmap : total (suf.map (fun x => min x j)) < total suf := by
        rw [hsu]
        exact hlt
      omega

theorem subboard_isYoung {l : List Nat} (hl : IsYoung l) (i j : Nat) :
    IsYoung (subboard l i j) := by
  rcases hl with ⟨hpos, hpw⟩
  constructor
  · intro x hx
    unfold subboard at hx
    rw [List.mem_filter] at hx
    have := of_decide_eq_true hx.2
    exact this
  · unfold subboard
    apply List.Pairwise.filter
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · exact hpw.take
    · exact List.Pairwise.map (f := fun x => min x j)
        (R := fun a b => b ≤ a) (S := fun a b => b ≤ a)
        (fun a b hab => by
          have hba : b ≤ a := hab
          rw [Nat.min_def, Nat.min_def]
          split <;> split <;> omega) hpw.drop
    · intro a ha b hb
      rw [List.mem_map] at hb
      obtain ⟨x, hx, rfl⟩ := hb
      have hsplitPair : List.Pairwise (fun a b => b ≤ a)
          (List.take i l ++ List.drop i l) := by
        rwa [List.take_append_drop]
      have hcross := (List.pairwise_append.mp hsplitPair).2.2
      have hx_le_a : x ≤ a := hcross a ha x hx
      exact le_trans (Nat.min_le_left x j) hx_le_a

theorem optionsFrom_length (l : List Nat) :
    ∀ (i : Nat) (suffix : List Nat), (∀ x ∈ suffix, 0 < x) →
      total suffix - (if i = 0 then 1 else 0) =
      (optionsFrom l i suffix).length := by
  intro i suffix
  induction suffix generalizing i with
  | nil =>
      intro _
      simp [optionsFrom]
  | cons row rest ih =>
      intro hspos
      have hrow_pos : 0 < row := hspos row (by simp)
      have hrestpos : ∀ x ∈ rest, 0 < x := fun x hx => hspos x (by simp [hx])
      have hlen_js : (if i = 0 then
            ((List.range (row - 1)).map (fun k => k + 1))
          else List.range row).length =
          (if i = 0 then row - 1 else row) := by
        by_cases hi : i = 0
        · simp [hi, List.length_map, List.length_range]
        · simp [hi, List.length_range]
      have hero : (optionsFrom l i (row :: rest)).length =
          (if i = 0 then row - 1 else row) +
            (optionsFrom l (i + 1) rest).length := by
        simp only [optionsFrom, List.length_append, List.length_map]
        rw [hlen_js]
      have ih' := ih (i + 1) hrestpos
      have hnot0 : ¬ ((i + 1) = 0) := by omega
      rw [if_neg hnot0] at ih'
      rw [hero, ← ih']
      by_cases hi : i = 0
      · subst i
        simp only [if_true]
        simp [total]
        omega
      · simp only [hi, ite_false]
        simp [total]

theorem options_length {l : List Nat} (hl : IsYoung l) :
    (options l).length = total l - 1 := by
  have h := optionsFrom_length l 0 l hl.1
  simpa [options] using h.symm


/-! ## Membership and well-foundedness of the option recursion -/

theorem optionsFrom_isYoung (l : List Nat) (hl : IsYoung l) :
    ∀ (i : Nat) (suffix : List Nat), ∀ b ∈ optionsFrom l i suffix,
      IsYoung b := by
  intro i suffix
  induction suffix generalizing i with
  | nil =>
      intro b hb
      simp [optionsFrom] at hb
  | cons row rest ih =>
      intro b hb
      simp only [optionsFrom, List.mem_append, List.mem_map] at hb
      rcases hb with ⟨j, _, rfl⟩ | hb
      · exact subboard_isYoung hl i j
      · exact ih (i + 1) b hb

theorem options_isYoung {l : List Nat} (hl : IsYoung l) {b : List Nat}
    (hb : b ∈ options l) : IsYoung b :=
  optionsFrom_isYoung l hl 0 l b (by simpa [options] using hb)

theorem optionsFrom_total_lt (l : List Nat) (hl : IsYoung l) :
    ∀ (i : Nat) (suffix : List Nat), suffix = l.drop i →
      ∀ b ∈ optionsFrom l i suffix, total b < total l := by
  intro i suffix
  induction suffix generalizing i with
  | nil =>
      intro _ b hb
      simp [optionsFrom] at hb
  | cons row rest ih =>
      intro hsuf b hb
      have hsl : l.drop i = row :: rest := hsuf.symm
      have hi : i < l.length := by
        have hlen : (l.drop i).length = (row :: rest).length := by rw [hsl]
        simp only [List.length_drop] at hlen
        have hpos : 0 < (row :: rest).length := by simp
        omega
      have hrow : row = l[i] := by
        have hlen : 0 < (l.drop i).length := by rw [hsl]; simp
        have hget : (l.drop i)[0]'(by simpa using hlen) = l[i]'(hi) := by
          simp only [List.getElem_drop]
          simp
        simpa [hsl] using hget
      have hrest : rest = l.drop (i + 1) := by
        have hstep := List.drop_eq_getElem_cons (l := l) (i := i) hi
        rw [hstep, hrow] at hsl
        exact (List.cons.inj hsl).2.symm
      have hgetDrow : l.getD i 0 = row := by
        have hgetD : l.getD i 0 = l[i] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
          rfl
        rw [hgetD]
        exact hrow.symm
      simp only [optionsFrom, List.mem_append, List.mem_map] at hb
      rcases hb with ⟨j, hj, rfl⟩ | hb
      · have hjlt : j < row := by
          -- inspect js membership
          by_cases hi0 : i = 0
          · simp only [hi0, ite_true] at hj
            rw [List.mem_map] at hj
            obtain ⟨k, hk, rfl⟩ := hj
            rw [List.mem_range] at hk
            have hrowpos : 0 < row := hl.1 row (by rw [hrow]; exact List.getElem_mem hi)
            omega
          · simp only [hi0, ite_false] at hj
            exact List.mem_range.mp hj
        have hjgetD : j < l.getD i 0 := by rw [hgetDrow]; exact hjlt
        exact total_subboard_lt hl hi hjgetD
      · exact ih (i + 1) hrest b hb

theorem options_total_lt {l : List Nat} (hl : IsYoung l) {b : List Nat}
    (hb : b ∈ options l) : total b < total l :=
  optionsFrom_total_lt l hl 0 l rfl b (by simpa [options] using hb)

/-! ## Evaluation of the fuel-indexed recursion -/

theorem Pseq_eq (fuel : Nat) :
    ∀ l : List Nat, IsYoung l → total l ≤ fuel →
      Pseq fuel l = Pseq (total l) l := by
  induction fuel using Nat.strong_induction_on with
  | ind fuel ih =>
      intro l hl hle
      by_cases hnil : l = []
      · subst l
        cases fuel <;> simp [Pseq]
      · have hl0 : IsYoung l := hl
        rcases hl with ⟨hpos, hpw⟩
        have htot_pos : 0 < total l := by
          cases l with
          | nil => contradiction
          | cons x xs =>
              have hx : 0 < x := hpos x (by simp)
              simp [total]
              omega
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt htot_pos)
        have hfuel_ne : fuel ≠ 0 := by omega
        obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hfuel_ne
        have hper : ∀ b ∈ options l, Pseq f b = Pseq k b := by
          intro b hb
          have hby : IsYoung b := options_isYoung hl0 hb
          have hblt : total b < total l := options_total_lt hl0 hb
          have hblek : total b ≤ k := by rw [hk] at hblt; omega
          have hlef : total b ≤ f := by
            have : total l ≤ f + 1 := hle
            rw [hk] at this
            omega
          have h1 : Pseq f b = Pseq (total b) b := by
            exact ih f (by omega) b hby hlef
          have h2 : Pseq k b = Pseq (total b) b := by
            apply ih k
            · rw [hk] at hle; omega
            · exact hby
            · exact hblek
          exact h1.trans h2.symm
        have hmap : (options l).map (fun b => 1 - Pseq f b) =
            (options l).map (fun b => 1 - Pseq k b) := by
          apply List.map_congr_left
          intro b hb
          rw [hper b hb]
        rw [show total l = k + 1 from hk]
        simp only [Pseq, hnil, ite_false]
        rw [hmap]

theorem P_eq_of_young_ne_nil {l : List Nat} (hl : IsYoung l) (hne : l ≠ []) :
    P l = 1 / (total l : ℚ) *
      sumRat ((options l).map (fun b => 1 - P b)) := by
  have htot_pos : 0 < total l := by
    cases l with
    | nil => contradiction
    | cons x xs =>
        have hx : 0 < x := hl.1 x (by simp)
        simp [total]
        omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt htot_pos)
  have hbody : Pseq (total l) l =
      1 / (total l : ℚ) *
        sumRat ((options l).map (fun b => 1 - Pseq k b)) := by
    calc
      Pseq (total l) l = Pseq (k + 1) l := by rw [hk]
      _ = 1 / (total l : ℚ) *
            sumRat ((options l).map (fun b => 1 - Pseq k b)) := by
        simp only [Pseq, hne, ite_false]
  have hmap : (options l).map (fun b => 1 - Pseq k b) =
      (options l).map (fun b => 1 - P b) := by
    apply List.map_congr_left
    intro b hb
    have hby : IsYoung b := options_isYoung hl hb
    have hblt : total b < total l := options_total_lt hl hb
    have hblek : total b ≤ k := by rw [hk] at hblt; omega
    have hPeq : Pseq k b = P b := by
      rw [P]
      exact Pseq_eq k b hby hblek
    rw [hPeq]
  calc
    P l = Pseq (total l) l := rfl
    _ = 1 / (total l : ℚ) *
          sumRat ((options l).map (fun b => 1 - Pseq k b)) := hbody
    _ = 1 / (total l : ℚ) *
          sumRat ((options l).map (fun b => 1 - P b)) := by rw [hmap]

/-! ## Sums over lists and ranges -/

theorem sumRat_append (l₁ l₂ : List ℚ) :
    sumRat (l₁ ++ l₂) = sumRat l₁ + sumRat l₂ := by
  induction l₁ with
  | nil => simp
  | cons x xs ih => simp [sumRat, ih, add_assoc]

theorem sumRat_map_const {α : Type} (l : List α) (c : ℚ) :
    sumRat (l.map (fun _ => c)) = (l.length : ℚ) * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, sumRat_cons, List.length_cons]
      rw [ih]
      push_cast
      ring

theorem sumRat_map_add_const {α : Type} (l : List α) (c : ℚ) (f : α → ℚ) :
    sumRat (l.map (fun x => c + f x)) =
      (l.length : ℚ) * c + sumRat (l.map f) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, sumRat_cons, List.length_cons]
      rw [ih]
      push_cast
      ring

/-! ## Rows and columns -/

lemma options_single : options [1] = [] := by
  simp [options, optionsFrom]

lemma P_single : P [1] = 0 := by
  have hl : IsYoung [1] := by
    constructor
    · intro x hx; simp at hx; omega
    · simp [List.Pairwise]
  have hne : ([1] : List Nat) ≠ [] := by simp
  have h := P_eq_of_young_ne_nil hl hne
  rw [h, options_single]
  simp

lemma options_row (a : Nat) :
    options [a] = (List.range (a - 1)).map (fun k => [k + 1]) := by
  have h : options [a] =
      ((List.range (a - 1)).map (fun k => k + 1)).map
        (fun j => subboard [a] 0 j) := by
    simp [options, optionsFrom, List.map_map]
  rw [h, List.map_map]
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  simp only [Function.comp_apply]
  have hkgt : 0 < k + 1 := by omega
  have hklt : k + 1 < a := by omega
  unfold subboard
  have hmin : min a (k + 1) = k + 1 := Nat.min_eq_right (Nat.le_of_lt hklt)
  have hdec : decide (0 < k + 1) = true := decide_eq_true hkgt
  simp [hmin, hdec]

theorem P_row (a : Nat) (ha : 1 ≤ a) :
    P [a] = if a = 1 then 0 else 1 / 2 := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
      by_cases h1 : a = 1
      · subst a
        simpa [P_single]
      · have ha2 : 2 ≤ a := by omega
        have hl : IsYoung [a] := by
          constructor
          · intro x hx; simp at hx; omega
          · simp [List.Pairwise]
        have hne : ([a] : List Nat) ≠ [] := by simp
        have h := P_eq_of_young_ne_nil hl hne
        have htot : total [a] = a := rfl
        rw [options_row a, htot, List.map_map] at h
        have hcomp : ((fun b : List Nat => (1 : ℚ) - P b) ∘ (fun k => [k + 1])) =
            (fun k => (1 : ℚ) - P [k + 1]) := by
          funext k
          rfl
        rw [hcomp] at h
        rw [h]
        have hsum : sumRat
            ((List.range (a - 1)).map (fun k => 1 - P [k + 1])) =
            1 + ((a - 2 : Nat) : ℚ) * (1 / 2) := by
          have hr : a - 1 = (a - 2) + 1 := by omega
          rw [hr, List.range_succ_eq_map]
          simp only [List.map_cons, List.map_map, sumRat_cons]
          simp only [Nat.zero_add, P_single, sub_zero]
          have hcongr :
              ((List.range (a - 2)).map
                  ((fun k => (1 : ℚ) - P [k + 1]) ∘ Nat.succ)) =
                (List.range (a - 2)).map (fun _ => (1 / 2 : ℚ)) := by
            apply List.map_congr_left
            intro j hj
            rw [List.mem_range] at hj
            simp only [Function.comp_apply]
            have hlt : j + 2 < a := by omega
            have hge : 1 ≤ j + 2 := by omega
            have hne2 : j + 2 ≠ 1 := by omega
            have hP := ih (j + 2) hlt (by omega)
            simp only [hne2, ite_false] at hP
            rw [show Nat.succ j + 1 = j + 2 by omega, hP]
            ring
          rw [hcongr, sumRat_map_const (List.range (a - 2)) (1 / 2), List.length_range]
        rw [hsum]
        simp only [h1, ite_false]
        have haq : (a : ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
        rw [Nat.cast_sub (by omega : 2 ≤ a)]
        norm_num
        field_simp
        ring

lemma subboard_col (b i : Nat) (hi : i ≤ b) :
    subboard (List.replicate b 1) i 0 = List.replicate i 1 := by
  unfold subboard
  rw [List.take_replicate, List.drop_replicate]
  have hmin : min i b = i := Nat.min_eq_left hi
  rw [hmin]
  simp [List.map_replicate]

lemma optionsFrom_col (b : Nat) :
    ∀ (i m : Nat), 1 ≤ i → i + m = b →
      optionsFrom (List.replicate b 1) i (List.replicate m 1) =
        (List.range m).map (fun k => List.replicate (i + k) 1) := by
  intro i m
  induction m generalizing i with
  | zero =>
      intro _ _
      simp [optionsFrom]
  | succ m ih =>
      intro hi hm
      rw [List.replicate_succ]
      simp only [optionsFrom]
      have hine : i ≠ 0 := by omega
      simp only [hine, ite_false, List.range_one]
      have hsub : subboard (List.replicate b 1) i 0 = List.replicate i 1 := by
        apply subboard_col
        omega
      simp only [List.map_cons, List.map_nil, hsub]
      have hrec := ih (i + 1) (by omega) (by omega)
      rw [hrec]
      rw [show m + 1 = Nat.succ m by rfl, List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map]
      simp only [Nat.add_zero]
      rw [List.singleton_append]
      congr 1
      apply List.map_congr_left
      intro k _
      simp only [Function.comp_apply]
      have : i + Nat.succ k = (i + 1) + k := by omega
      rw [this]

lemma options_col (b : Nat) (hb : 1 ≤ b) :
    options (List.replicate b 1) =
      (List.range (b - 1)).map (fun k => List.replicate (k + 1) 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  have hfirst : options (List.replicate (n + 1) 1) =
      optionsFrom (List.replicate (n + 1) 1) 1 (List.replicate n 1) := by
    unfold options
    rw [List.replicate_succ]
    simp only [optionsFrom]
    simp
  rw [hfirst]
  rw [optionsFrom_col (n + 1) 1 n (by omega) (by omega)]
  apply List.map_congr_left
  intro k _
  rw [Nat.add_comm]

lemma total_replicate_one (b : Nat) :
    total (List.replicate b 1) = b := by
  induction b with
  | zero => simp
  | succ n ihn =>
      rw [List.replicate_succ, total_cons, ihn]
      omega

theorem P_col (b : Nat) (hb : 1 ≤ b) :
    P (List.replicate b 1) = if b = 1 then 0 else 1 / 2 := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
      by_cases h1 : b = 1
      · subst b
        have : List.replicate 1 1 = [1] := rfl
        simp [this, P_single]
      · have hb2 : 2 ≤ b := by omega
        have hl : IsYoung (List.replicate b 1) := by
          constructor
          · intro x hx
            rw [List.mem_replicate] at hx
            obtain ⟨_, rfl⟩ := hx
            norm_num
          · rw [List.pairwise_iff_getElem]
            intro i j hi hj hij
            simp
        have hne : List.replicate b 1 ≠ [] := by
          intro h
          have := congrArg List.length h
          simp at this
          omega
        have h := P_eq_of_young_ne_nil hl hne
        have htot : total (List.replicate b 1) = b := total_replicate_one b
        rw [options_col b (by omega), htot, List.map_map] at h
        have hcomp : ((fun b : List Nat => (1 : ℚ) - P b) ∘
            (fun k => List.replicate (k + 1) 1)) =
            (fun k => (1 : ℚ) - P (List.replicate (k + 1) 1)) := by
          funext k
          rfl
        rw [hcomp] at h
        rw [h]
        have hsum : sumRat
            ((List.range (b - 1)).map
              (fun k => 1 - P (List.replicate (k + 1) 1))) =
            1 + ((b - 2 : Nat) : ℚ) * (1 / 2) := by
          have hr : b - 1 = (b - 2) + 1 := by omega
          rw [hr, List.range_succ_eq_map]
          simp only [List.map_cons, List.map_map, sumRat_cons]
          have hrep1 : List.replicate 1 1 = [1] := rfl
          simp only [Nat.zero_add, hrep1, P_single, sub_zero]
          have hcongr :
              ((List.range (b - 2)).map
                  ((fun k => (1 : ℚ) - P (List.replicate (k + 1) 1)) ∘ Nat.succ)) =
                (List.range (b - 2)).map (fun _ => (1 / 2 : ℚ)) := by
            apply List.map_congr_left
            intro j hj
            rw [List.mem_range] at hj
            simp only [Function.comp_apply]
            have hlt : j + 2 < b := by omega
            have hge : 1 ≤ j + 2 := by omega
            have hne2 : j + 2 ≠ 1 := by omega
            have hP := ih (j + 2) hlt (by omega)
            simp only [hne2, ite_false] at hP
            rw [show Nat.succ j + 1 = j + 2 by omega, hP]
            ring
          rw [hcongr, sumRat_map_const (List.range (b - 2)) (1 / 2), List.length_range]
        rw [hsum]
        simp only [h1, ite_false]
        have haq : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
        rw [Nat.cast_sub (by omega : 2 ≤ b)]
        norm_num
        field_simp
        ring

/-! ## Deficit recurrence and conditional positivity bounds -/

theorem Delta_eq_of_young_ne_nil {l : List Nat} (hl : IsYoung l) (hne : l ≠ []) :
    Delta l = 1 / (total l : ℚ) *
      (1 / 2 - sumRat ((options l).map (fun b => Delta b))) := by
  have htot_pos : 0 < total l := by
    cases l with
    | nil => contradiction
    | cons x xs =>
        have hx : 0 < x := hl.1 x (by simp)
        simp [total]
        omega
  have hnq : (total l : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt htot_pos)
  have hP := P_eq_of_young_ne_nil hl hne
  have hmap : (options l).map (fun b => 1 - P b) =
      (options l).map (fun b => (1 / 2 : ℚ) + Delta b) := by
    apply List.map_congr_left
    intro b _
    unfold Delta
    ring
  have hsumval : sumRat ((options l).map (fun b => 1 - P b)) =
      ((total l : ℚ) - 1) * (1 / 2) +
        sumRat ((options l).map (fun b => Delta b)) := by
    rw [hmap, sumRat_map_add_const]
    have hlen := options_length hl
    rw [hlen]
    have hcast : ((total l - 1 : Nat) : ℚ) = (total l : ℚ) - 1 := by
      exact Nat.cast_sub (by omega : 1 ≤ total l)
    rw [hcast]
  change (1 / 2 - P l) =
    1 / (total l : ℚ) *
      (1 / 2 - sumRat ((options l).map (fun b => Delta b)))
  rw [hP, hsumval]
  field_simp
  ring

theorem sumRat_nonneg {l : List ℚ} (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ sumRat l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [sumRat_cons]
      have hx : 0 ≤ x := h x (by simp)
      have hxs : 0 ≤ sumRat xs := ih (fun y hy => h y (by simp [hy]))
      linarith

/-- Conjecture 1.5 of Devlin and Trifonova (formal statement). -/
def Conjecture15 : Prop :=
  ∀ B : List Nat, IsYoung B → 2 ≤ B.length → 2 ≤ B.getD 0 0 → P B < 1 / 2

theorem delta_nonneg_of_conjecture15 (h15 : Conjecture15) {l : List Nat}
    (hl : IsYoung l) : 0 ≤ Delta l := by
  by_cases hnil : l = []
  · subst l
    have hP0 : P ([] : List Nat) = 0 := by
      simp [P, total, Pseq]
    unfold Delta
    rw [hP0]
    norm_num
  · by_cases hrc : 2 ≤ l.length ∧ 2 ≤ l.getD 0 0
    · have hP := h15 l hl hrc.1 hrc.2
      unfold Delta
      linarith
    · by_cases hrow : l.length = 1
      · rcases l with _ | ⟨a, xs⟩
        · contradiction
        · cases xs with
          | nil =>
              have ha_pos : 0 < a := hl.1 a (by simp)
              have hP := P_row a (by omega)
              unfold Delta
              rw [hP]
              by_cases ha1 : a = 1
              · simp [ha1]
              · simp [ha1]
          | cons y ys =>
              simp at hrow
      · have hlen2 : 2 ≤ l.length := by
          have hpos : 0 < l.length := by
            cases l with
            | nil => contradiction
            | cons x xs => simp
          omega
        have hhead_lt2 : l.getD 0 0 < 2 := by
          by_contra hge
          exact hrc ⟨hlen2, by omega⟩
        have hhead_pos : 0 < l.getD 0 0 := by
          rcases l with _ | ⟨a, xs⟩
          · contradiction
          · exact hl.1 a (by simp)
        have hhead1 : l.getD 0 0 = 1 := by omega
        have halleq : ∀ x ∈ l, x = 1 := by
          rcases l with _ | ⟨a, xs⟩
          · contradiction
          · have hpw_cons := (List.pairwise_cons.mp hl.2)
            have ha1 : a = 1 := by simpa using hhead1
            intro x hx
            rw [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact ha1
            · have hle : x ≤ a := hpw_cons.1 x hx
              have hxpos : 0 < x := hl.1 x (by simp [hx])
              omega
        have hlrep : l = List.replicate l.length 1 := by
          apply List.ext_getElem
          · simp
          · intro i hi _
            simp [halleq l[i] (List.getElem_mem hi)]
        have hP := P_col l.length (by omega)
        unfold Delta
        rw [hlrep, hP]
        by_cases hlen1 : l.length = 1
        · simp [hlen1]
        · simp [hlen1]

theorem delta_upper_of_conjecture15 (h15 : Conjecture15) {l : List Nat}
    (hl : IsYoung l) (hrows : 2 ≤ l.length) (hcols : 2 ≤ l.getD 0 0) :
    Delta l ≤ 1 / (2 * (total l : ℚ)) := by
  have hne : l ≠ [] := by
    intro h
    subst l
    simp at hrows
  have htot_pos : 0 < total l := by
    cases l with
    | nil => contradiction
    | cons x xs =>
        have hx : 0 < x := hl.1 x (by simp)
        simp [total]
        omega
  have hnq : (0 : ℚ) < (total l : ℚ) := by exact_mod_cast htot_pos
  have hrec := Delta_eq_of_young_ne_nil hl hne
  have hsum_nonneg :
      0 ≤ sumRat ((options l).map (fun b => Delta b)) := by
    apply sumRat_nonneg
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨b, hb, rfl⟩ := hx
    exact delta_nonneg_of_conjecture15 h15 (options_isYoung hl hb)
  have hle1 : 1 / 2 - sumRat ((options l).map (fun b => Delta b)) ≤ 1 / 2 := by
    linarith
  have hcoef : 0 ≤ 1 / (total l : ℚ) := by positivity
  rw [hrec]
  calc
    1 / (total l : ℚ) *
        (1 / 2 - sumRat ((options l).map (fun b => Delta b)))
      ≤ 1 / (total l : ℚ) * (1 / 2) := by
        exact mul_le_mul_of_nonneg_left hle1 hcoef
    _ = 1 / (2 * (total l : ℚ)) := by
        field_simp

theorem P_lower_bound_of_conjecture15 (h15 : Conjecture15) {l : List Nat}
    (hl : IsYoung l) (hrows : 2 ≤ l.length) (hcols : 2 ≤ l.getD 0 0) :
    1 / 2 - 1 / (2 * (total l : ℚ)) ≤ P l := by
  have h := delta_upper_of_conjecture15 h15 hl hrows hcols
  unfold Delta at h
  linarith

/-! ## Rational denominator bound from the finite recurrence -/

lemma scaled_list_sum {l : List ℚ} {D : ℚ} (hD : D ≠ 0)
    (h : ∀ x ∈ l, ∃ k : ℤ, x = (k : ℚ) / D) :
    ∃ k : ℤ, sumRat l = (k : ℚ) / D := by
  induction l with
  | nil =>
      refine ⟨0, ?_⟩
      simp
  | cons x xs ih =>
      obtain ⟨kx, hkx⟩ := h (x := x) (by simp)
      obtain ⟨kxs, hkxs⟩ := ih (fun y hy => h y (by simp [hy]))
      refine ⟨kx + kxs, ?_⟩
      simp only [sumRat_cons, hkx, hkxs]
      rw [← add_div]
      push_cast
      ring

theorem P_factorial_scaled (l : List Nat) (hl : IsYoung l) :
    ∃ k : ℤ, P l = (k : ℚ) / ((total l).factorial : ℚ) := by
  generalize hn : total l = n
  -- strong induction on the number of cells n
  induction n using Nat.strong_induction_on generalizing l with
  | ind n ih =>
      by_cases hnil : l = []
      · subst l
        have hn0 : n = 0 := by
          have : total ([] : List Nat) = 0 := rfl
          omega
        subst n
        refine ⟨0, ?_⟩
        simp [P, total, Pseq]
      · have hlne : l ≠ [] := hnil
        have hnpos : 0 < n := by
          rw [← hn]
          cases l with
          | nil => contradiction
          | cons x xs =>
              have hx : 0 < x := hl.1 x (by simp)
              simp [total]
              omega
        let D : Nat := (n - 1).factorial
        have hDpos : 0 < D := Nat.factorial_pos (n - 1)
        have hDq_ne : (D : ℚ) ≠ 0 := by
          exact_mod_cast (Nat.ne_of_gt hDpos)
        have hopt :
            ∀ b ∈ options l, ∃ kb : ℤ,
              P b = (kb : ℚ) / (D : ℚ) := by
          intro b hb
          have hby : IsYoung b := options_isYoung hl hb
          have hblt : total b < total l := options_total_lt hl hb
          rw [hn] at hblt
          obtain ⟨kb, hkb⟩ := ih (total b) hblt b hby rfl
          have hmlen : total b ≤ n - 1 := by omega
          obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hmlen
          have hcne : c ≠ 0 := by
            intro hc0
            have hDpos' := Nat.factorial_pos (n - 1)
            rw [hc, hc0, Nat.mul_zero] at hDpos'
            exact Nat.lt_irrefl 0 hDpos'
          refine ⟨kb * (c : ℤ), ?_⟩
          rw [hkb]
          have hmq_ne : (((total b).factorial : Nat) : ℚ) ≠ 0 := by
            exact_mod_cast (Nat.ne_of_gt (Nat.factorial_pos (total b)))
          have hcq_ne : (c : ℚ) ≠ 0 := by
            exact_mod_cast hcne
          have hD_eq : (D : ℚ) =
              (((total b).factorial : Nat) : ℚ) * (c : ℚ) := by
            unfold D
            exact_mod_cast hc
          rw [hD_eq]
          push_cast
          field_simp
        have hterm :
            ∀ x ∈ (options l).map (fun b => 1 - P b),
              ∃ k : ℤ, x = (k : ℚ) / (D : ℚ) := by
          intro x hx
          rw [List.mem_map] at hx
          obtain ⟨b, hb, rfl⟩ := hx
          obtain ⟨kb, hkb⟩ := hopt b hb
          refine ⟨(D : ℤ) - kb, ?_⟩
          rw [hkb]
          push_cast
          field_simp
        obtain ⟨K, hK⟩ := scaled_list_sum hDq_ne hterm
        refine ⟨K, ?_⟩
        have hP := P_eq_of_young_ne_nil hl hlne
        rw [hP, hn, hK]
        have hfact : n.factorial = n * (n - 1).factorial := by
          have hn' : n - 1 + 1 = n := by omega
          calc
            n.factorial = (n - 1 + 1).factorial := by rw [hn']
            _ = (n - 1 + 1) * (n - 1).factorial := Nat.factorial_succ (n - 1)
            _ = n * (n - 1).factorial := by rw [hn']
        have hnq_ne : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hnpos)
        rw [hfact]
        push_cast
        field_simp
        ring

theorem delta_factorial_lower_of_conjecture15 (h15 : Conjecture15) {l : List Nat}
    (hl : IsYoung l) (hrows : 2 ≤ l.length) (hcols : 2 ≤ l.getD 0 0) :
    1 / (2 * (((total l).factorial : Nat) : ℚ)) ≤ Delta l := by
  obtain ⟨k, hk⟩ := P_factorial_scaled l hl
  have hP_lt := h15 l hl hrows hcols
  have hpos : 0 < Delta l := by
    unfold Delta
    linarith
  let D : Nat := (total l).factorial
  have hDpos : 0 < D := Nat.factorial_pos _
  have hDq : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hDpos
  have hDk : P l = (k : ℚ) / (D : ℚ) := by simpa [D] using hk
  let N : ℤ := (D : ℤ) - 2 * k
  have hDelta_eq : Delta l = (N : ℚ) / (2 * (D : ℚ)) := by
    unfold Delta
    rw [hDk]
    unfold N
    push_cast
    field_simp
  have hdenpos : 0 < 2 * (D : ℚ) := by positivity
  have hnumpos : 0 < (N : ℚ) := by
    have hquotpos : 0 < (N : ℚ) / (2 * (D : ℚ)) := by
      rwa [← hDelta_eq]
    rcases lt_or_ge (N : ℚ) 0 with hneg | hge
    · have : (N : ℚ) / (2 * (D : ℚ)) < 0 := by
        exact div_neg_of_neg_of_pos hneg hdenpos
      linarith
    · have hNz : 0 < (N : ℚ) ∨ 0 = (N : ℚ) := lt_or_eq_of_le hge
      rcases hNz with hposN | hzero
      · exact hposN
      · rw [← hzero] at hquotpos
        norm_num at hquotpos
  have hNint : 0 < N := Int.cast_pos.mp hnumpos
  have hNge : (1 : ℤ) ≤ N := by omega
  have hNgeQ : (1 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hNge
  change 1 / (2 * (D : ℚ)) ≤ Delta l
  calc
    1 / (2 * (D : ℚ)) = (1 : ℚ) / (2 * (D : ℚ)) := by norm_num
    _ ≤ (N : ℚ) / (2 * (D : ℚ)) := by
        exact div_le_div_of_nonneg_right hNgeQ (le_of_lt hdenpos)
    _ = Delta l := hDelta_eq.symm

/-! ## Theorem B: equivalence of Conjectures 1.5 and 1.6 and explicit bound -/

/-- Elementary limit statement for rational sequences. -/
def TendsToZero (h : Nat → ℚ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ N, ∀ n ≥ N, |h n| < ε

/-- Conjecture 1.6 of Devlin and Trifonova (formal rational-sequence version). -/
def Conjecture16 : Prop :=
  ∃ g h : Nat → ℚ,
    (∀ n, 0 < g n) ∧ (∀ n, g n < h n) ∧ TendsToZero h ∧
      ∀ B : List Nat, IsYoung B → 2 ≤ B.length → 2 ≤ B.getD 0 0 →
        1 / 2 - h (total B) < P B ∧ P B < 1 / 2 - g (total B)

def gWitness (n : Nat) : ℚ := 1 / (4 * (n.factorial : ℚ))

def hWitness (n : Nat) : ℚ := 2 / ((n : ℚ) + 1)

lemma le_factorial (n : Nat) : n ≤ n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.factorial_succ]
      exact Nat.le_mul_of_pos_right (n + 1) (Nat.factorial_pos n)

lemma factorial_gt_linear (n : Nat) : n + 1 < 8 * n.factorial := by
  by_cases h0 : n = 0
  · subst n
    norm_num
  · have hn1 : 1 ≤ n := by omega
    have hle : n ≤ n.factorial := le_factorial n
    have hfacpos : 0 < n.factorial := Nat.factorial_pos n
    have step1 : n + 1 ≤ 2 * n := by omega
    have step2 : 2 * n ≤ 2 * n.factorial := Nat.mul_le_mul_left 2 hle
    have step3 : 2 * n.factorial < 8 * n.factorial :=
      Nat.mul_lt_mul_of_pos_right (by norm_num : 2 < 8) hfacpos
    exact lt_of_le_of_lt (le_trans step1 step2) step3

lemma gWitness_pos (n : Nat) : 0 < gWitness n := by
  unfold gWitness
  have hq : (0 : ℚ) < (n.factorial : ℚ) := by
    exact_mod_cast Nat.factorial_pos n
  positivity

lemma hWitness_pos (n : Nat) : 0 < hWitness n := by
  unfold hWitness
  positivity

lemma gWitness_lt_hWitness (n : Nat) : gWitness n < hWitness n := by
  unfold gWitness hWitness
  have hnat := factorial_gt_linear n
  have hfacpos : (0 : ℚ) < (n.factorial : ℚ) := by
    exact_mod_cast Nat.factorial_pos n
  have hdenpos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
  have hq : (n : ℚ) + 1 < 8 * (n.factorial : ℚ) := by
    have hcast : ((n + 1 : Nat) : ℚ) < ((8 * n.factorial : Nat) : ℚ) := by
      exact_mod_cast hnat
    simpa using hcast
  field_simp
  linarith

lemma tendsToZero_hWitness : TendsToZero hWitness := by
  intro ε hε
  have hquotpos : 0 < 2 / ε := div_pos (by norm_num) hε
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  refine ⟨m, ?_⟩
  intro n hn
  unfold hWitness
  have hdenpos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
  have hfracpos : 0 < 2 / ((n : ℚ) + 1) := div_pos (by norm_num) hdenpos
  rw [abs_of_pos hfracpos]
  have hmn : (m : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hm_lt : (m : ℚ) < (n : ℚ) + 1 := by linarith
  have hlt : 2 / ε < (n : ℚ) + 1 := lt_trans hm hm_lt
  rw [div_lt_iff₀ hdenpos]
  have hmul := mul_lt_mul_of_pos_left hlt hε
  have hleft : ε * (2 / ε) = 2 := by field_simp
  rw [hleft] at hmul
  exact hmul

lemma length_le_total {l : List Nat} (hpos : ∀ x ∈ l, 0 < x) :
    l.length ≤ total l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      have hx : 0 < x := hpos x (by simp)
      have hxs : ∀ y ∈ xs, 0 < y := fun y hy => hpos y (by simp [hy])
      have hih := ih hxs
      simp only [List.length_cons, total_cons]
      omega

theorem conjecture15_implies_conjecture16 (h15 : Conjecture15) :
    Conjecture16 := by
  refine ⟨gWitness, hWitness, ?_, ?_, tendsToZero_hWitness, ?_⟩
  · intro n
    exact gWitness_pos n
  · intro n
    exact gWitness_lt_hWitness n
  · intro B hl hrows hcols
    constructor
    · have hP := P_lower_bound_of_conjecture15 h15 hl hrows hcols
      have htot_ge : 2 ≤ total B := by
        have hlen := length_le_total hl.1
        omega
      have hn1 : (1 : ℚ) ≤ (total B : ℚ) := by
        have : 1 ≤ total B := by omega
        exact_mod_cast this
      have hnpos : (0 : ℚ) < (total B : ℚ) := by linarith
      have hhgt : 1 / (2 * (total B : ℚ)) < hWitness (total B) := by
        unfold hWitness
        field_simp
        nlinarith
      linarith
    · have hdelta := delta_factorial_lower_of_conjecture15 h15 hl hrows hcols
      have hfacq : (0 : ℚ) < ((total B).factorial : ℚ) := by
        exact_mod_cast Nat.factorial_pos (total B)
      have hg_lt : gWitness (total B) <
          1 / (2 * (((total B).factorial : Nat) : ℚ)) := by
        unfold gWitness
        field_simp
        nlinarith
      have hP_eq : P B = 1 / 2 - Delta B := by
        unfold Delta
        ring
      calc
        P B = 1 / 2 - Delta B := hP_eq
        _ ≤ 1 / 2 - 1 / (2 * (((total B).factorial : Nat) : ℚ)) := by
            linarith
        _ < 1 / 2 - gWitness (total B) := by linarith

theorem conjecture16_implies_conjecture15 (h16 : Conjecture16) :
    Conjecture15 := by
  rcases h16 with ⟨g, h, hgpos, hgh, hlim, hbound⟩
  intro B hl hrows hcols
  have hb := hbound B hl hrows hcols
  have hg := hgpos (total B)
  linarith

/-- Theorem B: logical equivalence of Conjectures 1.5 and 1.6. -/
theorem theoremB_equivalence : Conjecture15 ↔ Conjecture16 :=
  ⟨conjecture15_implies_conjecture16, conjecture16_implies_conjecture15⟩

/-- Theorem B: explicit uniform lower bound implied by Conjecture 1.5. -/
theorem theoremB_uniform_bound (h15 : Conjecture15) {B : List Nat}
    (hl : IsYoung B) (hrows : 2 ≤ B.length) (hcols : 2 ≤ B.getD 0 0) :
    1 / 2 - 1 / (2 * (total B : ℚ)) ≤ P B ∧ P B < 1 / 2 :=
  ⟨P_lower_bound_of_conjecture15 h15 hl hrows hcols,
    h15 B hl hrows hcols⟩

/-! ## Hook boards and their options -/

/-- Hook board `H(a,b) = (a, 1^{b-1})`, with `a + b - 1` cells. -/
def hook (a b : Nat) : List Nat := a :: List.replicate (b - 1) 1

def Dq (a b : Nat) : ℚ :=
  (((a : ℚ) - 1) * ((b : ℚ) - 1)) /
    ((((a : ℚ) + (b : ℚ) - 1) * ((a : ℚ) + (b : ℚ) - 2)) *
      ((a : ℚ) + (b : ℚ) - 3))

def G (j b : Nat) : ℚ :=
  (((b : ℚ) - 1) * (2 * (j : ℚ) + (b : ℚ) - 2)) /
    (2 * (((j : ℚ) + (b : ℚ) - 1) * ((j : ℚ) + (b : ℚ) - 2)))

lemma total_hook (a b : Nat) : total (hook a b) = a + (b - 1) := by
  simp [hook, total_replicate_one]

lemma total_hook_eq {a b : Nat} (hb : 1 ≤ b) :
    total (hook a b) = a + b - 1 := by
  rw [total_hook]
  omega

lemma hook_one_eq_col (b : Nat) (hb : 1 ≤ b) :
    hook 1 b = List.replicate b 1 := by
  have hb' : b = (b - 1) + 1 := by omega
  unfold hook
  conv_rhs => rw [hb', List.replicate_succ]

lemma hook_a_one (a : Nat) : hook a 1 = [a] := by
  simp [hook]

lemma hook_isYoung {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IsYoung (hook a b) := by
  constructor
  · intro x hx
    unfold hook at hx
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · rw [List.mem_replicate] at hx
      obtain ⟨_, rfl⟩ := hx
      norm_num
  · unfold hook
    rw [List.pairwise_cons]
    constructor
    · intro x hx
      rw [List.mem_replicate] at hx
      obtain ⟨_, rfl⟩ := hx
      exact ha
    · clear ha hb
      induction (b - 1) with
      | zero => simp
      | succ n ih =>
          rw [List.replicate_succ, List.pairwise_cons]
          exact ⟨fun x hx => by
            rw [List.mem_replicate] at hx
            obtain ⟨_, rfl⟩ := hx
            norm_num, ih⟩

lemma subboard_hook_arm {a b j : Nat} (hj1 : 0 < j) (hja : j < a) :
    subboard (hook a b) 0 j = hook j b := by
  unfold subboard hook
  have hmin_a : min a j = j := Nat.min_eq_right (Nat.le_of_lt hja)
  have hmin_1 : min 1 j = 1 := Nat.min_eq_left (by omega)
  have hdecj : decide (0 < j) = true := decide_eq_true hj1
  have hdec1 : decide (0 < 1) = true := by norm_num
  simp only [List.take_zero, List.drop_zero, List.nil_append, List.map_cons,
    List.map_replicate, hmin_a, hmin_1, List.filter_cons, hdecj, hdec1,
    List.filter_replicate]
  simp

lemma subboard_hook_leg {a b i : Nat} (ha : 1 ≤ a) (hi1 : 1 ≤ i) (hib : i ≤ b) :
    subboard (hook a b) i 0 = hook a i := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := by
    refine ⟨i - 1, ?_⟩
    omega
  unfold subboard hook
  have htake : List.take (k + 1) (a :: List.replicate (b - 1) 1) =
      a :: List.replicate k 1 := by
    rw [List.take_succ_cons]
    congr 1
    rw [List.take_replicate]
    have hkb : k ≤ b - 1 := by omega
    rw [min_eq_left hkb]
  rw [htake]
  rw [show k + 1 - 1 = k by omega]
  have hadec : decide (0 < a) = true := decide_eq_true (by omega)
  have hdec1 : decide (0 < 1) = true := by norm_num
  have hdec0 : decide (0 < 0) = false := by norm_num
  simp [List.map_replicate, List.filter_append, List.filter_replicate,
    hadec, hdec1, hdec0]

lemma optionsFrom_hook_tail (a b : Nat) (ha : 1 ≤ a) :
    ∀ (i m : Nat), 1 ≤ i → i + m = b →
      optionsFrom (hook a b) i (List.replicate m 1) =
        (List.range m).map (fun k => hook a (i + k)) := by
  intro i m
  induction m generalizing i with
  | zero =>
      intro _ _
      simp [optionsFrom]
  | succ m ih =>
      intro hi hm
      rw [List.replicate_succ]
      simp only [optionsFrom]
      have hine : i ≠ 0 := by omega
      simp only [hine, ite_false, List.range_one]
      have hsub : subboard (hook a b) i 0 = hook a i := by
        apply subboard_hook_leg ha
        · exact hi
        · omega
      simp only [List.map_cons, List.map_nil, hsub]
      have hrec := ih (i + 1) (by omega) (by omega)
      rw [hrec]
      rw [show m + 1 = Nat.succ m by rfl, List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map]
      simp only [Nat.add_zero]
      rw [List.singleton_append]
      congr 1
      apply List.map_congr_left
      intro k _
      simp only [Function.comp_apply]
      have : i + Nat.succ k = (i + 1) + k := by omega
      rw [this]

lemma options_hook (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    options (hook a b) =
      (List.range (a - 1)).map (fun k => hook (k + 1) b) ++
      (List.range (b - 1)).map (fun k => hook a (k + 1)) := by
  have hfirst : options (hook a b) =
      ((List.range (a - 1)).map (fun k => k + 1)).map
          (fun j => subboard (hook a b) 0 j) ++
        optionsFrom (hook a b) 1 (List.replicate (b - 1) 1) := by
    unfold options
    simp only [hook, optionsFrom, zero_add, ite_true]
  rw [hfirst]
  have harm : ((List.range (a - 1)).map (fun k => k + 1)).map
      (fun j => subboard (hook a b) 0 j) =
      (List.range (a - 1)).map (fun k => hook (k + 1) b) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro k hk
    rw [List.mem_range] at hk
    simp only [Function.comp_apply]
    exact subboard_hook_arm (by omega) (by omega)
  rw [harm]
  have htail := optionsFrom_hook_tail a b ha 1 (b - 1) (by omega) (by omega)
  rw [htail]
  congr 1
  apply List.map_congr_left
  intro k _
  rw [Nat.add_comm]

/-! ## Telescoping identities for hook boards -/

lemma Dq_comm (a b : Nat) : Dq a b = Dq b a := by
  unfold Dq
  ring

lemma G_one (b : Nat) (hb : 2 ≤ b) : G 1 b = 1 / 2 := by
  unfold G
  simp only [Nat.cast_one]
  have hbq : (2 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb
  have hm1 : (0 : ℚ) < (b : ℚ) - 1 := by linarith
  have hbpos : (0 : ℚ) < (b : ℚ) := by linarith
  have hnum : ((b : ℚ) - 1) * (2 * (1 : ℚ) + (b : ℚ) - 2) =
      (b : ℚ) * ((b : ℚ) - 1) := by ring
  have hden : 2 * (((1 : ℚ) + (b : ℚ) - 1) * ((1 : ℚ) + (b : ℚ) - 2)) =
      2 * ((b : ℚ) * ((b : ℚ) - 1)) := by ring
  rw [hnum, hden]
  have hbne : (b : ℚ) ≠ 0 := ne_of_gt hbpos
  have hm1ne : (b : ℚ) - 1 ≠ 0 := ne_of_gt hm1
  field_simp [hbne, hm1ne]

lemma G_sub_step {j b : Nat} (hj : 2 ≤ j) (hb : 2 ≤ b) :
    G (j - 1) b - G j b = Dq j b := by
  have hjcast : ((j - 1 : Nat) : ℚ) = (j : ℚ) - 1 := by
    have h := Nat.cast_sub (R := ℚ) (by omega : 1 ≤ j)
    simpa using h
  have hjq : (2 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj
  have hbq : (2 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb
  have hd1 : (0 : ℚ) < (j : ℚ) + (b : ℚ) - 3 := by linarith
  have hd2 : (0 : ℚ) < (j : ℚ) + (b : ℚ) - 2 := by linarith
  have hd3 : (0 : ℚ) < (j : ℚ) + (b : ℚ) - 1 := by linarith
  have hn1 : (j : ℚ) + (b : ℚ) - 3 ≠ 0 := ne_of_gt hd1
  have hn2 : (j : ℚ) + (b : ℚ) - 2 ≠ 0 := ne_of_gt hd2
  have hn3 : (j : ℚ) + (b : ℚ) - 1 ≠ 0 := ne_of_gt hd3
  have hnA : ((j : ℚ) - 1) + (b : ℚ) - 1 ≠ 0 := by
    have h : ((j : ℚ) - 1) + (b : ℚ) - 1 = (j : ℚ) + (b : ℚ) - 2 := by ring
    rw [h]; exact hn2
  have hnB : ((j : ℚ) - 1) + (b : ℚ) - 2 ≠ 0 := by
    have h : ((j : ℚ) - 1) + (b : ℚ) - 2 = (j : ℚ) + (b : ℚ) - 3 := by ring
    rw [h]; exact hn1
  unfold G Dq
  rw [hjcast]
  field_simp [hn1, hn2, hn3, hnA, hnB]
  ring

lemma telescope {f : Nat → ℚ} (m : Nat) :
    sumRat ((List.range m).map (fun k => f (k + 1) - f (k + 2))) =
      f 1 - f (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.map_append, sumRat_append, ih]
      simp only [List.map_cons, List.map_nil, sumRat_cons, sumRat_nil, add_zero]
      ring

lemma sum_Dq_arm (a b : Nat) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    sumRat ((List.range (a - 2)).map (fun k => Dq (k + 2) b)) =
      1 / 2 - G (a - 1) b := by
  have hmap : (List.range (a - 2)).map (fun k => Dq (k + 2) b) =
      (List.range (a - 2)).map (fun k => G (k + 1) b - G (k + 2) b) := by
    apply List.map_congr_left
    intro k hk
    rw [List.mem_range] at hk
    have hstep := G_sub_step (j := k + 2) (b := b) (by omega) hb
    have hidx : k + 2 - 1 = k + 1 := by omega
    simpa [hidx] using hstep.symm
  rw [hmap, telescope (f := fun j => G j b)]
  have hG1 := G_one b hb
  have hidx : a - 2 + 1 = a - 1 := by omega
  rw [hG1, hidx]

lemma G_combine {a b : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    G (a - 1) b + G (b - 1) a - 1 / 2 =
      (((a + b - 1 : Nat) : ℚ)) * Dq a b := by
  have hacast : ((a - 1 : Nat) : ℚ) = (a : ℚ) - 1 := by
    have h := Nat.cast_sub (R := ℚ) (by omega : 1 ≤ a)
    simpa using h
  have hbcast : ((b - 1 : Nat) : ℚ) = (b : ℚ) - 1 := by
    have h := Nat.cast_sub (R := ℚ) (by omega : 1 ≤ b)
    simpa using h
  have habcast : ((a + b - 1 : Nat) : ℚ) = (a : ℚ) + (b : ℚ) - 1 := by
    have h := Nat.cast_sub (R := ℚ) (by omega : 1 ≤ a + b)
    simpa using h
  have haq : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
  have hbq : (2 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb
  have hd1 : (0 : ℚ) < (a : ℚ) + (b : ℚ) - 3 := by linarith
  have hd2 : (0 : ℚ) < (a : ℚ) + (b : ℚ) - 2 := by linarith
  have hd3 : (0 : ℚ) < (a : ℚ) + (b : ℚ) - 1 := by linarith
  have hn1 : (a : ℚ) + (b : ℚ) - 3 ≠ 0 := ne_of_gt hd1
  have hn2 : (a : ℚ) + (b : ℚ) - 2 ≠ 0 := ne_of_gt hd2
  have hn3 : (a : ℚ) + (b : ℚ) - 1 ≠ 0 := ne_of_gt hd3
  have hnA1 : ((a : ℚ) - 1) + (b : ℚ) - 1 ≠ 0 := by
    have h : ((a : ℚ) - 1) + (b : ℚ) - 1 = (a : ℚ) + (b : ℚ) - 2 := by ring
    rw [h]; exact hn2
  have hnA2 : ((a : ℚ) - 1) + (b : ℚ) - 2 ≠ 0 := by
    have h : ((a : ℚ) - 1) + (b : ℚ) - 2 = (a : ℚ) + (b : ℚ) - 3 := by ring
    rw [h]; exact hn1
  have hnB1 : ((b : ℚ) - 1) + (a : ℚ) - 1 ≠ 0 := by
    have h : ((b : ℚ) - 1) + (a : ℚ) - 1 = (a : ℚ) + (b : ℚ) - 2 := by ring
    rw [h]; exact hn2
  have hnB2 : ((b : ℚ) - 1) + (a : ℚ) - 2 ≠ 0 := by
    have h : ((b : ℚ) - 1) + (a : ℚ) - 2 = (a : ℚ) + (b : ℚ) - 3 := by ring
    rw [h]; exact hn1
  unfold G Dq
  rw [hacast, hbcast, habcast]
  field_simp [hn1, hn2, hn3, hnA1, hnA2, hnB1, hnB2]
  ring

/-! ## Theorem C: exact closed form for all hook boards -/

theorem P_hook_aux :
    ∀ n a b : Nat, 2 ≤ a → 2 ≤ b → a + b = n →
      P (hook a b) = 1 / 2 - Dq a b := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro a b ha hb hab
      have ha1 : 1 ≤ a := by omega
      have hb1 : 1 ≤ b := by omega
      have hl : IsYoung (hook a b) := hook_isYoung ha1 hb1
      have hne : hook a b ≠ [] := by simp [hook]
      have hDelta : Delta (hook a b) = Dq a b := by
        have harm_list : List.map Delta
              (List.map (fun k => hook (k + 1) b) (List.range (a - 1))) =
            List.map (fun k => Delta (hook (k + 1) b)) (List.range (a - 1)) := by
          rw [List.map_map]
          have hcomp : (Delta ∘ (fun k : Nat => hook (k + 1) b)) =
              (fun k : Nat => Delta (hook (k + 1) b)) := by
            funext k
            rfl
          rw [hcomp]
        have hleg_list : List.map Delta
              (List.map (fun k => hook a (k + 1)) (List.range (b - 1))) =
            List.map (fun k => Delta (hook a (k + 1))) (List.range (b - 1)) := by
          rw [List.map_map]
          have hcomp : (Delta ∘ (fun k : Nat => hook a (k + 1))) =
              (fun k : Nat => Delta (hook a (k + 1))) := by
            funext k
            rfl
          rw [hcomp]
        have harm_val : sumRat
              (List.map (fun k => Delta (hook (k + 1) b)) (List.range (a - 1))) =
            1 / 2 - G (a - 1) b := by
          have hr : a - 1 = (a - 2) + 1 := by omega
          rw [hr, List.range_succ_eq_map]
          simp only [List.map_cons, List.map_map, sumRat_cons]
          have hfirst : Delta (hook (0 + 1) b) = 0 := by
            have hcol : hook 1 b = List.replicate b 1 := hook_one_eq_col b hb1
            unfold Delta
            rw [hcol, P_col b hb1]
            have hbne1 : b ≠ 1 := by omega
            simp [hbne1]
          rw [hfirst]
          simp only [zero_add]
          have hcongr :
              List.map ((fun k => Delta (hook (k + 1) b)) ∘ Nat.succ)
                  (List.range (a - 2)) =
                List.map (fun t => Dq (t + 2) b) (List.range (a - 2)) := by
            apply List.map_congr_left
            intro t ht
            rw [List.mem_range] at ht
            simp only [Function.comp_apply]
            have hlt_a : t + 2 < a := by omega
            have hge2 : 2 ≤ t + 2 := by omega
            have hsumlt : (t + 2) + b < n := by omega
            have hPsub := ih ((t + 2) + b) hsumlt (t + 2) b hge2 hb rfl
            have hDelta_sub : Delta (hook (t + 2) b) = Dq (t + 2) b := by
              unfold Delta
              rw [hPsub]
              ring
            rw [show Nat.succ t + 1 = t + 2 by omega, hDelta_sub]
          rw [hcongr]
          rw [show a - 2 + 1 = a - 1 by omega]
          exact sum_Dq_arm a b ha hb
        have hleg_val : sumRat
              (List.map (fun k => Delta (hook a (k + 1))) (List.range (b - 1))) =
            1 / 2 - G (b - 1) a := by
          have hr : b - 1 = (b - 2) + 1 := by omega
          rw [hr, List.range_succ_eq_map]
          simp only [List.map_cons, List.map_map, sumRat_cons]
          have hfirst : Delta (hook a (0 + 1)) = 0 := by
            unfold Delta
            rw [hook_a_one a, P_row a ha1]
            have hane1 : a ≠ 1 := by omega
            simp [hane1]
          rw [hfirst]
          simp only [zero_add]
          have hcongr :
              List.map ((fun k => Delta (hook a (k + 1))) ∘ Nat.succ)
                  (List.range (b - 2)) =
                List.map (fun t => Dq a (t + 2)) (List.range (b - 2)) := by
            apply List.map_congr_left
            intro t ht
            rw [List.mem_range] at ht
            simp only [Function.comp_apply]
            have hlt_b : t + 2 < b := by omega
            have hge2 : 2 ≤ t + 2 := by omega
            have hsumlt : a + (t + 2) < n := by omega
            have hPsub := ih (a + (t + 2)) hsumlt a (t + 2) ha hge2 rfl
            have hDelta_sub : Delta (hook a (t + 2)) = Dq a (t + 2) := by
              unfold Delta
              rw [hPsub]
              ring
            rw [show Nat.succ t + 1 = t + 2 by omega, hDelta_sub]
          rw [hcongr]
          have hcommute : List.map (fun t => Dq a (t + 2)) (List.range (b - 2)) =
              List.map (fun t => Dq (t + 2) a) (List.range (b - 2)) := by
            apply List.map_congr_left
            intro t _
            exact Dq_comm a (t + 2)
          rw [hcommute]
          rw [show b - 2 + 1 = b - 1 by omega]
          exact sum_Dq_arm b a hb ha
        rw [Delta_eq_of_young_ne_nil hl hne, options_hook a b ha1 hb1,
          List.map_append, sumRat_append, harm_list, hleg_list, harm_val, hleg_val]
        rw [total_hook_eq hb1]
        have hnpos : 0 < a + b - 1 := by omega
        have hnq_ne : (((a + b - 1 : Nat)) : ℚ) ≠ 0 := by
          exact_mod_cast (Nat.ne_of_gt hnpos)
        have hinner :
            1 / 2 - ((1 / 2 - G (a - 1) b) + (1 / 2 - G (b - 1) a)) =
              G (a - 1) b + G (b - 1) a - 1 / 2 := by ring
        have hcomb := G_combine ha hb
        rw [hinner] at *
        rw [hcomb]
        field_simp [hnq_ne]
      unfold Delta at hDelta
      linarith

theorem P_hook (a b : Nat) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    P (hook a b) = 1 / 2 - Dq a b :=
  P_hook_aux (a + b) a b ha hb rfl

/-- Theorem C: exact closed form for every hook board `H(a,b)`. -/
theorem theoremC_hook_closed_form (a b : Nat) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    P (hook a b) =
      1 / 2 - (((a : ℚ) - 1) * ((b : ℚ) - 1)) /
        ((((a : ℚ) + (b : ℚ) - 1) * ((a : ℚ) + (b : ℚ) - 2)) *
          ((a : ℚ) + (b : ℚ) - 3)) :=
  P_hook a b ha hb

/-- Theorem C: every hook board of width and height at least two has `P < 1/2`. -/
theorem theoremC_hook_lt_half (a b : Nat) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    P (hook a b) < 1 / 2 := by
  rw [P_hook a b ha hb]
  have hnum : (0 : ℚ) < ((a : ℚ) - 1) * ((b : ℚ) - 1) := by
    have haq : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
    have hbq : (2 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb
    nlinarith
  have hden : (0 : ℚ) < ((a : ℚ) + (b : ℚ) - 1) *
      ((a : ℚ) + (b : ℚ) - 2) * ((a : ℚ) + (b : ℚ) - 3) := by
    have haq : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
    have hbq : (2 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb
    have h1 : (0 : ℚ) < (a : ℚ) + (b : ℚ) - 3 := by linarith
    have h2 : (0 : ℚ) < (a : ℚ) + (b : ℚ) - 2 := by linarith
    have h3 : (0 : ℚ) < (a : ℚ) + (b : ℚ) - 1 := by linarith
    positivity
  have hDpos : (0 : ℚ) < Dq a b := by
    unfold Dq
    exact div_pos hnum hden
  linarith

end RandomChomp
