/-!
Formalization of the infinite disproof of Conjecture 2.1 of
Danai--Ellis--Thanatipanonda, "Generalizing OOOOOOB" (2026),
for Version B of multi-pile ooooob.
-/

set_option autoImplicit false

/-- Total number of tokens in a list of pile heights or column lengths. -/
def total : List Nat → Nat
  | [] => 0
  | a :: rest => a + total rest

@[simp] theorem total_nil : total [] = 0 := rfl
@[simp] theorem total_cons (a : Nat) (rest : List Nat) :
    total (a :: rest) = a + total rest := rfl

theorem total_append : ∀ (l₁ l₂ : List Nat),
    total (l₁ ++ l₂) = total l₁ + total l₂ := by
  intro l₁ l₂
  induction l₁ with
  | nil => simp
  | cons a rest ih => simp [total, ih, Nat.add_assoc]

/-- A sorted positive list: nonincreasing, with all entries positive. -/
def SortedPos (l : List Nat) : Prop :=
  List.Pairwise (fun a b => b ≤ a) l ∧ ∀ x ∈ l, 0 < x

@[simp] theorem sortedPos_nil : SortedPos [] := by
  simp [SortedPos]

theorem sortedPos_cons_iff (a : Nat) (rest : List Nat) :
    SortedPos (a :: rest) ↔
      0 < a ∧ (∀ x ∈ rest, x ≤ a) ∧ SortedPos rest := by
  constructor
  · intro h
    rcases h with ⟨hp, hpos⟩
    have hhead : ∀ x ∈ rest, x ≤ a := by
      rw [List.pairwise_cons] at hp
      exact hp.1
    have hp' : List.Pairwise (fun a b => b ≤ a) rest := by
      rw [List.pairwise_cons] at hp
      exact hp.2
    have hpos' : ∀ x ∈ rest, 0 < x := by
      intro x hx
      exact hpos x (List.mem_cons_of_mem a hx)
    have hposa : 0 < a := hpos a (by simp)
    exact ⟨hposa, hhead, ⟨hp', hpos'⟩⟩
  · intro h
    rcases h with ⟨ha, hhead, hp', hpos'⟩
    refine ⟨?_, ?_⟩
    · rw [List.pairwise_cons]
      exact ⟨hhead, hp'⟩
    · intro x hx
      rw [List.mem_cons] at hx
      rcases hx with rfl | hxmem
      · exact ha
      · exact hpos' x hxmem

theorem sortedPos_append {l₁ l₂ : List Nat}
    (h₁ : SortedPos l₁) (h₂ : SortedPos l₂)
    (hbound : ∀ x ∈ l₁, ∀ y ∈ l₂, y ≤ x) :
    SortedPos (l₁ ++ l₂) := by
  rcases h₁ with ⟨hp₁, hpos₁⟩
  rcases h₂ with ⟨hp₂, hpos₂⟩
  constructor
  · rw [List.pairwise_append]
    exact ⟨hp₁, hp₂, hbound⟩
  · intro x hx
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · exact hpos₁ x hx
    · exact hpos₂ x hx

theorem sortedPos_tail {a : Nat} {rest : List Nat}
    (h : SortedPos (a :: rest)) : SortedPos rest :=
  (sortedPos_cons_iff a rest).mp h |>.2.2

theorem sortedPos_head_le {a : Nat} {rest : List Nat}
    (h : SortedPos (a :: rest)) {x : Nat} (hx : x ∈ rest) : x ≤ a :=
  (sortedPos_cons_iff a rest).mp h |>.2.1 x hx

theorem sortedPos_head_pos {a : Nat} {rest : List Nat}
    (h : SortedPos (a :: rest)) : 0 < a :=
  (sortedPos_cons_iff a rest).mp h |>.1

/-- A paired tail: concatenation of pairs `(a,a)`. -/
inductive IsPairedTail : List Nat → Prop
  | nil : IsPairedTail []
  | pair (a : Nat) (T : List Nat) (h : IsPairedTail T) :
      IsPairedTail (a :: a :: T)

theorem paired_pos {T : List Nat} (h : IsPairedTail T) :
    ∀ a rest, T = a :: a :: rest → IsPairedTail rest := by
  intro a rest hT
  induction h with
  | nil => simp at hT
  | pair b R _ ih =>
      simp at hT
      rcases hT with ⟨rfl, rfl⟩
      exact ‹IsPairedTail R›

/-- All entries of a list except its last are even. -/
def AllEvenExceptLast : List Nat → Prop
  | [] => False
  | [_] => True
  | a :: rest => a % 2 = 0 ∧ AllEvenExceptLast rest

/-- Last entry of a nonempty list (0 for the empty list). -/
def lastVal (l : List Nat) : Nat := l.getLastD 0

theorem allEvenExceptLast_append_single (P : List Nat) (h : Nat)
    (hP : ∀ x ∈ P, x % 2 = 0) :
    AllEvenExceptLast (P ++ [h]) := by
  induction P with
  | nil => simp [AllEvenExceptLast]
  | cons a rest ih =>
      have ha : a % 2 = 0 := hP a (by simp)
      have hrest : ∀ x ∈ rest, x % 2 = 0 := by
        intro x hx
        exact hP x (by simp [hx])
      simp [AllEvenExceptLast, ha, ih hrest]

/-- The three-type family U of column tuples (without the sortedness part). -/
inductive InU : List Nat → Prop
  | type0 (T : List Nat) (hT : IsPairedTail T) : InU T
  | type1 (h₁ h₂ : Nat) (T : List Nat)
      (hle : h₂ ≤ h₁) (hpos : 0 < h₂)
      (hpar : h₁ % 2 = h₂ % 2) (hT : IsPairedTail T) :
      InU (h₁ :: h₂ :: T)
  | type2 (H T : List Nat)
      (hlen : 3 ≤ H.length)
      (heven : AllEvenExceptLast H)
      (hlast_ge : H.length ≤ lastVal H)
      (hpar : lastVal H % 2 = H.length % 2)
      (hT : IsPairedTail T) :
      InU (H ++ T)

/-- Members of U are valid column tuples and have one of the three head types. -/
def IsU (C : List Nat) : Prop := SortedPos C ∧ InU C

#check SortedPos
#check InU
#check IsU

/-! ### Conjugate column partition -/

/-- Number of entries of `l` strictly greater than the 0-based column index `j`. -/
def colCount (l : List Nat) (j : Nat) : Nat :=
  List.countP (fun x => decide (j < x)) l

/-- First entry of a nonempty list (0 for the empty list). -/
def headVal : List Nat → Nat
  | [] => 0
  | a :: _ => a

@[simp] theorem headVal_nil : headVal [] = 0 := rfl
@[simp] theorem headVal_cons (a : Nat) (rest : List Nat) :
    headVal (a :: rest) = a := rfl

/-- Conjugate partition: column lengths of the diagram with row lengths `p`. -/
def conj (p : List Nat) : List Nat :=
  (List.range (headVal p)).map (fun j => colCount p j)

@[simp] theorem colCount_nil (j : Nat) : colCount [] j = 0 := by
  simp [colCount]

@[simp] theorem colCount_cons_zero (a : Nat) (rest : List Nat) (j : Nat) :
    colCount (a :: rest) j =
      colCount rest j + (if j < a then 1 else 0) := by
  by_cases h : j < a <;> simp [colCount, h]

@[simp] theorem getD_cons_zero (a : Nat) (rest : List Nat) (d : Nat) :
    (a :: rest).getD 0 d = a := rfl

@[simp] theorem getD_cons_succ (a : Nat) (rest : List Nat) (i d : Nat) :
    (a :: rest).getD (i + 1) d = rest.getD i d := rfl

theorem getD_eq_getElem (l : List Nat) {i : Nat} (h : i < l.length) :
    l.getD i 0 = l[i] := by
  induction l generalizing i with
  | nil => simp at h
  | cons a rest ih =>
      cases i with
      | zero => simp
      | succ i =>
          simp at h ⊢
          exact ih h

theorem getD_zero_of_ge (l : List Nat) {i : Nat} (h : l.length ≤ i) :
    l.getD i 0 = 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons a rest ih =>
      cases i with
      | zero => simp at h
      | succ i =>
          simp at h ⊢
          exact ih (by omega)

theorem colCount_le_length (l : List Nat) (j : Nat) :
    colCount l j ≤ l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      simp [colCount_cons_zero]
      split <;> omega

theorem colCount_eq_zero_of_forall_le {l : List Nat} {j : Nat}
    (h : ∀ x ∈ l, x ≤ j) : colCount l j = 0 := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      have ha : a ≤ j := h a (by simp)
      have hrest : ∀ x ∈ rest, x ≤ j := by
        intro x hx; exact h x (by simp [hx])
      have hnot : ¬ j < a := by omega
      simp [colCount_cons_zero, hnot, ih hrest]

theorem colCount_mono {l : List Nat} {j k : Nat} (hjk : j ≤ k) :
    colCount l k ≤ colCount l j := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      by_cases hka : k < a
      · have hja : j < a := by omega
        simp [colCount_cons_zero, hka, hja]
        omega
      · by_cases hja : j < a
        · simp [colCount_cons_zero, hka, hja]
          omega
        · simp [colCount_cons_zero, hka, hja]
          exact ih

theorem colCount_eq_length_of_pos {l : List Nat}
    (h : ∀ x ∈ l, 0 < x) : colCount l 0 = l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      have ha : 0 < a := h a (by simp)
      have hrest : ∀ x ∈ rest, 0 < x := by
        intro x hx; exact h x (by simp [hx])
      simp [colCount_cons_zero, ha, ih hrest]

theorem getD_le_of_forall_le {l : List Nat} {M d : Nat}
    (h : ∀ x ∈ l, x ≤ M) (hd : d ≤ M) (i : Nat) :
    l.getD i d ≤ M := by
  induction l generalizing i with
  | nil => exact hd
  | cons a rest ih =>
      cases i with
      | zero => simpa using h a (by simp)
      | succ i =>
          simpa using ih (fun x hx => h x (by simp [hx])) i

theorem lt_colCount_iff_getD {p : List Nat} (hp : SortedPos p)
    (i j : Nat) :
    i < colCount p j ↔ i < p.length ∧ j < p.getD i 0 := by
  induction p generalizing i with
  | nil => simp [colCount]
  | cons a rest ih =>
      have hle : ∀ x ∈ rest, x ≤ a := fun x hx => sortedPos_head_le hp hx
      have hpr : SortedPos rest := sortedPos_tail hp
      cases i with
      | zero =>
          by_cases hja : j < a
          · constructor
            · intro _; exact ⟨by simp, by simpa using hja⟩
            · intro _; simp [colCount_cons_zero, hja]
          · have hle' : ∀ x ∈ a :: rest, x ≤ j := by
              intro x hx
              rw [List.mem_cons] at hx
              rcases hx with rfl | hxmem
              · omega
              · have := hle x hxmem; omega
            have hz : colCount (a :: rest) j = 0 :=
              colCount_eq_zero_of_forall_le hle'
            constructor
            · intro h; omega
            · intro h
              have hja' : j < a := by simpa using h.2
              omega
      | succ i =>
          by_cases hja : j < a
          · have hstep : colCount (a :: rest) j = 1 + colCount rest j := by
              rw [colCount_cons_zero]
              simp [hja, Nat.add_comm]
            rw [hstep]
            constructor
            · intro h
              have hi : i < colCount rest j := by omega
              rcases (ih hpr i).mp hi with ⟨hlen, hjget⟩
              refine ⟨?_, ?_⟩
              · simp only [List.length_cons]; omega
              · simpa using hjget
            · intro h
              rcases h with ⟨hlen, hjget⟩
              simp only [List.length_cons] at hlen
              have hjget' : j < rest.getD i 0 := by
                simpa using hjget
              have hi : i < colCount rest j :=
                (ih hpr i).mpr ⟨by omega, hjget'⟩
              omega
          · have hzero_rest : colCount rest j = 0 := by
              apply colCount_eq_zero_of_forall_le
              intro x hx
              have := hle x hx
              omega
            have hzero : colCount (a :: rest) j = 0 := by
              simp [colCount_cons_zero, hja, hzero_rest]
            constructor
            · intro h; omega
            · intro h
              rcases h with ⟨hlen, hjget⟩
              simp only [List.length_cons] at hlen
              have hjget' : j < rest.getD i 0 := by
                simpa using hjget
              have hle_get : rest.getD i 0 ≤ a :=
                getD_le_of_forall_le (fun x hx => hle x hx) (by omega) i
              omega

@[simp] theorem conj_nil : conj [] = [] := by
  simp [conj]

theorem conj_length (p : List Nat) :
    (conj p).length = headVal p := by
  simp [conj]

theorem conj_cons (a : Nat) (rest : List Nat) :
    conj (a :: rest) = (List.range a).map (fun j => colCount (a :: rest) j) := rfl

theorem colCount_pos_iff_exists_gt (l : List Nat) (j : Nat) :
    0 < colCount l j ↔ ∃ x ∈ l, j < x := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      rw [colCount_cons_zero]
      by_cases hja : j < a
      · constructor
        · intro _
          exact ⟨a, by simp, hja⟩
        · intro _; simp [hja]
      · constructor
        · intro h
          have hrestpos : 0 < colCount rest j := by
            simpa [hja] using h
          rcases ih.mp hrestpos with ⟨x, hx, hjx⟩
          exact ⟨x, by simp [hx], hjx⟩
        · intro h
          rcases h with ⟨x, hx, hjx⟩
          rw [List.mem_cons] at hx
          rcases hx with rfl | hxmem
          · omega
          · have := ih.mpr ⟨x, hxmem, hjx⟩
            omega

theorem conj_sortedPos {p : List Nat} (hp : SortedPos p) :
    SortedPos (conj p) := by
  cases p with
  | nil =>
      simp [conj, SortedPos]
  | cons a rest =>
      have ha : 0 < a := sortedPos_head_pos hp
      constructor
      · rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp only [conj, List.length_map, List.length_range, headVal_cons] at hi hj
        have hi' : i < (List.range a).length := by simpa using hi
        have hj' : j < (List.range a).length := by simpa using hj
        simp only [conj, headVal_cons, List.getElem_map,
          List.getElem_range hi', List.getElem_range hj']
        exact colCount_mono (Nat.le_of_lt hij)
      · intro x hx
        simp only [conj, List.mem_map, List.mem_range] at hx
        rcases hx with ⟨j, hj, rfl⟩
        rw [colCount_pos_iff_exists_gt]
        exact ⟨a, by simp, hj⟩

theorem conj_headD {p : List Nat} (hp : SortedPos p) :
    headVal (conj p) = p.length := by
  cases p with
  | nil => simp [conj]
  | cons a rest =>
      have hpos : ∀ x ∈ a :: rest, 0 < x := hp.2
      have hcnt := colCount_eq_length_of_pos hpos
      cases a with
      | zero =>
          have := sortedPos_head_pos hp
          omega
      | succ d =>
          simp only [conj, List.range_succ_eq_map, List.map_cons, headVal]
          exact hcnt

theorem getD_le_head {p : List Nat} (hp : SortedPos p) (i : Nat) :
    p.getD i 0 ≤ headVal p := by
  cases p with
  | nil => simp
  | cons a rest =>
      have ha : 0 < a := sortedPos_head_pos hp
      have hall : ∀ x ∈ a :: rest, x ≤ a := by
        intro x hx
        rw [List.mem_cons] at hx
        rcases hx with rfl | hxmem
        · simp
        · exact sortedPos_head_le hp hxmem
      have := getD_le_of_forall_le (l := a :: rest) (M := a) (d := 0) hall (by omega) i
      simpa using this

theorem countP_congr {l : List Nat} {f g : Nat → Bool}
    (h : ∀ x ∈ l, f x = g x) :
    List.countP f l = List.countP g l := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      rw [List.countP_cons, List.countP_cons]
      have ha : f a = g a := h a (by simp)
      have hrest : ∀ x ∈ rest, f x = g x := by
        intro x hx; exact h x (by simp [hx])
      rw [ha, ih hrest]

theorem countP_range_lt (m n : Nat) (h : m ≤ n) :
    List.countP (fun j => decide (j < m)) (List.range n) = m := by
  induction n generalizing m with
  | zero =>
      have hm : m = 0 := by omega
      subst m
      simp
  | succ n ih =>
      rw [List.range_succ, List.countP_append]
      have hlast : List.countP (fun j => decide (j < m)) [n] =
          (if n < m then 1 else 0) := by
        by_cases hlt : n < m <;> simp [List.countP_cons, hlt]
      rw [hlast]
      by_cases hle : m ≤ n
      · rw [ih m hle]
        have hnot : ¬ n < m := by omega
        simp [hnot]
      · have hm : m = n + 1 := by omega
        subst m
        have hprev : List.countP (fun j => decide (j < n + 1))
            (List.range n) = n := by
          have hfilter : List.filter (fun j => decide (j < n + 1))
              (List.range n) = List.range n := by
            rw [List.filter_eq_self]
            intro x hx
            simp only [List.mem_range] at hx
            simp [show x < n + 1 by omega]
          rw [List.countP_eq_length_filter, hfilter, List.length_range]
        rw [hprev]
        simp

theorem colCount_conj (p : List Nat) (i : Nat) :
    colCount (conj p) i =
      List.countP (fun j => decide (i < colCount p j))
        (List.range (headVal p)) := by
  simp only [colCount, conj]
  rw [List.countP_map]
  rfl

theorem conj_conj {p : List Nat} (hp : SortedPos p) :
    conj (conj p) = p := by
  have hq : SortedPos (conj p) := conj_sortedPos hp
  have hqhead : headVal (conj p) = p.length := conj_headD hp
  apply List.ext_getElem
  · simp [conj_length, hqhead]
  · intro i hi₁ hi₂
    -- hi₁ : i < (conj (conj p)).length
    have hilen : i < p.length := by
      simpa [conj_length, hqhead] using hi₁
    have hget_conj : (conj (conj p))[i] = colCount (conj p) i := by
      simp [conj, List.getElem_map, List.getElem_range, hqhead, hilen]
    rw [hget_conj, colCount_conj]
    have hrange_len : (List.range (headVal p)).length = headVal p := List.length_range
    have hm_le : p.getD i 0 ≤ headVal p := getD_le_head hp i
    have hcongr : List.countP (fun j => decide (i < colCount p j))
        (List.range (headVal p)) =
        List.countP (fun j => decide (j < p.getD i 0))
        (List.range (headVal p)) := by
      apply countP_congr
      intro j hj
      simp only [List.mem_range] at hj
      have hiff := (lt_colCount_iff_getD hp i j)
      have hdecide : decide (i < colCount p j) = decide (j < p.getD i 0) := by
        by_cases hlt : j < p.getD i 0
        · have hleft : i < colCount p j := hiff.mpr ⟨hilen, hlt⟩
          simp only [hleft, hlt, decide_true]
        · have hnotleft : ¬ i < colCount p j := by
            intro hleft
            have := (hiff.mp hleft).2
            omega
          simp only [hnotleft, hlt, decide_false]
      exact hdecide
    rw [hcongr]
    rw [countP_range_lt (p.getD i 0) (headVal p) hm_le]
    have hget := getD_eq_getElem p hi₂
    exact hget

/-! ### Moves in the two coordinate systems -/

/-- The "next entry is strictly smaller" condition after an entry `a`. -/
def IsDecNext (a : Nat) (B : List Nat) : Prop :=
  B = [] ∨ ∃ b Btail, B = b :: Btail ∧ b < a

/-- Decrement one entry at a strict descent (or at the very end), dropping a
terminal 1. This is both the pile UNI move (on the last copy of a repeated
pile height) and the column UNI move. -/
def UniMove (p p' : List Nat) : Prop :=
  ∃ (A : List Nat) (a : Nat) (B : List Nat),
    p = A ++ a :: B ∧ 0 < a ∧ IsDecNext a B ∧
    p' = A ++ (if a = 1 then [] else [a - 1]) ++ B

/-- Decrement every nonempty pile by one, deleting piles of size one. -/
def decAll : List Nat → List Nat
  | [] => []
  | a :: rest => if a = 1 then decAll rest else (a - 1) :: decAll rest

/-- Version B moves on sorted pile lists: UNI or ALL. -/
def PileMove (p p' : List Nat) : Prop :=
  UniMove p p' ∨
    ∃ (a : Nat) (rest : List Nat),
      p = a :: rest ∧ 1 ≤ a ∧ p' = decAll (a :: rest)

/-- Version B moves on column tuples: UNI or deleting the first column. -/
def ColMove (c c' : List Nat) : Prop :=
  UniMove c c' ∨
    ∃ (a : Nat) (rest : List Nat),
      0 < a ∧ c = a :: rest ∧ c' = rest

theorem total_uni_lt {p p' : List Nat} (h : UniMove p p') :
    total p' < total p := by
  rcases h with ⟨A, a, B, rfl, ha, hnext, rfl⟩
  have htot : total (A ++ (if a = 1 then [] else [a - 1]) ++ B) =
      total A + (if a = 1 then 0 else a - 1) + total B := by
    rw [List.append_assoc, total_append, total_append]
    by_cases h1 : a = 1 <;> simp [h1, total]
    omega
  have hdec : (if a = 1 then 0 else a - 1) < a := by
    by_cases h1 : a = 1
    · simp [h1]
    · simp [h1]; omega
  calc
    total (A ++ (if a = 1 then [] else [a - 1]) ++ B)
        = total A + (if a = 1 then 0 else a - 1) + total B := htot
    _ < total A + a + total B := by omega
    _ = total (A ++ a :: B) := by
      rw [total_append]
      simp [total, Nat.add_assoc]

theorem mem_decAll_pos {l : List Nat} (h : ∀ x ∈ l, 0 < x) :
    ∀ y ∈ decAll l, 0 < y := by
  induction l with
  | nil => simp [decAll]
  | cons a rest ih =>
      have ha : 0 < a := h a (by simp)
      have hrest : ∀ x ∈ rest, 0 < x := by
        intro x hx; exact h x (by simp [hx])
      unfold decAll
      by_cases ha1 : a = 1
      · simp only [if_pos ha1]
        exact ih hrest
      · simp only [if_neg ha1]
        intro y hy
        rw [List.mem_cons] at hy
        rcases hy with rfl | hyrest
        · omega
        · exact ih hrest y hyrest

theorem mem_decAll_lt {l : List Nat} {M : Nat} (hM : 0 < M)
    (h : ∀ x ∈ l, x ≤ M) :
    ∀ y ∈ decAll l, y < M := by
  induction l with
  | nil => simp [decAll]
  | cons a rest ih =>
      have haM : a ≤ M := h a (by simp)
      have hrest : ∀ x ∈ rest, x ≤ M := by
        intro x hx; exact h x (by simp [hx])
      unfold decAll
      by_cases ha1 : a = 1
      · simp only [if_pos ha1]
        exact ih hrest
      · simp only [if_neg ha1]
        intro y hy
        rw [List.mem_cons] at hy
        rcases hy with rfl | hyrest
        · omega
        · exact ih hrest y hyrest

theorem sortedPos_append_iff {A B : List Nat} :
    SortedPos (A ++ B) ↔
      SortedPos A ∧ SortedPos B ∧
        (∀ x ∈ A, ∀ y ∈ B, y ≤ x) := by
  constructor
  · intro h
    rcases h with ⟨hp, hpos⟩
    rw [List.pairwise_append] at hp
    have hposA : ∀ x ∈ A, 0 < x := by
      intro x hx; exact hpos x (by simp [hx])
    have hposB : ∀ y ∈ B, 0 < y := by
      intro y hy; exact hpos y (by simp [hy])
    exact ⟨⟨hp.1, hposA⟩, ⟨hp.2.1, hposB⟩, hp.2.2⟩
  · intro h
    rcases h with ⟨⟨hpA, hposA⟩, ⟨hpB, hposB⟩, hbound⟩
    constructor
    · rw [List.pairwise_append]
      exact ⟨hpA, hpB, hbound⟩
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact hposA x hx
      · exact hposB x hx

theorem sortedPos_head_max {a : Nat} {rest : List Nat}
    (h : SortedPos (a :: rest)) {x : Nat} (hx : x ∈ rest) : x ≤ a :=
  sortedPos_head_le h hx

theorem sortedPos_decAll {l : List Nat} (h : SortedPos l) :
    SortedPos (decAll l) := by
  induction l with
  | nil => simp [decAll, SortedPos]
  | cons a rest ih =>
      have hpr : SortedPos rest := sortedPos_tail h
      have ih' := ih hpr
      have ha : 0 < a := sortedPos_head_pos h
      have hle : ∀ x ∈ rest, x ≤ a := fun x hx => sortedPos_head_le h hx
      have hposrest : ∀ x ∈ rest, 0 < x := hpr.2
      unfold decAll
      by_cases ha1 : a = 1
      · simp only [if_pos ha1]
        exact ih'
      · simp only [if_neg ha1]
        rw [sortedPos_cons_iff]
        have ha2 : 2 ≤ a := by omega
        refine ⟨by omega, ?_, ih'⟩
        intro y hy
        have hypos : 0 < y := mem_decAll_pos hposrest y hy
        have hylt : y < a := mem_decAll_lt ha hle y hy
        omega

theorem sortedPos_of_uniMove {p p' : List Nat}
    (hp : SortedPos p) (hm : UniMove p p') : SortedPos p' := by
  rcases hm with ⟨A, a, B, rfl, ha, hnext, rfl⟩
  have hp_split := (sortedPos_append_iff (A := A) (B := a :: B)).mp hp
  have hA : SortedPos A := hp_split.1
  have hcons : SortedPos (a :: B) := hp_split.2.1
  have hboundAB : ∀ x ∈ A, ∀ y ∈ a :: B, y ≤ x := hp_split.2.2
  have hB : SortedPos B := sortedPos_tail hcons
  by_cases ha1 : a = 1
  · subst a
    have hBempty : B = [] := by
      cases hnext with
      | inl h => exact h
      | inr h =>
          rcases h with ⟨b, Btail, rfl, hb⟩
          have hbpos : 0 < b := hB.2 b (by simp)
          omega
    subst B
    simp [hA]
  · have ha2 : 2 ≤ a := by omega
    rw [List.append_assoc]
    simp only [if_neg ha1]
    apply (sortedPos_append_iff (A := A) (B := (a - 1) :: B)).mpr
    refine ⟨hA, ?_, ?_⟩
    · rw [sortedPos_cons_iff]
      refine ⟨by omega, ?_, hB⟩
      intro y hy
      have hlt : y < a := by
        cases hnext with
        | inl h => subst B; simp at hy
        | inr h =>
            rcases h with ⟨b, Btail, rfl, hb⟩
            have hyb : y ≤ b := by
              rw [List.mem_cons] at hy
              rcases hy with rfl | hyTail
              · omega
              · exact sortedPos_head_le hB hyTail
            omega
      omega
    · intro x hx y hy
      rw [List.mem_cons] at hy
      rcases hy with rfl | hyB
      · have hxa : a ≤ x := hboundAB x hx a (by simp)
        omega
      · exact hboundAB x hx y (by simp [hyB])

@[simp] theorem colCount_append {A B : List Nat} (j : Nat) :
    colCount (A ++ B) j = colCount A j + colCount B j := by
  simp [colCount, List.countP_append]

theorem colCount_decAll (p : List Nat) (i : Nat) :
    colCount (decAll p) i = colCount p (i + 1) := by
  induction p with
  | nil => simp [decAll]
  | cons a rest ih =>
      unfold decAll
      by_cases ha1 : a = 1
      · simp [ha1, ih]
      · simp only [ha1, ↓reduceIte]
        rw [colCount_cons_zero, colCount_cons_zero, ih]
        by_cases hlt : i < a - 1
        · have hlt' : i + 1 < a := by omega
          simp [hlt, hlt']
        · have hlt' : ¬ i + 1 < a := by omega
          simp [hlt, hlt']

theorem sortedPos_mem_le_head {p : List Nat} (hp : SortedPos p)
    {a : Nat} (ha : a ∈ p) : a ≤ headVal p := by
  cases p with
  | nil => simp at ha
  | cons h rest =>
      rw [headVal_cons]
      rw [List.mem_cons] at ha
      rcases ha with rfl | hmem
      · simp
      · exact sortedPos_head_le hp hmem

theorem decAll_eq_nil_of_all_one {l : List Nat}
    (h : ∀ x ∈ l, x = 1) : decAll l = [] := by
  induction l with
  | nil => simp [decAll]
  | cons a rest ih =>
      have ha : a = 1 := h a (by simp)
      have hrest : ∀ x ∈ rest, x = 1 := by
        intro x hx; exact h x (by simp [hx])
      simp [decAll, ha, ih hrest]

theorem headVal_decAll {p : List Nat} (hp : SortedPos p) :
    headVal (decAll p) = headVal p - 1 := by
  cases p with
  | nil => simp [decAll, headVal]
  | cons a rest =>
      have ha : 0 < a := sortedPos_head_pos hp
      by_cases ha1 : a = 1
      · have hall : ∀ x ∈ a :: rest, x = 1 := by
          intro x hx
          rw [List.mem_cons] at hx
          rcases hx with rfl | hxmem
          · omega
          · have hle := sortedPos_head_le hp hxmem
            have hpos := hp.2 x (by simp [hxmem])
            omega
        have hnil : decAll (a :: rest) = [] := decAll_eq_nil_of_all_one hall
        subst a
        simp [hnil]
      · have heq : decAll (a :: rest) = (a - 1) :: decAll rest := by
          simp [decAll, ha1]
        rw [heq]
        simp [headVal]

theorem split_at {l : List Nat} {i : Nat} (h : i < l.length) :
    l = l.take i ++ l[i] :: l.drop (i + 1) := by
  have hd := List.drop_eq_getElem_cons (l := l) h
  have ht := List.take_append_drop i l
  rw [hd] at ht
  exact ht.symm

theorem conj_getElem {p : List Nat} {i : Nat}
    (h : i < (conj p).length) :
    (conj p)[i] = colCount p i := by
  have h' : i < (List.range (headVal p)).length := by
    simpa [conj_length] using h
  simp only [conj, List.getElem_map, List.getElem_range h']

/-- Conjugating after ALL (decrement every pile) deletes the first column. -/
theorem conj_decAll {p : List Nat} (hp : SortedPos p) :
    conj (decAll p) = (conj p).tail := by
  cases p with
  | nil => simp [decAll, conj]
  | cons a rest =>
      have ha : 0 < a := sortedPos_head_pos hp
      by_cases ha1 : a = 1
      · have hall : ∀ x ∈ a :: rest, x = 1 := by
          intro x hx
          rw [List.mem_cons] at hx
          rcases hx with rfl | hxmem
          · omega
          · have hle := sortedPos_head_le hp hxmem
            have hpos := hp.2 x (by simp [hxmem])
            omega
        have hnil : decAll (a :: rest) = [] := decAll_eq_nil_of_all_one hall
        subst a
        rw [hnil, conj_nil]
        have hlen : (conj (1 :: rest)).length = 1 := by
          rw [conj_length]; simp [headVal_cons]
        apply Eq.symm
        apply List.eq_nil_of_length_eq_zero
        rw [List.length_tail, hlen]
      · have hdec_cons : decAll (a :: rest) = (a - 1) :: decAll rest := by
          simp [decAll, ha1]
        have ha2 : 2 ≤ a := by omega
        let p' := decAll (a :: rest)
        have hp' : SortedPos p' := sortedPos_decAll hp
        have hhead' : headVal p' = a - 1 := by
          rw [show p' = (a - 1) :: decAll rest by simpa [p'] using hdec_cons]
          simp [headVal]
        have hhead : headVal (a :: rest) = a := rfl
        apply List.ext_getElem
        · rw [conj_length, hhead', List.length_tail, conj_length, hhead]
        · intro i hi₁ hi₂
          have hi₁' : i < (conj p').length := hi₁
          have hilen : i < a - 1 := by
            rw [conj_length, hhead'] at hi₁'
            exact hi₁'
          have hqlen : i < (conj (a :: rest)).length := by
            rw [conj_length, hhead]; omega
          have htailget := List.getElem_tail (l := conj (a :: rest)) (i := i) hi₂
          rw [htailget]
          rw [conj_getElem (p := p') hi₁', conj_getElem (p := a :: rest) (by
            rw [conj_length, hhead]; omega)]
          have hp'_eq : p' = decAll (a :: rest) := rfl
          rw [hp'_eq, colCount_decAll]

theorem colCount_succ_lt_of_mem {p : List Nat} {a : Nat}
    (ha : 0 < a) (hmem : a ∈ p) :
    colCount p a < colCount p (a - 1) := by
  induction p with
  | nil => simp at hmem
  | cons x rest ih =>
      by_cases hxeq : x = a
      · subst x
        rw [colCount_cons_zero, colCount_cons_zero]
        have hnot1 : ¬ a < a := by omega
        have hlt1 : a - 1 < a := by omega
        simp [hnot1, hlt1]
        have hmono := colCount_mono (l := rest) (j := a - 1) (k := a) (by omega)
        omega
      · rw [List.mem_cons] at hmem
        have hmemrest : a ∈ rest := by
          rcases hmem with h | h
          · exact absurd h.symm hxeq
          · exact h
        have hih := ih hmemrest
        rw [colCount_cons_zero, colCount_cons_zero]
        by_cases hxa : x < a
        · have hnot : ¬ a < x := by omega
          have hnot' : ¬ a - 1 < x := by omega
          simp [hnot, hnot']
          exact hih
        · have hgt : a < x := by omega
          have hgt' : a - 1 < x := by omega
          simp [hgt, hgt']
          exact hih

theorem colCount_uni_eq {A B : List Nat} {a j : Nat} (ha : 0 < a) :
    colCount (A ++ (if a = 1 then [] else [a - 1]) ++ B) j =
      if j = a - 1 then colCount (A ++ a :: B) j - 1
      else colCount (A ++ a :: B) j := by
  have hold : colCount (A ++ a :: B) j =
      colCount A j + (if j < a then 1 else 0) + colCount B j := by
    rw [colCount_append, colCount_cons_zero]
    omega
  have hnew : colCount ((A ++ (if a = 1 then [] else [a - 1])) ++ B) j =
      colCount A j + (if a = 1 then 0 else (if j < a - 1 then 1 else 0))
        + colCount B j := by
    rw [colCount_append, colCount_append]
    by_cases h1 : a = 1
    · simp [h1]
    · simp only [h1, ↓reduceIte, colCount_cons_zero, colCount_nil]
      omega
  -- normalize the left expression to the same association
  have hnorm : A ++ (if a = 1 then [] else [a - 1]) ++ B =
      (A ++ (if a = 1 then [] else [a - 1])) ++ B := rfl
  rw [hnorm, hnew, hold]
  by_cases h1 : a = 1
  · subst a
    by_cases hj : j = 0
    · subst j
      simp
    · have hnot : ¬ j < 1 := by omega
      simp [hj, hnot]
  · have ha2 : 2 ≤ a := by omega
    by_cases hj : j = a - 1
    · subst j
      have hja : a - 1 < a := by omega
      simp [h1, hja]
    · have hcases : j < a - 1 ∨ a - 1 < j := by omega
      rcases hcases with hlt | hgt
      · have hja : j < a := by omega
        simp [h1, hj, hlt, hja]
      · have hnota : ¬ j < a := by omega
        have hnlt : ¬ j < a - 1 := by omega
        simp [h1, hj, hnlt, hnota]

theorem getElem_replace_keep {c : List Nat} {k v j : Nat}
    (hk : k < c.length) (hj : j < c.length)
    (hjR : j < ((c.take k ++ [v - 1]) ++ c.drop (k + 1)).length) :
    (((c.take k) ++ [v - 1]) ++ c.drop (k + 1))[j] =
      if j = k then v - 1 else c[j] := by
  have hklen : (c.take k).length = k := by
    simp [List.length_take]; omega
  have hL1len : (c.take k ++ [v - 1]).length = k + 1 := by
    simp [hklen]
  have hgoal_opt :
      (((c.take k) ++ [v - 1]) ++ c.drop (k + 1))[j]? =
        some (if j = k then v - 1 else c[j]) := by
    rw [List.getElem?_append]
    by_cases hlt : j < k
    · have hjL1 : j < (c.take k ++ [v - 1]).length := by rw [hL1len]; omega
      rw [if_pos hjL1, List.getElem?_append]
      have hjt : j < (c.take k).length := by rw [hklen]; exact hlt
      rw [if_pos hjt, List.getElem?_take, if_pos hlt, List.getElem?_eq_getElem hj]
      rw [if_neg (by omega)]
    · by_cases heq : j = k
      · subst j
        have hkL1 : k < (c.take k ++ [v - 1]).length := by rw [hL1len]; omega
        rw [if_pos hkL1, List.getElem?_append]
        have hnot : ¬ k < (c.take k).length := by rw [hklen]; omega
        rw [if_neg hnot]
        have hzero : k - (c.take k).length = 0 := by rw [hklen]; omega
        rw [hzero]
        simp
      · have hnotL1 : ¬ j < (c.take k ++ [v - 1]).length := by rw [hL1len]; omega
        rw [if_neg hnotL1]
        rw [hL1len, List.getElem?_drop]
        have hsum : k + 1 + (j - (k + 1)) = j := by omega
        rw [hsum, List.getElem?_eq_getElem hj, if_neg (by omega)]
  have hRopt := List.getElem?_eq_getElem (l := ((c.take k ++ [v - 1]) ++ c.drop (k + 1))) hjR
  rw [hRopt] at hgoal_opt
  exact Option.some.inj hgoal_opt

theorem conj_uni {p p' : List Nat} (hp : SortedPos p) (hm : UniMove p p') :
    UniMove (conj p) (conj p') := by
  rcases hm with ⟨A, a, B, rfl, ha, hnext, rfl⟩
  have hsplit := (sortedPos_append_iff (A := A) (B := a :: B)).mp hp
  have hA : SortedPos A := hsplit.1
  have hcons : SortedPos (a :: B) := hsplit.2.1
  have hbound : ∀ x ∈ A, ∀ y ∈ a :: B, y ≤ x := hsplit.2.2
  have hB : SortedPos B := sortedPos_tail hcons
  have hBle_a : ∀ y ∈ B, y ≤ a := fun y hy => sortedPos_head_le hcons hy
  have hBle_pred : ∀ y ∈ B, y ≤ a - 1 := by
    intro y hy
    cases hnext with
    | inl hBempty =>
        subst B; simp at hy
    | inr h =>
        rcases h with ⟨b, Btail, rfl, hb⟩
        have hyb : y ≤ b := by
          rw [List.mem_cons] at hy
          rcases hy with rfl | hyt
          · omega
          · exact sortedPos_head_le hB hyt
        omega
  have hBzero : colCount B (a - 1) = 0 :=
    colCount_eq_zero_of_forall_le hBle_pred
  have hmem_a : a ∈ A ++ a :: B := by simp
  have hhead_le : a ≤ headVal (A ++ a :: B) :=
    sortedPos_mem_le_head hp hmem_a
  let k := a - 1
  let c := conj (A ++ a :: B)
  let c' := conj ((A ++ (if a = 1 then [] else [a - 1])) ++ B)
  let cval := colCount (A ++ a :: B) k
  have hk : k < c.length := by
    simp only [c, conj_length]
    dsimp [k]; omega
  have hkget : c[k] = cval := by
    have htmp := conj_getElem (p := A ++ a :: B) (i := k) (by simpa [c] using hk)
    simpa [c, cval] using htmp
  have hcval_pos : 0 < cval := by
    dsimp [cval]
    rw [colCount_pos_iff_exists_gt]
    exact ⟨a, by simp, by dsimp [k]; omega⟩
  have hnext_col : IsDecNext cval (c.drop (k + 1)) := by
    by_cases hdropnil : c.drop (k + 1) = []
    · exact Or.inl hdropnil
    · right
      cases hdrop : c.drop (k + 1) with
      | nil => exact absurd hdrop hdropnil
      | cons b Btail =>
          refine ⟨b, Btail, rfl, ?_⟩
          have hdlen : 0 < (c.drop (k + 1)).length := by
            rw [hdrop]; simp
          have hk1 : k + 1 < c.length := by
            have hlen := List.length_drop (i := k + 1) (l := c)
            rw [hlen] at hdlen
            omega
          have hdrop_opt : (c.drop (k + 1))[0]? = some b := by rw [hdrop]; simp
          have hdrop_drop : (c.drop (k + 1))[0]? = c[(k + 1) + 0]? :=
            List.getElem?_drop (xs := c) (i := k + 1) (j := 0)
          have hcopt : c[k + 1]? = some b := by
            have hsum : k + 1 + 0 = k + 1 := by omega
            rw [hsum] at hdrop_drop
            exact hdrop_opt.symm.trans hdrop_drop |>.symm
          have hkb : b = c[k + 1] := by
            rcases (List.getElem?_eq_some_iff.mp hcopt) with ⟨_, hceq⟩
            exact hceq.symm
          have hk1eq : k + 1 = a := by dsimp [k]; omega
          have hc_get : c[k + 1] = colCount (A ++ a :: B) (k + 1) :=
            conj_getElem (p := A ++ a :: B) (i := k + 1) (by simpa [c] using hk1)
          have hstrict_base : colCount (A ++ a :: B) a <
              colCount (A ++ a :: B) (a - 1) :=
            colCount_succ_lt_of_mem ha hmem_a
          rw [hkb, hc_get, hk1eq]
          dsimp [cval, k] at *
          omega
  have hsplitc : c = c.take k ++ cval :: c.drop (k + 1) := by
    have hsp := split_at hk
    rw [hkget] at hsp
    exact hsp
  refine ⟨c.take k, cval, c.drop (k + 1), hsplitc, hcval_pos, hnext_col, ?_⟩
  rcases A with _ | ⟨h, Arest⟩
  · -- A = []
    have hc_eq : c = conj (a :: B) := by simp [c]
    have hc'_eq : c' = conj ((if a = 1 then [] else [a - 1]) ++ B) := by
      simp [c']
    have hcval1 : cval = 1 := by
      dsimp [cval, k]
      rw [colCount_cons_zero]
      have hlt : a - 1 < a := by omega
      simp [hBzero, hlt]
    have hc_len : c.length = a := by
      rw [hc_eq, conj_length, headVal_cons]
    have hc'head : headVal ((if a = 1 then [] else [a - 1]) ++ B) = a - 1 := by
      by_cases ha1 : a = 1
      · have hBnil : B = [] := by
          cases B with
          | nil => rfl
          | cons b bs =>
              have hpos := hB.2 b (by simp)
              have hle := hBle_pred b (by simp)
              omega
        have hz : a - 1 = 0 := by omega
        simp [ha1, hBnil, headVal, hz]
      · simp [ha1, headVal]
    have hc'_len : c'.length = k := by
      rw [hc'_eq, conj_length, hc'head]
    have hk1a : k + 1 = a := by dsimp [k]; omega
    have hcdrop_nil : c.drop (k + 1) = [] := by
      apply List.drop_eq_nil_of_le
      rw [hc_len, hk1a]
      omega
    rw [hcval1, if_pos rfl, List.append_nil, hcdrop_nil, List.append_nil]
    have htklen : (c.take k).length = k := by
      rw [List.length_take, Nat.min_eq_left (by omega : k ≤ c.length)]
    apply List.ext_getElem
    · rw [hc'_len, htklen]
    · intro j hj₁ hj₂
      have hjltk : j < k := by rw [hc'_len] at hj₁; exact hj₁
      have hc'_get : c'[j] = colCount ((if a = 1 then [] else [a - 1]) ++ B) j := by
        exact conj_getElem (p := (if a = 1 then [] else [a - 1]) ++ B) (i := j) hj₁
      rw [hc'_get]
      have hcoluni := colCount_uni_eq (A := ([] : List Nat)) (B := B) (a := a) (j := j) ha
      simp only [List.nil_append] at hcoluni
      rw [hcoluni]
      have hne : j ≠ a - 1 := by dsimp [k] at hjltk; omega
      rw [if_neg hne]
      rw [List.getElem_take (xs := c) (j := k) (i := j) (h := hj₂)]
      have hcJ : c[j] = colCount (a :: B) j :=
        conj_getElem (p := a :: B) (i := j) (by
          rw [conj_length, headVal_cons]; omega)
      exact hcJ.symm
  · -- A = h :: Arest
    have hha : a ≤ h := hbound h (by simp) a (by simp)
    have hAcnt_pos : 0 < colCount (h :: Arest) k := by
      rw [colCount_pos_iff_exists_gt]
      exact ⟨h, by simp, by dsimp [k]; omega⟩
    have hcval_eq : cval = colCount (h :: Arest) k + 1 := by
      dsimp [cval]
      rw [colCount_cons_zero]
      have htmp : colCount (Arest ++ a :: B) k =
          colCount Arest k + (colCount B k + (if k < a then 1 else 0)) := by
        rw [colCount_append, colCount_cons_zero]
      rw [htmp]
      have hBzero_k : colCount B k = 0 := by
        apply colCount_eq_zero_of_forall_le
        intro y hy
        have := hBle_pred y hy
        dsimp [k] at *
        omega
      have hka : k < a := by dsimp [k]; omega
      have hkh : k < h := by dsimp [k]; omega
      rw [colCount_cons_zero]
      simp only [hBzero_k, hka, hkh, if_true, Nat.add_zero]
    have hcval2 : 2 ≤ cval := by omega
    have hx'_head : headVal (((h :: Arest) ++ (if a = 1 then [] else [a - 1])) ++ B) = h := by
      simp [headVal]
    have hc_len : c.length = h := by
      have hc_eq' : c = conj (h :: (Arest ++ a :: B)) := rfl
      rw [hc_eq', conj_length, headVal_cons]
    have hc'_len : c'.length = h := by
      have hc'_eq' : c' = conj (((h :: Arest) ++ (if a = 1 then [] else [a - 1])) ++ B) := rfl
      rw [hc'_eq', conj_length, hx'_head]
    have hc_len_eq : c'.length = c.length := by rw [hc'_len, hc_len]
    have hcval_ne1 : cval ≠ 1 := by omega
    rw [if_neg hcval_ne1]
    have htake_len : (c.take k).length = k := by
      rw [List.length_take, Nat.min_eq_left (by omega : k ≤ c.length)]
    have hRlen : (((c.take k ++ [cval - 1]) ++ c.drop (k + 1)).length) = c.length := by
      rw [List.length_append, List.length_append, htake_len, List.length_drop]
      simp only [List.length_singleton]
      have hklt : k + 1 ≤ c.length := by omega
      omega
    apply List.ext_getElem
    · rw [hc_len_eq, hRlen]
    · intro j hj₁ hj₂
      have hjc : j < c.length := by
        rw [hc_len]
        have hjlen : j < (conj (((h :: Arest) ++ (if a = 1 then [] else [a - 1])) ++ B)).length := hj₁
        rw [conj_length, hx'_head] at hjlen
        exact hjlen
      have hjR : j < ((c.take k ++ [cval - 1]) ++ c.drop (k + 1)).length := hj₂
      have hc'_val : c'[j] = colCount (((h :: Arest) ++ (if a = 1 then [] else [a - 1])) ++ B) j :=
        conj_getElem (p := (((h :: Arest) ++ (if a = 1 then [] else [a - 1])) ++ B))
          (i := j) hj₁
      rw [hc'_val]
      have hcoluni := colCount_uni_eq (A := h :: Arest) (B := B) (a := a) (j := j) ha
      rw [hcoluni]
      rw [getElem_replace_keep (c := c) (k := k) (v := cval) (j := j) hk hjc hjR]
      by_cases hjk : j = k
      · subst j
        rw [if_pos rfl, if_pos rfl]
      · rw [if_neg hjk, if_neg hjk]
        have hcJ : c[j] = colCount (((h :: Arest) ++ a :: B)) j :=
          conj_getElem (p := (h :: Arest) ++ a :: B) (i := j) hjc
        rw [hcJ]

theorem total_decAll_le (p : List Nat) :
    total (decAll p) ≤ total p := by
  induction p with
  | nil => simp [decAll]
  | cons a rest ih =>
      unfold decAll
      by_cases ha1 : a = 1
      · simp only [ha1, ↓reduceIte]
        simp [total]
        omega
      · simp only [ha1, ↓reduceIte]
        simp [total]
        omega

theorem total_pileAll_lt {p p' : List Nat}
    (hm : ∃ a rest, p = a :: rest ∧ 1 ≤ a ∧ p' = decAll (a :: rest)) :
    total p' < total p := by
  rcases hm with ⟨a, rest, rfl, ha, rfl⟩
  have hrestle := total_decAll_le rest
  unfold decAll
  by_cases ha1 : a = 1
  · simp only [ha1, ↓reduceIte]
    simp [total] at hrestle ⊢
    omega
  · simp only [ha1, ↓reduceIte]
    simp [total] at hrestle ⊢
    omega

theorem total_pileMove_lt {p p' : List Nat} (h : PileMove p p') :
    total p' < total p := by
  cases h with
  | inl hu => exact total_uni_lt hu
  | inr ha => exact total_pileAll_lt ha

theorem total_colMove_lt {c c' : List Nat} (h : ColMove c c') :
    total c' < total c := by
  cases h with
  | inl hu => exact total_uni_lt hu
  | inr ha =>
      rcases ha with ⟨a, rest, hapos, rfl, rfl⟩
      simp [total]
      omega

def IsP (R : List Nat → List Nat → Prop)
    (hdec : ∀ x y, R x y → total y < total x) (x : List Nat) : Prop :=
  x = [] ∨ ∀ y, R x y → ¬ IsP R hdec y
termination_by total x
decreasing_by
  exact hdec _ _ (by assumption)

def PileP (p : List Nat) : Prop :=
  IsP PileMove (fun x y h => total_pileMove_lt h) p
def ColP (c : List Nat) : Prop :=
  IsP ColMove (fun x y h => total_colMove_lt h) c

theorem isP_nil (R : List Nat → List Nat → Prop)
    (hdec : ∀ x y, R x y → total y < total x) :
    IsP R hdec [] := by
  rw [IsP]
  exact Or.inl rfl

theorem isP_nonempty_iff (R : List Nat → List Nat → Prop)
    (hdec : ∀ x y, R x y → total y < total x)
    {x : List Nat} (hx : x ≠ []) :
    IsP R hdec x ↔ ∀ y, R x y → ¬ IsP R hdec y := by
  rw [IsP]
  simp [hx]

theorem isP_no_move_to_isP (R : List Nat → List Nat → Prop)
    (hdec : ∀ x y, R x y → total y < total x)
    {x y : List Nat} (hx : IsP R hdec x) (hm : R x y) :
    ¬ IsP R hdec y := by
  have hxne : x ≠ [] := by
    intro hnil
    subst x
    have := hdec [] y hm
    simp [total] at this
  have hall := (isP_nonempty_iff R hdec hxne).mp hx
  exact hall y hm

theorem isP_of_options (R : List Nat → List Nat → Prop)
    (hdec : ∀ x y, R x y → total y < total x)
    {x : List Nat} (hx : x ≠ [])
    (h : ∀ y, R x y → ¬ IsP R hdec y) :
    IsP R hdec x :=
  (isP_nonempty_iff R hdec hx).mpr h

theorem sortedPos_pileMove {p p' : List Nat}
    (hp : SortedPos p) (hm : PileMove p p') : SortedPos p' := by
  cases hm with
  | inl hu => exact sortedPos_of_uniMove hp hu
  | inr ha =>
      rcases ha with ⟨a, rest, rfl, ha1, rfl⟩
      exact sortedPos_decAll hp

theorem sortedPos_colMove {c c' : List Nat}
    (hc : SortedPos c) (hm : ColMove c c') : SortedPos c' := by
  cases hm with
  | inl hu => exact sortedPos_of_uniMove hc hu
  | inr ha =>
      rcases ha with ⟨a, rest, hapos, rfl, rfl⟩
      exact sortedPos_tail hc

theorem conj_pileMove {p p' : List Nat}
    (hp : SortedPos p) (hm : PileMove p p') :
    ColMove (conj p) (conj p') := by
  cases hm with
  | inl hu => exact Or.inl (conj_uni hp hu)
  | inr ha =>
      rcases ha with ⟨a, rest, rfl, ha1, rfl⟩
      right
      have hcd := conj_decAll (p := a :: rest) hp
      have hcS : SortedPos (conj (a :: rest)) := conj_sortedPos hp
      cases hc : conj (a :: rest) with
      | nil =>
          have hlen : (conj (a :: rest)).length = a := by
            rw [conj_length, headVal_cons]
          rw [hc] at hlen
          simp at hlen
          omega
      | cons b ctail =>
          refine ⟨b, ctail, ?_, rfl, ?_⟩
          · rw [hc] at hcS
            exact sortedPos_head_pos hcS
          · rw [hcd, hc]
            simp

theorem colMove_lift {p c' : List Nat}
    (hp : SortedPos p) (hm : ColMove (conj p) c') :
    ∃ p', PileMove p p' ∧ c' = conj p' ∧ SortedPos p' := by
  cases hm with
  | inl hu =>
      have hcS : SortedPos (conj p) := conj_sortedPos hp
      have hc'S : SortedPos c' := sortedPos_of_uniMove hcS hu
      have hp'S : SortedPos (conj c') := conj_sortedPos hc'S
      have hrel : UniMove (conj (conj p)) (conj c') := conj_uni hcS hu
      have hrel' : UniMove p (conj c') := by
        rwa [conj_conj hp] at hrel
      exact ⟨conj c', Or.inl hrel', (conj_conj hc'S).symm, hp'S⟩
  | inr ha =>
      rcases ha with ⟨a, rest, hapos, hc, rfl⟩
      cases p with
      | nil =>
          simp [conj] at hc
      | cons b prest =>
          have hbpos : 0 < b := sortedPos_head_pos hp
          have hrel : PileMove (b :: prest) (decAll (b :: prest)) := by
            right
            exact ⟨b, prest, rfl, by omega, rfl⟩
          have hdec := conj_decAll (p := b :: prest) hp
          have hconj : conj (decAll (b :: prest)) = c' := by
            rw [hdec, hc]
            simp
          exact ⟨decAll (b :: prest), hrel, hconj.symm, sortedPos_decAll hp⟩

theorem pileP_iff_colP_conj {p : List Nat} (hp : SortedPos p) :
    PileP p ↔ ColP (conj p) := by
  have main : ∀ n, ∀ p : List Nat, total p = n → SortedPos p →
      (PileP p ↔ ColP (conj p)) := by
    intro n
    refine Nat.strongRecOn n ?_
    intro n ih p hptot hpsorted
    constructor
    · intro hP
      cases p with
      | nil =>
          simp only [conj_nil]
          exact isP_nil ColMove (fun x y h => total_colMove_lt h)
      | cons a rest =>
          have ha : 0 < a := sortedPos_head_pos hpsorted
          have hclen : (conj (a :: rest)).length = a := by
            rw [conj_length, headVal_cons]
          have hcne : conj (a :: rest) ≠ [] := by
            intro hnil
            rw [hnil] at hclen
            simp at hclen
            omega
          apply isP_of_options ColMove (fun x y h => total_colMove_lt h) hcne
          intro c' hcmove
          rcases colMove_lift hpsorted hcmove with ⟨p', hpile, hc', hps'⟩
          have hsmall : total p' < total (a :: rest) := total_pileMove_lt hpile
          have hltn : total p' < n := by
            rw [← hptot]; exact hsmall
          have hiff := ih (total p') hltn p' rfl hps'
          have hnotp : ¬ PileP p' :=
            isP_no_move_to_isP PileMove (fun x y h => total_pileMove_lt h) hP hpile
          intro hC'
          rw [hc'] at hC'
          exact hnotp (hiff.mpr hC')
    · intro hC
      cases p with
      | nil =>
          exact isP_nil PileMove (fun x y h => total_pileMove_lt h)
      | cons a rest =>
          have hne : (a :: rest) ≠ [] := by simp
          apply isP_of_options PileMove (fun x y h => total_pileMove_lt h) hne
          intro p' hpile
          have hps' : SortedPos p' := sortedPos_pileMove hpsorted hpile
          have hsmall : total p' < total (a :: rest) := total_pileMove_lt hpile
          have hltn : total p' < n := by
            rw [← hptot]; exact hsmall
          have hiff := ih (total p') hltn p' rfl hps'
          have hcmove := conj_pileMove hpsorted hpile
          have hnotc : ¬ ColP (conj p') :=
            isP_no_move_to_isP ColMove (fun x y h => total_colMove_lt h) hC hcmove
          intro hP'
          exact hnotc (hiff.mp hP')
  exact main (total p) p rfl hp

theorem append_left_cancel {L A B : List Nat} (h : L ++ A = L ++ B) :
    A = B := by
  induction L with
  | nil => simpa using h
  | cons x xs ih =>
      simp only [List.cons_append] at h
      exact ih (List.cons.inj h).2

theorem append_prefix_decomp {H T A X : List Nat}
    (h : H ++ T = A ++ X) (hlen : H.length ≤ A.length) :
    ∃ C, A = H ++ C ∧ T = C ++ X := by
  induction H generalizing A T X with
  | nil =>
      exact ⟨A, by simp, by simpa using h⟩
  | cons h0 H' ih =>
      cases A with
      | nil => simp at hlen
      | cons a A' =>
          simp only [List.cons_append] at h
          have hinj := List.cons.inj h
          have hha : h0 = a := hinj.1
          have htail : H' ++ T = A' ++ X := hinj.2
          have hlen' : H'.length ≤ A'.length := by simpa using hlen
          obtain ⟨C, hA', hT⟩ := ih htail hlen'
          refine ⟨C, ?_, hT⟩
          rw [hA', hha]
          simp

theorem append_split_of_short {A X P Y : List Nat}
    (h : A ++ X = P ++ Y) (hlen : A.length < P.length) :
    ∃ C, C ≠ [] ∧ P = A ++ C ∧ X = C ++ Y := by
  induction A generalizing P X Y with
  | nil =>
      have hPne : P ≠ [] := by
        intro hP; subst P; simp at hlen
      refine ⟨P, hPne, by simp, ?_⟩
      simpa using h
  | cons a A' ih =>
      cases P with
      | nil => simp at hlen
      | cons p P' =>
          simp only [List.cons_append] at h
          have hinj := List.cons.inj h
          have hap : a = p := hinj.1
          have htail : A' ++ X = P' ++ Y := hinj.2
          have hlen' : A'.length < P'.length := by simpa using hlen
          obtain ⟨C, hne, hP', hX⟩ := ih htail hlen'
          refine ⟨C, hne, ?_, hX⟩
          rw [hP', hap]
          simp

theorem head_move_split {H T A B : List Nat} {a : Nat}
    (hC : H ++ T = A ++ a :: B) (hlen : A.length < H.length) :
    ∃ Hrest, H = A ++ a :: Hrest ∧ B = Hrest ++ T := by
  obtain ⟨C, hne, hH, hX⟩ :=
    append_split_of_short (A := A) (X := a :: B) (P := H) (Y := T) hC.symm hlen
  cases C with
  | nil => exact absurd rfl hne
  | cons c Ctail =>
      simp only [List.cons_append] at hX
      have hinj := List.cons.inj hX
      have hac : a = c := hinj.1
      have hB : B = Ctail ++ T := hinj.2
      refine ⟨Ctail, ?_, hB⟩
      rw [hH, hac]

theorem tail_move_decomp {H T A B : List Nat} {a : Nat}
    (hC : H ++ T = A ++ a :: B) (hlen : H.length ≤ A.length) :
    ∃ AT, A = H ++ AT ∧ T = AT ++ a :: B :=
  append_prefix_decomp (H := H) (T := T) (A := A) (X := a :: B) hC hlen

theorem paired_append {P Q : List Nat}
    (hP : IsPairedTail P) (hQ : IsPairedTail Q) :
    IsPairedTail (P ++ Q) := by
  induction hP with
  | nil => simpa using hQ
  | pair a T hT ih =>
      simp only [List.cons_append]
      exact IsPairedTail.pair a (T ++ Q) ih

theorem paired_cons_inv {t : Nat} {Ttail : List Nat}
    (h : IsPairedTail (t :: Ttail)) :
    ∃ R, Ttail = t :: R ∧ IsPairedTail R := by
  cases h with
  | pair a0 R hR =>
      exact ⟨R, rfl, hR⟩

theorem exists_split_last : ∀ (l : List Nat), l ≠ [] →
    ∃ A a, l = A ++ [a] ∧ lastVal l = a := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons x xs ih =>
      intro hne
      cases xs with
      | nil =>
          refine ⟨[], x, ?_, ?_⟩
          · simp
          · simp [lastVal]
      | cons y ys =>
          have hxs : y :: ys ≠ [] := by simp
          obtain ⟨A, a, hsplit, hlast⟩ := ih hxs
          refine ⟨x :: A, a, ?_, ?_⟩
          · simp [hsplit]
          · have hlast2 : lastVal (x :: y :: ys) = lastVal (y :: ys) := by
              simp only [lastVal, List.getLastD_cons]
            rw [hlast2, hlast]

theorem lastVal_append_single (A : List Nat) (a : Nat) :
    lastVal (A ++ [a]) = a := by
  simp [lastVal]
theorem allEvenExceptLast_append_single_iff (A : List Nat) (a : Nat) :
    AllEvenExceptLast (A ++ [a]) ↔ ∀ x ∈ A, x % 2 = 0 := by
  induction A with
  | nil => simp [AllEvenExceptLast]
  | cons x xs ih =>
      cases xs with
      | nil => simp [AllEvenExceptLast]
      | cons y ys =>
          have ih' : AllEvenExceptLast (y :: (ys ++ [a])) ↔
              ∀ z ∈ (y :: ys), z % 2 = 0 := by
            simpa only [List.cons_append] using ih
          have hlist : (x :: y :: ys) ++ [a] = x :: (y :: (ys ++ [a])) := by simp
          rw [hlist]
          simp only [AllEvenExceptLast]
          rw [ih']
          constructor
          · intro h z hz
            rw [List.mem_cons] at hz
            rcases hz with rfl | hz'
            · exact h.1
            · exact h.2 z hz'
          · intro h
            refine ⟨h x (by simp), ?_⟩
            intro z hz
            exact h z (by simp [hz])

theorem paired_prefix_char {T AT B : List Nat} {a : Nat}
    (hT : IsPairedTail T) (hsplit : T = AT ++ a :: B)
    (ha : 0 < a) (hnext : IsDecNext a B) :
    ∃ P, IsPairedTail P ∧ IsPairedTail B ∧ AT = P ++ [a] := by
  induction hT generalizing AT with
  | nil =>
      cases AT <;> simp at hsplit
  | pair c R hR ih =>
      cases AT with
      | nil =>
          simp only [List.nil_append] at hsplit
          have h1 := List.cons.inj hsplit
          have hca : c = a := h1.1
          have hB : B = c :: R := h1.2.symm
          rw [hB] at hnext
          rcases hnext with hnil | ⟨b, Btail, hbeq, hba⟩
          · simp at hnil
          · have hbinj := List.cons.inj hbeq
            have hbc : c = b := hbinj.1
            omega
      | cons d AT' =>
          simp only [List.cons_append] at hsplit
          have h1 := List.cons.inj hsplit
          have hcd : c = d := h1.1
          have htail : c :: R = AT' ++ a :: B := h1.2
          cases AT' with
          | nil =>
              simp only [List.nil_append] at htail
              have h2 := List.cons.inj htail
              have hca : c = a := h2.1
              have hRB : R = B := h2.2
              refine ⟨[], IsPairedTail.nil, ?_, ?_⟩
              · rw [← hRB]; exact hR
              · have hda : d = a := hcd.symm.trans hca
                simp [hda]
          | cons q AT'' =>
              simp only [List.cons_append] at htail
              have hinj2 := List.cons.inj htail
              have hcq : c = q := hinj2.1
              have hReq : R = AT'' ++ a :: B := hinj2.2
              obtain ⟨P, hP, hB, hAT''⟩ := ih hReq
              refine ⟨c :: c :: P, ?_, hB, ?_⟩
              · exact IsPairedTail.pair c P hP
              · have hdc : d = c := hcd.symm
                have hqc : q = c := hcq.symm
                rw [hAT'', hdc, hqc]
                simp
theorem tail_reply {H T A B : List Nat} {a : Nat} {C' : List Nat}
    (hT : IsPairedTail T) (hTpos : ∀ x ∈ T, 0 < x)
    (hCeq : H ++ T = A ++ a :: B)
    (ha : 0 < a) (hnext : IsDecNext a B)
    (hA : ∃ AT, A = H ++ AT)
    (hC' : C' = A ++ (if a = 1 then [] else [a - 1]) ++ B) :
    ∃ C'' T'', C'' = H ++ T'' ∧ IsPairedTail T'' ∧ UniMove C' C'' := by
  rcases hA with ⟨AT, rfl⟩
  have hsplitT : T = AT ++ a :: B := by
    rw [List.append_assoc] at hCeq
    exact append_left_cancel hCeq
  obtain ⟨P, hP, hB, hAT⟩ := paired_prefix_char hT hsplitT ha hnext
  by_cases ha1 : a = 1
  · have hBnil : B = [] := by
      rcases hnext with hBnil | ⟨b, Btail, hBeq, hba⟩
      · exact hBnil
      · exfalso
        have hbin : b ∈ T := by
          rw [hsplitT, hAT, hBeq]
          simp
        have hbpos : 0 < b := hTpos b hbin
        omega
    subst a
    refine ⟨H ++ P, P, ?_, hP, ?_⟩
    · simp [List.append_assoc]
    · have hC'e : C' = (H ++ P) ++ 1 :: ([] : List Nat) := by
        rw [hC', hAT, hBnil]
        simp [List.append_assoc]
      refine ⟨H ++ P, 1, [], ?_, by omega, Or.inl rfl, ?_⟩
      · exact hC'e
      · simp [List.append_assoc]
  · have ha2 : 2 ≤ a := by omega
    have hC'e : C' = (H ++ P) ++ a :: ([a - 1] ++ B) := by
      rw [hC', hAT]
      simp [ha1, List.append_assoc]
    refine ⟨H ++ (P ++ [a - 1, a - 1] ++ B), P ++ [a - 1, a - 1] ++ B, ?_, ?_, ?_⟩
    · simp [List.append_assoc]
    · have hpair : IsPairedTail ((a - 1) :: (a - 1) :: B) :=
        IsPairedTail.pair (a - 1) B hB
      have hpair' : IsPairedTail ([a - 1, a - 1] ++ B) := by
        simpa using hpair
      have happ := paired_append hP hpair'
      simpa [List.append_assoc] using happ
    · refine ⟨H ++ P, a, [a - 1] ++ B, ?_, ha, ?_, ?_⟩
      · exact hC'e
      · right
        exact ⟨a - 1, B, by simp, by omega⟩
      · simp [ha1, List.append_assoc]

theorem allEvenExceptLast_of_all_even {l : List Nat} (hne : l ≠ [])
    (h : ∀ x ∈ l, x % 2 = 0) : AllEvenExceptLast l := by
  obtain ⟨P, a, hsplit, _⟩ := exists_split_last l hne
  rw [hsplit]
  apply (allEvenExceptLast_append_single_iff P a).mpr
  intro x hx
  apply h x
  rw [hsplit]
  simp [hx]

theorem IsU_reply {C C' : List Nat} (hU : IsU C) (hm : ColMove C C') :
    ∃ C'', ColMove C' C'' ∧ IsU C'' := by
  rcases hU with ⟨hCs, hNice⟩
  cases hNice with
  | type0 T hT =>
      cases hm with
      | inl hu =>
          rcases hu with ⟨A, a, B, hCeq, ha, hnext, hC'eq⟩
          have hTpos : ∀ x ∈ C, 0 < x := hCs.2
          have hCeq' : ([] : List Nat) ++ C = A ++ a :: B := by simpa using hCeq
          obtain ⟨C'', T'', hC''eq, hT''pair, hmreply⟩ :=
            tail_reply hT hTpos hCeq' ha hnext ⟨A, by simp⟩ hC'eq
          have hm_orig : ColMove C C' :=
            Or.inl ⟨A, a, B, hCeq, ha, hnext, hC'eq⟩
          refine ⟨C'', Or.inl hmreply, ⟨?_, ?_⟩⟩
          · have hC's : SortedPos C' := sortedPos_colMove hCs hm_orig
            exact sortedPos_colMove hC's (Or.inl hmreply)
          · rw [hC''eq]
            exact InU.type0 T'' hT''pair
      | inr ha =>
          rcases ha with ⟨a, rest, hapos, hCeq, hC'eq⟩
          have hm_orig : ColMove C C' := Or.inr ⟨a, rest, hapos, hCeq, hC'eq⟩
          cases hT with
          | nil => simp at hCeq
          | pair a0 R hR =>
              have hcons : (a0 :: a0 :: R) = a :: rest := hCeq
              have hinj := List.cons.inj hcons
              have haeq : a0 = a := hinj.1
              have hrest : a0 :: R = rest := hinj.2
              have hmreply : ColMove C' R := by
                right
                refine ⟨a0, R, ?_, ?_, rfl⟩
                · omega
                · rw [hC'eq, hrest]
              refine ⟨R, hmreply, ⟨?_, InU.type0 R hR⟩⟩
              · have hC's : SortedPos C' := sortedPos_colMove hCs hm_orig
                exact sortedPos_colMove hC's hmreply
  | type1 h1 h2 T hle hpos2 hpar hT =>
      have h1pos : 0 < h1 := hCs.2 h1 (by simp)
      have hTpos : ∀ x ∈ T, 0 < x := by
        intro x hx
        exact hCs.2 x (by simp [hx])
      cases hm with
      | inr hall =>
          rcases hall with ⟨a, rest, hapos, hCeq, hC'eq⟩
          have hcons : h1 :: h2 :: T = a :: rest := hCeq
          have hinj := List.cons.inj hcons
          have hrest : h2 :: T = rest := hinj.2
          have hmreply : ColMove C' T := by
            right
            refine ⟨h2, T, hpos2, ?_, rfl⟩
            rw [hC'eq, hrest]
          have hm_orig : ColMove (h1 :: h2 :: T) C' :=
            Or.inr ⟨a, rest, hapos, hCeq, hC'eq⟩
          refine ⟨T, hmreply, ⟨?_, InU.type0 T hT⟩⟩
          · have hC's : SortedPos C' := sortedPos_colMove hCs hm_orig
            exact sortedPos_colMove hC's hmreply
      | inl hu =>
          rcases hu with ⟨A, a, B, hCeq, ha, hnext, hC'eq⟩
          have hm_orig : ColMove (h1 :: h2 :: T) C' :=
            Or.inl ⟨A, a, B, hCeq, ha, hnext, hC'eq⟩
          by_cases hshort : A.length < 2
          · have hHsplit := head_move_split (H := [h1, h2]) (T := T) (A := A) (B := B)
              (a := a) (by simpa using hCeq) (by simpa using hshort)
            rcases hHsplit with ⟨Hrest, hHeq, hBeq⟩
            cases A with
            | nil =>
                simp only [List.nil_append] at hHeq
                have hHinj := List.cons.inj hHeq
                have ha1 : a = h1 := hHinj.1.symm
                have hHrest : [h2] = Hrest := hHinj.2
                have hBcons : B = h2 :: T := by
                  rw [← hHrest] at hBeq
                  simpa using hBeq
                have hh2lt : h2 < a := by
                  rcases hnext with hBnil | ⟨b, Btail, hbeq, hba⟩
                  · rw [hBcons] at hBnil; simp at hBnil
                  · rw [hBcons] at hbeq
                    have hbinj := List.cons.inj hbeq
                    have hb2 : b = h2 := hbinj.1.symm
                    omega
                have ha_ge : h2 + 2 ≤ a := by
                  have hmod : a % 2 = h2 % 2 := by
                    rw [ha1]; exact hpar
                  omega
                have hane1 : a ≠ 1 := by omega
                have ha2pos : 0 < a - 1 := by omega
                have ha1pos : 0 < a - 2 := by omega
                have hC'form : C' = (a - 1) :: (h2 :: T) := by
                  rw [hC'eq]
                  simp [hane1, hBcons]
                have hmreply : ColMove C' ((a - 2) :: h2 :: T) := by
                  left
                  refine ⟨[], a - 1, h2 :: T, ?_, ha2pos, ?_, ?_⟩
                  · simpa using hC'form
                  · right
                    exact ⟨h2, T, rfl, by omega⟩
                  · have hane1' : a - 1 ≠ 1 := by omega
                    have hsub : a - 1 - 1 = a - 2 := by omega
                    simp [hane1', hsub]
                have hInU'' : InU ((a - 2) :: h2 :: T) := by
                  apply InU.type1 (a - 2) h2 T
                  · omega
                  · exact hpos2
                  · have hmod : a % 2 = h2 % 2 := by rw [ha1]; exact hpar
                    omega
                  · exact hT
                refine ⟨(a - 2) :: h2 :: T, hmreply, ⟨?_, hInU''⟩⟩
                · have hC's : SortedPos C' := sortedPos_colMove hCs hm_orig
                  exact sortedPos_colMove hC's hmreply
            | cons x xs =>
                have hxs_nil : xs = [] := by
                  have hlen : xs.length + 1 < 2 := by simpa using hshort
                  exact List.eq_nil_of_length_eq_zero (by omega)
                subst xs
                simp only [List.cons_append] at hHeq
                have hHinj := List.cons.inj hHeq
                have hx1 : x = h1 := hHinj.1.symm
                have h2eq : [h2] = a :: Hrest := hHinj.2
                have h2inj := List.cons.inj h2eq
                have h2a : h2 = a := h2inj.1
                have hHrestnil : Hrest = [] := h2inj.2.symm
                have hBeq' : B = T := by
                  rw [hBeq, hHrestnil]
                  simp
                have haeq2 : a = h2 := h2a.symm
                by_cases h2one : h2 = 1
                · -- h2 = 1, reply ALL to empty
                  have hTnil : T = [] := by
                    rcases hnext with hTnil | ⟨b, Btail, hbeq, hba⟩
                    · rw [hBeq'] at hTnil; exact hTnil
                    · exfalso
                      rw [hBeq'] at hbeq
                      have hbT : b ∈ T := by
                        rw [hbeq]; simp
                      have hbpos : 0 < b := hTpos b hbT
                      have hba' : b < 1 := by omega
                      omega
                  have hC'form : C' = h1 :: [] := by
                    rw [hC'eq]
                    simp [haeq2, h2one, hBeq', hTnil, hx1]
                  have hmreply : ColMove C' [] := by
                    right
                    refine ⟨h1, [], h1pos, hC'form, rfl⟩
                  have hInU'' : InU ([] : List Nat) := InU.type0 [] IsPairedTail.nil
                  refine ⟨[], hmreply, ⟨?_, hInU''⟩⟩
                  · have hC's : SortedPos C' := sortedPos_colMove hCs hm_orig
                    exact sortedPos_colMove hC's hmreply
                · -- h2 ≥ 2
                  have h2ge : 2 ≤ h2 := by omega
                  have h1ne1 : h1 ≠ 1 := by omega
                  have h1dec : 0 < h1 - 1 := by omega
                  have h2dec : 0 < h2 - 1 := by omega
                  have h2ne1 : h2 ≠ 1 := by omega
                  have hC'form : C' = h1 :: ((h2 - 1) :: T) := by
                    rw [hC'eq]
                    simp [haeq2, h2ne1, hBeq', hx1]
                  have hmreply : ColMove C' ((h1 - 1) :: (h2 - 1) :: T) := by
                    left
                    refine ⟨[], h1, (h2 - 1) :: T, ?_, h1pos, ?_, ?_⟩
                    · simpa using hC'form
                    · right
                      exact ⟨h2 - 1, T, rfl, by omega⟩
                    · have hsub : h1 - 1 = h1 - 1 := rfl
                      simp [h1ne1]
                  have hInU'' : InU ((h1 - 1) :: (h2 - 1) :: T) := by
                    apply InU.type1 (h1 - 1) (h2 - 1) T
                    · omega
                    · exact h2dec
                    · omega
                    · exact hT
                  refine ⟨(h1 - 1) :: (h2 - 1) :: T, hmreply, ⟨?_, hInU''⟩⟩
                  · have hC's : SortedPos C' := sortedPos_colMove hCs hm_orig
                    exact sortedPos_colMove hC's hmreply
          · have hlen : ([h1, h2] : List Nat).length ≤ A.length := by
              simp at hshort ⊢
              omega
            have hCeq' : ([h1, h2] : List Nat) ++ T = A ++ a :: B := by
              simpa using hCeq
            have htaildecomp := tail_move_decomp (H := [h1, h2]) (T := T) (A := A) (B := B)
              (a := a) hCeq' hlen
            rcases htaildecomp with ⟨AT, hA, hTsplit⟩
            obtain ⟨C'', T'', hC''eq, hT''pair, hmreply⟩ :=
              tail_reply hT hTpos hCeq' ha hnext ⟨AT, hA⟩ hC'eq
            refine ⟨C'', Or.inl hmreply, ⟨?_, ?_⟩⟩
            · have hC's : SortedPos C' := sortedPos_colMove hCs hm_orig
              exact sortedPos_colMove hC's (Or.inl hmreply)
            · rw [hC''eq]
              exact InU.type1 h1 h2 T'' hle hpos2 hpar hT''pair
  | type2 H T hlen3 heven hlast_ge hpar hT =>
      have hTpos : ∀ x ∈ T, 0 < x := by
        intro x hx
        exact hCs.2 x (by rw [List.mem_append]; right; exact hx)
      have hH_le_T : ∀ x ∈ H, ∀ y ∈ T, y ≤ x := by
        have hs := (sortedPos_append_iff (A := H) (B := T)).mp hCs
        exact hs.2.2
      have hHne : H ≠ [] := by
        intro hnil; rw [hnil] at hlen3; simp at hlen3
      obtain ⟨Hinit, h, hHsplit, hlastval⟩ := exists_split_last H hHne
      have hEvenInit : ∀ x ∈ Hinit, x % 2 = 0 := by
        have hev : AllEvenExceptLast (Hinit ++ [h]) := by
          rw [← hHsplit]; exact heven
        exact (allEvenExceptLast_append_single_iff Hinit h).mp hev
      have hInitlen : Hinit.length = H.length - 1 := by
        have hlen := congrArg List.length hHsplit
        simp at hlen
        omega
      have hInitlen2 : 2 ≤ Hinit.length := by omega
      have hhg : H.length ≤ h := by
        rw [hlastval] at hlast_ge
        exact hlast_ge
      have hhp : h % 2 = H.length % 2 := by
        rw [hlastval] at hpar
        exact hpar
      have hhpos : 0 < h := by omega
      cases hm with
      | inr hall =>
          rcases hall with ⟨a, rest, hapos, hCeq, hC'eq⟩
          have hm_orig : ColMove (H ++ T) C' :=
            Or.inr ⟨a, rest, hapos, hCeq, hC'eq⟩
          cases Hinit with
          | nil => simp at hInitlen2
          | cons h1 Htail =>
              have hHtail_len_pos : 0 < Htail.length := by
                simp only [List.length_cons] at hInitlen2
                omega
              have hHtail_even : ∀ x ∈ Htail, x % 2 = 0 := by
                intro x hx
                exact hEvenInit x (by simp [hx])
              have hCform : H ++ T = h1 :: ((Htail ++ [h]) ++ T) := by
                rw [hHsplit]
                simp [List.append_assoc]
              have heq : h1 :: ((Htail ++ [h]) ++ T) = a :: rest := by
                rw [← hCform]; exact hCeq
              have hinj := List.cons.inj heq
              have hrest_eq : rest = (Htail ++ [h]) ++ T := hinj.2.symm
              have hC'form_base : C' = (Htail ++ [h]) ++ T := by
                rw [hC'eq, hrest_eq]
              have hHlen_eq : H.length = Htail.length + 2 := by
                rw [hHsplit]; simp
              by_cases hdec : IsDecNext h T
              · -- reply UNI on the last head element
                let C'' := (Htail ++ [h - 1]) ++ T
                have hneq1 : h ≠ 1 := by omega
                have hC'form : C' = Htail ++ h :: T := by
                  rw [hC'form_base]
                  simp [List.append_assoc]
                have hmreply : ColMove C' C'' := by
                  left
                  refine ⟨Htail, h, T, hC'form, hhpos, hdec, ?_⟩
                  simp only [C'']
                  rw [if_neg hneq1]
                by_cases hHtail1 : Htail.length = 1
                · -- r = 3, head becomes Type 1
                  cases Htail with
                  | nil => simp at hHtail1
                  | cons x xs =>
                      have hxs : xs = [] := by
                        cases xs with
                        | nil => rfl
                        | cons y ys => simp at hHtail1
                      subst xs
                      have hC''form : C'' = x :: ((h - 1) :: T) := by
                        simp only [C'']
                        simp [List.append_assoc]
                      have hC's : SortedPos C' := sortedPos_colMove hCs hm_orig
                      have hC''s : SortedPos C'' := sortedPos_colMove hC's hmreply
                      have hxge : h - 1 ≤ x := by
                        rw [hC''form] at hC''s
                        exact sortedPos_head_le (a := x) (rest := (h - 1) :: T) hC''s (by simp)
                      have hh1pos : 0 < h - 1 := by omega
                      have hxeven : x % 2 = 0 := hHtail_even x (by simp)
                      have hxpar : x % 2 = (h - 1) % 2 := by
                        have hr3 : H.length = 3 := by rw [hHlen_eq]; simp
                        have hhodd : h % 2 = 1 := by rw [hhp, hr3]
                        omega
                      have hInU'' : InU C'' := by
                        rw [hC''form]
                        exact InU.type1 x (h - 1) T hxge hh1pos hxpar hT
                      exact ⟨C'', hmreply, ⟨hC''s, hInU''⟩⟩
                · -- r ≥ 4, head becomes Type 2
                  have hHtail_ge2 : 2 ≤ Htail.length := by omega
                  have hHnewlen_ge3 : 3 ≤ (Htail ++ [h - 1]).length := by
                    rw [List.length_append]; simp; omega
                  have hHnew_even : AllEvenExceptLast (Htail ++ [h - 1]) := by
                    apply (allEvenExceptLast_append_single_iff Htail (h - 1)).mpr
                    exact hHtail_even
                  have hHnew_last : lastVal (Htail ++ [h - 1]) = h - 1 :=
                    lastVal_append_single Htail (h - 1)
                  have hHnew_len : (Htail ++ [h - 1]).length = H.length - 1 := by
                    rw [List.length_append, hHlen_eq]; simp
                  have hHnew_ge : (Htail ++ [h - 1]).length ≤ lastVal (Htail ++ [h - 1]) := by
                    rw [hHnew_last, hHnew_len]; omega
                  have hHnew_par : lastVal (Htail ++ [h - 1]) % 2 =
                      (Htail ++ [h - 1]).length % 2 := by
                    rw [hHnew_last, hHnew_len]
                    have := hhp; omega
                  have hInU'' : InU C'' := by
                    simp only [C'']
                    apply InU.type2 (Htail ++ [h - 1]) T
                    · exact hHnewlen_ge3
                    · exact hHnew_even
                    · exact hHnew_ge
                    · exact hHnew_par
                    · exact hT
                  have hC's : SortedPos C' := sortedPos_colMove hCs hm_orig
                  have hC''s : SortedPos C'' := sortedPos_colMove hC's hmreply
                  exact ⟨C'', hmreply, ⟨hC''s, hInU''⟩⟩
              · -- head of T equals h; T = h :: h :: R
                have hTne : T ≠ [] := by
                  intro hnil; subst T
                  exact hdec (Or.inl rfl)
                cases T with
                | nil => exact absurd rfl hTne
                | cons t Ttail =>
                    have hmemh : h ∈ H := by rw [hHsplit]; simp
                    have ht_le_h : t ≤ h := hH_le_T h hmemh t (by simp)
                    have ht_eq : t = h := by
                      by_cases hlt : t < h
                      · exact absurd (Or.inr ⟨t, Ttail, rfl, hlt⟩) hdec
                      · omega
                    obtain ⟨R, hTtail, hR⟩ := paired_cons_inv hT
                    have hTeq : (t :: Ttail) = h :: h :: R := by
                      rw [ht_eq]; rw [hTtail]; rw [ht_eq]
                    by_cases hHtail1 : Htail.length = 1
                    · -- r = 3
                      cases Htail with
                      | nil => simp at hHtail1
                      | cons x xs =>
                          have hxs : xs = [] := by
                            cases xs with
                            | nil => rfl
                            | cons y ys => simp at hHtail1
                          subst xs
                          -- C' = x :: (h :: (t :: Ttail))
                          have hC'formx : C' = x :: (h :: (t :: Ttail)) := by
                            rw [hC'form_base, List.append_assoc]
                            simp
                          have hC's : SortedPos C' := sortedPos_colMove hCs hm_orig
                          have hC's_form : SortedPos (x :: h :: (t :: Ttail)) := by
                            rwa [hC'formx] at hC's
                          have hxpos : 0 < x := sortedPos_head_pos hC's_form
                          have hh_le_x : h ≤ x :=
                            sortedPos_head_le (a := x) (rest := h :: (t :: Ttail)) hC's_form (by simp)
                          have hxeven : x % 2 = 0 := hHtail_even x (by simp)
                          have hr3 : H.length = 3 := by rw [hHlen_eq]; simp
                          have hhodd : h % 2 = 1 := by rw [hhp, hr3]
                          have hh_lt_x : h < x := by omega
                          have hxne1 : x ≠ 1 := by omega
                          have hxdecpos : 0 < x - 1 := by omega
                          let C'' := (x - 1) :: (h :: (t :: Ttail))
                          have hmreply : ColMove C' C'' := by
                            left
                            refine ⟨[], x, h :: (t :: Ttail), ?_, hxpos, ?_, ?_⟩
                            · simpa using hC'formx
                            · right
                              exact ⟨h, (t :: Ttail), rfl, hh_lt_x⟩
                            · simp only [C'']
                              simp [hxne1]
                          have hparx : (x - 1) % 2 = h % 2 := by omega
                          have hInU'' : InU C'' := by
                            simp only [C'']
                            exact InU.type1 (x - 1) h (t :: Ttail) (by omega) hhpos hparx hT
                          have hC''s : SortedPos C'' := sortedPos_colMove hC's hmreply
                          exact ⟨C'', hmreply, ⟨hC''s, hInU''⟩⟩
                    · -- r ≥ 4, reply ALL again
                      have hHtail_ge2 : 2 ≤ Htail.length := by omega
                      cases Htail with
                      | nil => simp at hHtail_ge2
                      | cons x2 Htail2 =>
                          have hHtail2_ne : Htail2 ≠ [] := by
                            intro hnil; subst Htail2
                            simp at hHtail_ge2
                          cases Htail2 with
                          | nil => simp at hHtail2_ne
                          | cons x3 Htail3 =>
                              -- H.tail = x2 :: ((x3 :: Htail3) ++ [h])
                              have hHtail2_even : ∀ z ∈ (x3 :: Htail3), z % 2 = 0 := by
                                intro z hz
                                exact hHtail_even z (by simp [hz])
                              let Hnew := (x3 :: Htail3) ++ [h]
                              have hC'form_new : C' = x2 :: (Hnew ++ (t :: Ttail)) := by
                                rw [hC'form_base]
                                simp only [Hnew]
                                simp [List.append_assoc]
                              have hx2pos : 0 < x2 := by
                                have hmem : x2 ∈ H := by
                                  rw [hHsplit]
                                  simp
                                exact hCs.2 x2 (by rw [List.mem_append]; left; exact hmem)
                              let C'' := Hnew ++ (t :: Ttail)
                              have hmreply : ColMove C' C'' := by
                                right
                                refine ⟨x2, C'', hx2pos, hC'form_new, rfl⟩
                              by_cases hHtail3nil : Htail3 = []
                              · -- r = 4, new head Type 1 [x3, h]
                                have hC''form : C'' = (x3 :: []) ++ h :: (t :: Ttail) := by
                                  simp only [C'', Hnew]
                                  simp [hHtail3nil]
                                have hnewform : Hnew = [x3, h] := by
                                  simp only [Hnew]; simp [hHtail3nil]
                                have hC''form' : C'' = x3 :: (h :: (t :: Ttail)) := by
                                  simp only [C'', Hnew]; simp [hHtail3nil]
                                have hC's : SortedPos C' := sortedPos_colMove hCs hm_orig
                                have hC''s : SortedPos C'' := sortedPos_colMove hC's hmreply
                                have hC''s_form : SortedPos (x3 :: h :: (t :: Ttail)) := by
                                  rwa [hC''form'] at hC''s
                                have hh_le_x3 : h ≤ x3 :=
                                  sortedPos_head_le (a := x3) (rest := h :: (t :: Ttail)) hC''s_form (by simp)
                                have hx3even : x3 % 2 = 0 := by
                                  exact hHtail2_even x3 (by simp)
                                have hr4 : H.length = 4 := by
                                  rw [hHsplit, hHtail3nil]
                                  simp
                                have hheven : h % 2 = 0 := by rw [hhp, hr4]
                                have hparx3 : x3 % 2 = h % 2 := by omega
                                have hInU'' : InU C'' := by
                                  rw [hC''form']
                                  exact InU.type1 x3 h (t :: Ttail) hh_le_x3 hhpos hparx3 hT
                                exact ⟨C'', hmreply, ⟨hC''s, hInU''⟩⟩
                              · -- r ≥ 5, new head Type 2
                                have hHnew_len_ge3 : 3 ≤ Hnew.length := by
                                  have hHtail3_pos : 0 < Htail3.length := by
                                    cases Htail3 with
                                    | nil => contradiction
                                    | cons _ _ => simp
                                  simp only [Hnew, List.length_append]
                                  simp
                                  omega
                                have hHnew_even : AllEvenExceptLast Hnew := by
                                  apply (allEvenExceptLast_append_single_iff (x3 :: Htail3) h).mpr
                                  exact hHtail2_even
                                have hHnew_last : lastVal Hnew = h := lastVal_append_single (x3 :: Htail3) h
                                have hHnew_len : Hnew.length = H.length - 2 := by
                                  suffices H.length = Hnew.length + 2 by omega
                                  rw [hHlen_eq]
                                  simp only [Hnew]
                                  simp [List.append_assoc]
                                have hHnew_ge : Hnew.length ≤ lastVal Hnew := by
                                  rw [hHnew_last, hHnew_len]; omega
                                have hHnew_par : lastVal Hnew % 2 = Hnew.length % 2 := by
                                  rw [hHnew_last, hHnew_len]; have := hhp; omega
                                have hInU'' : InU C'' := by
                                  simp only [C'']
                                  exact InU.type2 Hnew (t :: Ttail) hHnew_len_ge3 hHnew_even hHnew_ge hHnew_par hT
                                have hC's : SortedPos C' := sortedPos_colMove hCs hm_orig
                                have hC''s : SortedPos C'' := sortedPos_colMove hC's hmreply
                                exact ⟨C'', hmreply, ⟨hC''s, hInU''⟩⟩
      | inl hu =>
          rcases hu with ⟨A, a, B, hCeq, ha, hnext, hC'eq⟩
          have hm_orig : ColMove (H ++ T) C' :=
            Or.inl ⟨A, a, B, hCeq, ha, hnext, hC'eq⟩
          cases Hinit with
          | nil => simp at hInitlen2
          | cons h1 Htail =>
              have hHtail_len_pos : 0 < Htail.length := by
                simp only [List.length_cons] at hInitlen2
                omega
              have hHtail_even : ∀ x ∈ Htail, x % 2 = 0 := by
                intro x hx
                exact hEvenInit x (by simp [hx])
              have hHsplit' : H = h1 :: (Htail ++ [h]) := by
                rw [hHsplit]; simp
              have hHlen_eq' : H.length = Htail.length + 2 := by
                rw [hHsplit']; simp
              have hh1pos : 0 < h1 := by
                have hmem : h1 ∈ H ++ T := by
                  rw [List.mem_append]; left; rw [hHsplit']; simp
                exact hCs.2 h1 hmem
              by_cases hlenA : A.length < H.length
              · -- head move
                obtain ⟨Hrest, hHdec, hB⟩ :=
                  head_move_split (H := H) (T := T) (A := A) (B := B)
                    (a := a) hCeq hlenA
                have hEq : A ++ a :: Hrest = (h1 :: Htail) ++ [h] := by
                  rw [← hHdec, hHsplit']; simp
                have hHrest_len : A.length ≤ Htail.length + 1 := by
                  have := hlenA; rw [hHlen_eq'] at this; omega
                by_cases hltInit : A.length < Htail.length + 1
                · -- selected inside Hinit
                  obtain ⟨Cmid, hCmidne, hInitSplit, hXsplit⟩ :=
                    append_split_of_short (A := A) (X := a :: Hrest)
                      (P := h1 :: Htail) (Y := [h]) hEq hltInit
                  cases Cmid with
                  | nil => exact absurd rfl hCmidne
                  | cons c Ctail =>
                      simp only [List.cons_append] at hXsplit
                      have hinjC := List.cons.inj hXsplit
                      have hca : a = c := hinjC.1
                      have hHrest_eq : Hrest = Ctail ++ [h] := hinjC.2
                      -- Hinit = A ++ a :: Ctail = h1 :: Htail
                      have hInitSplit' : (h1 :: Htail) = A ++ a :: Ctail := by
                        rw [hInitSplit, hca]
                      have ha_mem_Hinit : a ∈ h1 :: Htail := by
                        rw [hInitSplit']; simp
                      have ha_even : a % 2 = 0 := hEvenInit a ha_mem_Hinit
                      have ha_pos : 0 < a := by
                        have hmem : a ∈ H ++ T := by
                          rw [hHdec]; simp
                        exact hCs.2 a hmem
                      cases Ctail with
                      | nil =>
                          -- Hrest = [h], next is h
                          have hHrest_eq' : Hrest = [h] := by
                            simp [hHrest_eq]
                          have hBform : B = h :: T := by
                            rw [hB, hHrest_eq']; simp
                          have hh_lt_a : h < a := by
                            rcases hnext with hBnil | ⟨b, Btail, hbeq, hba⟩
                            · rw [hBform] at hBnil; simp at hBnil
                            · rw [hBform] at hbeq
                              have hbinj := List.cons.inj hbeq
                              have hbh : b = h := hbinj.1.symm
                              omega
                          have hA_even : ∀ x ∈ A, x % 2 = 0 := by
                            intro x hx
                            have hxm : x ∈ h1 :: Htail := by
                              rw [hInitSplit']; simp [hx]
                            exact hEvenInit x hxm
                          have hA_sorted_pos : ∀ x ∈ A, 0 < x := by
                            intro x hx
                            have hxm : x ∈ H ++ T := by
                              rw [hHdec]; simp [hx]
                            exact hCs.2 x hxm
                          by_cases hsame : a - 1 > h
                          · -- reply UNI at same position again
                            let Hnew := A ++ (a - 2) :: [h]
                            let C'' := Hnew ++ T
                            have hC'form : C' = A ++ (a - 1) :: (h :: T) := by
                              rw [hC'eq]
                              have hane1 : a ≠ 1 := by omega
                              rw [if_neg hane1, hBform]
                              simp [List.append_assoc]
                            have ha2pos : 0 < a - 1 := by omega
                            have hdec' : IsDecNext (a - 1) (h :: T) :=
                              Or.inr ⟨h, T, rfl, hsame⟩
                            have hane1' : a - 1 ≠ 1 := by omega
                            have hsub : a - 1 - 1 = a - 2 := by omega
                            have hmreply : ColMove C' C'' := by
                              left
                              refine ⟨A, a - 1, h :: T, hC'form, by omega, hdec', ?_⟩
                              simp only [C'', Hnew]
                              rw [if_neg hane1']
                              simp only [hsub]
                              simp [List.append_assoc]
                            have hHnew_even : AllEvenExceptLast Hnew := by
                              have hpre_even : ∀ x ∈ A ++ [(a - 2)], x % 2 = 0 := by
                                intro x hx
                                rw [List.mem_append] at hx
                                rcases hx with hx | hx
                                · exact hA_even x hx
                                · simp at hx; subst x; omega
                              have hnew_eq : Hnew = (A ++ [a - 2]) ++ [h] := by
                                simp only [Hnew]; simp [List.append_assoc]
                              rw [hnew_eq]
                              apply (allEvenExceptLast_append_single_iff (A ++ [a - 2]) h).mpr
                              exact hpre_even
                            have hHnew_len_eq : Hnew.length = H.length := by
                              have hlenAeq : A.length = Htail.length := by
                                have hlen := congrArg List.length hInitSplit'
                                simp at hlen
                                omega
                              simp only [Hnew, List.length_append, List.length_cons,
                                List.length_nil, Nat.add_zero, hHlen_eq', hlenAeq]
                            have hHnew_len_ge3 : 3 ≤ Hnew.length := by omega
                            have hHnew_last : lastVal Hnew = h := by
                              have hnew_eq : Hnew = (A ++ [a - 2]) ++ [h] := by
                                simp only [Hnew]; simp [List.append_assoc]
                              rw [hnew_eq]
                              exact lastVal_append_single (A ++ [a - 2]) h
                            have hHnew_ge : Hnew.length ≤ lastVal Hnew := by
                              rw [hHnew_last, hHnew_len_eq]; exact hhg
                            have hHnew_par : lastVal Hnew % 2 = Hnew.length % 2 := by
                              rw [hHnew_last, hHnew_len_eq]; exact hhp
                            have hInU'' : InU C'' := by
                              simp only [C'']
                              exact InU.type2 Hnew T hHnew_len_ge3 hHnew_even hHnew_ge hHnew_par hT
                            have hC's : SortedPos C' := sortedPos_colMove hCs hm_orig
                            have hC''s : SortedPos C'' := sortedPos_colMove hC's hmreply
                            exact ⟨C'', hmreply, ⟨hC''s, hInU''⟩⟩
                          · -- special case a = h + 1
                            have ha_eq : a = h + 1 := by omega
                            have hHlength_odd : H.length % 2 = 1 := by
                              have hhmod : h % 2 = 1 := by omega
                              have := hhp; omega
                            -- A is nonempty because H.length >= 3 and a,h are last two
                            have hA_len_pos : 0 < A.length := by
                              have hlenEq : H.length = A.length + 2 := by
                                rw [hHdec, hHrest_eq']; simp
                              omega
                            cases A with
                            | nil => simp at hA_len_pos
                            | cons a0 Atail =>
                                -- C' = a0 :: (Atail ++ [h, h] ++ T)
                                have hC'form : C' = a0 :: (Atail ++ ([h, h] ++ T)) := by
                                  rw [hC'eq]
                                  have hane1 : a ≠ 1 := by omega
                                  have hsubh : a - 1 = h := by omega
                                  simp [hane1, hsubh, hBform, hHrest_eq', List.append_assoc]
                                let Tnew := [h, h] ++ T
                                let C'' := Atail ++ Tnew
                                have hTnew_pair : IsPairedTail Tnew := by
                                  have hp : IsPairedTail (h :: h :: T) := IsPairedTail.pair h T hT
                                  simpa [Tnew] using hp
                                have hmreply : ColMove C' C'' := by
                                  right
                                  refine ⟨a0, C'', ?_, hC'form, rfl⟩
                                  have hmem : a0 ∈ H ++ T := by
                                    rw [hHdec]; simp
                                  exact hCs.2 a0 hmem
                                have hC's : SortedPos C' := sortedPos_colMove hCs hm_orig
                                have hC''s : SortedPos C'' := sortedPos_colMove hC's hmreply
                                have hAall_even : ∀ x ∈ Atail, x % 2 = 0 := by
                                  intro x hx
                                  have hmemA : x ∈ a0 :: Atail := by simp [hx]
                                  exact hA_even x hmemA
                                have hHnew_len_eq : Atail.length = H.length - 3 := by
                                  have hlenH : H.length = Atail.length + 3 := by
                                    rw [hHdec, hHrest_eq']; simp [List.append_assoc]
                                  omega
                                by_cases hr3 : H.length = 3
                                · -- Type 0 with tail [h,h] ++ T
                                  have hAtail_nil : Atail = [] := by
                                    have hlen0 : Atail.length = 0 := by omega
                                    exact List.eq_nil_of_length_eq_zero hlen0
                                  subst Atail
                                  have hC''form : C'' = Tnew := by simp [C'']
                                  have hInU'' : InU C'' := by
                                    rw [hC''form]
                                    exact InU.type0 Tnew hTnew_pair
                                  exact ⟨C'', hmreply, ⟨by rw [hC''form]; exact hC''s, hInU''⟩⟩
                                · by_cases hr5 : H.length = 5
                                  · -- Type 1 new head Atail of length 2
                                    have hAtail_len : Atail.length = 2 := by omega
                                    cases Atail with
                                    | nil => simp at hAtail_len
                                    | cons p1 ptail =>
                                        cases ptail with
                                        | nil => simp at hAtail_len
                                        | cons p2 prest =>
                                            have hprest_nil : prest = [] := by
                                              simp only [List.length_cons] at hAtail_len
                                              exact List.eq_nil_of_length_eq_zero (by omega)
                                            subst prest
                                            have hC''form : C'' = p1 :: (p2 :: Tnew) := by
                                              simp [C'', List.append_assoc]
                                            have hC''s_form : SortedPos (p1 :: p2 :: Tnew) := by
                                              rwa [hC''form] at hC''s
                                            have hle12 : p2 ≤ p1 :=
                                              sortedPos_head_le (a := p1) (rest := p2 :: Tnew) hC''s_form (by simp)
                                            have hp2pos : 0 < p2 := by
                                              exact hC''s_form.2 p2 (by simp)
                                            have hp1_even : p1 % 2 = 0 := by
                                              apply hAall_even
                                              simp
                                            have hp2_even : p2 % 2 = 0 := by
                                              apply hAall_even
                                              simp
                                            have hpar12 : p1 % 2 = p2 % 2 := by omega
                                            have hInU'' : InU C'' := by
                                              rw [hC''form]
                                              exact InU.type1 p1 p2 Tnew hle12 hp2pos hpar12 hTnew_pair
                                            exact ⟨C'', hmreply, ⟨hC''s, hInU''⟩⟩
                                  · -- Type 2 with head Atail
                                    have hHlen_ge6 : 6 ≤ H.length := by omega
                                    have hHodd : H.length % 2 = 1 := hHlength_odd
                                    have hAtail_len_ge3 : 3 ≤ Atail.length := by omega
                                    have hAtail_ne : Atail ≠ [] := by
                                      intro h0; rw [h0] at hAtail_len_ge3; simp at hAtail_len_ge3
                                    have hAtail_even_last : AllEvenExceptLast Atail := by
                                      apply allEvenExceptLast_of_all_even
                                      · intro hnil; rw [hnil] at hAtail_len_ge3; simp at hAtail_len_ge3
                                      · exact hAall_even
                                    have hlastAtail_ge : Atail.length ≤ lastVal Atail := by
                                      obtain ⟨Pat, av, hAtSplit, hAtLast⟩ :=
                                        exists_split_last Atail hAtail_ne
                                      have hv_mem_Atail : av ∈ Atail := by
                                        rw [hAtSplit]; simp
                                      have hv_even : av % 2 = 0 := hAall_even av hv_mem_Atail
                                      have hC''s_here : SortedPos C'' := hC''s
                                      have hAt_ge_T : ∀ x ∈ Atail, ∀ y ∈ Tnew, y ≤ x :=
                                        ((sortedPos_append_iff (A := Atail) (B := Tnew)).mp hC''s_here).2.2
                                      have hh_mem_Tnew : h ∈ Tnew := by simp [Tnew]
                                      have hh_le_av : h ≤ av := hAt_ge_T av hv_mem_Atail h hh_mem_Tnew
                                      have hAt_len_le : Atail.length ≤ H.length := by omega
                                      have hlen_ge : H.length ≤ h := hhg
                                      omega
                                    have hAt_len_ge2 : 2 ≤ Atail.length := by omega
                                    have hlastAtail_par : lastVal Atail % 2 = Atail.length % 2 := by
                                      obtain ⟨Pat, av, hAtSplit, hAtLast⟩ :=
                                        exists_split_last Atail hAtail_ne
                                      have hv_mem_Atail : av ∈ Atail := by
                                        rw [hAtSplit]; simp
                                      have hv_even : av % 2 = 0 := hAall_even av hv_mem_Atail
                                      rw [hAtLast, hHnew_len_eq]
                                      have : H.length % 2 = 1 := hHlength_odd
                                      omega
                                    have hInU'' : InU C'' := by
                                      simp only [C'']
                                      exact InU.type2 Atail Tnew hAtail_len_ge3
                                        hAtail_even_last hlastAtail_ge hlastAtail_par hTnew_pair
                                    exact ⟨C'', hmreply, ⟨hC''s, hInU''⟩⟩
                      | cons b CtailTail =>
                          have hInitSplit'' : (h1 :: Htail) = A ++ a :: b :: CtailTail := by
                            simpa using hInitSplit'
                          have hHrest_form : Hrest = (b :: CtailTail) ++ [h] := by
                            simpa using hHrest_eq
                          have hBform : B = b :: ((CtailTail ++ [h]) ++ T) := by
                            rw [hB, hHrest_form]
                            simp [List.append_assoc]
                          have hb_lt_a : b < a := by
                            rcases hnext with hBnil | ⟨b0, Btail, hbeq, hba⟩
                            · rw [hBform] at hBnil; simp at hBnil
                            · rw [hBform] at hbeq
                              have hbinj := List.cons.inj hbeq
                              have hb0 : b0 = b := hbinj.1.symm
                              omega
                          have hb_mem_Hinit : b ∈ h1 :: Htail := by
                            rw [hInitSplit'']; simp
                          have hb_even : b % 2 = 0 := hEvenInit b hb_mem_Hinit
                          have hb_pos : 0 < b := by
                            have hmemH : b ∈ H := by
                              rw [hHdec, hHrest_form]; simp
                            have hmem : b ∈ H ++ T := by
                              rw [List.mem_append]; left; exact hmemH
                            exact hCs.2 b hmem
                          have ha_ge_b2 : b + 2 ≤ a := by
                            have hmod : a % 2 = b % 2 := by omega
                            omega
                          have ha_ge4 : 4 ≤ a := by
                            have haeven := ha_even
                            omega
                          have hane1 : a ≠ 1 := by omega
                          have hdecpos : 0 < a - 1 := by omega
                          have hane1' : a - 1 ≠ 1 := by omega
                          have hsub : a - 1 - 1 = a - 2 := by omega
                          have hA_even : ∀ x ∈ A, x % 2 = 0 := by
                            intro x hx
                            apply hEvenInit x
                            rw [hInitSplit'']; simp [hx]
                          let Hnew := (A ++ (a - 2) :: b :: CtailTail) ++ [h]
                          let C'' := Hnew ++ T
                          have hC'form : C' = A ++ (a - 1) :: B := by
                            rw [hC'eq]
                            simp [hane1, List.append_assoc]
                          have hdec' : IsDecNext (a - 1) B := by
                            right
                            exact ⟨b, (CtailTail ++ [h]) ++ T, hBform, by omega⟩
                          have hmreply : ColMove C' C'' := by
                            left
                            refine ⟨A, a - 1, B, hC'form, hdecpos, hdec', ?_⟩
                            simp only [C'', Hnew]
                            rw [if_neg hane1']
                            simp only [hsub]
                            rw [hBform]
                            simp [List.append_assoc]
                          have hHnew_len_eq : Hnew.length = H.length := by
                            have hHlen_form : H.length = A.length + (b :: CtailTail).length + 1 + 1 := by
                              rw [hHsplit, hInitSplit'']
                              simp [List.append_assoc]
                              omega
                            have hHnew_len : Hnew.length = A.length + (b :: CtailTail).length + 1 + 1 := by
                              simp only [Hnew, List.length_append, List.length_cons,
                                List.length_nil, Nat.add_zero]
                              omega
                            omega
                          have hHnew_len_ge3 : 3 ≤ Hnew.length := by
                            rw [hHnew_len_eq]; exact hlen3
                          have hHnew_prefix_even : ∀ x ∈ A ++ (a - 2) :: b :: CtailTail, x % 2 = 0 := by
                            intro x hx
                            rw [List.mem_append] at hx
                            rcases hx with hx | hx
                            · exact hA_even x hx
                            · rw [List.mem_cons] at hx
                              rw [List.mem_cons] at hx
                              rcases hx with rfl | hx2
                              · have hmod := ha_even; omega
                              · rcases hx2 with rfl | hx3
                                · exact hb_even
                                · apply hEvenInit x
                                  rw [hInitSplit'']; simp [hx3]
                          have hHnew_even : AllEvenExceptLast Hnew := by
                            have hnew_eq : Hnew = (A ++ (a - 2) :: b :: CtailTail) ++ [h] := rfl
                            rw [hnew_eq]
                            apply (allEvenExceptLast_append_single_iff _ h).mpr
                            exact hHnew_prefix_even
                          have hHnew_last : lastVal Hnew = h := by
                            have hnew_eq : Hnew = (A ++ (a - 2) :: b :: CtailTail) ++ [h] := rfl
                            rw [hnew_eq]
                            exact lastVal_append_single _ h
                          have hHnew_ge : Hnew.length ≤ lastVal Hnew := by
                            rw [hHnew_last, hHnew_len_eq]; exact hhg
                          have hHnew_par : lastVal Hnew % 2 = Hnew.length % 2 := by
                            rw [hHnew_last, hHnew_len_eq]; exact hhp
                          have hInU'' : InU C'' := by
                            simp only [C'']
                            exact InU.type2 Hnew T hHnew_len_ge3 hHnew_even hHnew_ge hHnew_par hT
                          have hC's : SortedPos C' := sortedPos_colMove hCs hm_orig
                          have hC''s : SortedPos C'' := sortedPos_colMove hC's hmreply
                          exact ⟨C'', hmreply, ⟨hC''s, hInU''⟩⟩

                · -- selected last element h
                  have hA_len_eq : A.length = (h1 :: Htail).length := by
                    simp
                    omega
                  have hlin : (h1 :: Htail).length ≤ A.length := by omega
                  obtain ⟨Cmid, hA_eq, hlast_eq⟩ :=
                    append_prefix_decomp (H := h1 :: Htail) (T := [h])
                      (A := A) (X := a :: Hrest) (by simpa using hEq.symm) hlin
                  have hlast_len := congrArg List.length hlast_eq
                  simp at hlast_len
                  have hCmid_nil : Cmid = [] :=
                    List.eq_nil_of_length_eq_zero (by omega)
                  have hHrest_nil : Hrest = [] :=
                    List.eq_nil_of_length_eq_zero (by omega)
                  subst Cmid
                  rw [List.nil_append] at hlast_eq
                  have hlast_inj := List.cons.inj hlast_eq
                  have ha_eq : a = h := hlast_inj.1.symm
                  subst Hrest
                  have hA_eq' : A = h1 :: Htail := by simpa using hA_eq
                  have hBT : B = T := by
                    rw [hB]; simp
                  have hC'form : C' = h1 :: ((Htail ++ [h - 1]) ++ T) := by
                    rw [hC'eq, hA_eq', hBT]
                    have hane1 : a ≠ 1 := by omega
                    have hsub : a - 1 = h - 1 := by omega
                    simp [hane1, hsub, List.append_assoc]
                  let C'' := (Htail ++ [h - 1]) ++ T
                  have hmreply : ColMove C' C'' := by
                    right
                    refine ⟨h1, C'', hh1pos, hC'form, rfl⟩
                  have hC's : SortedPos C' := sortedPos_colMove hCs hm_orig
                  have hC''s : SortedPos C'' := sortedPos_colMove hC's hmreply
                  have hhdec1pos : 0 < h - 1 := by omega
                  by_cases hHtail1 : Htail.length = 1
                  · -- r = 3
                    cases Htail with
                    | nil => simp at hHtail1
                    | cons x xs =>
                        have hxs : xs = [] := by
                          cases xs with
                          | nil => rfl
                          | cons y ys => simp at hHtail1
                        subst xs
                        have hC''form : C'' = x :: ((h - 1) :: T) := by
                          simp only [C'']; simp [List.append_assoc]
                        have hC''s_form : SortedPos (x :: (((h - 1) :: T))) := by
                          rwa [hC''form] at hC''s
                        have hxge : h - 1 ≤ x := by
                          exact sortedPos_head_le (a := x) (rest := (h - 1) :: T) hC''s_form (by simp)
                        have hxeven : x % 2 = 0 := hHtail_even x (by simp)
                        have hr3 : H.length = 3 := by rw [hHlen_eq']; simp
                        have hhodd : h % 2 = 1 := by rw [hhp, hr3]
                        have hxpar : x % 2 = (h - 1) % 2 := by omega
                        have hInU'' : InU C'' := by
                          rw [hC''form]
                          exact InU.type1 x (h - 1) T hxge hhdec1pos hxpar hT
                        exact ⟨C'', hmreply, ⟨hC''s, hInU''⟩⟩
                  · -- r ≥ 4
                    have hHtail_ge2 : 2 ≤ Htail.length := by omega
                    have hHnewlen_ge3 : 3 ≤ (Htail ++ [h - 1]).length := by
                      rw [List.length_append]; simp; omega
                    have hHnew_even : AllEvenExceptLast (Htail ++ [h - 1]) := by
                      apply (allEvenExceptLast_append_single_iff Htail (h - 1)).mpr
                      exact hHtail_even
                    have hHnew_last : lastVal (Htail ++ [h - 1]) = h - 1 :=
                      lastVal_append_single Htail (h - 1)
                    have hHnew_len_eq : (Htail ++ [h - 1]).length = H.length - 1 := by
                      rw [List.length_append, hHlen_eq']; simp
                    have hHnew_ge : (Htail ++ [h - 1]).length ≤ lastVal (Htail ++ [h - 1]) := by
                      rw [hHnew_last, hHnew_len_eq]; omega
                    have hHnew_par : lastVal (Htail ++ [h - 1]) % 2 =
                        (Htail ++ [h - 1]).length % 2 := by
                      rw [hHnew_last, hHnew_len_eq]
                      have := hhp; omega
                    have hInU'' : InU C'' := by
                      simp only [C'']
                      exact InU.type2 (Htail ++ [h - 1]) T hHnewlen_ge3 hHnew_even
                        hHnew_ge hHnew_par hT
                    exact ⟨C'', hmreply, ⟨hC''s, hInU''⟩⟩
              · -- tail move
                have hlen_ge : H.length ≤ A.length := by omega
                obtain ⟨AT, hAdecomp, hTsplit⟩ :=
                  tail_move_decomp (H := H) (T := T) (A := A) (B := B)
                    (a := a) hCeq hlen_ge
                obtain ⟨C'', T'', hC''eq, hT''pair, hmreply⟩ :=
                  tail_reply hT hTpos hCeq ha hnext ⟨AT, hAdecomp⟩ hC'eq
                refine ⟨C'', Or.inl hmreply, ⟨?_, ?_⟩⟩
                · have hC's : SortedPos C' := sortedPos_colMove hCs hm_orig
                  exact sortedPos_colMove hC's (Or.inl hmreply)
                · rw [hC''eq]
                  exact InU.type2 H T'' hlen3 heven hlast_ge hpar hT''pair

theorem colP_of_isU {C : List Nat} (hU : IsU C) : ColP C := by
  have main : ∀ n, ∀ C : List Nat, total C = n → IsU C → ColP C := by
    intro n
    refine Nat.strongRecOn n ?_
    intro n ih C hCtot hCU
    by_cases hCnil : C = []
    · subst C
      exact isP_nil ColMove (fun x y h => total_colMove_lt h)
    · apply isP_of_options ColMove (fun x y h => total_colMove_lt h) hCnil
      intro C' hm
      obtain ⟨C'', hmreply, hU''⟩ := IsU_reply hCU hm
      have hsmall1 : total C' < total C := total_colMove_lt hm
      have hsmall2 : total C'' < total C' := total_colMove_lt hmreply
      have hltn : total C'' < n := by
        rw [← hCtot]; omega
      have hPC'' : ColP C'' := ih (total C'') hltn C'' rfl hU''
      intro hPC'
      exact isP_no_move_to_isP ColMove (fun x y h => total_colMove_lt h) hPC' hmreply hPC''
  exact main (total C) C rfl hU

/-- The position `G_q = (q^q, (q-1)^q)` (sorted nonincreasing). -/
def Gq (q : Nat) : List Nat :=
  List.replicate q q ++ List.replicate q (q - 1)

theorem colCount_replicate_eq (n a j : Nat) :
    colCount (List.replicate n a) j = if j < a then n else 0 := by
  induction n with
  | zero => simp [colCount]
  | succ n ih =>
      rw [List.replicate_succ, colCount_cons_zero, ih]
      by_cases h : j < a <;> simp [h]

theorem sortedPos_Gq {q : Nat} (hq : 2 ≤ q) : SortedPos (Gq q) := by
  constructor
  · rw [Gq, List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_replicate]; right; simp
    · rw [List.pairwise_replicate]; right; simp
    · intro x hx y hy
      rw [List.mem_replicate] at hx hy
      rcases hx with ⟨_, rfl⟩
      rcases hy with ⟨_, rfl⟩
      omega
  · intro x hx
    rw [Gq, List.mem_append] at hx
    rcases hx with hx | hx
    · rw [List.mem_replicate] at hx
      rcases hx with ⟨_, rfl⟩
      omega
    · rw [List.mem_replicate] at hx
      rcases hx with ⟨_, rfl⟩
      omega

theorem length_Gq (q : Nat) : (Gq q).length = 2 * q := by
  simp [Gq, List.length_append, List.length_replicate]
  omega

theorem headVal_Gq {q : Nat} (hq : 2 ≤ q) : headVal (Gq q) = q := by
  have hq' : q = (q - 1) + 1 := by omega
  rw [Gq, hq', List.replicate_succ]
  simp [headVal]

theorem colCount_Gq {q : Nat} (hq : 2 ≤ q) (j : Nat) :
    colCount (Gq q) j =
      if j < q - 1 then 2 * q else if j = q - 1 then q else 0 := by
  rw [Gq, colCount_append, colCount_replicate_eq, colCount_replicate_eq]
  by_cases hlt1 : j < q - 1
  · have hltq : j < q := by omega
    simp [hlt1, hltq]
    omega
  · by_cases hjeq : j = q - 1
    · subst j
      have hltq : q - 1 < q := by omega
      simp [hltq]
    · have hnot : ¬ j < q := by omega
      simp [hlt1, hjeq, hnot]

theorem conj_Gq {q : Nat} (hq : 2 ≤ q) :
    conj (Gq q) = List.replicate (q - 1) (2 * q) ++ [q] := by
  have hhead := headVal_Gq hq
  apply List.ext_getElem
  · rw [conj_length, hhead, List.length_append, List.length_replicate]
    simp
    omega
  · intro i hi₁ hi₂
    have hiq : i < q := by
      rw [conj_length, hhead] at hi₁; exact hi₁
    have hget := conj_getElem (p := Gq q) (i := i) hi₁
    rw [hget, colCount_Gq hq i]
    have hlenR : (List.replicate (q - 1) (2 * q) ++ [q]).length = q := by
      rw [List.length_append, List.length_replicate]; simp; omega
    have hj : i < (List.replicate (q - 1) (2 * q) ++ [q]).length := by
      rw [hlenR]; exact hiq
    by_cases hlt : i < q - 1
    · rw [if_pos hlt]
      have hiRep : i < (List.replicate (q - 1) (2 * q)).length := by
        rw [List.length_replicate]; exact hlt
      rw [List.getElem_append_left (h := hiRep)]
      rw [List.getElem_replicate (h := hiRep)]
    · have heq : i = q - 1 := by omega
      subst i
      rw [if_neg (by omega), if_pos rfl]
      have hlenRep : (List.replicate (q - 1) (2 * q)).length = q - 1 := List.length_replicate
      rw [List.getElem_append_right (h₁ := by rw [hlenRep]; omega) (h₂ := hj)]
      simp [hlenRep]

theorem isU_conj_Gq {q : Nat} (hq : 2 ≤ q) : IsU (conj (Gq q)) := by
  rw [conj_Gq hq]
  constructor
  · constructor
    · rw [List.pairwise_append]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.pairwise_replicate]; right; simp
      · exact List.pairwise_singleton _ _
      · intro x hx y hy
        rw [List.mem_replicate] at hx
        rw [List.mem_singleton] at hy
        rcases hx with ⟨_, rfl⟩
        subst y
        omega
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · rw [List.mem_replicate] at hx
        rcases hx with ⟨_, rfl⟩
        omega
      · rw [List.mem_singleton] at hx
        subst x
        omega
  · by_cases hq2 : q = 2
    · subst q
      have hlist : (List.replicate (2 - 1) (2 * 2) ++ [2]) = [4, 2] := by simp
      rw [hlist]
      exact InU.type1 4 2 [] (by omega) (by omega) rfl IsPairedTail.nil
    · have hq3 : 3 ≤ q := by omega
      -- use the whole list as Type 2 head, with empty tail
      let H := List.replicate (q - 1) (2 * q) ++ [q]
      have hHlen : H.length = q := by
        simp only [H, List.length_append, List.length_replicate]
        simp; omega
      have hHlen3 : 3 ≤ H.length := by omega
      have hHeven : AllEvenExceptLast H := by
        have hEvenRep : ∀ x ∈ List.replicate (q - 1) (2 * q), x % 2 = 0 := by
          intro x hx
          rw [List.mem_replicate] at hx
          rcases hx with ⟨_, rfl⟩
          omega
        have hsplit : H = List.replicate (q - 1) (2 * q) ++ [q] := rfl
        rw [hsplit]
        exact (allEvenExceptLast_append_single_iff _ q).mpr hEvenRep
      have hHlast : lastVal H = q := by
        simp only [H]
        exact lastVal_append_single _ q
      have hHlast_ge : H.length ≤ lastVal H := by
        rw [hHlast, hHlen]; omega
      have hHpar : lastVal H % 2 = H.length % 2 := by
        rw [hHlast, hHlen]
      have hIn : InU (List.replicate (q - 1) (2 * q) ++ [q]) := by
        have htmp := InU.type2 H [] hHlen3 hHeven hHlast_ge hHpar IsPairedTail.nil
        simpa [H] using htmp
      exact hIn

theorem versionB_Gq_isP {q : Nat} (hq : 2 ≤ q) : PileP (Gq q) := by
  have hp : SortedPos (Gq q) := sortedPos_Gq hq
  apply (pileP_iff_colP_conj hp).mpr
  exact colP_of_isU (isU_conj_Gq hq)

theorem countP_replicate_eq (n a : Nat) (f : Nat → Bool) :
    List.countP f (List.replicate n a) = if f a = true then n else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.replicate_succ, List.countP_cons, ih]
      by_cases hf : f a = true <;> simp [hf]

def oddCount (p : List Nat) : Nat :=
  List.countP (fun x => decide (x % 2 = 1)) p

theorem oddCount_Gq {q : Nat} (hq : 1 ≤ q) : oddCount (Gq q) = q := by
  rw [oddCount, Gq, List.countP_append, countP_replicate_eq, countP_replicate_eq]
  by_cases hmod : q % 2 = 1
  · have hpred : (q - 1) % 2 = 0 := by omega
    simp [hmod, hpred]
  · have heven : q % 2 = 0 := by omega
    have hpred : (q - 1) % 2 = 1 := by omega
    simp [hmod, hpred]

/-- Integer ceiling of `n / 3`. -/
def ceilDiv3 (n : Nat) : Nat := (n + 2) / 3

/-- The odd-pile-count condition in Conjecture 2.1 of
Danai--Ellis--Thanatipanonda (2026), stated for arbitrary number of piles `k`. -/
def AllowedOddCount (k odd : Nat) : Prop :=
  if k % 2 = 1 then
    odd % 2 = 0 ∧ odd < k
  else if k % 4 = 0 then
    (odd % 2 = 0 ∧ odd ≤ k / 2 - 2) ∨ (k / 2 + 1 ≤ odd ∧ odd ≤ k - 1)
  else
    (odd % 2 = 0 ∧ odd ≤ k / 2 - 1) ∨ (k / 2 + 2 ≤ odd ∧ odd ≤ k - 1)

theorem not_allowed_odd_count_2q {q : Nat} (hq : 6 ≤ q) :
    ¬ AllowedOddCount (2 * q) q := by
  unfold AllowedOddCount
  have hk2 : (2 * q) % 2 ≠ 1 := by omega
  rw [if_neg hk2]
  by_cases hqpar : q % 2 = 0
  · have hk4 : (2 * q) % 4 = 0 := by omega
    rw [if_pos hk4]
    intro h
    rcases h with ⟨_, hle⟩ | ⟨hge, _⟩
    · omega
    · omega
  · have hqodd : q % 2 = 1 := by omega
    have hk4 : ¬ (2 * q) % 4 = 0 := by omega
    rw [if_neg hk4]
    intro h
    rcases h with ⟨hevenq, _⟩ | ⟨hge, _⟩
    · omega
    · omega

theorem Gq_min_exceeds_ceil {q : Nat} (hq : 6 ≤ q) :
    ∀ x ∈ Gq q, ceilDiv3 (2 * q) < x := by
  intro x hx
  rw [Gq, List.mem_append] at hx
  rcases hx with hx | hx
  · rw [List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩
    simp only [ceilDiv3]
    omega
  · rw [List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩
    simp only [ceilDiv3]
    omega

theorem conj21_false_all_even_ge12 :
    ∀ q : Nat, 6 ≤ q →
      let k := 2 * q
      let p := Gq q
      SortedPos p ∧ p.length = k ∧
      (∀ x ∈ p, ceilDiv3 k < x) ∧
      oddCount p = q ∧
      PileP p ∧
      ¬ AllowedOddCount k q := by
  intro q hq
  dsimp
  have hq2 : 2 ≤ q := by omega
  refine ⟨sortedPos_Gq hq2, length_Gq q, Gq_min_exceeds_ceil hq,
    oddCount_Gq (by omega), versionB_Gq_isP hq2, not_allowed_odd_count_2q hq⟩

#print axioms versionB_Gq_isP
#print axioms conj21_false_all_even_ge12
