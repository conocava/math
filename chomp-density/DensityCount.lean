import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting weakly decreasing words that meet every line at most once

`W m n` is the set of weakly decreasing lists of length `m` with entries `≤ n`
(Ferrers diagrams in an `m × n` box, with zero rows allowed).  A predicate `Q` has the
*line property* if two lists that differ in exactly one entry never both satisfy `Q`.
We bound the number of members of `W m n` that satisfy such a predicate.
-/

open Finset

namespace Chomp

/-- Weakly decreasing lists of length `m` with entries at most `n`. -/
def W : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | m + 1, n => (range (n + 1)).biUnion fun a => (W m a).image (List.cons a)

lemma mem_W_succ {m n : ℕ} {l : List ℕ} :
    l ∈ W (m + 1) n ↔ ∃ a ≤ n, ∃ t ∈ W m a, l = a :: t := by
  simp only [W, mem_biUnion, mem_range, mem_image, Nat.lt_succ_iff]
  constructor
  · rintro ⟨a, ha, t, ht, rfl⟩; exact ⟨a, ha, t, ht, rfl⟩
  · rintro ⟨a, ha, t, ht, rfl⟩; exact ⟨a, ha, t, ht, rfl⟩

lemma mem_W {m : ℕ} : ∀ {n : ℕ} {l : List ℕ},
    l ∈ W m n ↔ l.length = m ∧ (∀ x ∈ l, x ≤ n) ∧ l.Pairwise (fun x y => y ≤ x) := by
  induction m with
  | zero =>
      intro n l
      simp only [W, mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨h, -⟩; exact List.length_eq_zero_iff.mp h
  | succ m ih =>
      intro n l
      rw [mem_W_succ]
      constructor
      · rintro ⟨a, ha, t, ht, rfl⟩
        obtain ⟨h1, h2, h3⟩ := ih.mp ht
        refine ⟨by simp [h1], ?_, List.pairwise_cons.mpr ⟨h2, h3⟩⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ha
        · exact (h2 x hx).trans ha
      · rintro ⟨h1, h2, h3⟩
        cases l with
        | nil => simp at h1
        | cons a t =>
            obtain ⟨h4, h5⟩ := List.pairwise_cons.mp h3
            exact ⟨a, h2 a (by simp), t, ih.mpr ⟨by simpa using h1, h4, h5⟩, rfl⟩

lemma W_mono {m a n : ℕ} (h : a ≤ n) : W m a ⊆ W m n := by
  intro l hl
  obtain ⟨h1, h2, h3⟩ := mem_W.mp hl
  exact mem_W.mpr ⟨h1, fun x hx => (h2 x hx).trans h, h3⟩

open Classical in
/-- Number of members of `W m n` that satisfy `Q`. -/
noncomputable def cnt (Q : List ℕ → Prop) (m n : ℕ) : ℕ := ((W m n).filter Q).card

open Classical in
lemma cnt_succ (Q : List ℕ → Prop) (m n : ℕ) :
    cnt Q (m + 1) n = ∑ a ∈ range (n + 1), cnt (fun t => Q (a :: t)) m a := by
  unfold cnt
  rw [W, filter_biUnion, card_biUnion]
  · refine sum_congr rfl fun a _ => ?_
    rw [filter_image, card_image_of_injective _ List.cons_injective]
  · intro a _ b _ hab
    rw [Function.onFun, disjoint_left]
    intro l h1 h2
    simp only [mem_filter, mem_image] at h1 h2
    obtain ⟨⟨t, -, rfl⟩, -⟩ := h1
    obtain ⟨⟨s, -, hs⟩, -⟩ := h2
    exact hab (List.cons.inj hs).1.symm

lemma card_W (m n : ℕ) : (W m n).card = (n + m).choose m := by
  have h : ∀ m n, cnt (fun _ => True) m n = (n + m).choose m := by
    intro m
    induction m with
    | zero => intro n; simp [cnt, W]
    | succ m ih =>
        intro n
        rw [cnt_succ, sum_congr rfl fun a _ => ih a, Nat.sum_range_add_choose]
        rfl
  rw [← h m n, cnt]; simp

lemma cnt_le (Q : List ℕ → Prop) (m n : ℕ) : cnt Q m n ≤ (n + m).choose m := by
  classical
  rw [← card_W, cnt]; exact card_le_card (filter_subset _ _)

/-- Two lists that differ in exactly one entry never both satisfy `Q`. -/
def LineProp (Q : List ℕ → Prop) : Prop :=
  ∀ (u : List ℕ) (a a' : ℕ) (v : List ℕ), a < a' → Q (u ++ a :: v) → Q (u ++ a' :: v) → False

lemma LineProp.cons {Q : List ℕ → Prop} (h : LineProp Q) (a : ℕ) :
    LineProp (fun t => Q (a :: t)) :=
  fun u b b' v hb h1 h2 => h (a :: u) b b' v hb h1 h2

/-- Fixing everything but the first entry leaves at most one list with property `Q`. -/
lemma cnt_succ_le {Q : List ℕ → Prop} (h : LineProp Q) (m n : ℕ) :
    cnt Q (m + 1) n ≤ (n + m).choose m := by
  classical
  rw [← card_W, cnt]
  refine card_le_card_of_injOn List.tail ?_ ?_
  · intro l hl
    obtain ⟨hl, -⟩ := mem_filter.mp hl
    obtain ⟨a, ha, t, ht, rfl⟩ := mem_W_succ.mp hl
    exact W_mono ha ht
  · intro l hl l' hl' e
    obtain ⟨hl, hq⟩ := mem_filter.mp hl
    obtain ⟨hl', hq'⟩ := mem_filter.mp hl'
    obtain ⟨a, ha, t, ht, rfl⟩ := mem_W_succ.mp hl
    obtain ⟨a', ha', t', ht', rfl⟩ := mem_W_succ.mp hl'
    simp only [List.tail_cons] at e
    subst e
    rcases lt_trichotomy a a' with h1 | h1 | h1
    · exact (h [] a a' t h1 hq hq').elim
    · rw [h1]
    · exact (h [] a' a t h1 hq' hq).elim

/-- For fixed second entry `b`, the first entries `a ∈ A` contribute at most one list for each
continuation. -/
lemma sum_cnt_le {Q : List ℕ → Prop} (h : LineProp Q) (m b : ℕ) (A : Finset ℕ) :
    ∑ a ∈ A, cnt (fun t => Q (a :: b :: t)) m b ≤ (b + m).choose m := by
  classical
  unfold cnt
  rw [← card_W, ← card_biUnion]
  · exact card_le_card (biUnion_subset.mpr fun a _ => filter_subset _ _)
  · intro a _ a' _ hab
    rw [Function.onFun, disjoint_left]
    intro t h1 h2
    have h1 := (mem_filter.mp h1).2
    have h2 := (mem_filter.mp h2).2
    rcases lt_or_gt_of_ne hab with h3 | h3
    · exact h [] a a' (b :: t) h3 h1 h2
    · exact h [] a' a (b :: t) h3 h2 h1

/-- Exchange of the order of summation over the first two entries `b ≤ a ≤ n`. -/
lemma sum_swap (f : ℕ → ℕ → ℕ) (n : ℕ) :
    ∑ a ∈ range (n + 1), ∑ b ∈ range (a + 1), f a b =
      ∑ b ∈ range (n + 1), ∑ a ∈ Icc b n, f a b := by
  refine sum_comm' fun a b => ?_
  simp only [mem_range, mem_Icc]
  omega

lemma cnt_succ_succ (Q : List ℕ → Prop) (m n : ℕ) :
    cnt Q (m + 2) n =
      ∑ b ∈ range (n + 1), ∑ a ∈ Icc b n, cnt (fun t => Q (a :: b :: t)) m b := by
  rw [cnt_succ, ← sum_swap]
  exact sum_congr rfl fun a _ => cnt_succ _ m a

lemma choose_succ_succ_eq_sum (m n : ℕ) :
    (n + (m + 2)).choose (m + 2) = ∑ b ∈ range (n + 1), (n + 1 - b) * (b + m).choose m := by
  have h := cnt_succ_succ (fun _ => True) m n
  have h0 : ∀ m n, cnt (fun _ => True) m n = (n + m).choose m := by
    intro m n; rw [← card_W, cnt]; simp
  rw [h0] at h
  rw [h]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_congr rfl fun a _ => h0 m b]
  simp

/-- Shortening the box by `G` columns costs a factor at most `3 ^ G`. -/
lemma choose_ratio (m k : ℕ) (hm : m ≤ 2 * k) : ∀ G : ℕ,
    (k + G + m).choose m ≤ 3 ^ G * (k + m).choose m := by
  intro G
  induction G with
  | zero => simp
  | succ G ih =>
      have h := Nat.choose_mul_succ_eq (k + G + m) m
      have h1 : k + G + m + 1 - m = k + G + 1 := by omega
      rw [h1] at h
      have h2 : k + (G + 1) + m = k + G + m + 1 := by ring
      rw [h2]
      have h3 : (k + G + m + 1).choose m * (k + G + 1) ≤
          (3 * (k + G + m).choose m) * (k + G + 1) := by
        rw [← h]
        have : k + G + m + 1 ≤ 3 * (k + G + 1) := by omega
        calc _ ≤ (k + G + m).choose m * (3 * (k + G + 1)) := Nat.mul_le_mul_left _ this
          _ = _ := by ring
      have h4 := Nat.le_of_mul_le_mul_right h3 (by omega)
      calc _ ≤ 3 * (k + G + m).choose m := h4
        _ ≤ 3 * (3 ^ G * (k + m).choose m) := Nat.mul_le_mul_left _ ih
        _ = _ := by ring

/-- The part of the sum in `choose_succ_succ_eq_sum` with `n - b < G` misses at least a
proportion `3 ^ (-G)`. -/
lemma small_gap_sum (m n G : ℕ) (hG : G ≤ n) (hm : m + 2 ≤ 2 * (n - G)) :
    ((∑ b ∈ (range (n + 1)).filter (fun b => n < b + G),
        (n + 1 - b) * (b + m).choose m : ℕ) : ℝ) ≤
      (1 - 1 / 3 ^ G) * ((n + (m + 2)).choose (m + 2) : ℕ) := by
  set s := ∑ b ∈ (range (n + 1)).filter (fun b => n < b + G), (n + 1 - b) * (b + m).choose m
  have h1 : s + ((n - G) + (m + 2)).choose (m + 2) ≤ (n + (m + 2)).choose (m + 2) := by
    rw [choose_succ_succ_eq_sum m n, choose_succ_succ_eq_sum m (n - G),
      ← sum_filter_add_sum_filter_not (range (n + 1)) (fun b => n < b + G)]
    refine Nat.add_le_add_left ?_ _
    have : (range (n + 1)).filter (fun b => ¬ n < b + G) = range (n - G + 1) := by
      ext b; simp only [mem_filter, mem_range]; omega
    rw [this]
    exact sum_le_sum fun b _ => Nat.mul_le_mul_right _ (by omega)
  have h2 := choose_ratio (m + 2) (n - G) hm G
  rw [Nat.sub_add_cancel hG] at h2
  have h1' : (s : ℝ) + (((n - G) + (m + 2)).choose (m + 2) : ℕ) ≤
      ((n + (m + 2)).choose (m + 2) : ℕ) := by exact_mod_cast h1
  have h2' : (((n + (m + 2)).choose (m + 2) : ℕ) : ℝ) ≤
      3 ^ G * (((n - G) + (m + 2)).choose (m + 2) : ℕ) := by exact_mod_cast h2
  have h3 : (1 / 3 ^ G : ℝ) * ((n + (m + 2)).choose (m + 2) : ℕ) ≤
      (((n - G) + (m + 2)).choose (m + 2) : ℕ) := by
    rw [one_div, inv_mul_le_iff₀ (by positivity)]; exact h2'
  linarith

/-- **Main count.**  Among the weakly decreasing words of length `m ≥ 2j` in `[0, n]`, the
proportion satisfying a predicate with the line property is at most
`1 / (G + 1) + (1 - 3 ^ (-G)) ^ j`.

Idea: call `λ₀, λ₂, …, λ_{2j-2}` the free entries.  If the other entries are fixed, the free
entries range independently over intervals.  If one of these intervals has more than `G`
elements we use the line property in that direction; the words for which all of the first `j`
intervals are short are rare. -/
theorem cnt_bound (G : ℕ) : ∀ (j m n : ℕ) (Q : List ℕ → Prop), LineProp Q →
    2 * j ≤ m → j * G ≤ n → m ≤ 2 * (n - j * G) →
    (cnt Q m n : ℝ) ≤ (1 / (G + 1) + (1 - 1 / 3 ^ G) ^ j) * ((n + m).choose m : ℕ) := by
  have hθ : (0 : ℝ) ≤ 1 - 1 / 3 ^ G := by
    have : (1 : ℝ) / 3 ^ G ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    linarith
  intro j
  induction j with
  | zero =>
      intro m n Q _ _ _ _
      have h : (cnt Q m n : ℝ) ≤ ((n + m).choose m : ℕ) := by exact_mod_cast cnt_le Q m n
      have h1 : (0 : ℝ) ≤ 1 / (G + 1) * ((n + m).choose m : ℕ) := by positivity
      rw [pow_zero, add_mul, one_mul]; linarith
  | succ j ih =>
      intro m' n Q hQ hj hG hm'
      obtain ⟨m, rfl⟩ : ∃ m, m' = m + 2 := ⟨m' - 2, by omega⟩
      set θ : ℝ := 1 - 1 / 3 ^ G with hθdef
      have hjG : (j + 1) * G = j * G + G := by ring
      rw [hjG] at hG hm'
      -- the bound for fixed second entry `b`
      have key : ∀ b ∈ range (n + 1),
          ((∑ a ∈ Icc b n, cnt (fun t => Q (a :: b :: t)) m b : ℕ) : ℝ) ≤
            1 / (G + 1) * ((n + 1 - b) * (b + m).choose m : ℕ) +
            (if n < b + G then θ ^ j * ((n + 1 - b) * (b + m).choose m : ℕ) else 0) := by
        intro b hb
        have hb' : b ≤ n := by simpa [Nat.lt_succ_iff] using hb
        have hc0 : (0 : ℝ) ≤ ((b + m).choose m : ℕ) := by positivity
        by_cases hbG : n < b + G
        · rw [ite_eq_left hbG, Nat.cast_sum]
          calc _ ≤ ∑ a ∈ Icc b n, (1 / (G + 1) + θ ^ j) * (((b + m).choose m : ℕ) : ℝ) := by
                refine sum_le_sum fun a _ => ?_
                exact ih m b _ ((hQ.cons a).cons b) (by omega) (by omega) (by omega)
            _ = _ := by
                rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring
        · rw [ite_eq_right hbG, add_zero]
          have h1 : ((∑ a ∈ Icc b n, cnt (fun t => Q (a :: b :: t)) m b : ℕ) : ℝ) ≤
              ((b + m).choose m : ℕ) := by exact_mod_cast sum_cnt_le hQ m b _
          refine h1.trans ?_
          have h2 : (G : ℝ) + 1 ≤ ((n + 1 - b : ℕ) : ℝ) := by
            have : G + 1 ≤ n + 1 - b := by omega
            exact_mod_cast this
          rw [Nat.cast_mul, ← mul_assoc]
          have h3 : (1 : ℝ) ≤ 1 / (G + 1) * ((n + 1 - b : ℕ) : ℝ) := by
            rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]; linarith
          nlinarith
      rw [cnt_succ_succ, Nat.cast_sum]
      refine (sum_le_sum key).trans ?_
      rw [sum_add_distrib, ← mul_sum, ← Nat.cast_sum, ← choose_succ_succ_eq_sum,
        ← sum_filter, ← mul_sum, ← Nat.cast_sum, add_mul]
      have h := small_gap_sum m n G (by omega) (by omega)
      have hp : (0 : ℝ) ≤ θ ^ j := pow_nonneg hθ j
      have := mul_le_mul_of_nonneg_left h hp
      rw [pow_succ]
      nlinarith

end Chomp
