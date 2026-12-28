import DensityCount
import DensityTranspose
import Mathlib.Data.Set.Card

/-!
# Boards in a box and the line property of P-positions

`box M N` is the set of nonempty Ferrers diagrams with at most `M` rows and `N` columns.
Padding with zero rows identifies it with the nonzero words of `W M N`.  P-positions have the
line property: if two positions differ in exactly one row, one bite leads from the larger to
the smaller.
-/

namespace Chomp

/-- Nonempty Ferrers diagrams with at most `M` rows and at most `N` columns
(the paper's `𝓘_{M,N}`). -/
def box (M N : ℕ) : Set Board := {b | Valid b ∧ Rstat b ≤ M ∧ Cstat b ≤ N}

/-- Remove the zero rows. -/
def strip (l : List ℕ) : Board := l.filter (fun x => 0 < x)

lemma strip_append (u v : List ℕ) : strip (u ++ v) = strip u ++ strip v :=
  List.filter_append _ _

lemma strip_eq_self {l : List ℕ} (h : ∀ x ∈ l, 0 < x) : strip l = l :=
  List.filter_eq_self.mpr (by simpa using h)

lemma strip_eq_nil {l : List ℕ} (h : ∀ x ∈ l, x ≤ 0) : strip l = [] :=
  List.filter_eq_nil_iff.mpr (by simpa using h)

lemma positive_strip (l : List ℕ) : Positive (strip l) := by
  intro x hx; simpa using (List.mem_filter.mp hx).2

lemma strip_length_le (l : List ℕ) : (strip l).length ≤ l.length := List.length_filter_le _ _

/-- A weakly decreasing word is its positive part followed by zeros. -/
lemma pad_strip {l : List ℕ} (h : l.Pairwise (fun x y => y ≤ x)) :
    strip l ++ List.replicate (l.length - (strip l).length) 0 = l := by
  induction l with
  | nil => simp [strip]
  | cons x xs ih =>
      obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
      by_cases hx : 0 < x
      · have h3 : strip (x :: xs) = x :: strip xs := by simp [strip, hx]
        rw [h3]
        simp only [List.length_cons, Nat.add_sub_add_right, List.cons_append]
        rw [ih h2]
      · have hx0 : x = 0 := by omega
        subst hx0
        have h3 : ∀ y ∈ (0 :: xs : List ℕ), y ≤ 0 := by
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact le_rfl
          · exact h1 y hy
        rw [strip_eq_nil h3]
        simp only [List.length_nil, Nat.sub_zero, List.nil_append]
        exact (List.eq_replicate_iff.mpr ⟨rfl, fun y hy => Nat.le_zero.mp (h3 y hy)⟩).symm

lemma strip_injOn (M N : ℕ) : Set.InjOn strip (W M N : Set (List ℕ)) := by
  intro l hl l' hl' e
  obtain ⟨h1, -, h2⟩ := mem_W.mp (Finset.mem_coe.mp hl)
  obtain ⟨h1', -, h2'⟩ := mem_W.mp (Finset.mem_coe.mp hl')
  rw [← pad_strip h2, ← pad_strip h2', e, h1, h1']

lemma headD_le {l : List ℕ} {n : ℕ} (h : ∀ x ∈ l, x ≤ n) : l.headD 0 ≤ n := by
  cases l with
  | nil => simp
  | cons x xs => exact h x (by simp)

/-- Padding with zero rows identifies `box M N` with the nonzero words of `W M N`. -/
lemma box_eq_image (M N : ℕ) : box M N = strip '' {l | l ∈ W M N ∧ strip l ≠ []} := by
  ext b
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, hR, hC⟩
    have hR' : b.length ≤ M := hR
    have hs : strip (b ++ List.replicate (M - b.length) 0) = b := by
      rw [strip_append, strip_eq_self h2, strip_eq_nil (by simp), List.append_nil]
    refine ⟨b ++ List.replicate (M - b.length) 0, ⟨mem_W.mpr ⟨?_, ?_, ?_⟩, ?_⟩, hs⟩
    · simp; omega
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · cases b with
        | nil => simp at hx
        | cons y ys =>
            have hy : y ≤ N := by simpa [Cstat] using hC
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hy
            · exact ((List.pairwise_cons.mp h3).1 x hx).trans hy
      · rw [(List.mem_replicate.mp hx).2]; exact Nat.zero_le _
    · refine List.pairwise_append.mpr ⟨h3, List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
      intro x _ y hy
      rw [(List.mem_replicate.mp hy).2]; exact Nat.zero_le _
    · rw [hs]; exact h1
  · rintro ⟨l, ⟨hl, hne⟩, rfl⟩
    obtain ⟨h1, h2, h3⟩ := mem_W.mp hl
    refine ⟨⟨hne, positive_strip l, h3.sublist List.filter_sublist⟩, ?_, ?_⟩
    · exact (strip_length_le l).trans h1.le
    · exact headD_le fun x hx => h2 x (List.mem_of_mem_filter hx)

/-- Sanity check of the model: `|𝓘_{M,N}| = C(M+N, M) - 1`. -/
theorem box_card (M N : ℕ) : (box M N).ncard = (M + N).choose M - 1 := by
  have hinj : Set.InjOn strip {l | l ∈ W M N ∧ strip l ≠ []} :=
    (strip_injOn M N).mono fun l hl => hl.1
  rw [box_eq_image, hinj.ncard_image]
  have h : {l | l ∈ W M N ∧ strip l ≠ []} =
      (((W M N).erase (List.replicate M 0) : Finset (List ℕ)) : Set (List ℕ)) := by
    ext l
    simp only [Set.mem_ofPred_eq, Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe,
      Set.mem_singleton_iff]
    refine and_congr_right fun hl => not_congr ?_
    obtain ⟨h1, -, h3⟩ := mem_W.mp hl
    constructor
    · intro h0
      have := pad_strip h3
      rw [h0, h1] at this
      simpa using this.symm
    · rintro rfl
      exact strip_eq_nil (by simp)
  rw [h, Set.ncard_coe_finset, Finset.card_erase_of_mem, card_W, Nat.add_comm N M]
  refine mem_W.mpr ⟨by simp, ?_, List.pairwise_replicate.mpr (Or.inr le_rfl)⟩
  intro x hx
  rw [(List.mem_replicate.mp hx).2]; exact Nat.zero_le _

/-- The word `l` encodes a nonempty P-position. -/
def PWord (l : List ℕ) : Prop :=
  l.Pairwise (fun x y => y ≤ x) ∧ strip l ≠ [] ∧ IsP (strip l)

/-- If two positions differ in exactly one row, then one bite leads from the larger to the
smaller; so they are not both P-positions. -/
theorem lineProp_PWord : LineProp PWord := by
  rintro u a a' v haa' ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
  obtain ⟨-, hav, -⟩ := List.pairwise_append.mp h1
  obtain ⟨-, -, hua⟩ := List.pairwise_append.mp h1'
  have hv : ∀ x ∈ v, x ≤ a := (List.pairwise_cons.mp hav).1
  have hu : ∀ x ∈ u, 0 < x := fun x hx => by
    have := hua x hx a' (by simp); omega
  have e1 : strip (u ++ a :: v) = u ++ strip (a :: v) := by
    rw [strip_append, strip_eq_self hu]
  have e2 : strip (u ++ a' :: v) = u ++ a' :: strip v := by
    rw [strip_append, strip_eq_self hu]
    congr 1
    have : 0 < a' := by omega
    simp [strip, this]
  have hne : ¬ (u.length = 0 ∧ a = 0) := by
    rintro ⟨h0, rfl⟩
    apply h2
    rw [e1, List.length_eq_zero_iff.mp h0, List.nil_append]
    apply strip_eq_nil
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_rfl
    · exact hv x hx
  have hm : move (strip (u ++ a' :: v)) u.length a = some (strip (u ++ a :: v)) := by
    rw [e1, e2]
    have hc : u.length < (u ++ a' :: strip v).length ∧
        a < (u ++ a' :: strip v).getD u.length 0 ∧ ¬ (u.length = 0 ∧ a = 0) := by
      refine ⟨by simp, ?_, hne⟩
      simpa using haa'
    rw [move, dite_eq_left hc]
    dsimp only
    rw [List.take_left, List.drop_left]
    congr 2
    have hmap : (strip v).map (fun x => min x a) = strip v := by
      conv_rhs => rw [← List.map_id (strip v)]
      refine List.map_congr_left fun x hx => ?_
      exact min_eq_left (hv x (List.mem_of_mem_filter hx))
    rw [List.map_cons, hmap, min_eq_right haa'.le]
    show strip (a :: strip v) = strip (a :: v)
    simp [strip, List.filter_cons]
  exact not_isP_of_move_to_isP ⟨_, _, hm⟩ h3 h3'

/-- The number of P-positions in the box is the number of words with property `PWord`. -/
lemma ncard_isP (M N : ℕ) : {b | b ∈ box M N ∧ IsP b}.ncard = cnt PWord M N := by
  classical
  have h : {b | b ∈ box M N ∧ IsP b} =
      strip '' (((W M N).filter PWord : Finset (List ℕ)) : Set (List ℕ)) := by
    rw [box_eq_image]
    ext b
    constructor
    · rintro ⟨⟨l, ⟨hl, hne⟩, rfl⟩, hP⟩
      exact ⟨l, by simpa using ⟨hl, (mem_W.mp hl).2.2, hne, hP⟩, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      obtain ⟨hl, -, hne, hP⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hl)
      exact ⟨⟨l, ⟨hl, hne⟩, rfl⟩, hP⟩
  have hinj : Set.InjOn strip (((W M N).filter PWord : Finset (List ℕ)) : Set (List ℕ)) :=
    (strip_injOn M N).mono fun l hl => (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).1
  rw [h, hinj.ncard_image, Set.ncard_coe_finset, cnt]

/-- The number of P-positions in a box does not change under transposition. -/
lemma ncard_isP_comm (M N : ℕ) :
    {b | b ∈ box M N ∧ IsP b}.ncard = {b | b ∈ box N M ∧ IsP b}.ncard := by
  have hmem : ∀ {M N b}, b ∈ {b | b ∈ box M N ∧ IsP b} →
      colLens b ∈ {b | b ∈ box N M ∧ IsP b} := by
    rintro M N b ⟨⟨hv, hR, hC⟩, hP⟩
    exact ⟨⟨valid_colLens hv, by rwa [Rstat_colLens], by rwa [Cstat_colLens hv]⟩,
      (isP_colLens hv).mpr hP⟩
  refine Set.ncard_congr (fun b _ => colLens b) (fun b hb => hmem hb) ?_ ?_
  · intro b b' hb hb' e
    rw [← colLens_colLens hb.1.1, ← colLens_colLens hb'.1.1, e]
  · intro b hb
    exact ⟨colLens b, hmem hb, colLens_colLens hb.1.1⟩

end Chomp
