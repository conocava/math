import EnvelopeSplit2
import EnvelopeComb

/-!
# The envelope inequality for coordinate deletions

Formalization of Theorem `thm:envelope`, Corollary `cor:sapi` and Proposition `prop:envimpliescover` of the paper
"projective-covers", over an arbitrary field `F` (infinite fields and coordinate points allowed).

`PS F (m+2)` is the projective space `ℙ^{m+1}(F)`, so the number of coordinates is `n = m + 2`, and the paper's
exponent `(n-2)/(n-1)` is `m/(m+1)`.  `f i D` is the number of occupied fibres of the `i`-th deletion on `D`.
-/

namespace Envelope
open ProjArb Finset
open scoped Classical

variable {F : Type*} [Field F]

/-- Base case `n = 2`. -/
lemma base_case (D : Finset (PS F 2)) (hD : D.Nonempty) :
    bb 0 D.card ≤ ((∑ i, f i D : ℕ) : ℝ) := by
  rw [Fin.sum_univ_two]
  have hone : ∀ i : Fin 2, (∀ p ∈ D, p = axis i) → D.card = 1 := by
    intro i h
    apply le_antisymm _ (Finset.card_pos.2 hD)
    exact Finset.card_le_one.2 fun a ha b hb => (h a ha).trans (h b hb).symm
  have hsum1 : 1 ≤ f 0 D + f 1 D := by
    rcases f_pos_or 0 D with h | h
    · omega
    · rcases f_pos_or 1 D with h' | h'
      · omega
      · obtain ⟨p, hp⟩ := hD
        exact absurd ((h p hp).symm.trans (h' p hp)) (axis_ne (by decide))
  rcases Nat.lt_or_ge D.card 2 with h1 | h2
  · have : D.card = 1 := le_antisymm (by omega) (Finset.card_pos.2 hD)
    rw [this, bb_one]
    have : (1 : ℝ) ≤ ((f 0 D + f 1 D : ℕ) : ℝ) := by exact_mod_cast hsum1
    simpa using this
  · rw [bb_zero h2]
    have h0 : 1 ≤ f 0 D := (f_pos_or 0 D).resolve_right fun h => by have := hone 0 h; omega
    have h1 : 1 ≤ f 1 D := (f_pos_or 1 D).resolve_right fun h => by have := hone 1 h; omega
    have : 2 ≤ f 0 D + f 1 D := by omega
    exact_mod_cast this

/-- The main induction: `∑ f_i(D) ≥ bb m |D|` for every nonempty `D`. -/
theorem main_bound (m : ℕ) : ∀ D : Finset (PS F (m + 2)), D.Nonempty →
    bb m D.card ≤ ((∑ i, f i D : ℕ) : ℝ) := by
  induction m with
  | zero => exact base_case
  | succ m ih =>
    intro D
    induction hM : D.card using Nat.strong_induction_on generalizing D with
    | _ M ihM =>
    intro hD
    have hM1 : 1 ≤ M := hM ▸ Finset.card_pos.2 hD
    by_cases hz : ∃ j, ∃ p ∈ D, p.rep j = 0
    · -- slicing by the hyperplane `x_j = 0`
      obtain ⟨j, p, hp, hpj⟩ := hz
      set D0 := D.filter (fun p => p.rep j = 0) with hD0
      set D1 := D.filter (fun p => ¬ p.rep j = 0) with hD1
      have hcard : D0.card + D1.card = M := by
        rw [← hM]; exact Finset.card_filter_add_card_filter_not _
      have hD0ne : D0.Nonempty := ⟨p, Finset.mem_filter.2 ⟨hp, hpj⟩⟩
      have hx : 1 ≤ D0.card := Finset.card_pos.2 hD0ne
      have hf0 : f j D0 = D0.card := f_hyperplane j fun q hq => (Finset.mem_filter.1 hq).2
      -- the hyperplane part, seen in one dimension less
      have hE : (proj j D0).card = D0.card := hf0
      have ih0 := ih (proj j D0) (Finset.card_pos.1 (by omega))
      rw [hE] at ih0
      have hs0 : ∑ i', f i' (proj j D0) ≤ ∑ i', f (j.succAbove i') D0 :=
        Finset.sum_le_sum fun i' _ => f_proj_le j i' D0
      have hs : ∑ i', f (j.succAbove i') D0 + ∑ i', f (j.succAbove i') D1
          ≤ ∑ i', f (j.succAbove i') D := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i' _ => f_split (Fin.succAbove_ne j i') D
      have hj0 : D0.card ≤ f j D := hf0 ▸ f_mono j (Finset.filter_subset _ _)
      have hj1 : f j D1 ≤ f j D := f_mono j (Finset.filter_subset _ _)
      have htot : ∑ i, f i D = f j D + ∑ i', f (j.succAbove i') D := Fin.sum_univ_succAbove _ j
      have htot1 : ∑ i, f i D1 = f j D1 + ∑ i', f (j.succAbove i') D1 :=
        Fin.sum_univ_succAbove _ j
      -- the two lower bounds
      have b1 : ∑ i', f i' (proj j D0) + ∑ i, f i D1 ≤ ∑ i, f i D := by omega
      have b2 : ∑ i', f i' (proj j D0) + D0.card + ∑ i', f (j.succAbove i') D1
          ≤ ∑ i, f i D := by omega
      have b1' : ((∑ i', f i' (proj j D0) : ℕ) : ℝ) + ((∑ i, f i D1 : ℕ) : ℝ)
          ≤ ((∑ i, f i D : ℕ) : ℝ) := by exact_mod_cast b1
      have b2' : ((∑ i', f i' (proj j D0) : ℕ) : ℝ) + (D0.card : ℝ)
          + ((∑ i', f (j.succAbove i') D1 : ℕ) : ℝ) ≤ ((∑ i, f i D : ℕ) : ℝ) := by
        exact_mod_cast b2
      rcases Finset.eq_empty_or_nonempty D1 with he | hD1ne
      · -- `D` lies in the hyperplane
        have h0 : D0.card = M := by rw [he, Finset.card_empty] at hcard; omega
        rw [h0] at ih0 b2'
        have h1 := bb_succ_le (m := m) hM1
        have h2 : (0 : ℝ) ≤ ((∑ i', f (j.succAbove i') D1 : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      · have hy : 1 ≤ D1.card := Finset.card_pos.2 hD1ne
        have ih1 := ihM D1.card (by omega) D1 rfl hD1ne
        have haff := affine_bound j hD1ne fun q hq => (Finset.mem_filter.1 hq).2
        rw [← hcard]
        apply bb_split hx hy
        · linarith
        · have e : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
          rw [e] at haff
          push_cast at b2' haff ⊢
          push_cast at ih0
          linarith
    · -- zero-free sets
      push Not at hz
      apply bb_le_of_A_le hM1
      have e : ((m + 1 : ℕ) : ℝ) + 2 = (m : ℝ) + 3 := by push_cast; ring
      rw [e]
      set A : ℝ := (M : ℝ) ^ (1 - 1 / (((m + 1 : ℕ) : ℝ) + 1)) with hA
      have haff : ∀ j, ((m : ℝ) + 2) * A ≤ (∑ i, (f i D : ℝ)) - f j D := by
        intro j
        have h := affine_bound j hD (hz j)
        have e2 : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
        rw [Fin.sum_univ_succAbove _ j]
        rw [hM, ← hA, e2] at h
        linarith
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ => haff j
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at hsum
      push_cast at hsum ⊢
      have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      refine le_of_mul_le_mul_left ?_ hm
      linarith

lemma exponent_eq (m : ℕ) : (m : ℝ) / ((m : ℝ) + 1) = 1 - 1 / ((m : ℝ) + 1) := by
  field_simp; ring

/-- **Envelope inequality** (Theorem `thm:envelope`, first part). -/
theorem envelope (m : ℕ) (D : Finset (PS F (m + 2))) (hD : 2 ≤ D.card) :
    min (((m : ℝ) + 2) * (D.card : ℝ) ^ ((m : ℝ) / ((m : ℝ) + 1))) ((m : ℝ) * D.card + 2)
      ≤ ∑ i, (f i D : ℝ) := by
  have h := main_bound m D (Finset.card_pos.1 (by omega))
  push_cast at h
  rw [exponent_eq]
  exact (min_le_bb hD).trans h

/-- **Envelope inequality** (Theorem `thm:envelope`, second part): sizes at least `5`. -/
theorem envelope_large (m : ℕ) (D : Finset (PS F (m + 2))) (hD : 5 ≤ D.card) :
    ((m : ℝ) + 2) * (D.card : ℝ) ^ ((m : ℝ) / ((m : ℝ) + 1)) ≤ ∑ i, (f i D : ℝ) := by
  have h := main_bound m D (Finset.card_pos.1 (by omega))
  push_cast at h
  rw [exponent_eq]
  exact (A_le_bb hD).trans h

/-- **Projection threshold** (Corollary `cor:sapi`). -/
theorem projection_threshold (m : ℕ) (D : Finset (PS F (m + 2))) (hne : D.Nonempty)
    (hD : D.card < 3 ^ (m + 1)) :
    ((m : ℝ) + 2) / 3 * D.card < ∑ i, (f i D : ℝ) := by
  have h := main_bound m D hne
  push_cast at h
  exact (third_lt_bb (Finset.card_pos.2 hne) hD).trans_le h

/-- Corollary `cor:sapi`, last sentence: if every deletion occupies at most `|D|/3` fibres, then
`|D| ≥ 3^{n-1}`. -/
theorem card_ge_of_f_le_third (m : ℕ) (D : Finset (PS F (m + 2))) (hne : D.Nonempty)
    (h : ∀ i, (f i D : ℝ) ≤ (D.card : ℝ) / 3) : 3 ^ (m + 1) ≤ D.card := by
  by_contra hlt
  have h1 := projection_threshold m D hne (not_le.1 hlt)
  have h2 := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  push_cast at h2
  linarith

/-- In a `k`-cover every deletion occupies at most `|D|/k` fibres. -/
lemma mul_f_le_card {k n : ℕ} {D : Finset (PS F (n + 1))} (hc : IsCover k n D) (i : Fin (n + 1)) :
    k * f i D ≤ D.card := by
  have h1 : ∀ z ∈ proj i D, k ≤ (D.filter (fun p => del i p = some z)).card := by
    intro z hz
    obtain ⟨p, hp, hpz⟩ := mem_proj.1 hz
    have := hc p hp i (by rw [hpz]; rfl)
    rwa [hpz] at this
  have h2 : (proj i D).card * k ≤ ∑ z ∈ proj i D, (D.filter (fun p => del i p = some z)).card := by
    rw [← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ h1
  have h3 : ∑ z ∈ proj i D, (D.filter (fun p => del i p = some z)).card
      = ((proj i D).biUnion fun z => D.filter (fun p => del i p = some z)).card := by
    symm
    apply Finset.card_biUnion
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpa hpb
    have ha := (Finset.mem_filter.1 hpa).2
    have hb := (Finset.mem_filter.1 hpb).2
    exact hab (Option.some.inj (ha.symm.trans hb))
  have h4 : ((proj i D).biUnion fun z => D.filter (fun p => del i p = some z)).card ≤ D.card := by
    apply Finset.card_le_card
    intro p hp
    obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.1 hp
    exact (Finset.mem_filter.1 hz).1
  rw [f, mul_comm]
  omega

/-- Proposition `prop:envimpliescover`: the covering bound, deduced from the envelope inequality
(for `n = m + 2 ≥ 2` coordinates; it does not use `ProjArb.cover_card_ge_pow`). -/
theorem cover_card_ge_pow_of_envelope (m k : ℕ) (hk : 2 ≤ k) (D : Finset (PS F (m + 2)))
    (hne : D.Nonempty) (hc : IsCover k (m + 1) D) : k ^ (m + 1) ≤ D.card := by
  have hM1 : 1 ≤ D.card := Finset.card_pos.2 hne
  have hsumN : k * ∑ i, f i D ≤ (m + 2) * D.card := by
    rw [Finset.mul_sum]
    calc ∑ i, k * f i D ≤ ∑ _i : Fin (m + 2), D.card :=
          Finset.sum_le_sum fun i _ => mul_f_le_card hc i
      _ = (m + 2) * D.card := by simp
  rcases Nat.lt_or_ge D.card 5 with h5 | h5
  · -- sizes at most four
    have hb := main_bound m D hne
    have hM2 : 2 ≤ D.card := by
      by_contra h1
      have h1 : D.card = 1 := by omega
      have hf : ∀ i, f i D = 0 := by
        intro i
        have := mul_f_le_card hc i
        rw [h1] at this
        by_contra h0
        have : k * 1 ≤ k * f i D := Nat.mul_le_mul_left k (Nat.one_le_iff_ne_zero.2 h0)
        omega
      rw [h1, bb_one] at hb
      simp only [hf, Finset.sum_const_zero, Nat.cast_zero] at hb
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have hB : m * D.card + 2 ≤ ∑ i, f i D := by
      rw [bb_small hM2 (by omega)] at hb
      exact_mod_cast hb
    generalize (∑ i, f i D) = T at hsumN hB
    generalize D.card = M at hsumN hB hM2 h5 ⊢
    have h2 : k * (m * M + 2) ≤ (m + 2) * M := (Nat.mul_le_mul_left k hB).trans hsumN
    have h3 : 2 * (m * M + 2) ≤ (m + 2) * M := (Nat.mul_le_mul_right _ hk).trans h2
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [zero_add, pow_one]; omega
    · -- here `m = 1`, `M = 4`, `k = 2`
      have h4 : M = 4 ∧ m = 1 := by interval_cases M <;> omega
      obtain ⟨rfl, rfl⟩ := h4
      have hk2 : k = 2 := by omega
      subst hk2; norm_num
  · have h := envelope_large m D h5
    have hM0 : (0 : ℝ) < D.card := by exact_mod_cast hM1
    have hsumR : (k : ℝ) * ∑ i, (f i D : ℝ) ≤ ((m : ℝ) + 2) * D.card := by exact_mod_cast hsumN
    rw [exponent_eq, Real.rpow_sub hM0, Real.rpow_one] at h
    set w : ℝ := (D.card : ℝ) ^ (1 / ((m : ℝ) + 1)) with hw
    have hw0 : 0 < w := Real.rpow_pos_of_pos hM0 _
    have hkw : (k : ℝ) ≤ w := by
      have h1 : (k : ℝ) * (((m : ℝ) + 2) * ((D.card : ℝ) / w)) ≤ ((m : ℝ) + 2) * D.card :=
        le_trans (by gcongr) hsumR
      have h2 : (k : ℝ) * (((m : ℝ) + 2) * ((D.card : ℝ) / w))
          = (((m : ℝ) + 2) * D.card) * (k / w) := by ring
      rw [h2] at h1
      have hpos : 0 < ((m : ℝ) + 2) * (D.card : ℝ) := by positivity
      have h3 : (k : ℝ) / w ≤ 1 := by
        by_contra hgt
        have := mul_lt_mul_of_pos_left (not_le.1 hgt) hpos
        linarith
      rwa [div_le_one hw0] at h3
    have hwp : w ^ (m + 1) = D.card := by
      rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hM0.le]
      push_cast
      rw [one_div_mul_cancel (by positivity), Real.rpow_one]
    have : (k : ℝ) ^ (m + 1) ≤ D.card := by
      rw [← hwp]; gcongr
    exact_mod_cast this

end Envelope

#print axioms Envelope.envelope
#print axioms Envelope.envelope_large
#print axioms Envelope.projection_threshold
#print axioms Envelope.card_ge_of_f_le_third
#print axioms Envelope.cover_card_ge_pow_of_envelope
