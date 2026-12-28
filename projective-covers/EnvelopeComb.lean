import Theorem1Arbitrary
import EnvelopeLW
import Mathlib.Data.Finset.Option
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Occupied fibres of coordinate deletions, and slicing by a coordinate hyperplane
-/

namespace Envelope
open ProjArb Finset
open scoped Classical

variable {F : Type*} [Field F]

/-- `π_i(D \ {e_i})`: the set of all defined values of the deletion `del i` on `D`. -/
noncomputable def proj {n : ℕ} (i : Fin (n + 1)) (D : Finset (PS F (n + 1))) : Finset (PS F n) :=
  eraseNone (D.image (del i))

/-- `f_i(D) = |π_i(D \ {e_i})|`, the number of occupied fibres of the `i`-th coordinate deletion.
The deletion `del i` takes values in `Option`, and is `none` exactly at the coordinate point `e_i`. -/
noncomputable def f {n : ℕ} (i : Fin (n + 1)) (D : Finset (PS F (n + 1))) : ℕ := (proj i D).card

lemma mem_proj {n : ℕ} {i : Fin (n + 1)} {D : Finset (PS F (n + 1))} {z : PS F n} :
    z ∈ proj i D ↔ ∃ p ∈ D, del i p = some z := by
  simp [proj]

/-- Sanity check: `f i D` is the size of the image of `D \ {e_i}`, as in the paper. -/
lemma f_eq_card_image_erase_axis {n : ℕ} (i : Fin (n + 1)) (D : Finset (PS F (n + 1))) :
    f i D = ((D.erase (axis i)).image (del i)).card := by
  rw [f, proj]
  have h : eraseNone (D.image (del i)) = eraseNone ((D.erase (axis i)).image (del i)) := by
    ext z
    simp only [mem_eraseNone, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨p, hp, hz⟩
      refine ⟨p, ⟨?_, hp⟩, hz⟩
      rintro rfl
      rw [del_axis_same] at hz; cases hz
    · rintro ⟨p, ⟨_, hp⟩, hz⟩
      exact ⟨p, hp, hz⟩
  rw [h, card_eraseNone_of_notMem]
  intro hn
  obtain ⟨p, hp, hz⟩ := Finset.mem_image.1 hn
  exact (Finset.mem_erase.1 hp).1 ((del_eq_none_iff_axis i p).1 hz)

/-! ### Representatives -/

lemma del_rep {n : ℕ} (i : Fin (n + 1)) (p : PS F (n + 1)) :
    del i p = del i (Projectivization.mk F p.rep p.rep_ne_zero) := by
  rw [Projectivization.mk_rep]

lemma rep_of_del_eq {n : ℕ} {i : Fin (n + 1)} {p q : PS F (n + 1)} (h : del i p = del i q) :
    ∃ c : F, c ≠ 0 ∧ ∀ j, j ≠ i → q.rep j = c * p.rep j := by
  rw [del_rep i p, del_rep i q] at h
  exact scalar_of_del_eq i p.rep_ne_zero q.rep_ne_zero h

lemma del_eq_none {n : ℕ} {i : Fin (n + 1)} {p : PS F (n + 1)} (h : del i p = none) :
    ∀ j, j ≠ i → p.rep j = 0 := by
  rw [del_rep, del_mk] at h
  by_cases h0 : delLin i p.rep = 0
  · intro j hj
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hj
    have := congrFun h0 k
    rw [delLin_apply, hk] at this
    exact this
  · rw [dite_eq_right h0] at h; cases h

lemma eq_of_rep {n : ℕ} {p q : PS F n} {c : F} (h : ∀ j, q.rep j = c * p.rep j) : p = q := by
  rw [← Projectivization.mk_rep p, ← Projectivization.mk_rep q]
  symm
  apply (Projectivization.mk_eq_mk_iff' F _ _ _ _).2
  exact ⟨c, by ext j; simp [h j]⟩

/-! ### Counting -/

lemma card_eraseNone_image_le {α β γ : Type*} [DecidableEq β] [DecidableEq γ] {S : Finset α}
    {g : α → Option β} {h : α → Option γ}
    (H : ∀ p ∈ S, ∀ q ∈ S, g p = g q → h p = h q) (H0 : ∀ p ∈ S, g p = none → h p = none) :
    (eraseNone (S.image h)).card ≤ (eraseNone (S.image g)).card := by
  apply Finset.card_le_card_of_forall_subsingleton
    (fun z z' => ∃ p ∈ S, h p = some z ∧ g p = some z')
  · intro z hz
    obtain ⟨p, hp, hpz⟩ := Finset.mem_image.1 (mem_eraseNone.1 hz)
    rcases hg : g p with _ | z'
    · rw [H0 p hp hg] at hpz; cases hpz
    · exact ⟨z', mem_eraseNone.2 (Finset.mem_image.2 ⟨p, hp, hg⟩), p, hp, hpz, hg⟩
  · rintro z' _ z1 ⟨_, p, hp, hp1, hp2⟩ z2 ⟨_, q, hq, hq1, hq2⟩
    have := H p hp q hq (hp2.trans hq2.symm)
    rw [hp1, hq1] at this
    exact Option.some.inj this

lemma f_mono {n : ℕ} (i : Fin (n + 1)) {D E : Finset (PS F (n + 1))} (h : D ⊆ E) :
    f i D ≤ f i E := by
  apply Finset.card_le_card
  intro z hz
  obtain ⟨p, hp, hz⟩ := mem_proj.1 hz
  exact mem_proj.2 ⟨p, h hp, hz⟩

lemma f_le_card {n : ℕ} (i : Fin (n + 1)) (D : Finset (PS F (n + 1))) : f i D ≤ D.card :=
  (card_eraseNone_le _).trans Finset.card_image_le

/-- On the hyperplane `x_j = 0` the deletion of coordinate `j` is defined and injective. -/
lemma f_hyperplane {n : ℕ} (j : Fin (n + 1)) {D : Finset (PS F (n + 1))}
    (h : ∀ p ∈ D, p.rep j = 0) : f j D = D.card := by
  apply le_antisymm (f_le_card j D)
  have := card_eraseNone_image_le (S := D) (g := del j) (h := some) ?_ ?_
  · rwa [eraseNone_image_some] at this
  · intro p hp q hq hpq
    obtain ⟨c, _, hc⟩ := rep_of_del_eq hpq
    congr 1
    apply eq_of_rep (c := c)
    intro k
    by_cases hk : k = j
    · rw [hk, h p hp, h q hq, mul_zero]
    · exact hc k hk
  · intro p hp hnone
    exfalso
    apply p.rep_ne_zero
    funext k
    by_cases hk : k = j
    · rw [hk]; exact h p hp
    · exact del_eq_none hnone k hk

/-- Deleting coordinate `i'` after coordinate `j` occupies at most as many fibres as deleting the coordinate
`j.succAbove i'` in the original space. -/
lemma f_proj_le {n : ℕ} (j : Fin (n + 2)) (i' : Fin (n + 1)) (D : Finset (PS F (n + 2))) :
    f i' (proj j D) ≤ f (j.succAbove i') D := by
  have e : proj i' (proj j D)
      = eraseNone (D.image (fun p => (del j p).bind (fun q => del i' q))) := by
    ext z
    simp only [mem_proj, mem_eraseNone, Finset.mem_image, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨q, ⟨p, hp, hpq⟩, hq⟩
      exact ⟨p, hp, q, hpq, hq⟩
    · rintro ⟨p, hp, q, hpq, hq⟩
      exact ⟨q, ⟨p, hp, hpq⟩, hq⟩
  have hne : ∀ k, j.succAbove (i'.succAbove k) ≠ j.succAbove i' := by
    intro k hk
    exact Fin.succAbove_ne i' k (Fin.succAbove_right_injective hk)
  have hb : ∀ p : PS F (n + 2), (del j p).bind (fun q => del i' q) =
      if h : delLin i' (delLin j p.rep) = 0 then none
      else some (Projectivization.mk F (delLin i' (delLin j p.rep)) h) := by
    intro p
    rw [← del_bind_mk i' j p.rep p.rep_ne_zero, Projectivization.mk_rep]
  rw [f, e]
  apply card_eraseNone_image_le
  · intro p _ q _ hpq
    obtain ⟨c, hc0, hc⟩ := rep_of_del_eq hpq
    have hv : delLin i' (delLin j q.rep) = c • delLin i' (delLin j p.rep) := by
      ext k
      simp only [delLin_apply, Pi.smul_apply, smul_eq_mul]
      exact hc _ (hne k)
    show (del j p).bind (fun q => del i' q) = (del j q).bind (fun q => del i' q)
    rw [hb p, hb q]
    by_cases h0 : delLin i' (delLin j p.rep) = 0
    · have h0' : delLin i' (delLin j q.rep) = 0 := by rw [hv, h0, smul_zero]
      rw [dite_eq_left h0, dite_eq_left h0']
    · have h0' : delLin i' (delLin j q.rep) ≠ 0 := by
        rw [hv]; exact smul_ne_zero hc0 h0
      rw [dite_eq_right h0, dite_eq_right h0']
      congr 1
      symm
      exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).2 ⟨c, hv.symm⟩
  · intro p _ hnone
    show (del j p).bind (fun q => del i' q) = none
    have h0 : delLin i' (delLin j p.rep) = 0 := by
      ext k
      simp only [delLin_apply, Pi.zero_apply]
      exact del_eq_none hnone _ (hne k)
    rw [hb p, dite_eq_left h0]

/-- For `i ≠ j` the images of the part in the hyperplane `x_j = 0` and of the rest are disjoint. -/
lemma f_split {n : ℕ} {i j : Fin (n + 1)} (hij : i ≠ j) (D : Finset (PS F (n + 1))) :
    f i (D.filter (fun p => p.rep j = 0)) + f i (D.filter (fun p => ¬ p.rep j = 0)) ≤ f i D := by
  have hd : Disjoint (proj i (D.filter (fun p => p.rep j = 0)))
      (proj i (D.filter (fun p => ¬ p.rep j = 0))) := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    obtain ⟨p, hp, hpz⟩ := mem_proj.1 h1
    obtain ⟨q, hq, hqz⟩ := mem_proj.1 h2
    obtain ⟨c, _, hc⟩ := rep_of_del_eq (hpz.trans hqz.symm)
    apply (Finset.mem_filter.1 hq).2
    rw [hc j hij.symm, (Finset.mem_filter.1 hp).2, mul_zero]
  rw [f, f, ← Finset.card_union_of_disjoint hd]
  apply Finset.card_le_card
  apply Finset.union_subset
  · intro z hz
    obtain ⟨p, hp, hz⟩ := mem_proj.1 hz
    exact mem_proj.2 ⟨p, (Finset.mem_filter.1 hp).1, hz⟩
  · intro z hz
    obtain ⟨p, hp, hz⟩ := mem_proj.1 hz
    exact mem_proj.2 ⟨p, (Finset.mem_filter.1 hp).1, hz⟩

/-- Loomis–Whitney for the affine chart `x_j ≠ 0`. -/
lemma affine_bound {r : ℕ} (j : Fin (r + 2)) {D : Finset (PS F (r + 2))} (hD : D.Nonempty)
    (h : ∀ p ∈ D, p.rep j ≠ 0) :
    ((r : ℝ) + 1) * (D.card : ℝ) ^ (1 - 1 / ((r : ℝ) + 1))
      ≤ ∑ i', (f (j.succAbove i') D : ℝ) := by
  set N : PS F (r + 2) → (Fin (r + 1) → F) := fun p k => p.rep (j.succAbove k) / p.rep j with hN
  have hcard : (D.image N).card = D.card := by
    apply Finset.card_image_of_injOn
    intro p hp q hq hpq
    have hp := h p (Finset.mem_coe.1 hp)
    have hq := h q (Finset.mem_coe.1 hq)
    apply eq_of_rep (c := q.rep j / p.rep j)
    intro k
    by_cases hk : k = j
    · rw [hk]; field_simp
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk
      have := congrFun hpq l
      simp only [hN] at this
      rw [div_eq_div_iff hp hq] at this
      field_simp
      linear_combination -this
  have hlw := loomis_whitney_sum r (D.image N) (hD.image _)
  rw [hcard] at hlw
  refine hlw.trans ?_
  apply Finset.sum_le_sum
  intro i' _
  have hne : ∀ k, j.succAbove (i'.succAbove k) ≠ j.succAbove i' := by
    intro k hk
    exact Fin.succAbove_ne i' k (Fin.succAbove_right_injective hk)
  have hji : j ≠ j.succAbove i' := (Fin.succAbove_ne j i').symm
  have := card_eraseNone_image_le (S := D) (g := del (j.succAbove i'))
    (h := fun p => some (rho i' (N p))) ?_ ?_
  · have e : D.image (fun p => some (rho i' (N p))) = ((D.image N).image (rho i')).image some := by
      rw [Finset.image_image, Finset.image_image]; rfl
    rw [e, eraseNone_image_some] at this
    exact_mod_cast this
  · intro p hp q hq hpq
    obtain ⟨c, hc0, hc⟩ := rep_of_del_eq hpq
    show some (rho i' (N p)) = some (rho i' (N q))
    congr 1
    funext k
    simp only [rho, hN]
    rw [hc _ (hne k), hc j hji, mul_div_mul_left _ _ hc0]
  · intro p hp hnone
    exact absurd (del_eq_none hnone j hji) (h p hp)

lemma f_pos_or {n : ℕ} (i : Fin (n + 1)) (D : Finset (PS F (n + 1))) :
    1 ≤ f i D ∨ ∀ p ∈ D, p = axis i := by
  by_cases h : ∃ p ∈ D, p ≠ axis i
  · left
    obtain ⟨p, hp, hpa⟩ := h
    rcases hz : del i p with _ | z
    · exact absurd ((del_eq_none_iff_axis i p).1 hz) hpa
    · exact Finset.card_pos.2 ⟨z, mem_proj.2 ⟨p, hp, hz⟩⟩
  · right
    push Not at h
    exact h

end Envelope
