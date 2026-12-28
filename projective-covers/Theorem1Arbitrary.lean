import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Sets
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Data.Fin.Tuple.Basic

open scoped Classical LinearAlgebra.Projectivization

namespace ProjArb

variable {F : Type*} [Field F]

/-- Projective space of dimension `n-1` over `F`. -/
abbrev PS (F : Type*) [Field F] (n : ℕ) := ℙ F (Fin n → F)

noncomputable instance psDecEq (n : ℕ) : DecidableEq (PS F n) := Classical.decEq _

/-- Linear map deleting coordinate `t`. -/
def delLin {n : ℕ} (t : Fin (n+1)) : (Fin (n+1) → F) →ₗ[F] (Fin n → F) where
  toFun v k := v (t.succAbove k)
  map_add' v w := by ext k; simp
  map_smul' a v := by ext k; simp

@[simp] lemma delLin_apply {n : ℕ} (t : Fin (n+1)) (v : Fin (n+1) → F) (k : Fin n) :
    delLin t v k = v (t.succAbove k) := rfl

/-- Partial coordinate deletion on projective space. -/
noncomputable def del {n : ℕ} (t : Fin (n+1)) (p : PS F (n+1)) : Option (PS F n) :=
  Projectivization.lift (K := F) (V := Fin (n+1) → F)
    (fun v =>
      if h : delLin t v.1 = 0 then none
      else some (Projectivization.mk F (delLin t v.1) h))
    (by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ c hc
      dsimp at hc
      have hc0 : c ≠ 0 := by
        intro hzero
        apply ha
        rw [hc, hzero, zero_smul]
      have hlin : delLin t a = c • delLin t b := by
        rw [hc, map_smul]
      by_cases hbzero : delLin t b = 0
      · have hazero : delLin t a = 0 := by rw [hlin, hbzero, smul_zero]
        simp [hbzero, hazero]
      · have hazero : delLin t a ≠ 0 := by
          intro h
          apply hbzero
          have hscaled : delLin t b = c⁻¹ • delLin t a := by
            rw [hlin, smul_smul, inv_mul_cancel₀ hc0, one_smul]
          rw [hscaled, h, smul_zero]
        simp [hbzero, hazero]
        exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).2 ⟨c, hlin.symm⟩)
    p

@[simp] lemma del_mk {n : ℕ} (t : Fin (n+1)) (v : Fin (n+1) → F) (hv : v ≠ 0) :
    del t (Projectivization.mk F v hv) =
      if h : delLin t v = 0 then none
      else some (Projectivization.mk F (delLin t v) h) := rfl

/-- Coordinate axis point `e_t`. -/
noncomputable def axis {n : ℕ} (t : Fin n) : PS F n :=
  Projectivization.mk F (Pi.single t (1 : F)) (by
    intro h
    have := congrFun h t
    simpa using this)

@[simp] lemma del_axis_same {n : ℕ} (t : Fin (n+1)) :
    del t (axis (F := F) t) = none := by
  rw [axis, del_mk]
  have hzero : delLin t (Pi.single t (1 : F) : Fin (n+1) → F) = 0 := by
    ext k
    simp [delLin, Pi.single_eq_of_ne (Fin.succAbove_ne t k).symm]
  simp [hzero]

lemma del_eq_none_iff_axis {n : ℕ} (t : Fin (n+1)) (p : PS F (n+1)) :
    del t p = none ↔ p = axis (F := F) t := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [del_mk]
    by_cases hzero : delLin t v = 0
    · simp only [hzero, dite_true]
      constructor
      · intro _
        exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).2 ⟨v t, by
          ext j
          by_cases hjt : j = t
          · subst hjt; simp
          · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (x := j) (y := t) hjt
            have hvj : v j = 0 := by
              have := congrFun hzero k
              simpa [delLin, hk] using this
            simp [hjt, hvj]⟩
      · intro _; trivial
    · rw [dif_neg hzero]
      constructor
      · intro h; cases h
      · intro hp
        exfalso
        apply hzero
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).1 hp
        rw [← hc]
        ext k
        simp [delLin]

end ProjArb

namespace ProjArb

variable {F : Type*} [Field F]

lemma scalar_of_del_eq {n : ℕ} (t : Fin (n+1)) {v w : Fin (n+1) → F}
    (hv : v ≠ 0) (hw : w ≠ 0)
    (h : del t (Projectivization.mk F v hv) = del t (Projectivization.mk F w hw)) :
    ∃ c : F, c ≠ 0 ∧ ∀ j : Fin (n+1), j ≠ t → w j = c * v j := by
  by_cases hv0 : delLin t v = 0
  · have hw0 : delLin t w = 0 := by
      rw [del_mk, del_mk] at h
      rw [dif_pos hv0] at h
      by_contra hwne
      rw [dif_neg hwne] at h
      cases h
    refine ⟨1, one_ne_zero, ?_⟩
    intro j hj
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (x := j) (y := t) hj
    have vj : v j = 0 := by
      have := congrFun hv0 k
      simpa [delLin, hk] using this
    have wj : w j = 0 := by
      have := congrFun hw0 k
      simpa [delLin, hk] using this
    simp [vj, wj]
  · rw [del_mk, del_mk] at h
    rw [dif_neg hv0] at h
    by_cases hw0 : delLin t w = 0
    · rw [dif_pos hw0] at h
      cases h
    · rw [dif_neg hw0] at h
      have hAB : Projectivization.mk F (delLin t v) hv0 =
          Projectivization.mk F (delLin t w) hw0 := Option.some.inj h
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).1 hAB
      have hc0 : c ≠ 0 := by
        intro hzero
        apply hv0
        rw [← hc, hzero, zero_smul]
      refine ⟨c⁻¹, inv_ne_zero hc0, ?_⟩
      intro j hj
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (x := j) (y := t) hj
      have hcoeff : c * w j = v j := by
        have := congrFun hc k
        simpa [delLin, hk] using this
      rw [← hcoeff, inv_mul_cancel_left₀ hc0]

lemma eq_of_two_del_mk_eq {n : ℕ} {t s : Fin (n+1)} (hts : t ≠ s)
    {v w : Fin (n+1) → F} (hv : v ≠ 0) (hw : w ≠ 0)
    {r : Fin (n+1)} (hrt : r ≠ t) (hrs : r ≠ s) (hvr : v r ≠ 0)
    (ht : del t (Projectivization.mk F v hv) = del t (Projectivization.mk F w hw))
    (hs : del s (Projectivization.mk F v hv) = del s (Projectivization.mk F w hw)) :
    Projectivization.mk F v hv = Projectivization.mk F w hw := by
  obtain ⟨ct, hct0, hct⟩ := scalar_of_del_eq t hv hw ht
  obtain ⟨cs, hcs0, hcs⟩ := scalar_of_del_eq s hv hw hs
  have hctr : w r = ct * v r := hct r hrt
  have hcsr : w r = cs * v r := hcs r hrs
  have hctcs : ct = cs := by
    apply mul_right_cancel₀ hvr
    rw [← hctr, ← hcsr]
  have hrel : ∀ j : Fin (n+1), w j = ct * v j := by
    intro j
    by_cases hjt : j = t
    · subst hjt
      rw [hcs j hts, hctcs]
    · exact hct j hjt
  apply (Projectivization.mk_eq_mk_iff' F _ _ _ _).2
  refine ⟨ct⁻¹, ?_⟩
  ext j
  simp [hrel j, inv_mul_cancel_left₀ hct0]

lemma del_bind_mk {r : ℕ} (s : Fin (r+1)) (t : Fin (r+2)) (v : Fin (r+2) → F) (hv : v ≠ 0) :
    Option.bind (del t (Projectivization.mk F v hv)) (fun q => del s q) =
      if h : delLin s (delLin t v) = 0 then none
      else some (Projectivization.mk F (delLin s (delLin t v)) h) := by
  rw [del_mk]
  by_cases ht : delLin t v = 0
  · rw [dif_pos ht]
    have hzero : delLin s (delLin t v) = 0 := by rw [ht, map_zero]
    rw [dif_pos hzero]
    rfl
  · rw [dif_neg ht]
    simp only [Option.bind_some]
    rw [del_mk]

lemma succAbove_castSucc_castSucc {r : ℕ} (j : Fin (r+1)) (k : Fin r) :
    (j.castSucc).succAbove (k.castSucc) = (j.succAbove k).castSucc := by
  by_cases h : k.castSucc < j
  · have hL : (k.castSucc).castSucc < (j.castSucc : Fin (r+2)) := by
      rw [Fin.lt_def] at h ⊢
      simpa only [Fin.val_castSucc] using h
    rw [Fin.succAbove_of_castSucc_lt _ _ hL, Fin.succAbove_of_castSucc_lt j k h]
  · have hRle : j ≤ k.castSucc := le_of_not_gt h
    have hLle : (j.castSucc : Fin (r+2)) ≤ (k.castSucc).castSucc := by
      rw [Fin.le_def] at hRle ⊢
      exact hRle
    rw [Fin.succAbove_of_le_castSucc _ _ hLle, Fin.succAbove_of_le_castSucc j k hRle]
    exact Fin.succ_castSucc k

lemma succAbove_last_castSucc {r : ℕ} (j : Fin (r+1)) (k : Fin r) :
    (Fin.last (r+1)).succAbove (j.succAbove k) =
      (j.castSucc).succAbove ((Fin.last r).succAbove k) := by
  rw [Fin.succAbove_last, Fin.succAbove_last]
  exact (succAbove_castSucc_castSucc j k).symm

lemma del_bind_comm {n : ℕ} (j : Fin (n+1)) (p : PS F (n+2)) :
    Option.bind (del (Fin.last (n+1)) p) (fun q => del j q) =
    Option.bind (del (j.castSucc) p) (fun q => del (Fin.last n) q) := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [del_bind_mk, del_bind_mk]
    have hraw : delLin j (delLin (Fin.last (n+1)) v) =
        delLin (Fin.last n) (delLin (j.castSucc) v) := by
      ext k
      simp only [delLin_apply]
      exact congrArg v (succAbove_last_castSucc j k)
    rw [hraw]

end ProjArb

namespace ProjArb

variable {F : Type*} [Field F]

lemma axis_ne {n : ℕ} {s t : Fin n} (hst : s ≠ t) : axis (F := F) s ≠ axis (F := F) t := by
  intro h
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).1 h
  have hs := congrFun hc s
  simp [Pi.single_eq_of_ne hst] at hs

lemma del_last_axis_castSucc {r : ℕ} (j : Fin (r+1)) :
    del (Fin.last (r+1)) (axis (F := F) (j.castSucc : Fin (r+2))) = some (axis (F := F) j) := by
  rw [axis, del_mk]
  have hzero_ne : delLin (Fin.last (r+1)) (Pi.single (j.castSucc : Fin (r+2)) (1 : F)) ≠ 0 := by
    intro h
    have hk : (delLin (Fin.last (r+1)) (Pi.single (j.castSucc : Fin (r+2)) (1 : F))) j = 0 := by
      rw [h]; simp
    simp [delLin, Fin.succAbove_last] at hk
  rw [dif_neg hzero_ne]
  congr 1
  apply (Projectivization.mk_eq_mk_iff' F _ _ _ _).2
  refine ⟨1, ?_⟩
  ext k
  simp only [Pi.smul_apply, smul_eq_mul, one_mul, delLin_apply, Fin.succAbove_last]
  by_cases hk : k = j
  · subst hk
    simp
  · have hk' : k.castSucc ≠ j.castSucc := fun h => hk (Fin.castSucc_inj.mp h)
    simp [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk']

def IsCover (k : ℕ) (r : ℕ) (D : Finset (PS F (r+1))) : Prop :=
  ∀ (p : PS F (r+1)), p ∈ D → ∀ t : Fin (r+1),
    (del t p).isSome → k ≤ (D.filter (fun q => del t q = del t p)).card

lemma fibre_card_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (D : Finset α) (f : α → β) (k : ℕ)
    (h : ∀ x ∈ D, k ≤ (D.filter (fun y => f y = f x)).card) :
    k * (D.image f).card ≤ D.card := by
  let D' := D.image f
  have hmaps : Set.MapsTo f (↑D : Set α) (↑D' : Set β) := by
    intro x hx
    exact Finset.mem_image_of_mem f hx
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hsum : ∑ b ∈ D', k ≤ ∑ b ∈ D', (D.filter (fun y => f y = b)).card := by
    apply Finset.sum_le_sum
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    exact h x hx
  calc
    k * D'.card = ∑ b ∈ D', k := by
      simp [Finset.sum_const, mul_comm]
    _ ≤ ∑ b ∈ D', (D.filter (fun y => f y = b)).card := hsum

end ProjArb

namespace ProjArb

variable {F : Type*} [Field F]

lemma exists_ne_axis_coord {n : ℕ} (y : PS F n) {j : Fin n}
    (hy : y ≠ axis (F := F) j) :
    ∃ k : Fin n, k ≠ j ∧ y.rep k ≠ 0 := by
  by_contra h
  push_neg at h
  have hothers : ∀ k : Fin n, k ≠ j → y.rep k = 0 := fun k hk => h k hk
  have hj0 : y.rep j ≠ 0 := by
    intro hj
    apply Projectivization.rep_ne_zero y
    ext k
    by_cases hk : k = j
    · subst hk; exact hj
    · exact hothers k hk
  apply hy
  rw [← Projectivization.mk_rep y]
  rw [axis]
  apply (Projectivization.mk_eq_mk_iff' F _ _ _ _).2
  refine ⟨y.rep j, ?_⟩
  ext k
  by_cases hk : k = j
  · subst hk
    simp
  · simp [hothers k hk, hk]

noncomputable def dropLast {r : ℕ} (p : PS F (r+2)) : PS F (r+1) :=
  match h : del (Fin.last (r+1)) p with
  | some q => q
  | none => axis (F := F) (⟨0, Nat.succ_pos r⟩ : Fin (r+1))

lemma dropLast_eq_of_del {r : ℕ} {p : PS F (r+2)} {q : PS F (r+1)}
    (h : del (Fin.last (r+1)) p = some q) : dropLast p = q := by
  unfold dropLast
  rw [h]

lemma dropLast_eq_none_default {r : ℕ} {p : PS F (r+2)}
    (h : del (Fin.last (r+1)) p = none) :
    dropLast p = axis (F := F) (⟨0, Nat.succ_pos r⟩ : Fin (r+1)) := by
  unfold dropLast
  rw [h]

lemma proj_isCover (k r : ℕ) (D : Finset (PS F (r+2)))
    (hD : IsCover k (r+1) D) :
    IsCover k r ((D.filter (fun p => (del (Fin.last (r+1)) p).isSome)).image
      (fun p => dropLast p)) := by
  intro y hy hj hsj
  obtain ⟨p, hpDf, hp_eq⟩ := Finset.mem_image.mp hy
  have hpD : p ∈ D := (Finset.mem_filter.mp hpDf).1
  have hp_some : (del (Fin.last (r+1)) p).isSome := (Finset.mem_filter.mp hpDf).2
  have hp_some_eq : ∃ q, del (Fin.last (r+1)) p = some q := Option.isSome_iff_exists.mp hp_some
  obtain ⟨q, hq⟩ := hp_some_eq
  have hqy : q = y := by rw [← hp_eq, dropLast_eq_of_del hq]
  rw [hqy] at hq
  -- hq : del last p = some y, hp_eq : dropLast p = y
  let j : Fin (r+1) := hj
  let s : Fin (r+2) := j.castSucc
  let last : Fin (r+2) := Fin.last (r+1)
  have hsp_some : (del s p).isSome := by
    by_contra hnone
    have hnone_eq : del s p = none := Option.not_isSome_iff_eq_none.mp hnone
    have hp_axis : p = axis (F := F) s := (del_eq_none_iff_axis s p).1 hnone_eq
    have hy_axis : y = axis (F := F) j := by
      have hy_eq : del last p = some (axis (F := F) j) := by
        rw [hp_axis]
        exact del_last_axis_castSucc j
      rw [hq] at hy_eq
      exact Option.some.inj hy_eq
    -- del j y is none, contradiction
    have hnone_j : del j y = none := by rw [hy_axis, del_axis_same]
    rw [hnone_j] at hsj
    simp at hsj
  choose x hx using Option.isSome_iff_exists.mp hsp_some
  -- hx : del s p = some x
  have hcover := hD p hpD s hsp_some
  -- want lower bound on filtered D' fibre; use fibP
  let fibP := D.filter (fun z => del s z = del s p)
  have hfibP_card : k ≤ fibP.card := by simpa [fibP, hsp_some] using hcover
  -- obtain coordinate kcoord ≠ j with nonzero rep in y
  have hy_ne_axis : y ≠ axis (F := F) j := by
    intro hyax
    have hnone : del j y = none := by rw [hyax, del_axis_same]
    have := hsj
    rw [hnone] at this
    simp at this
  obtain ⟨kc, hkc_ne, hyk⟩ := exists_ne_axis_coord y hy_ne_axis
  let rc : Fin (r+2) := kc.castSucc
  have hrc_ne_s : rc ≠ s := by
    intro h
    apply hkc_ne
    exact Fin.castSucc_inj.mp h
  have hrc_ne_last : rc ≠ last := by
    intro h
    have := congrArg Fin.val h
    simp [rc, last, Fin.castSucc, Fin.last] at this
    omega
  have hlast_ne_s : last ≠ s := by
    intro h
    have := congrArg Fin.val h
    simp [last, s, Fin.castSucc, Fin.last] at this
    omega
  -- p.rep rc ≠ 0
  have hp_rc : p.rep rc ≠ 0 := by
    rw [← Projectivization.mk_rep p, del_mk] at hq
    by_cases hz : delLin last p.rep = 0
    · rw [dif_pos hz] at hq; cases hq
    · rw [dif_neg hz] at hq
      have hy_eq : y = Projectivization.mk F (delLin last p.rep) hz := (Option.some.inj hq).symm
      have hrel : ∃ a : F, a • delLin last p.rep = y.rep := by
        have hh : Projectivization.mk F y.rep (Projectivization.rep_ne_zero y) =
            Projectivization.mk F (delLin last p.rep) hz := by
          rw [Projectivization.mk_rep y, hy_eq]
        exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).1 hh
      obtain ⟨a, ha⟩ := hrel
      have hvk : delLin last p.rep kc ≠ 0 := by
        intro h0
        apply hyk
        rw [← ha]
        simp [h0]
      simpa [delLin, rc, last, Fin.succAbove_last] using hvk
  -- For every z in fibP, z has nonzero rc and del last z is some
  have hz_defined : ∀ z ∈ fibP, (del last z).isSome := by
    intro z hz
    have hzD : z ∈ D := (Finset.mem_filter.mp hz).1
    have hzs : del s z = del s p := (Finset.mem_filter.mp hz).2
    have hzrep : Projectivization.mk F z.rep (Projectivization.rep_ne_zero z) =
        z := Projectivization.mk_rep z
    have hprep : Projectivization.mk F p.rep (Projectivization.rep_ne_zero p) =
        p := Projectivization.mk_rep p
    have hs_eq : del s (Projectivization.mk F p.rep (Projectivization.rep_ne_zero p)) =
        del s (Projectivization.mk F z.rep (Projectivization.rep_ne_zero z)) := by
      rw [hzrep, hprep, hzs]
    obtain ⟨c, hc0, hc⟩ := scalar_of_del_eq s (Projectivization.rep_ne_zero p)
      (Projectivization.rep_ne_zero z) hs_eq
    have hzrc : z.rep rc ≠ 0 := by
      have hval : z.rep rc = c * p.rep rc := hc rc hrc_ne_s
      rw [hval]
      exact mul_ne_zero hc0 hp_rc
    have hz_ne_axis : z ≠ axis (F := F) last := by
      intro hzax
      have hsingle_ne : (Pi.single last (1 : F) : Fin (r+2) → F) ≠ 0 := by
        intro hzero
        have := congrFun hzero last
        simpa using this
      have hz_eq : Projectivization.mk F z.rep (Projectivization.rep_ne_zero z) =
          Projectivization.mk F (Pi.single last (1 : F)) hsingle_ne := by
        calc
          Projectivization.mk F z.rep (Projectivization.rep_ne_zero z) = z :=
            Projectivization.mk_rep z
          _ = axis (F := F) last := hzax
          _ = Projectivization.mk F (Pi.single last (1 : F)) hsingle_ne := rfl
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).1 hz_eq
      have hcoord := congrFun ha rc
      have hsing : (Pi.single last (1 : F) : Fin (r+2) → F) rc = 0 :=
        Pi.single_eq_of_ne hrc_ne_last 1
      simp [hsing] at hcoord
      exact hzrc hcoord.symm
    by_contra hno
    have hnone : del last z = none := Option.not_isSome_iff_eq_none.mp hno
    exact hz_ne_axis ((del_eq_none_iff_axis last z).1 hnone)
  -- image under dropLast of fibP is subset target fibre and has card≥k
  let G := fibP.image (fun z => dropLast z)
  have hGcard : fibP.card ≤ G.card := by
    -- injection
    have hinj : Set.InjOn (fun z : PS F (r+2) => dropLast z) (↑fibP : Set (PS F (r+2))) := by
      intro z1 hz1 z2 hz2 heq
      rw [Finset.mem_coe] at hz1 hz2
      have hdelz1 : ∃ q1, del last z1 = some q1 :=
        Option.isSome_iff_exists.mp (hz_defined z1 hz1)
      have hdelz2 : ∃ q2, del last z2 = some q2 :=
        Option.isSome_iff_exists.mp (hz_defined z2 hz2)
      obtain ⟨q1, hq1⟩ := hdelz1
      obtain ⟨q2, hq2⟩ := hdelz2
      have hq12 : q1 = q2 := by
        have h1 : q1 = dropLast z1 := (dropLast_eq_of_del hq1).symm
        have h2 : q2 = dropLast z2 := (dropLast_eq_of_del hq2).symm
        rw [h1, h2]
        exact heq
      subst hq12
      have hzs1 : del s z1 = del s p := (Finset.mem_filter.mp hz1).2
      have hzs2 : del s z2 = del s p := (Finset.mem_filter.mp hz2).2
      have hs_eq : del s z1 = del s z2 := by rw [hzs1, hzs2]
      -- nonzero coord rc for z1,z2 from earlier argument
      have hz_rc : ∀ z ∈ fibP, z.rep rc ≠ 0 := by
        intro z hz
        have hzs : del s z = del s p := (Finset.mem_filter.mp hz).2
        have hzrep : Projectivization.mk F z.rep (Projectivization.rep_ne_zero z) = z :=
          Projectivization.mk_rep z
        have hprep : Projectivization.mk F p.rep (Projectivization.rep_ne_zero p) = p :=
          Projectivization.mk_rep p
        have hs_eq' : del s (Projectivization.mk F p.rep (Projectivization.rep_ne_zero p)) =
            del s (Projectivization.mk F z.rep (Projectivization.rep_ne_zero z)) := by
          rw [hzrep, hprep, hzs]
        obtain ⟨c, hc0, hc⟩ := scalar_of_del_eq s (Projectivization.rep_ne_zero p)
          (Projectivization.rep_ne_zero z) hs_eq'
        have hval : z.rep rc = c * p.rep rc := hc rc hrc_ne_s
        rw [hval]
        exact mul_ne_zero hc0 hp_rc
      have hrc1 := hz_rc z1 hz1
      have hlast_eq : del last z1 = del last z2 := by rw [hq1, hq2]
      have hs_eq_mk : del s (Projectivization.mk F z1.rep (Projectivization.rep_ne_zero z1)) =
          del s (Projectivization.mk F z2.rep (Projectivization.rep_ne_zero z2)) := by
        rw [Projectivization.mk_rep z1, Projectivization.mk_rep z2]
        exact hs_eq
      have hlast_eq_mk : del last (Projectivization.mk F z1.rep (Projectivization.rep_ne_zero z1)) =
          del last (Projectivization.mk F z2.rep (Projectivization.rep_ne_zero z2)) := by
        rw [Projectivization.mk_rep z1, Projectivization.mk_rep z2]
        exact hlast_eq
      have hzeq := eq_of_two_del_mk_eq (t := s) (s := last) (r := rc) hlast_ne_s.symm
        (Projectivization.rep_ne_zero z1) (Projectivization.rep_ne_zero z2)
        hrc_ne_s hrc_ne_last hrc1 hs_eq_mk hlast_eq_mk
      rw [← Projectivization.mk_rep z1, ← Projectivization.mk_rep z2]
      exact hzeq
    rw [Finset.card_image_of_injOn hinj]
  have hGsub : G ⊆ ( (D.filter (fun p => (del (Fin.last (r+1)) p).isSome)).image
      (fun p => dropLast p)).filter (fun z => del j z = del j y) := by
    intro z hz
    obtain ⟨w, hwP, rfl⟩ := Finset.mem_image.mp hz
    have hwD : w ∈ D := (Finset.mem_filter.mp hwP).1
    have hws : del s w = del s p := (Finset.mem_filter.mp hwP).2
    have hw_some : (del last w).isSome := hz_defined w hwP
    obtain ⟨qw, hqw⟩ := Option.isSome_iff_exists.mp hw_some
    have hwdrop : dropLast w = qw := dropLast_eq_of_del hqw
    rw [Finset.mem_filter]
    constructor
    · rw [Finset.mem_image]
      refine ⟨w, ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨hwD, hw_some⟩
    · -- del j (dropLast w) = del j y
      have hcommw := del_bind_comm j w
      have hcommp := del_bind_comm j p
      rw [hqw] at hcommw
      simp only [Option.bind_some] at hcommw
      rw [← hwdrop] at hcommw
      rw [hq] at hcommp
      simp only [Option.bind_some] at hcommp
      -- hcommw : del j (dropLast w) = Option.bind (del s w) ...
      -- hcommp : del j y = Option.bind (del s p) ...
      rw [hcommw, hcommp, hws]
  have htargetcard : k ≤ ((((D.filter (fun p => (del last p).isSome)).image
      (fun p => dropLast p)).filter (fun z => del j z = del j y))).card := by
    calc
      k ≤ fibP.card := hfibP_card
      _ ≤ G.card := hGcard
      _ ≤ _ := Finset.card_le_card hGsub
  simpa [j, last] using htargetcard


variable {F : Type*} [Field F]

theorem cover_card_ge_pow (k : ℕ) (hk : 2 ≤ k) :
    ∀ (r : ℕ) (D : Finset (PS F (r+1))),
      D.Nonempty → IsCover k r D → k ^ r ≤ D.card := by
  intro r
  induction r with
  | zero =>
    intro D hne hcov
    simp only [pow_zero]
    exact Nat.succ_le_of_lt (Finset.card_pos.mpr hne)
  | succ r ih =>
    intro D hne hcov
    let last : Fin (r+2) := Fin.last (r+1)
    let Df : Finset (PS F (r+2)) := D.filter (fun p => (del last p).isSome)
    let D' : Finset (PS F (r+1)) := Df.image (fun p => dropLast p)
    have hDf_ne : Df.Nonempty := by
      by_contra hnot
      have hempty : Df = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnot
      have hall_axis : ∀ q ∈ D, q = axis (F := F) last := by
        intro q hq
        have hnotmem : q ∉ Df := by rw [hempty]; simp
        have hnotsome : ¬ (del last q).isSome := by
          intro hsome
          exact hnotmem (Finset.mem_filter.mpr ⟨hq, hsome⟩)
        exact (del_eq_none_iff_axis last q).1 (Option.not_isSome_iff_eq_none.mp hnotsome)
      obtain ⟨p0, hp0D⟩ := hne
      have hp0_axis : p0 = axis (F := F) last := hall_axis p0 hp0D
      let t0 : Fin (r+2) := ⟨0, Nat.zero_lt_succ (r+1)⟩
      have ht0last : t0 ≠ last := by
        intro h
        have := congrArg Fin.val h
        simp [t0, last, Fin.last] at this
      have hdel_not_none : del t0 p0 ≠ none := by
        intro hnone
        have hpd : p0 = axis (F := F) t0 := (del_eq_none_iff_axis t0 p0).1 hnone
        rw [hp0_axis] at hpd
        exact axis_ne (F := F) (s := t0) (t := last) ht0last hpd.symm
      have hsome_t0 : (del t0 p0).isSome := by
        cases hopt : del t0 p0 with
        | none => exact absurd hopt hdel_not_none
        | some q => rfl
      have hcov_t0 := hcov p0 hp0D t0 hsome_t0
      have hDsub : D ⊆ {p0} := by
        intro q hq
        rw [Finset.mem_singleton]
        rw [hall_axis q hq, hp0_axis]
      have hDcard_le : D.card ≤ 1 := by
        calc
          D.card ≤ ({p0} : Finset (PS F (r+2))).card := Finset.card_le_card hDsub
          _ = 1 := Finset.card_singleton p0
      have hfib_le : (D.filter (fun q => del t0 q = del t0 p0)).card ≤ 1 := by
        calc
          (D.filter (fun q => del t0 q = del t0 p0)).card ≤ D.card :=
            Finset.card_filter_le _ _
          _ ≤ 1 := hDcard_le
      have hk1 : k ≤ 1 := le_trans hcov_t0 hfib_le
      omega
    have hD'ne : D'.Nonempty := by
      obtain ⟨p, hp⟩ := hDf_ne
      exact ⟨dropLast p, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
    have hD'cover : IsCover k r D' := proj_isCover k r D hcov
    have ih' : k ^ r ≤ D'.card := ih D' hD'ne hD'cover
    have hfib_g : ∀ p ∈ Df, k ≤ (Df.filter (fun q => dropLast q = dropLast p)).card := by
      intro p hpDf
      have hpD : p ∈ D := (Finset.mem_filter.mp hpDf).1
      have hpsome : (del last p).isSome := (Finset.mem_filter.mp hpDf).2
      obtain ⟨q0, hq0⟩ := Option.isSome_iff_exists.mp hpsome
      have hpd : dropLast p = q0 := dropLast_eq_of_del hq0
      have hcov_last := hcov p hpD last hpsome
      have heqfib : Df.filter (fun q => dropLast q = dropLast p) =
          D.filter (fun q => del last q = del last p) := by
        ext z
        constructor
        · intro hz
          have hzDf : z ∈ Df := (Finset.mem_filter.mp hz).1
          have hzeq : dropLast z = dropLast p := (Finset.mem_filter.mp hz).2
          have hzD : z ∈ D := (Finset.mem_filter.mp hzDf).1
          refine Finset.mem_filter.mpr ⟨hzD, ?_⟩
          have hzsome : (del last z).isSome := (Finset.mem_filter.mp hzDf).2
          obtain ⟨qz, hqz⟩ := Option.isSome_iff_exists.mp hzsome
          have hzdrop : dropLast z = qz := dropLast_eq_of_del hqz
          have hz_q0 : qz = q0 := by rw [← hzdrop, hzeq, hpd]
          rw [hqz, hq0, hz_q0]
        · intro hz
          have hzD : z ∈ D := (Finset.mem_filter.mp hz).1
          have hdel_eq : del last z = del last p := (Finset.mem_filter.mp hz).2
          have hzsome : (del last z).isSome := by
            rw [hdel_eq]; exact hpsome
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hzD, hzsome⟩, ?_⟩
          obtain ⟨qz, hqz⟩ := Option.isSome_iff_exists.mp hzsome
          have hzdrop : dropLast z = qz := dropLast_eq_of_del hqz
          rw [hzdrop]
          have : some qz = some q0 := by rw [← hqz, hdel_eq, hq0]
          have hzq : qz = q0 := Option.some.inj this
          rw [hzq, hpd]
      rw [heqfib]
      exact hcov_last
    have hfb := fibre_card_bound Df (fun p => dropLast p) k hfib_g
    have hDfcard_le : Df.card ≤ D.card := Finset.card_filter_le _ _
    calc
      k ^ (r+1) = k * k ^ r := by rw [pow_succ, Nat.mul_comm]
      _ ≤ k * D'.card := Nat.mul_le_mul_left k ih'
      _ ≤ Df.card := hfb
      _ ≤ D.card := hDfcard_le

#print axioms ProjArb.cover_card_ge_pow

end ProjArb

namespace ProjArb

variable {F : Type*} [Field F]

lemma projective_one_subsingleton : Subsingleton (PS F 1) := by
  constructor
  intro p q
  induction p using Projectivization.ind with
  | h v hv =>
    induction q using Projectivization.ind with
    | h w hw =>
      apply (Projectivization.mk_eq_mk_iff' F _ _ _ _).2
      have hw0 : w 0 ≠ 0 := by
        intro h0
        apply hw
        ext i
        have hi : i = 0 := Fin.eq_zero i
        subst hi
        simpa using h0
      refine ⟨v 0 / w 0, ?_⟩
      ext i
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      simp only [Pi.smul_apply, smul_eq_mul]
      exact div_mul_cancel₀ (v 0) hw0

/-- Equality case in dimension 1 (P^1): no coordinate axis occurs. -/
theorem equality_axis_free_dim_one (k : ℕ) (hk : 2 ≤ k)
    (D : Finset (PS F 2)) (hD : IsCover k 1 D) (hcard : D.card = k) :
    axis (F := F) (0 : Fin 2) ∉ D ∧ axis (F := F) (1 : Fin 2) ∉ D := by
  classical
  haveI : Subsingleton (PS F 1) := projective_one_subsingleton (F := F)
  have hkpos : 0 < k := by omega
  constructor
  · intro he0
    have hcard_pos : 0 < D.card := by rw [hcard]; exact hkpos
    have herase_card : (D.erase (axis (F := F) (0 : Fin 2))).card = k - 1 := by
      rw [Finset.card_erase_of_mem he0, hcard]
    have herase_ne : (D.erase (axis (F := F) (0 : Fin 2))).Nonempty := by
      rw [← Finset.card_pos, herase_card]
      omega
    obtain ⟨p, hp_erase⟩ := herase_ne
    have hpD : p ∈ D := (Finset.mem_erase.mp hp_erase).2
    have hpne : p ≠ axis (F := F) (0 : Fin 2) := (Finset.mem_erase.mp hp_erase).1
    have hpdel_notnone : del (0 : Fin 2) p ≠ none := by
      intro hnone
      exact hpne ((del_eq_none_iff_axis (0 : Fin 2) p).1 hnone)
    have hpsome : (del (0 : Fin 2) p).isSome :=
      Option.isSome_iff_ne_none.mpr hpdel_notnone
    have hfib := hD p hpD (0 : Fin 2) hpsome
    have hfilt : D.filter (fun q => del (0 : Fin 2) q = del (0 : Fin 2) p) =
        D.erase (axis (F := F) (0 : Fin 2)) := by
      ext q
      constructor
      · intro hq
        have hqD := (Finset.mem_filter.mp hq).1
        have hqeq := (Finset.mem_filter.mp hq).2
        refine Finset.mem_erase.mpr ⟨?_, hqD⟩
        intro hqaxis
        rw [hqaxis, del_axis_same] at hqeq
        have hsome := hpsome
        rw [← hqeq] at hsome
        simp at hsome
      · intro hq
        have hqD := (Finset.mem_erase.mp hq).2
        have hqne := (Finset.mem_erase.mp hq).1
        have hq_some : (del (0 : Fin 2) q).isSome := by
          apply Option.isSome_iff_ne_none.mpr
          intro hnone
          exact hqne ((del_eq_none_iff_axis (0 : Fin 2) q).1 hnone)
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hq_some
        obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hpsome
        have hrs : r = s := Subsingleton.elim r s
        subst hrs
        exact Finset.mem_filter.mpr ⟨hqD, by rw [hr, hs]⟩
    rw [hfilt, herase_card] at hfib
    omega
  · intro he1
    have hcard_pos : 0 < D.card := by rw [hcard]; exact hkpos
    have herase_card : (D.erase (axis (F := F) (1 : Fin 2))).card = k - 1 := by
      rw [Finset.card_erase_of_mem he1, hcard]
    have herase_ne : (D.erase (axis (F := F) (1 : Fin 2))).Nonempty := by
      rw [← Finset.card_pos, herase_card]
      omega
    obtain ⟨p, hp_erase⟩ := herase_ne
    have hpD : p ∈ D := (Finset.mem_erase.mp hp_erase).2
    have hpne : p ≠ axis (F := F) (1 : Fin 2) := (Finset.mem_erase.mp hp_erase).1
    have hpdel_notnone : del (1 : Fin 2) p ≠ none := by
      intro hnone
      exact hpne ((del_eq_none_iff_axis (1 : Fin 2) p).1 hnone)
    have hpsome : (del (1 : Fin 2) p).isSome :=
      Option.isSome_iff_ne_none.mpr hpdel_notnone
    have hfib := hD p hpD (1 : Fin 2) hpsome
    have hfilt : D.filter (fun q => del (1 : Fin 2) q = del (1 : Fin 2) p) =
        D.erase (axis (F := F) (1 : Fin 2)) := by
      ext q
      constructor
      · intro hq
        have hqD := (Finset.mem_filter.mp hq).1
        have hqeq := (Finset.mem_filter.mp hq).2
        refine Finset.mem_erase.mpr ⟨?_, hqD⟩
        intro hqaxis
        rw [hqaxis, del_axis_same] at hqeq
        have hsome := hpsome
        rw [← hqeq] at hsome
        simp at hsome
      · intro hq
        have hqD := (Finset.mem_erase.mp hq).2
        have hqne := (Finset.mem_erase.mp hq).1
        have hq_some : (del (1 : Fin 2) q).isSome := by
          apply Option.isSome_iff_ne_none.mpr
          intro hnone
          exact hqne ((del_eq_none_iff_axis (1 : Fin 2) q).1 hnone)
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hq_some
        obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hpsome
        have hrs : r = s := Subsingleton.elim r s
        subst hrs
        exact Finset.mem_filter.mpr ⟨hqD, by rw [hr, hs]⟩
    rw [hfilt, herase_card] at hfib
    omega

end ProjArb

namespace ProjArb

variable {F : Type*} [Field F]

/-- Equality case in arbitrary dimension: the last coordinate projection is a
minimal cover of size `k^s`, no point is dropped (so the last axis is absent),
and the total number of points is accounted for by the projected fibres. -/
theorem equality_last_structure (k s : ℕ) (hk : 2 ≤ k)
    (D : Finset (PS F (s+2))) (hD : IsCover k (s+1) D)
    (hcard : D.card = k ^ (s+1)) :
    let last : Fin (s+2) := Fin.last (s+1)
    let Df : Finset (PS F (s+2)) := D.filter (fun p => (del last p).isSome)
    let D' : Finset (PS F (s+1)) := Df.image (fun p => dropLast p)
    axis (F := F) last ∉ D ∧ D'.card = k ^ s ∧ Df.card = D.card := by
  classical
  intro last Df D'
  have hkpos : 0 < k := by omega
  have hcardpos : 0 < D.card := by rw [hcard]; exact Nat.pow_pos hkpos
  have hDne : D.Nonempty := Finset.card_pos.mp hcardpos
  have hDf_ne : Df.Nonempty := by
    by_contra hnot
    have hempty : Df = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnot
    have hall_axis : ∀ q ∈ D, q = axis (F := F) last := by
      intro q hq
      have hnotmem : q ∉ Df := by rw [hempty]; simp
      have hnotsome : ¬ (del last q).isSome := by
        intro hsome
        exact hnotmem (Finset.mem_filter.mpr ⟨hq, hsome⟩)
      exact (del_eq_none_iff_axis last q).1 (Option.not_isSome_iff_eq_none.mp hnotsome)
    obtain ⟨p0, hp0D⟩ := hDne
    have hp0_axis : p0 = axis (F := F) last := hall_axis p0 hp0D
    let t0 : Fin (s+2) := ⟨0, Nat.zero_lt_succ (s+1)⟩
    have ht0last : t0 ≠ last := by
      intro h
      have := congrArg Fin.val h
      simp [t0, last, Fin.last] at this
    have hdel_not_none : del t0 p0 ≠ none := by
      intro hnone
      have hpd : p0 = axis (F := F) t0 := (del_eq_none_iff_axis t0 p0).1 hnone
      rw [hp0_axis] at hpd
      exact axis_ne (F := F) (s := t0) (t := last) ht0last hpd.symm
    have hsome_t0 : (del t0 p0).isSome :=
      Option.isSome_iff_ne_none.mpr hdel_not_none
    have hcov_t0 := hD p0 hp0D t0 hsome_t0
    have hDsub : D ⊆ {p0} := by
      intro q hq
      rw [Finset.mem_singleton]
      rw [hall_axis q hq, hp0_axis]
    have hDcard_le : D.card ≤ 1 := by
      calc
        D.card ≤ ({p0} : Finset (PS F (s+2))).card := Finset.card_le_card hDsub
        _ = 1 := Finset.card_singleton p0
    have hfib_le : (D.filter (fun q => del t0 q = del t0 p0)).card ≤ 1 := by
      calc
        (D.filter (fun q => del t0 q = del t0 p0)).card ≤ D.card :=
          Finset.card_filter_le _ _
        _ ≤ 1 := hDcard_le
    have hk1 : k ≤ 1 := le_trans hcov_t0 hfib_le
    omega
  have hD'ne : D'.Nonempty := by
    obtain ⟨p, hp⟩ := hDf_ne
    exact ⟨dropLast p, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
  have hD'cover : IsCover k s D' := proj_isCover k s D hD
  have hD'ge : k ^ s ≤ D'.card := cover_card_ge_pow k hk s D' hD'ne hD'cover
  have hfib_g : ∀ p ∈ Df, k ≤ (Df.filter (fun q => dropLast q = dropLast p)).card := by
    intro p hpDf
    have hpD : p ∈ D := (Finset.mem_filter.mp hpDf).1
    have hpsome : (del last p).isSome := (Finset.mem_filter.mp hpDf).2
    obtain ⟨q0, hq0⟩ := Option.isSome_iff_exists.mp hpsome
    have hpd : dropLast p = q0 := dropLast_eq_of_del hq0
    have hcov_last := hD p hpD last hpsome
    have heqfib : Df.filter (fun q => dropLast q = dropLast p) =
        D.filter (fun q => del last q = del last p) := by
      ext z
      constructor
      · intro hz
        have hzDf : z ∈ Df := (Finset.mem_filter.mp hz).1
        have hzeq : dropLast z = dropLast p := (Finset.mem_filter.mp hz).2
        have hzD : z ∈ D := (Finset.mem_filter.mp hzDf).1
        refine Finset.mem_filter.mpr ⟨hzD, ?_⟩
        have hzsome : (del last z).isSome := (Finset.mem_filter.mp hzDf).2
        obtain ⟨qz, hqz⟩ := Option.isSome_iff_exists.mp hzsome
        have hzdrop : dropLast z = qz := dropLast_eq_of_del hqz
        have hz_q0 : qz = q0 := by rw [← hzdrop, hzeq, hpd]
        rw [hqz, hq0, hz_q0]
      · intro hz
        have hzD : z ∈ D := (Finset.mem_filter.mp hz).1
        have hdel_eq : del last z = del last p := (Finset.mem_filter.mp hz).2
        have hzsome : (del last z).isSome := by
          rw [hdel_eq]; exact hpsome
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hzD, hzsome⟩, ?_⟩
        obtain ⟨qz, hqz⟩ := Option.isSome_iff_exists.mp hzsome
        have hzdrop : dropLast z = qz := dropLast_eq_of_del hqz
        rw [hzdrop]
        have : some qz = some q0 := by rw [← hqz, hdel_eq, hq0]
        have hzq : qz = q0 := Option.some.inj this
        rw [hzq, hpd]
    rw [heqfib]
    exact hcov_last
  have hfb := fibre_card_bound Df (fun p => dropLast p) k hfib_g
  have hDfcard_le : Df.card ≤ D.card := Finset.card_filter_le _ _
  have hD'le : D'.card ≤ k ^ s := by
    have hmul : k * D'.card ≤ k * k ^ s := by
      calc
        k * D'.card ≤ Df.card := hfb
        _ ≤ D.card := hDfcard_le
        _ = k * k ^ s := by rw [hcard, pow_succ, Nat.mul_comm]
    exact Nat.le_of_mul_le_mul_left hmul hkpos
  have hD'eq : D'.card = k ^ s := le_antisymm hD'le hD'ge
  have hDf_eq : Df.card = D.card := by
    have hmul_ge : k * k ^ s ≤ Df.card := by
      calc
        k * k ^ s = k * D'.card := by rw [hD'eq]
        _ ≤ Df.card := hfb
    have hmul_le : k * k ^ s ≤ D.card := by
      rw [hcard, pow_succ, Nat.mul_comm]
    have : Df.card ≤ D.card := hDfcard_le
    have hge : k ^ (s+1) ≤ Df.card := by
      simpa [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hmul_ge
    have hle : Df.card ≤ k ^ (s+1) := by simpa [hcard] using this
    exact le_antisymm this (by simpa [hcard] using hge)
  have haxis_notin : axis (F := F) last ∉ D := by
    intro haxis
    have hnotmem : axis (F := F) last ∉ Df := by
      simp [Df, del_axis_same]
    have hssub : Df ⊂ D := by
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      exact ⟨axis (F := F) last, haxis, hnotmem⟩
    have hlt := Finset.card_lt_card hssub
    rw [hDf_eq] at hlt
    exact lt_irrefl _ hlt
  exact ⟨haxis_notin, hD'eq, hDf_eq⟩

end ProjArb

#print axioms ProjArb.equality_axis_free_dim_one
#print axioms ProjArb.equality_last_structure
