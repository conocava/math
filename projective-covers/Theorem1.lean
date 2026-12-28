import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic

open scoped Classical

def Point (F : Type*) [Field F] (m : ℕ) := {x : Fin m → F // ∀ i, x i ≠ 0}

namespace Proj

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

noncomputable instance pointFintype (m : ℕ) : Fintype (Point F m) := by
  unfold Point
  classical
  infer_instance

noncomputable instance pointDecEq (m : ℕ) : DecidableEq (Point F m) := Classical.decEq _

def dFirst {m : ℕ} (x : Point F (m+1)) : Point F m :=
  ⟨fun k : Fin m => x.1 k.succ / x.1 0,
   fun _ => div_ne_zero (x.2 _) (x.2 0)⟩

def dCoord {m : ℕ} (i : Fin (m+1)) (x : Point F (m+1)) : Point F m :=
  ⟨fun k : Fin m => x.1 (i.succAbove k), fun _ => x.2 _⟩

def delMap {m : ℕ} : Option (Fin (m+1)) → Point F (m+1) → Point F m
  | none, x => dFirst x
  | some i, x => dCoord i x

def lastMap (m : ℕ) : Point F (m+1) → Point F m :=
  dCoord (Fin.last m)

lemma comm_coord (r : ℕ) (j : Fin (r+1)) (x : Point F (r+2)) :
    dCoord j (dCoord (Fin.last (r+1)) x) = dCoord (Fin.last r) (dCoord (j.castSucc) x) := by
  apply Subtype.ext; funext k; simp [dCoord]

lemma comm_first (r : ℕ) (x : Point F (r+2)) :
    dFirst (dCoord (Fin.last (r+1)) x) = dCoord (Fin.last r) (dFirst x) := by
  apply Subtype.ext; funext k; simp [dFirst, dCoord]

lemma inj_first (r : ℕ) (x y : Point F (r+2))
    (hL : dCoord (Fin.last (r+1)) x = dCoord (Fin.last (r+1)) y)
    (hF : dFirst x = dFirst y) : x = y := by
  apply Subtype.ext
  funext j
  refine Fin.lastCases ?_ ?_ j
  · have h0 : x.1 0 = y.1 0 := by
      have := congrFun (congrArg Subtype.val hL) (0 : Fin (r+1))
      simpa [dCoord] using this
    have hFlast : x.1 (Fin.last (r+1)) / x.1 0 = y.1 (Fin.last (r+1)) / y.1 0 := by
      have := congrFun (congrArg Subtype.val hF) (Fin.last r)
      simpa [dFirst] using this
    rw [← h0] at hFlast
    exact (div_left_inj₀ (x.2 0)).mp hFlast
  · intro k
    have := congrFun (congrArg Subtype.val hL) k
    simpa [dCoord] using this

lemma inj_coord (r : ℕ) (j : Fin (r+1)) (x y : Point F (r+2))
    (hL : dCoord (Fin.last (r+1)) x = dCoord (Fin.last (r+1)) y)
    (hC : dCoord j.castSucc x = dCoord j.castSucc y) : x = y := by
  apply Subtype.ext
  funext jj
  refine Fin.lastCases ?_ ?_ jj
  · have h := congrFun (congrArg Subtype.val hC) (Fin.last r)
    simpa [dCoord] using h
  · intro k
    have h := congrFun (congrArg Subtype.val hL) k
    simpa [dCoord] using h

-- fibre lower-bound cardinal lemma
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

end Proj

namespace Proj

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def IsCover (k : ℕ) : (r : ℕ) → Finset (Point F r) → Prop
  | 0, _ => True
  | r+1, D => ∀ (s : Option (Fin (r+1))) (x : Point F (r+1)), x ∈ D →
      k ≤ (D.filter (fun y => delMap s y = delMap s x)).card

lemma proj_isCover (k r : ℕ) (D : Finset (Point F (r+1)))
    (hD : IsCover k (r+1) D) :
    IsCover k r (D.image (lastMap r)) := by
  match r with
  | 0 => simp [IsCover]
  | r'+1 =>
    intro s y hy
    obtain ⟨x, hxD, rfl⟩ := Finset.mem_image.mp hy
    -- source deletion θ corresponding to target deletion s
    -- work directly by cases on s
    cases s with
    | none =>
      let θ : Option (Fin (r'+2)) := none
      let fib : Finset (Point F (r'+2)) :=
        D.filter (fun z => delMap (m := r'+1) θ z = delMap (m := r'+1) θ x)
      have hFcard : k ≤ fib.card := hD θ x hxD
      -- map lastMap (r'+1) injects F into target fibre
      have hinj : Set.InjOn (lastMap (r'+1)) (↑fib : Set (Point F (r'+2))) := by
        intro z1 hz1 z2 hz2 heq
        rw [Finset.mem_coe] at hz1 hz2
        have hz1D : z1 ∈ D := (Finset.mem_filter.mp hz1).1
        have hz2D : z2 ∈ D := (Finset.mem_filter.mp hz2).1
        have hz1C : delMap (m := r'+1) θ z1 = delMap (m := r'+1) θ x := (Finset.mem_filter.mp hz1).2
        have hz2C : delMap (m := r'+1) θ z2 = delMap (m := r'+1) θ x := (Finset.mem_filter.mp hz2).2
        have hF : dFirst z1 = dFirst z2 := by
          change delMap (m := r'+1) none z1 = delMap (m := r'+1) none z2
          rw [hz1C, hz2C]
        have hL : dCoord (Fin.last (r'+1)) z1 = dCoord (Fin.last (r'+1)) z2 := heq
        exact inj_first r' z1 z2 hL hF
      let G := fib.image (lastMap (r'+1))
      have hGcard : k ≤ G.card := by
        rw [Finset.card_image_of_injOn hinj]
        exact hFcard
      -- show G subset target fibre
      let T : Finset (Point F (r'+1)) :=
        (D.image (lastMap (r'+1))).filter
          (fun z => delMap (m := r') none z = delMap (m := r') none (lastMap (r'+1) x))
      have hsub : G ⊆ T := by
        intro z hz
        rw [Finset.mem_image] at hz
        obtain ⟨w, hwF, rfl⟩ := hz
        have hwD : w ∈ D := (Finset.mem_filter.mp hwF).1
        have hwC : delMap (m := r'+1) θ w = delMap (m := r'+1) θ x := (Finset.mem_filter.mp hwF).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_image_of_mem _ hwD, ?_⟩
        change dFirst (dCoord (Fin.last (r'+1)) w) =
          dFirst (dCoord (Fin.last (r'+1)) x)
        rw [comm_first r' w, comm_first r' x]
        -- RHS lastMap r' applied to dFirst via delMap none
        change delMap (m := r') (some (Fin.last r')) (delMap (m := r'+1) none w) =
          delMap (m := r') (some (Fin.last r')) (delMap (m := r'+1) none x)
        rw [hwC]
      change k ≤ T.card
      exact le_trans hGcard (Finset.card_le_card hsub)
    | some j =>
      let θ : Option (Fin (r'+2)) := some (j.castSucc)
      let fib : Finset (Point F (r'+2)) :=
        D.filter (fun z => delMap (m := r'+1) θ z = delMap (m := r'+1) θ x)
      have hFcard : k ≤ fib.card := hD θ x hxD
      have hinj : Set.InjOn (lastMap (r'+1)) (↑fib : Set (Point F (r'+2))) := by
        intro z1 hz1 z2 hz2 heq
        rw [Finset.mem_coe] at hz1 hz2
        have hz1C : delMap (m := r'+1) θ z1 = delMap (m := r'+1) θ x := (Finset.mem_filter.mp hz1).2
        have hz2C : delMap (m := r'+1) θ z2 = delMap (m := r'+1) θ x := (Finset.mem_filter.mp hz2).2
        have hC : dCoord j.castSucc z1 = dCoord j.castSucc z2 := by
          change delMap (m := r'+1) (some j.castSucc) z1 = delMap (m := r'+1) (some j.castSucc) z2
          rw [hz1C, hz2C]
        have hL : dCoord (Fin.last (r'+1)) z1 = dCoord (Fin.last (r'+1)) z2 := heq
        exact inj_coord r' j z1 z2 hL hC
      let G := fib.image (lastMap (r'+1))
      have hGcard : k ≤ G.card := by
        rw [Finset.card_image_of_injOn hinj]
        exact hFcard
      let T : Finset (Point F (r'+1)) :=
        (D.image (lastMap (r'+1))).filter
          (fun z => delMap (m := r') (some j) z = delMap (m := r') (some j) (lastMap (r'+1) x))
      have hsub : G ⊆ T := by
        intro z hz
        rw [Finset.mem_image] at hz
        obtain ⟨w, hwF, rfl⟩ := hz
        have hwD : w ∈ D := (Finset.mem_filter.mp hwF).1
        have hwC : delMap (m := r'+1) θ w = delMap (m := r'+1) θ x := (Finset.mem_filter.mp hwF).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_image_of_mem _ hwD, ?_⟩
        change dCoord j (dCoord (Fin.last (r'+1)) w) =
          dCoord j (dCoord (Fin.last (r'+1)) x)
        rw [comm_coord r' j w, comm_coord r' j x]
        change delMap (m := r') (some (Fin.last r')) (delMap (m := r'+1) (some j.castSucc) w) =
          delMap (m := r') (some (Fin.last r')) (delMap (m := r'+1) (some j.castSucc) x)
        rw [hwC]
      change k ≤ T.card
      exact le_trans hGcard (Finset.card_le_card hsub)

end Proj

namespace Proj

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem cover_card_ge_pow (k : ℕ) :
    ∀ (r : ℕ) (D : Finset (Point F r)),
      D.Nonempty → IsCover k r D → k ^ r ≤ D.card := by
  intro r
  induction r with
  | zero =>
    intro D hne hD
    simp only [pow_zero]
    exact Nat.succ_le_of_lt (Finset.card_pos.mpr hne)
  | succ r ih =>
    intro D hne hD
    let D' := D.image (lastMap r)
    have hne' : D'.Nonempty := hne.image _
    have hD' : IsCover k r D' := proj_isCover k r D hD
    have ih' : k ^ r ≤ D'.card := ih D' hne' hD'
    have hfib : ∀ x ∈ D, k ≤ (D.filter (fun y => lastMap r y = lastMap r x)).card := by
      intro x hx
      have h := hD (some (Fin.last r)) x hx
      change k ≤ (D.filter (fun y => dCoord (Fin.last r) y = dCoord (Fin.last r) x)).card at h
      exact h
    have hfb := fibre_card_bound D (lastMap r) k hfib
    calc
      k ^ (r+1) = k * k ^ r := by rw [pow_succ, Nat.mul_comm]
      _ ≤ k * D'.card := Nat.mul_le_mul_left k ih'
      _ ≤ D.card := hfb

#print axioms Proj.cover_card_ge_pow

end Proj

namespace Proj

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Equality case for two affine coordinates: a zero-free minimal cover is a
full Cartesian product of the two coordinate projections. -/
theorem equality_prod_two (k : ℕ) (hk : 2 ≤ k) (D : Finset (Point F 2))
    (hD : IsCover k 2 D) (hcard : D.card = k ^ 2) :
    let A : Finset F := D.image (fun x => x.1 0)
    let B : Finset F := D.image (fun x => x.1 1)
    A.card = k ∧ B.card = k ∧
      (∀ x : Point F 2, x ∈ D ↔ x.1 0 ∈ A ∧ x.1 1 ∈ B) := by
  classical
  intro A B
  have hkpos : 0 < k := by omega
  have hcardpos : 0 < D.card := by rw [hcard]; exact Nat.pow_pos hkpos
  have hDne : D.Nonempty := Finset.card_pos.mp hcardpos
  -- first-coordinate projection A1 via lastMap 1 = delete second affine coord
  let A1 : Finset (Point F 1) := D.image (lastMap 1)
  have hA1ne : A1.Nonempty := hDne.image _
  have hA1cover : IsCover k 1 A1 := proj_isCover k 1 D hD
  have hA1ge : k ^ 1 ≤ A1.card := cover_card_ge_pow k 1 A1 hA1ne hA1cover
  have hA1eq : A1.image (fun q : Point F 1 => q.1 0) = A := by
    ext a
    constructor
    · intro ha
      rw [Finset.mem_image] at ha ⊢
      obtain ⟨q, hq, rfl⟩ := ha
      rw [Finset.mem_image] at hq
      obtain ⟨x, hx, rfl⟩ := hq
      exact ⟨x, hx, rfl⟩
    · intro ha
      rw [Finset.mem_image] at ha ⊢
      obtain ⟨x, hx, rfl⟩ := ha
      refine ⟨lastMap 1 x, ?_, ?_⟩
      · exact Finset.mem_image_of_mem _ hx
      · rfl
  have hA1inj : Set.InjOn (fun q : Point F 1 => q.1 0) (↑A1 : Set (Point F 1)) := by
    intro q1 hq1 q2 hq2 heq
    apply Subtype.ext
    funext i
    have : i = 0 := by fin_cases i; rfl
    subst this
    exact heq
  have hAcard_ge : k ≤ A.card := by
    rw [← hA1eq, Finset.card_image_of_injOn hA1inj]
    simpa using hA1ge
  -- upper bound from the dCoord 1 fibre condition
  have hfibA : ∀ x ∈ D, k ≤ (D.filter (fun y => y.1 0 = x.1 0)).card := by
    intro x hx
    have h := hD (some (Fin.last 1)) x hx
    have hfilt : (D.filter (fun y => dCoord (Fin.last 1) y = dCoord (Fin.last 1) x)) =
        D.filter (fun y => y.1 0 = x.1 0) := by
      ext y
      constructor
      · intro hy
        have hy' := (Finset.mem_filter.mp hy).2
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,
          congrFun (congrArg Subtype.val hy') 0⟩
      · intro hy
        have hy' := (Finset.mem_filter.mp hy).2
        refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, ?_⟩
        apply Subtype.ext
        funext k
        have hk : k = 0 := Fin.eq_zero k
        subst hk
        simpa [dCoord] using hy'
    change k ≤ (D.filter (fun y => dCoord (Fin.last 1) y = dCoord (Fin.last 1) x)).card at h
    rwa [hfilt] at h
  have hfbA := fibre_card_bound D (fun x : Point F 2 => x.1 0) k hfibA
  have hAmul : k * A.card ≤ k * k := by
    calc
      k * A.card ≤ D.card := by simpa [A] using hfbA
      _ = k * k := by rw [hcard]; ring
  have hAcard_le : A.card ≤ k := Nat.le_of_mul_le_mul_left hAmul hkpos
  have hAcard : A.card = k := le_antisymm hAcard_le hAcard_ge
  -- B upper bound from the other affine-coordinate deletion
  have hfibB : ∀ x ∈ D, k ≤ (D.filter (fun y => y.1 1 = x.1 1)).card := by
    intro x hx
    have h := hD (some (0 : Fin 2)) x hx
    have hfilt : (D.filter (fun y => dCoord (0 : Fin 2) y = dCoord (0 : Fin 2) x)) =
        D.filter (fun y => y.1 1 = x.1 1) := by
      ext y
      constructor
      · intro hy
        have hy' := (Finset.mem_filter.mp hy).2
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,
          congrFun (congrArg Subtype.val hy') 0⟩
      · intro hy
        have hy' := (Finset.mem_filter.mp hy).2
        refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, ?_⟩
        apply Subtype.ext
        funext k
        have hk : k = 0 := Fin.eq_zero k
        subst hk
        simpa [dCoord] using hy'
    change k ≤ (D.filter (fun y => dCoord (0 : Fin 2) y = dCoord (0 : Fin 2) x)).card at h
    rwa [hfilt] at h
  have hfbB := fibre_card_bound D (fun x : Point F 2 => x.1 1) k hfibB
  have hBcard_le : B.card ≤ k := by
    have hmul : k * B.card ≤ k * k := by
      calc
        k * B.card ≤ D.card := by simpa [B] using hfbB
        _ = k * k := by rw [hcard]; ring
    exact Nat.le_of_mul_le_mul_left hmul hkpos
  -- every B-fibre is contained in A × {b}, hence has size ≤ k; cover gives ≥ k
  have hfibB_eq : ∀ b ∈ B, (D.filter (fun y => y.1 1 = b)).card = k := by
    intro b hb
    have hbimg : ∃ x ∈ D, x.1 1 = b := by
      simp only [B, Finset.mem_image] at hb
      exact hb
    obtain ⟨x, hx, rfl⟩ := hbimg
    have hge : k ≤ (D.filter (fun y => y.1 1 = x.1 1)).card := hfibB x hx
    have hsub : (D.filter (fun y => y.1 1 = x.1 1)).image (fun y : Point F 2 => y.1 0) ⊆ A := by
      intro a ha
      rw [Finset.mem_image] at ha
      obtain ⟨y, hy, rfl⟩ := ha
      simp only [A, Finset.mem_image]
      exact ⟨y, (Finset.mem_filter.mp hy).1, rfl⟩
    have hinj : Set.InjOn (fun y : Point F 2 => y.1 0)
        (↑(D.filter (fun y => y.1 1 = x.1 1)) : Set (Point F 2)) := by
      intro y1 hy1 y2 hy2 heq
      apply Subtype.ext
      funext i
      fin_cases i
      · simpa using heq
      · have h1 : y1.1 1 = x.1 1 := (Finset.mem_filter.mp hy1).2
        have h2 : y2.1 1 = x.1 1 := (Finset.mem_filter.mp hy2).2
        simpa using h1.trans h2.symm
    have hcard_le : (D.filter (fun y => y.1 1 = x.1 1)).card ≤ A.card := by
      calc
        (D.filter (fun y => y.1 1 = x.1 1)).card =
            ((D.filter (fun y => y.1 1 = x.1 1)).image (fun y : Point F 2 => y.1 0)).card := by
          rw [Finset.card_image_of_injOn hinj]
        _ ≤ A.card := Finset.card_le_card hsub
    rw [hAcard] at hcard_le
    exact le_antisymm hcard_le hge
  -- Cartesian product equality
  have hprod : ∀ x : Point F 2, x ∈ D ↔ x.1 0 ∈ A ∧ x.1 1 ∈ B := by
    intro x
    constructor
    · intro hx
      exact ⟨Finset.mem_image.mpr ⟨x, hx, rfl⟩, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
    · rintro ⟨ha, hb⟩
      -- use fibre over b=x.1 1, which is in B
      have hb_mem : x.1 1 ∈ B := hb
      have hfib := hfibB_eq (x.1 1) hb_mem
      have hinjFib : Set.InjOn (fun y : Point F 2 => y.1 0)
          (↑(D.filter (fun y => y.1 1 = x.1 1)) : Set (Point F 2)) := by
        intro y1 hy1 y2 hy2 heq
        apply Subtype.ext
        funext i
        fin_cases i
        · simpa using heq
        · have h1 : y1.1 1 = x.1 1 := (Finset.mem_filter.mp hy1).2
          have h2 : y2.1 1 = x.1 1 := (Finset.mem_filter.mp hy2).2
          simpa using h1.trans h2.symm
      have hsubeq_sub : (D.filter (fun y => y.1 1 = x.1 1)).image
            (fun y : Point F 2 => y.1 0) ⊆ A := by
        intro a ha
        rw [Finset.mem_image] at ha
        obtain ⟨y, hy, rfl⟩ := ha
        simp only [A, Finset.mem_image]
        exact ⟨y, (Finset.mem_filter.mp hy).1, rfl⟩
      have hsubeq_card : A.card ≤ ((D.filter (fun y => y.1 1 = x.1 1)).image
            (fun y : Point F 2 => y.1 0)).card := by
        have heqcard : A.card = ((D.filter (fun y => y.1 1 = x.1 1)).image
            (fun y : Point F 2 => y.1 0)).card :=
          hAcard.trans (hfib.symm.trans (Finset.card_image_of_injOn hinjFib).symm)
        exact le_of_eq heqcard
      have hsubeq : (D.filter (fun y => y.1 1 = x.1 1)).image
            (fun y : Point F 2 => y.1 0) = A :=
        Finset.eq_of_subset_of_card_le hsubeq_sub hsubeq_card
      have hx0mem : x.1 0 ∈ (D.filter (fun y => y.1 1 = x.1 1)).image
            (fun y : Point F 2 => y.1 0) := by
        rw [hsubeq]
        exact ha
      rw [Finset.mem_image] at hx0mem
      obtain ⟨y, hy, hy0⟩ := hx0mem
      have hyD : y ∈ D := (Finset.mem_filter.mp hy).1
      have hy1 : y.1 1 = x.1 1 := (Finset.mem_filter.mp hy).2
      have hxy : y = x := by
        apply Subtype.ext
        funext i
        fin_cases i
        · simpa using hy0
        · simpa using hy1
      rwa [← hxy]
  -- determine B.card from the B-fibre partition of D
  have hBcard : B.card = k := by
    have hmaps : Set.MapsTo (fun x : Point F 2 => x.1 1) (↑D : Set (Point F 2)) (↑B : Set F) := by
      intro x hx
      exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    have hsum := Finset.card_eq_sum_card_fiberwise hmaps
    have hsum_eq : ∑ b ∈ B, (D.filter (fun y => y.1 1 = b)).card = B.card * k := by
      calc
        ∑ b ∈ B, (D.filter (fun y => y.1 1 = b)).card =
            ∑ b ∈ B, k := by
          apply Finset.sum_congr rfl
          intro b hb
          exact hfibB_eq b hb
        _ = B.card * k := by simp [Finset.sum_const, Nat.mul_comm]
    have hk2 : k * k = B.card * k := by
      rw [show k * k = k ^ 2 by ring, ← hcard, hsum, hsum_eq]
    have hkpos' : 0 < k := hkpos
    exact (Nat.eq_of_mul_eq_mul_right hkpos' hk2).symm
  exact ⟨hAcard, hBcard, hprod⟩

end Proj

#print axioms Proj.equality_prod_two


namespace Proj

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Quotient-subgroup/coset completion of Theorem 3 in affine dimension 2. -/
theorem equality_coset_two (k : ℕ) (hk : 2 ≤ k) (D : Finset (Point F 2))
    (hD : IsCover k 2 D) (hcard : D.card = k ^ 2) :
    ∃ (H : Subgroup Fˣ) (a0 b0 : Fˣ),
      Fintype.card H = k ∧
      (∀ x : Point F 2, x ∈ D ↔
        ∃ h1 h2 : Fˣ, h1 ∈ H ∧ h2 ∈ H ∧
          x.1 0 = (a0 * h1 : F) ∧ x.1 1 = (b0 * h2 : F)) := by
  classical
  set A : Finset F := D.image (fun x => x.1 0) with hAdef
  set B : Finset F := D.image (fun x => x.1 1) with hBdef
  have hstruct := equality_prod_two k hk D hD hcard
  dsimp only at hstruct
  obtain ⟨hAcard, hBcard, hprod⟩ := hstruct
  have hkpos : 0 < k := by omega
  have hAp : 0 < A.card := by rw [hAcard]; omega
  have hBp : 0 < B.card := by rw [hBcard]; omega
  obtain ⟨a0, ha0⟩ := Finset.card_pos.mp hAp
  obtain ⟨b0, hb0⟩ := Finset.card_pos.mp hBp
  have hAne : ∀ a ∈ A, a ≠ 0 := by
    intro a ha
    simp only [A, Finset.mem_image] at ha
    obtain ⟨x, hx, rfl⟩ := ha
    exact x.2 0
  have hBne : ∀ b ∈ B, b ≠ 0 := by
    intro b hb
    simp only [B, Finset.mem_image] at hb
    obtain ⟨x, hx, rfl⟩ := hb
    exact x.2 1
  let a0u : Fˣ := Units.mk0 a0 (hAne a0 ha0)
  let b0u : Fˣ := Units.mk0 b0 (hBne b0 hb0)
  let r0 : Fˣ := b0u * a0u⁻¹
  -- stabilizer of A in Fˣ
  let H : Subgroup Fˣ :=
    { carrier := {u | ∀ a ∈ A, (u : F) * a ∈ A}
      one_mem' := by intro a ha; simpa using ha
      mul_mem' := by
        intro u v hu hv a ha
        have hvA : (v : F) * a ∈ A := hv a ha
        have := hu ((v : F) * a) hvA
        simpa [mul_assoc] using this
      inv_mem' := by
        intro u hu a ha
        let f : F → F := fun x => (u : F) * x
        have hinj : Function.Injective f := by
          intro x y h
          exact mul_left_cancel₀ (Units.ne_zero u) h
        have hsub : A.image f ⊆ A := by
          intro y hy
          rw [Finset.mem_image] at hy
          obtain ⟨x, hx, rfl⟩ := hy
          exact hu x hx
        have hcardimg : (A.image f).card = A.card := Finset.card_image_of_injOn (by
          intro x hx y hy hxy
          exact hinj hxy)
        have heq : A.image f = A :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hcardimg])
        have ha_img : a ∈ A.image f := by rw [heq]; exact ha
        rw [Finset.mem_image] at ha_img
        obtain ⟨b, hb, hba⟩ := ha_img
        have : (u : F)⁻¹ * a = b := by
          have hua : (u : F) * b = a := hba
          calc
            (u : F)⁻¹ * a = (u : F)⁻¹ * ((u : F) * b) := by rw [hua]
            _ = b := by
              rw [← mul_assoc, inv_mul_cancel₀ (Units.ne_zero u), one_mul]
        simpa [this] using hb
    }
  -- For any a∈A, b∈B, the ratio r=b/a maps A onto B.
  have ratio_set : ∀ (a : F) (ha : a ∈ A) (b : F) (hb : b ∈ B),
      A.image (fun t : F =>
        ((Units.mk0 b (hBne b hb) * (Units.mk0 a (hAne a ha))⁻¹ : Fˣ) : F) * t) = B := by
    intro a ha b hb
    let ua : Fˣ := Units.mk0 a (hAne a ha)
    let ub : Fˣ := Units.mk0 b (hBne b hb)
    let r : Fˣ := ub * ua⁻¹
    let xab : Point F 2 := ⟨fun i : Fin 2 => if i = 0 then a else b, by
      intro i; fin_cases i
      · simpa using hAne a ha
      · simpa using hBne b hb⟩
    have hx0ab : xab.1 0 = a := by simp [xab]
    have hx1ab : xab.1 1 = b := by simp [xab]
    have hxabD : xab ∈ D := by
      apply (hprod xab).2
      constructor
      · rw [hx0ab]; exact ha
      · rw [hx1ab]; exact hb
    have hr_sub : ∀ t ∈ A, (r : F) * t ∈ B := by
      intro t ht
      let F0 : Finset (Point F 2) := D.filter (fun y => delMap none y = delMap none xab)
      have hF0ge : k ≤ F0.card := by
        have h := hD none xab hxabD
        simpa [F0] using h
      have hF0_inj : Set.InjOn (fun y : Point F 2 => y.1 0) (↑F0 : Set (Point F 2)) := by
        intro y1 hy1 y2 hy2 heq
        apply Subtype.ext
        funext i
        fin_cases i
        · simpa using heq
        · have h1 : delMap none y1 = delMap none xab := (Finset.mem_filter.mp hy1).2
          have h2b : delMap none y2 = delMap none xab := (Finset.mem_filter.mp hy2).2
          have hEq : dFirst y1 = dFirst y2 := by
            have := h1.trans h2b.symm
            simpa [delMap] using this
          have hratio : y1.1 1 / y1.1 0 = y2.1 1 / y2.1 0 :=
            congrFun (congrArg Subtype.val hEq) 0
          have hy0 : y1.1 0 = y2.1 0 := heq
          rw [hy0] at hratio
          have hcross := (div_eq_div_iff (y2.2 0) (y2.2 0)).1 hratio
          exact mul_right_cancel₀ (y2.2 0) hcross
      have hF0_sub : F0.image (fun y : Point F 2 => y.1 0) ⊆ A := by
        intro z hz
        rw [Finset.mem_image] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        have hyD : y ∈ D := (Finset.mem_filter.mp hy).1
        exact ((hprod y).1 hyD).1
      have hF0_card : A.card ≤ (F0.image (fun y : Point F 2 => y.1 0)).card := by
        calc
          A.card = k := hAcard
          _ ≤ F0.card := hF0ge
          _ = (F0.image (fun y : Point F 2 => y.1 0)).card :=
            (Finset.card_image_of_injOn hF0_inj).symm
      have hF0_eq : F0.image (fun y : Point F 2 => y.1 0) = A :=
        Finset.eq_of_subset_of_card_le hF0_sub hF0_card
      have ht_img : t ∈ F0.image (fun y : Point F 2 => y.1 0) := by
        rw [hF0_eq]; exact ht
      rw [Finset.mem_image] at ht_img
      obtain ⟨y, hy, hy0⟩ := ht_img
      have hyD : y ∈ D := (Finset.mem_filter.mp hy).1
      have hyd : delMap none y = delMap none xab := (Finset.mem_filter.mp hy).2
      have hyB : y.1 1 ∈ B := ((hprod y).1 hyD).2
      have hdEq : dFirst y = dFirst xab := by simpa [delMap] using hyd
      have hratio : y.1 1 / y.1 0 = b / a := by
        have hd := congrFun (congrArg Subtype.val hdEq) 0
        simpa [dFirst, hx0ab, hx1ab] using hd
      have hcross : y.1 1 * a = b * y.1 0 :=
        (div_eq_div_iff (y.2 0) (hAne a ha)).1 hratio
      have hyval : y.1 1 = (r : F) * t := by
        have hrF : (r : F) = b / a := by
          simp [r, ua, ub, Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv]
        rw [hrF, ← hy0]
        rw [div_mul_eq_mul_div, eq_div_iff (hAne a ha)]
        simpa [mul_comm] using hcross
      rw [hyval] at hyB
      exact hyB
    have hr_inj : Set.InjOn (fun t : F => (r : F) * t) (↑A : Set F) := by
      intro x hx y hy hxy
      exact mul_left_cancel₀ (Units.ne_zero r) hxy
    have hr_card : (A.image (fun t : F => (r : F) * t)).card = A.card :=
      Finset.card_image_of_injOn hr_inj
    have hr_sub_finset : A.image (fun t : F => (r : F) * t) ⊆ B := by
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨t, ht, rfl⟩ := hy
      exact hr_sub t ht
    apply Finset.eq_of_subset_of_card_le hr_sub_finset
    rw [hr_card, hAcard, hBcard]
  -- r0 maps A onto B.
  let r0AeqB : A.image (fun t : F => (r0 : F) * t) = B := by
    have := ratio_set a0 ha0 b0 hb0
    simpa [r0, a0u, b0u] using this
  -- If r is any ratio b/a, then r * r0⁻¹ stabilizes A.
  have ratio_quot_mem_H : ∀ (a : F) (ha : a ∈ A) (b : F) (hb : b ∈ B),
      (let r : Fˣ := Units.mk0 b (hBne b hb) * (Units.mk0 a (hAne a ha))⁻¹
       r * r0⁻¹) ∈ H := by
    intro a ha b hb
    let r : Fˣ := Units.mk0 b (hBne b hb) * (Units.mk0 a (hAne a ha))⁻¹
    have hrAeqB : A.image (fun t : F => (r : F) * t) = B := by
      simpa [r] using ratio_set a ha b hb
    change (r * r0⁻¹) ∈ H
    change ∀ t ∈ A, ((r * r0⁻¹ : Fˣ) : F) * t ∈ A
    intro t ht
    have hrtB : (r : F) * t ∈ B := by
      have : (r : F) * t ∈ A.image (fun t : F => (r : F) * t) :=
        Finset.mem_image.mpr ⟨t, ht, rfl⟩
      rwa [hrAeqB] at this
    have hrt_in_r0 : (r : F) * t ∈ A.image (fun u : F => (r0 : F) * u) := by
      rwa [r0AeqB]
    rw [Finset.mem_image] at hrt_in_r0
    obtain ⟨u, hu, hru⟩ := hrt_in_r0
    have htu : ((r * r0⁻¹ : Fˣ) : F) * t = u := by
      have hru' : (r0 : F) * u = (r : F) * t := hru
      calc
        ((r * r0⁻¹ : Fˣ) : F) * t = (r : F) * (r0 : F)⁻¹ * t := by
          simp [Units.val_mul, Units.val_inv_eq_inv_val]
        _ = (r0 : F)⁻¹ * ((r : F) * t) := by ring
        _ = (r0 : F)⁻¹ * ((r0 : F) * u) := by rw [← hru']
        _ = u := by
          rw [← mul_assoc, inv_mul_cancel₀ (Units.ne_zero r0), one_mul]
    rw [htu]
    exact hu
  -- Coset membership for A and B.
  have hA_coset : ∀ (a : F) (ha : a ∈ A),
      Units.mk0 a (hAne a ha) * a0u⁻¹ ∈ H := by
    intro a ha
    let ua : Fˣ := Units.mk0 a (hAne a ha)
    have hmem := ratio_quot_mem_H a ha b0 hb0
    have heq : (Units.mk0 b0 (hBne b0 hb0) * (Units.mk0 a (hAne a ha))⁻¹) * r0⁻¹
        = a0u * ua⁻¹ := by
      apply Units.ext
      simp only [r0, a0u, b0u, ua, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
      field_simp [hAne a0 ha0, hAne a ha, hBne b0 hb0]
    have hmem' : a0u * ua⁻¹ ∈ H := by simpa [heq] using hmem
    have hinv := H.inv_mem hmem'
    simpa [ua, mul_assoc, mul_comm, mul_left_comm, inv_mul_cancel] using hinv
  have hB_coset : ∀ (b : F) (hb : b ∈ B),
      Units.mk0 b (hBne b hb) * b0u⁻¹ ∈ H := by
    intro b hb
    let ub : Fˣ := Units.mk0 b (hBne b hb)
    have hmem := ratio_quot_mem_H a0 ha0 b hb
    have heq : (Units.mk0 b (hBne b hb) * (Units.mk0 a0 (hAne a0 ha0))⁻¹) * r0⁻¹
        = ub * b0u⁻¹ := by
      apply Units.ext
      simp only [r0, a0u, b0u, ub, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
      field_simp [hAne a0 ha0, hBne b0 hb0, hBne b hb]
    simpa [heq] using hmem
  -- H has cardinality k via bijection with A.
  let HA : Finset Fˣ := A.attach.image (fun a =>
    Units.mk0 a.1 (hAne a.1 a.2) * a0u⁻¹)
  have hHA_inj : Set.InjOn (fun a : {x // x ∈ A} =>
      Units.mk0 a.1 (hAne a.1 a.2) * a0u⁻¹) (↑A.attach : Set {x // x ∈ A}) := by
    intro x hx y hy heq
    apply Subtype.ext
    have hcancel := congrArg (fun u : Fˣ => u * a0u) heq
    have hxy : Units.mk0 x.1 (hAne x.1 x.2) = Units.mk0 y.1 (hAne y.1 y.2) := by
      simpa [mul_assoc] using hcancel
    exact congrArg Units.val hxy
  have hHA_card : HA.card = A.card := by
    dsimp [HA]
    rw [Finset.card_image_of_injOn hHA_inj]
    simp
  have hHfinset : HA = Finset.univ.filter (fun u : Fˣ => u ∈ H) := by
    ext u
    constructor
    · intro hu
      rw [Finset.mem_image] at hu
      obtain ⟨a, ha, rfl⟩ := hu
      have hmem := hA_coset a.1 a.2
      simpa [mul_assoc] using hmem
    · intro hu
      rw [Finset.mem_filter] at hu
      have hmemH : u ∈ H := hu.2
      have hmemH' : ∀ a ∈ A, (u : F) * a ∈ A := hmemH
      have hua0 : (u : F) * a0 ∈ A := hmemH' a0 ha0
      let ua0 : Fˣ := Units.mk0 ((u : F) * a0) (hAne _ hua0)
      have heq : ua0 * a0u⁻¹ = u := by
        apply Units.ext
        simp [ua0, a0u, Units.val_mul, Units.val_inv_eq_inv_val]
      rw [Finset.mem_image]
      refine ⟨⟨(u : F) * a0, hua0⟩, ?_, ?_⟩
      · simp
      · simpa [ua0] using heq
  have hHcard : Fintype.card H = k := by
    have hcardH : (Finset.univ.filter (fun u : Fˣ => u ∈ H)).card = Fintype.card H := by
      rw [← Fintype.card_subtype (fun u : Fˣ => u ∈ H)]
    have hHAcardH : HA.card = Fintype.card H := by
      rw [hHfinset]
      exact hcardH
    rw [← hHAcardH, hHA_card, hAcard]
  have hB_stab : ∀ h ∈ H, ∀ b ∈ B, (h : F) * b ∈ B := by
    intro h hh b hb
    have hbimg : b ∈ A.image (fun a : F => (r0 : F) * a) := by rwa [r0AeqB]
    rw [Finset.mem_image] at hbimg
    obtain ⟨a, ha, hba⟩ := hbimg
    have hha : (h : F) * a ∈ A := hh a ha
    have hmem : (r0 : F) * ((h : F) * a) ∈ B := by
      have h1 : (r0 : F) * ((h : F) * a) ∈ A.image (fun x : F => (r0 : F) * x) :=
        Finset.mem_image_of_mem (fun x : F => (r0 : F) * x) hha
      rwa [r0AeqB] at h1
    have heq : (r0 : F) * ((h : F) * a) = (h : F) * b := by
      calc
        (r0 : F) * ((h : F) * a) = (h : F) * ((r0 : F) * a) := by ring
        _ = (h : F) * b := by rw [hba]
    rwa [heq] at hmem
  refine ⟨H, a0u, b0u, hHcard, ?_⟩
  intro x
  constructor
  · intro hx
    have hxAB := (hprod x).1 hx
    have hx0A : x.1 0 ∈ A := hxAB.1
    have hx1B : x.1 1 ∈ B := hxAB.2
    let h1 : Fˣ := Units.mk0 (x.1 0) (x.2 0) * a0u⁻¹
    let h2 : Fˣ := Units.mk0 (x.1 1) (x.2 1) * b0u⁻¹
    have h1H : h1 ∈ H := by
      have := hA_coset (x.1 0) hx0A
      simpa [h1] using this
    have h2H : h2 ∈ H := by
      have := hB_coset (x.1 1) hx1B
      simpa [h2] using this
    refine ⟨h1, h2, h1H, h2H, ?_, ?_⟩
    · simp only [h1, a0u, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
      field_simp [hAne a0 ha0, x.2 0]
    · simp only [h2, b0u, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
      field_simp [hBne b0 hb0, x.2 1]
  · rintro ⟨h1, h2, h1H, h2H, hx0, hx1⟩
    apply (hprod x).2
    constructor
    · rw [hx0]
      change a0 * (h1 : F) ∈ A
      have := (h1H : ∀ a ∈ A, (h1 : F) * a ∈ A) a0 ha0
      simpa [mul_comm] using this
    · rw [hx1]
      change b0 * (h2 : F) ∈ B
      have := hB_stab h2 h2H b0 hb0
      simpa [mul_comm] using this

end Proj

#print axioms Proj.equality_coset_two
