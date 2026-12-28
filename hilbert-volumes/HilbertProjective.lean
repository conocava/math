import HilbertFullProfile

/-! A genuine projective map of positive trace sections has a consistent-sign
linear lift, and homogeneity centers that lift. The only premise of the final
equivalence obstruction is the pointed algebraic rigidity theorem. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace HilbertQ2
open Set Matrix MeasureTheory
open scoped BigOperators Matrix ENNReal
noncomputable section

theorem pencil_add_real (m : Bool) (x y : X) :
    pencil m (x+y) = pencil m x + pencil m y := by
  ext i j
  rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
    simp [pencil,upperBlock,Matrix.fromBlocks,colBlock,a,b,c,q,v,w,action_add, add_mul] <;> ring

theorem pencil_smul_real (m : Bool) (r : ℝ) (x : X) :
    pencil m (r • x) = r • pencil m x := by
  ext i j
  rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
    simp [pencil,upperBlock,Matrix.fromBlocks,colBlock,a,b,c,q,v,w,action_smul,mul_assoc]

theorem convex_cone (m : Bool) : Convex ℝ (cone m) := by
  intro x hx y hy r s hr hs hsum
  change (pencil m x).PosDef at hx
  change (pencil m y).PosDef at hy
  change (pencil m (r • x + s • y)).PosDef
  rw [pencil_add_real, pencil_smul_real,pencil_smul_real]
  rcases eq_or_lt_of_le hr with h0|h0
  · have r0 : r = 0 := h0.symm
    have s1 : s = 1 := by linarith
    simpa [r0,s1] using hy
  · rcases eq_or_lt_of_le hs with h1|h1
    · have s0 : s = 0 := h1.symm
      have r1 : r = 1 := by linarith
      simpa [s0,r1] using hx
    · exact (hx.smul h0).add (hy.smul h1)


theorem cone_smul_pos (m : Bool) (r : ℝ) (hr : 0 < r) (x : X) :
    r • x ∈ cone m ↔ x ∈ cone m := by
  change (pencil m (r • x)).PosDef ↔ (pencil m x).PosDef
  rw [pencil_smul_real]
  constructor
  · intro h
    simpa only [smul_smul, inv_mul_cancel₀ hr.ne',one_smul] using h.smul (inv_pos.mpr hr)
  · intro h
    exact h.smul hr

theorem tau_pos_cone (m : Bool) (x : X) (hx : x∈cone m) : 0 < tau x := by
  obtain ⟨ha,hq,hz⟩ := (cone_iff_schur m x).mp hx
  have hv : 0 ≤ sq (v x) / a x := div_nonneg (sq_nonneg_real _) ha.le
  have hu : 0 ≤ sq (q x) / a x := div_nonneg (sq_nonneg_real _) ha.le
  have hw : 0 ≤ sq (shearResidual m x) / secondSchur x := div_nonneg (sq_nonneg_real _) hq.le
  unfold thirdSchur at hz
  unfold secondSchur at hq
  change 0 < (a x + b x + c x)/3
  linarith

theorem o_in_cone (m : Bool) : (o:X) ∈ cone m := by
  apply (cone_iff_schur m o).mpr
  simp [o,secondSchur,thirdSchur,shearResidual,sq,dot]

def positiveSection (m : Bool) : Set X := {x | x∈cone m ∧ tau x=1}

theorem section_convex (m : Bool) : Convex ℝ (positiveSection m) := by
  intro x hx y hy r s hr hs hsum
  exact ⟨convex_cone m hx.1 hy.1 hr hs hsum, by simp [hx.2,hy.2,hsum]⟩

theorem o_in_section (m : Bool) : (o:X) ∈ positiveSection m := ⟨o_in_cone m,tau_o⟩

def project (g : X ≃ₗ[ℝ] X) (x : X) : X := (tau (g x))⁻¹ • g x

/-- A nonsingular homogeneous linear map inducing a bijection of the
trace-one sections, in the affine chart with projective normalization. -/
def ProjectiveSectionEquiv (s t : Bool) (g : X ≃ₗ[ℝ] X) : Prop :=
  (∀ x ∈ positiveSection s, tau (g x) ≠ 0 ∧ project g x ∈ positiveSection t) ∧
  ∀ y ∈ positiveSection t, ∃ x ∈ positiveSection s, project g x = y

def negLift (g : X ≃ₗ[ℝ] X) : X ≃ₗ[ℝ] X := g.trans (LinearEquiv.neg ℝ)

theorem project_neg (g : X ≃ₗ[ℝ] X) (x : X) : project (negLift g) x = project g x := by
  change (tau (-g x))⁻¹ • (-g x) = _
  rw [map_neg, inv_neg, neg_smul, smul_neg, neg_neg]
  rfl

theorem projective_negLift {s t : Bool} {g : X ≃ₗ[ℝ] X}
    (h : ProjectiveSectionEquiv s t g) : ProjectiveSectionEquiv s t (negLift g) := by
  constructor
  · intro x hx
    rw [project_neg]
    exact ⟨by
      change tau (-g x) ≠ 0
      rw [map_neg, neg_ne_zero]
      exact (h.1 x hx).1, (h.1 x hx).2⟩
  · intro y hy
    obtain ⟨x,hx,he⟩ := h.2 y hy
    exact ⟨x,hx,(project_neg _ _).trans he⟩

/-- Convexity of the source prevents the nonzero projective denominator
from changing sign. This is proved by an explicit convex combination. -/
theorem denominator_positive (s : Bool) (g : X ≃ₗ[ℝ] X)
    (h : ∀ x ∈ positiveSection s, tau (g x) ≠ 0) (ho : 0 < tau (g o))
    (x : X) (hx : x∈positiveSection s) : 0 < tau (g x) := by
  by_contra! H
  let A := tau (g o)
  let B := tau (g x)
  have hB : B < 0 := lt_of_le_of_ne H (h x hx)
  have hAB : 0 < A-B := sub_pos.mpr (hB.trans ho)
  let r := (-B)/(A-B)
  let q := A/(A-B)
  have hr : 0 ≤ r := div_nonneg (neg_nonneg.mpr hB.le) hAB.le
  have hq : 0 ≤ q := div_nonneg ho.le hAB.le
  have hsum : r + q = 1 := by
    dsimp [r,q]
    field_simp
    <;> ring
  let z : X := r • o+q • x
  have hz : z∈positiveSection s := section_convex s (o_in_section s) hx hr hq hsum
  have he : tau (g z)=0 := by
    change tau (g (r • o+q • x)) = 0
    rw [map_add,map_smul,map_smul,map_add,map_smul,map_smul]
    change r*A+q*B=0
    dsimp [r,q]
    ring
  exact h z hz he

theorem normalized_in_section (m : Bool) (x : X) (hx : x∈cone m) :
    (tau x)⁻¹ • x ∈ positiveSection m := by
  have hp := tau_pos_cone m x hx
  exact ⟨(cone_smul_pos _ _ (inv_pos.mpr hp) _).mpr hx, by simp [inv_mul_cancel₀ hp.ne']⟩

/-- A positive representative of a projective section map carries the whole
positive cone onto the target cone, not merely a neighborhood of its base. -/
theorem positiveLift_cones {s t : Bool} {g : X ≃ₗ[ℝ] X}
    (h : ProjectiveSectionEquiv s t g) (hsgn : 0 < tau (g o)) :
    g '' cone s = cone t := by
  have hp (x : X) (hx : x∈positiveSection s) : 0 < tau (g x) :=
    denominator_positive s g (fun y hy => (h.1 y hy).1) hsgn x hx
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    let z := (tau x)⁻¹ • x
    have hz : z∈positiveSection s := normalized_in_section s x hx
    have hh : g z∈cone t :=
      (cone_smul_pos _ _ (inv_pos.mpr (hp z hz)) _).mp (h.1 z hz).2.1
    change g ((tau x)⁻¹ • x) ∈ cone t at hh
    rw [map_smul] at hh
    exact (cone_smul_pos _ _ (inv_pos.mpr (tau_pos_cone s x hx)) _).mp hh
  · intro hy
    have hτy := tau_pos_cone t y hy
    obtain ⟨x,hx,he⟩ := h.2 _ (normalized_in_section t y hy)
    have hτx := hp x hx
    refine ⟨(tau y * (tau (g x))⁻¹) • x,
      (cone_smul_pos _ _ (mul_pos hτy (inv_pos.mpr hτx)) _).mpr hx.1, ?_⟩
    rw [map_smul, ← smul_smul]
    change tau y • project g x = y
    rw [he,smul_smul,mul_inv_cancel₀ hτy.ne',one_smul]

theorem exists_coneLift {s t : Bool} {g : X ≃ₗ[ℝ] X}
    (h : ProjectiveSectionEquiv s t g) :
    ∃ f : X ≃ₗ[ℝ] X, f '' cone s = cone t := by
  have hh := (h.1 o (o_in_section s)).1
  rcases lt_or_gt_of_ne hh with hneg|hpos
  · refine ⟨negLift g, positiveLift_cones (projective_negLift h) ?_⟩
    change 0 < tau (-g o)
    rw [map_neg]
    exact neg_pos.mpr hneg
  · exact ⟨g,positiveLift_cones h hpos⟩

theorem cone_img_iff {s t : Bool} {f : X ≃ₗ[ℝ] X}
    (h : f '' cone s = cone t) (x : X) : f x ∈ cone t ↔ x∈cone s := by
  rw [← h]
  constructor
  · rintro ⟨y,hy,he⟩
    exact f.injective he ▸ hy
  · intro hx
    exact ⟨x,hx,rfl⟩

theorem coneLift_can_be_centered {s t : Bool} {f : X ≃ₗ[ℝ] X}
    (h : f '' cone s = cone t) :
    ∃ G : X ≃ₗ[ℝ] X, G o=o ∧ G '' cone s=cone t := by
  have hC := cone_img_iff h
  have ho : f o∈cone t := (hC _).mpr (o_in_cone s)
  obtain ⟨e,he,hE⟩ := homogeneous_cone_at_base t (f o) ho
  refine ⟨f.trans e.symm, ?_, ?_⟩
  · change e.symm (f o) = o
    rw [←he, e.symm_apply_apply]
  · ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      apply (hE (e.symm (f x))).mp
      rw [e.apply_symm_apply]
      exact (hC _).mpr hx
    · intro hy
      refine ⟨f.symm (e y), ?_, ?_⟩
      · apply (hC _).mp
        rw [f.apply_symm_apply]
        exact (hE _).mpr hy
      · change e.symm (f (f.symm (e y))) = y
        rw [f.apply_symm_apply,e.symm_apply_apply]

/-- Pointed linear cone inequivalence implies unpointed projective
inequivalence, by the actual transitive cone automorphisms. -/
theorem no_projective_of_pointed_rigidity
    (hRigidity : ¬∃ g : X ≃ₗ[ℝ] X, g o=o ∧ g '' cone false=cone true) :
    ¬∃ g : X ≃ₗ[ℝ] X, ProjectiveSectionEquiv false true g := by
  rintro ⟨g,hg⟩
  obtain ⟨f,hf⟩ := exists_coneLift hg
  exact hRigidity (coneLift_can_be_centered hf)

#print axioms no_projective_of_pointed_rigidity
#print axioms coneLift_can_be_centered
end
end HilbertQ2
