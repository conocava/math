import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Permutation symmetry and the L_p John volume certificate

Coordinate algebra and finite facet evaluation used by the five-dimensional
hypersimplex counterexample to the equality question after Theorem 7.1 of LYZ.
The support-form, equivariance, polytope functional and measure bridges are
stated explicitly as hypotheses; nothing is added as an axiom.
Source: https://math.nyu.edu/~yangd/papers/plms.pdf
-/

namespace LYZSymmetry
open scoped BigOperators

def coordDot (x y : Fin 6 → ℝ) : ℝ := ∑ i, x i * y i
def coordNormSq (x : Fin 6 → ℝ) : ℝ := ∑ i, x i ^ 2
def inH (x : Fin 6 → ℝ) : Prop := (∑ i, x i) = 0
def quad (M : Fin 6 → Fin 6 → ℝ) (x : Fin 6 → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * M i j * x j

/-- S₆-invariance, not independent coordinate reflection invariance. -/
def invariantMatrix (M : Fin 6 → Fin 6 → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin 6)) i j, M (σ i) (σ j) = M i j

private theorem perm_pair {ι : Type*} [DecidableEq ι] {a b c d : ι}
    (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ σ : Equiv.Perm ι, σ a = c ∧ σ b = d := by
  let e := Equiv.swap a c
  have hea : e a = c := Equiv.swap_apply_left _ _
  have heb : e b ≠ c := by
    intro he
    exact hab (e.injective (hea.trans he.symm))
  refine ⟨e.trans (Equiv.swap (e b) d), ?_, ?_⟩
  · change Equiv.swap (e b) d (e a) = c
    rw [hea, Equiv.swap_apply_of_ne_of_ne (Ne.symm heb) hcd]
  · change Equiv.swap (e b) d (e b) = d
    exact Equiv.swap_apply_left _ _

theorem invariantMatrix_entries (M : Fin 6 → Fin 6 → ℝ) (hM : invariantMatrix M)
    (i j : Fin 6) :
    M i j = M 0 1 + (if i = j then M 0 0 - M 0 1 else 0) := by
  by_cases hij : i = j
  · subst j
    have hd : M i i = M 0 0 := by
      simpa only [Equiv.swap_apply_left] using hM (Equiv.swap 0 i) 0 0
    simp [hd]
  · obtain ⟨σ, hσ0, hσ1⟩ := perm_pair (a := (0 : Fin 6)) (b := 1)
      (by decide) hij
    simpa [hij, hσ0, hσ1] using hM σ 0 1

private theorem single_diag_sum (x : Fin 6 → ℝ) (δ : ℝ) (i : Fin 6) :
    (∑ j : Fin 6, if i = j then x i * δ * x j else 0) = x i * δ * x i := by
  classical
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem invariant_quad (M : Fin 6 → Fin 6 → ℝ) (hM : invariantMatrix M)
    (x : Fin 6 → ℝ) :
    quad M x = (M 0 0 - M 0 1) * coordNormSq x + M 0 1 * (∑ i, x i) ^ 2 := by
  classical
  let b := M 0 1
  let δ := M 0 0 - b
  have hEntry : ∀ i j, x i * M i j * x j =
       b * (x i * x j) + (if i = j then x i * δ * x j else 0) := by
    intro i j
    rw [invariantMatrix_entries M hM]
    by_cases hij : i = j <;> simp [hij, b, δ] <;> ring
  calc
    quad M x =
        ∑ i, ∑ j, (b * (x i * x j) + (if i = j then x i * δ * x j else 0)) := by
      simp only [quad, hEntry]
    _ = ∑ i, ((∑ j, b * (x i * x j)) + x i * δ * x i) := by
      simp only [Finset.sum_add_distrib, single_diag_sum]
    _ = (∑ i, ∑ j, b * (x i * x j)) + ∑ i, x i * δ * x i := by
      rw [Finset.sum_add_distrib]
    _ = δ * coordNormSq x + b * (∑ i, x i) ^ 2 := by
      have hc : ∀ i, x i * δ * x i = δ * x i ^ 2 := by
        intro i
        ring
      simp_rw [hc, ← Finset.mul_sum]
      unfold coordNormSq
      rw [← Finset.sum_mul, pow_two]
      ac_rfl

theorem invariant_quad_on_H (M : Fin 6 → Fin 6 → ℝ) (hM : invariantMatrix M)
    (x : Fin 6 → ℝ) (hx : inH x) :
    quad M x = (M 0 0 - M 0 1) * coordNormSq x := by
  unfold inH at hx
  rw [invariant_quad M hM x, hx]
  ring

/-- Orthogonal projection onto the coordinate-sum-zero hyperplane. -/
noncomputable def projH (x : Fin 6 → ℝ) (i : Fin 6) : ℝ := x i - (∑ j, x j) / 6

def permute (σ : Equiv.Perm (Fin 6)) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  fun i => x (σ i)

theorem sum_permute (σ : Equiv.Perm (Fin 6)) (x : Fin 6 → ℝ) :
    (∑ i, permute σ x i) = ∑ i, x i := by
  simpa only [permute] using Equiv.sum_comp σ x

theorem projH_equivariant (σ : Equiv.Perm (Fin 6)) (x : Fin 6 → ℝ) :
    projH (permute σ x) = permute σ (projH x) := by
  funext i
  change x (σ i) - (∑ j, permute σ x j) / 6 = x (σ i) - (∑ j, x j) / 6
  rw [sum_permute]

theorem projH_mem (x : Fin 6 → ℝ) : inH (projH x) := by
  unfold inH projH
  rw [Finset.sum_sub_distrib]
  simp
  ring

theorem projH_fixed {x : Fin 6 → ℝ} (hx : inH x) : projH x = x := by
  funext i
  unfold inH at hx
  simp [projH, hx]

def coordBasis (i : Fin 6) : Fin 6 → ℝ := fun j => if i = j then 1 else 0

theorem projected_basis_permute (σ : Equiv.Perm (Fin 6)) (i : Fin 6) :
    projH (coordBasis (σ i)) = permute σ.symm (projH (coordBasis i)) := by
  rw [← projH_equivariant]
  congr 1
  funext j
  simp only [permute, coordBasis]
  have heq : σ i = j ↔ i = σ.symm j := σ.eq_symm_apply.symm
  simp only [heq]

abbrev HCoord := {x : Fin 6 → ℝ // inH x}

noncomputable def toH (x : Fin 6 → ℝ) : HCoord := ⟨projH x, projH_mem x⟩

def actH (σ : Equiv.Perm (Fin 6)) (x : HCoord) : HCoord :=
  ⟨permute σ x.1, (sum_permute σ x.1).trans x.2⟩

theorem projected_basis_act (σ : Equiv.Perm (Fin 6)) (i : Fin 6) :
    toH (coordBasis (σ i)) = actH σ.symm (toH (coordBasis i)) := by
  apply Subtype.ext
  exact projected_basis_permute σ i

/-- Ambient extension of a two-variable form on H, evaluated at coordinate basis. -/
noncomputable def extendMatrix (L : HCoord → HCoord → ℝ) (i j : Fin 6) : ℝ :=
  L (toH (coordBasis i)) (toH (coordBasis j))

theorem extended_form_invariant (L : HCoord → HCoord → ℝ)
    (hL : ∀ σ x y, L (actH σ x) (actH σ y) = L x y) :
    invariantMatrix (extendMatrix L) := by
  intro σ i j
  unfold extendMatrix
  rw [projected_basis_act, projected_basis_act, hL]

/-- A positive definite invariant squared support on H has a centered radius.
The standard geometric identification with the corresponding ball uses
uniqueness of a compact convex set from its support function. -/
theorem invariant_support_is_ball (M : Fin 6 → Fin 6 → ℝ)
    (hM : invariantMatrix M)
    (hpos : ∀ x, inH x → x ≠ 0 → 0 < quad M x) :
    ∃ r : ℝ, 0 < r ∧ ∀ x, inH x →
      Real.sqrt (quad M x) = r * Real.sqrt (coordNormSq x) := by
  let δ := M 0 0 - M 0 1
  let v : Fin 6 → ℝ := ![1, -1, 0, 0, 0, 0]
  have hv : inH v := by norm_num [inH, v, Fin.sum_univ_succ]
  have hv0 : v ≠ 0 := by
    intro h
    have hh := congrFun h (0 : Fin 6)
    norm_num [v] at hh
  have hv2 : coordNormSq v = 2 := by
    norm_num [coordNormSq, v, Fin.sum_univ_succ]
  have hδ : 0 < δ := by
    have hh := hpos v hv hv0
    rw [invariant_quad_on_H M hM v hv, hv2] at hh
    dsimp [δ]
    linarith
  refine ⟨Real.sqrt δ, Real.sqrt_pos.2 hδ, ?_⟩
  intro x hx
  rw [invariant_quad_on_H M hM x hx]
  exact Real.sqrt_mul hδ.le _

/-- Abstract maximality interface for LYZ Theorem 2.2 and Definition 2.4,
including the endpoint argument immediately after Theorem 2.2. -/
def Maximizer {E : Type*} (value : E → ℝ) (feasible : E → Prop) (e : E) : Prop :=
  feasible e ∧ ∀ b, feasible b → value b ≤ value e

theorem unique_maximizer_fixed {E : Type*} (value : E → ℝ) (feasible : E → Prop)
    (e : E) (he : Maximizer value feasible e)
    (hUnique : ∀ b, Maximizer value feasible b → b = e)
    (σ : E → E) (hVal : ∀ b, value (σ b) = value b)
    (hFeasible : ∀ b, feasible b → feasible (σ b)) :
    σ e = e := by
  apply hUnique
  refine ⟨hFeasible e he.1, ?_⟩
  intro b hb
  rw [hVal]
  exact he.2 b hb

theorem maximal_ball_has_radius {E : Type*} (value : E → ℝ)
    (feasible : E → Prop) (ball : ℝ → E) {e : E} {a ω : ℝ} {n : ℕ}
    (ha : 0 < a) (hω : 0 < ω) (hn : n ≠ 0)
    (hmax : Maximizer value feasible e)
    (hround : ∃ r : ℝ, 0 < r ∧ e = ball r)
    (hvol : ∀ r, 0 < r → value (ball r) = ω * r ^ n)
    (hfeas : ∀ r, 0 < r → (feasible (ball r) ↔ r ≤ a)) :
    e = ball a ∧ value e = ω * a ^ n := by
  obtain ⟨r, hr, her⟩ := hround
  have hra : r ≤ a := (hfeas r hr).1 (her ▸ hmax.1)
  have hvola : value (ball a) ≤ value e := hmax.2 (ball a) ((hfeas a ha).2 le_rfl)
  rw [her, hvol a ha, hvol r hr] at hvola
  have har : a ≤ r := by
    by_contra! hlt
    have hp := pow_lt_pow_left₀ hlt hr.le hn
    exact (not_lt_of_ge hvola) (mul_lt_mul_of_pos_left hp hω)
  have hrad : r = a := le_antisymm hra har
  rw [hrad] at her
  exact ⟨her, her.symm ▸ hvol a ha⟩

/-- Polytope specialization of LYZ (1.14): the cone-volume weights sum to
one, and the ellipsoid supports at the unit facet normals are constant. -/
noncomputable def finiteFacetNorm {F : Type*} [Fintype F]
    (p : ℝ) (w h : F → ℝ) (r : ℝ) : ℝ :=
  (∑ f, w f * (r / h f) ^ p) ^ p⁻¹

theorem finiteFacetNorm_constant {F : Type*} [Fintype F]
    (p : ℝ) (hp : p ≠ 0) (w : F → ℝ) (hw : ∑ f, w f = 1)
    {r a : ℝ} (hr : 0 ≤ r) (ha : 0 < a) :
    finiteFacetNorm p w (fun _ => a) r = r / a := by
  unfold finiteFacetNorm
  rw [← Finset.sum_mul, hw, one_mul]
  exact Real.rpow_rpow_inv (div_nonneg hr ha.le) hp

theorem finiteFacetNorm_feasible {F : Type*} [Fintype F]
    (p : ℝ) (hp : 0 < p) (w : F → ℝ) (hw : ∑ f, w f = 1)
    {r a : ℝ} (hr : 0 ≤ r) (ha : 0 < a) :
    finiteFacetNorm p w (fun _ => a) r ≤ 1 ↔ r ≤ a := by
  rw [finiteFacetNorm_constant p hp.ne' w hw hr ha, div_le_iff₀ ha]
  simp

/-- LYZ (1.15) endpoint, expressed using all facet ratios. -/
theorem infinityFacetNorm_feasible {F : Type*} [Nonempty F]
    {r a : ℝ} (ha : 0 < a) :
    (∀ _ : F, r / a ≤ 1) ↔ r ≤ a := by
  constructor
  · intro h
    obtain ⟨f⟩ := ‹Nonempty F›
    have hh := (div_le_iff₀ ha).1 (h f)
    simpa using hh
  · intro h _
    exact (div_le_iff₀ ha).2 (by simpa using h)

inductive JohnIndex where
  | finite (p : ℝ) (hp : 0 < p)
  | infinity

def FacetFeasible {F : Type*} [Fintype F] (p : JohnIndex)
    (w : F → ℝ) (a r : ℝ) : Prop :=
  match p with
  | .finite p _ => finiteFacetNorm p w (fun _ => a) r ≤ 1
  | .infinity => ∀ _ : F, r / a ≤ 1

theorem facetFeasible_iff {F : Type*} [Fintype F] [Nonempty F]
    (p : JohnIndex) (w : F → ℝ) (hw : ∑ f, w f = 1)
    {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    FacetFeasible p w a r ↔ r ≤ a := by
  cases p with
  | finite p hp => exact finiteFacetNorm_feasible p hp w hw hr ha
  | infinity => exact infinityFacetNorm_feasible (F := F) ha

/-- LYZ comparison with explicit geometric bridges: round is supplied by
the support quadratic representation and the S₆ argument above; facet is
LYZ (1.14)-(1.15); vol is usual 5D Lebesgue measure scaling. -/
theorem john_ball_all_p {F E : Type*} [Fintype F] [Nonempty F]
    (w : F → ℝ) (hw : ∑ f, w f = 1) (a ω : ℝ) (ha : 0 < a) (hω : 0 < ω)
    (value : E → ℝ) (ball : ℝ → E) (john : JohnIndex → E)
    (feasible : JohnIndex → E → Prop)
    (hmax : ∀ p, Maximizer value (feasible p) (john p))
    (round : ∀ p, ∃ r : ℝ, 0 < r ∧ john p = ball r)
    (facet : ∀ p r, 0 < r → (feasible p (ball r) ↔ FacetFeasible p w a r))
    (vol : ∀ r, 0 < r → value (ball r) = ω * r ^ (5 : ℕ)) :
    ∀ p, john p = ball a ∧ value (john p) = ω * a ^ (5 : ℕ) := by
  intro p
  refine maximal_ball_has_radius value (feasible p) ball ha hω (by decide)
    (hmax p) (round p) vol ?_
  intro r hr
  exact (facet p r hr).trans (facetFeasible_iff p w hw ha hr.le)

/-- Under the usual support-square representation of an ellipsoid, a fixed
ellipsoid has an invariant projected quadratic form. The hypotheses explicitly
describe the natural action of coordinate permutations on that form. -/
theorem fixed_ellipsoid_is_ball {E : Type*}
    (action : Equiv.Perm (Fin 6) → E → E) (ball : ℝ → E) (e : E)
    (shape : E → HCoord → HCoord → ℝ)
    (fixed : ∀ σ, action σ e = e)
    (shape_action : ∀ σ x y, shape (action σ e) x y =
      shape e (actH σ x) (actH σ y))
    (shape_positive : ∀ x, inH x → x ≠ 0 → 0 < quad (extendMatrix (shape e)) x)
    (ball_of_support : ∀ r, 0 < r →
      (∀ x, inH x → Real.sqrt (quad (extendMatrix (shape e)) x) =
        r * Real.sqrt (coordNormSq x)) → e = ball r) :
    ∃ r : ℝ, 0 < r ∧ e = ball r := by
  have hi : ∀ σ x y, shape e (actH σ x) (actH σ y) = shape e x y := by
    intro σ x y
    simpa only [fixed σ] using (shape_action σ x y).symm
  obtain ⟨r, hr, he⟩ := invariant_support_is_ball _ (extended_form_invariant _ hi)
    shape_positive
  exact ⟨r, hr, ball_of_support r hr he⟩

/-- The John conclusion as a composition of the analytic LYZ inputs and the
checked S₆ calculation. The centered ellipsoid and its support-square model
are explicit; no independent sign-reflection hypothesis is used. -/
theorem john_ball_all_p_of_permutations {F E : Type*} [Fintype F] [Nonempty F]
    (w : F → ℝ) (hw : ∑ f, w f = 1) (a ω : ℝ) (ha : 0 < a) (hω : 0 < ω)
    (value : E → ℝ) (ball : ℝ → E) (john : JohnIndex → E)
    (feasible : JohnIndex → E → Prop)
    (action : Equiv.Perm (Fin 6) → E → E)
    (shape : E → HCoord → HCoord → ℝ)
    (hmax : ∀ p, Maximizer value (feasible p) (john p))
    (hunique : ∀ p e, Maximizer value (feasible p) e → e = john p)
    (hVal : ∀ σ e, value (action σ e) = value e)
    (hFeasible : ∀ p σ e, feasible p e → feasible p (action σ e))
    (shape_action : ∀ p σ x y, shape (action σ (john p)) x y =
      shape (john p) (actH σ x) (actH σ y))
    (shape_positive : ∀ p x, inH x → x ≠ 0 → 0 < quad (extendMatrix (shape (john p))) x)
    (ball_of_support : ∀ p r, 0 < r →
      (∀ x, inH x → Real.sqrt (quad (extendMatrix (shape (john p))) x) =
        r * Real.sqrt (coordNormSq x)) → john p = ball r)
    (facet : ∀ p r, 0 < r → (feasible p (ball r) ↔ FacetFeasible p w a r))
    (vol : ∀ r, 0 < r → value (ball r) = ω * r ^ (5 : ℕ)) :
    ∀ p, john p = ball a ∧ value (john p) = ω * a ^ (5 : ℕ) := by
  refine john_ball_all_p w hw a ω ha hω value ball john feasible hmax ?_ facet vol
  intro p
  refine fixed_ellipsoid_is_ball action ball (john p) shape ?_ (shape_action p)
    (shape_positive p) (ball_of_support p)
  intro σ
  exact unique_maximizer_fixed value (feasible p) (john p) (hmax p) (hunique p)
    (action σ) (hVal σ) (hFeasible p σ)

end LYZSymmetry

#print axioms LYZSymmetry.invariant_quad_on_H
#print axioms LYZSymmetry.invariant_support_is_ball
#print axioms LYZSymmetry.finiteFacetNorm_constant
#print axioms LYZSymmetry.john_ball_all_p

#print axioms LYZSymmetry.john_ball_all_p_of_permutations

open Module MeasureTheory MeasureTheory.Measure
open scoped Pointwise BigOperators

namespace LYZSymmetry

/-- Coordinates with the true Euclidean norm, used for intrinsic Haar volume. -/
def sumMap : EuclideanSpace ℝ (Fin 6) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]

abbrev EuclideanH := LinearMap.ker sumMap

theorem sumMap_surj : Function.Surjective sumMap := by
  intro t
  refine ⟨EuclideanSpace.single (0 : Fin 6) t, ?_⟩
  change (∑ i : Fin 6, EuclideanSpace.single (0 : Fin 6) t i) = t
  simp [EuclideanSpace.single]

theorem finrank_euclideanH : finrank ℝ EuclideanH = 5 := by
  have h := LinearMap.finrank_range_add_finrank_ker sumMap
  rw [LinearMap.range_eq_top.mpr sumMap_surj, finrank_top, Module.finrank_self,
    finrank_euclideanSpace, Fintype.card_fin] at h
  change 1 + finrank ℝ EuclideanH = 6 at h
  omega

noncomputable def κ5 : ℝ :=
  (volume (Metric.closedBall (0 : EuclideanH) 1)).toReal

theorem κ5_pos : 0 < κ5 := by
  exact ENNReal.toReal_pos
    (ne_of_gt (Metric.measure_closedBall_pos (volume : Measure EuclideanH) _ zero_lt_one))
    (ne_of_lt measure_closedBall_lt_top)

/-- Real five-dimensional volume of the intrinsic ball, proved rather than
assumed, from Mathlib's Haar scaling. -/
theorem intrinsic_ball_volume {r : ℝ} (hr : 0 < r) :
    (volume (Metric.closedBall (0 : EuclideanH) r)).toReal = κ5 * r ^ (5 : ℕ) := by
  have hsets : r • Metric.closedBall (0 : EuclideanH) 1 =
      Metric.closedBall (0 : EuclideanH) r := by
    rw [smul_unitClosedBall, Real.norm_eq_abs, abs_of_pos hr]
  rw [← hsets, addHaar_smul_of_nonneg _ hr.le, finrank_euclideanH,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  exact mul_comm _ _

/-- Pure algebra turning the certified positive squared radii, 6/5 and
1/6, into the sharp expression κ₅²/(√5)⁵. -/
theorem sharp_john_product {a b ω : ℝ} (ha : 0 < a) (hb : 0 < b)
    (haSq : a ^ 2 = 6/5) (hbSq : b ^ 2 = 1/6) :
    (ω * a ^ (5 : ℕ)) * (ω * b ^ (5 : ℕ)) =
      ω ^ (2 : ℕ) / (Real.sqrt 5) ^ (5 : ℕ) := by
  have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  have h55 : (Real.sqrt (5 : ℝ)) ^ (2 : ℕ) = 5 := Real.sq_sqrt (by norm_num)
  have habSq : (a * b) ^ (2 : ℕ) = 1/5 := by
    rw [mul_pow, haSq, hbSq]
    norm_num
  have hprod : a * b * Real.sqrt 5 = 1 := by
    have hh : ((a * b) * Real.sqrt 5) ^ (2 : ℕ) = 1 := by
      rw [mul_pow, habSq, h55]
      norm_num
    have hpositive : 0 < (a * b) * Real.sqrt 5 := mul_pos (mul_pos ha hb) h5
    nlinarith
  have hprod' : a * b = 1 / Real.sqrt 5 := (eq_div_iff h5.ne').2 hprod
  calc
    (ω * a ^ (5 : ℕ)) * (ω * b ^ (5 : ℕ)) = ω ^ (2 : ℕ) * (a*b) ^ (5 : ℕ) := by ring
    _ = _ := by rw [hprod', div_pow, one_pow, mul_one_div]

theorem intrinsic_ball_pair_product {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (haSq : a ^ 2 = 6/5) (hbSq : b ^ 2 = 1/6) :
    (volume (Metric.closedBall (0 : EuclideanH) a)).toReal *
      (volume (Metric.closedBall (0 : EuclideanH) b)).toReal =
        κ5 ^ (2 : ℕ) / (Real.sqrt 5) ^ (5 : ℕ) := by
  rw [intrinsic_ball_volume ha, intrinsic_ball_volume hb]
  exact sharp_john_product ha hb haSq hbSq

section SupportReconstruction

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]

/-- Operational support for a Euclidean set. An image of the unit ball has
an attained maximum in every direction. -/
def ReachSupport (S : Set W) (u : W) (c : ℝ) : Prop :=
  (∀ y ∈ S, inner ℝ u y ≤ c) ∧ ∃ y ∈ S, inner ℝ u y = c

omit [FiniteDimensional ℝ W] in
theorem unit_ball_support (u : W) :
    ReachSupport (Metric.closedBall (0 : W) 1) u ‖u‖ := by
  constructor
  · intro y hy
    have hy' : ‖y‖ ≤ (1:ℝ) := by simpa using hy
    calc
      inner ℝ u y ≤ ‖u‖ * ‖y‖ := real_inner_le_norm _ _
      _ ≤ ‖u‖ := by simpa using mul_le_mul_of_nonneg_left hy' (norm_nonneg u)
  · by_cases hu : u = 0
    · subst u
      exact ⟨0, by simp, by simp⟩
    have hp : 0 < ‖u‖ := norm_pos_iff.mpr hu
    refine ⟨‖u‖⁻¹ • u, ?_, ?_⟩
    · simp [norm_smul, inv_mul_cancel₀ hp.ne']
    · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp

theorem image_ellipsoid_support (T : W ≃L[ℝ] W) (u : W) :
    ReachSupport (T '' Metric.closedBall (0 : W) 1) u ‖T.toContinuousLinearMap.adjoint u‖ := by
  have h := unit_ball_support (T.toContinuousLinearMap.adjoint u)
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    change inner ℝ u (T.toContinuousLinearMap x) ≤ _
    rw [← ContinuousLinearMap.adjoint_inner_left T.toContinuousLinearMap x u]
    exact h.1 x hx
  · obtain ⟨x,hx,hh⟩ := h.2
    refine ⟨T x, ⟨x,hx,rfl⟩, ?_⟩
    change inner ℝ u (T.toContinuousLinearMap x) = _
    rw [← ContinuousLinearMap.adjoint_inner_left T.toContinuousLinearMap x u]
    exact hh

omit [FiniteDimensional ℝ W] in
theorem reachSupport_unique {S : Set W} {u : W} {a b : ℝ}
    (ha : ReachSupport S u a) (hb : ReachSupport S u b) : a = b := by
  obtain ⟨a0,ha0,hea⟩ := ha.2
  obtain ⟨b0,hb0,heb⟩ := hb.2
  exact le_antisymm (hea ▸ hb.1 a0 ha0) (heb ▸ ha.1 b0 hb0)

/-- A concrete invertible linear image of the unit ball with round support
is precisely a Euclidean ball. This proves the standard support-to-ball
bridge for ellipsoids without appealing to a separation theorem. -/
theorem ellipsoid_eq_ball_of_adjoint_norm (T : W ≃L[ℝ] W) {r : ℝ} (hr : 0 < r)
    (round : ∀ u : W, ‖T.toContinuousLinearMap.adjoint u‖ = r * ‖u‖) :
    T '' Metric.closedBall (0 : W) 1 = Metric.closedBall (0 : W) r := by
  ext y
  constructor
  · intro hy
    have hh := (image_ellipsoid_support T y).1 y hy
    rw [round, real_inner_self_eq_norm_sq] at hh
    have hnorm : ‖y‖ ≤ r := by
      by_contra! hc
      have hbad := mul_lt_mul_of_pos_right hc (lt_trans hr hc)
      nlinarith
    simpa using hnorm
  · intro hy
    have hy' : ‖y‖ ≤ r := by simpa using hy
    let x := T.symm y
    let u := T.symm.toContinuousLinearMap.adjoint x
    have hcomp : T.symm.toContinuousLinearMap.comp T.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ W := by
      ext a
      exact T.symm_apply_apply a
    have hprod : T.toContinuousLinearMap.adjoint u = x := by
      change (T.toContinuousLinearMap.adjoint.comp T.symm.toContinuousLinearMap.adjoint) x = x
      rw [← ContinuousLinearMap.adjoint_comp, hcomp]
      simp
    have hadj : inner ℝ x x = inner ℝ u y := by
      have h := ContinuousLinearMap.adjoint_inner_left T.toContinuousLinearMap x u
      rw [hprod] at h
      have hxy : T.toContinuousLinearMap x = y := T.apply_symm_apply y
      rwa [hxy] at h
    have hle : ‖x‖ ^ (2 : ℕ) ≤ ‖u‖ * r := by
      rw [← real_inner_self_eq_norm_sq, hadj]
      exact le_trans (real_inner_le_norm u y)
        (mul_le_mul_of_nonneg_left hy' (norm_nonneg u))
    have hnormeq : ‖x‖ = r * ‖u‖ := by
      simpa only [hprod] using round u
    have hle1 : ‖x‖ ≤ 1 := by
      by_contra! hbad
      have hlt := mul_lt_mul_of_pos_right hbad (lt_trans zero_lt_one hbad)
      rw [one_mul] at hlt
      nlinarith
    exact ⟨x, by simpa using hle1, T.apply_symm_apply y⟩

end SupportReconstruction

/-- Orthogonal permutation on the intrinsic hyperplane. -/
noncomputable def isoPerm (σ : Equiv.Perm (Fin 6)) : EuclideanH ≃ₗᵢ[ℝ] EuclideanH := by
  let iso := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm
  have hcoord (x : EuclideanSpace ℝ (Fin 6)) (i : Fin 6) : iso x i = x (σ i) := rfl
  have hcoord' (x : EuclideanSpace ℝ (Fin 6)) (i : Fin 6) : iso.symm x i = x (σ.symm i) := by
    have hh := congrArg (fun y : EuclideanSpace ℝ (Fin 6) => y (σ.symm i))
      (iso.apply_symm_apply x)
    change iso (iso.symm x) (σ.symm i) = x (σ.symm i) at hh
    rwa [hcoord, σ.apply_symm_apply] at hh
  have hsum x (hx : sumMap x = 0) : sumMap (iso x) = 0 := by
    change (∑ i, iso x i) = 0
    simp only [hcoord]
    exact (Equiv.sum_comp σ (fun i => x i)).trans hx
  have hsum' x (hx : sumMap x = 0) : sumMap (iso.symm x) = 0 := by
    change (∑ i, iso.symm x i) = 0
    simp only [hcoord']
    exact (Equiv.sum_comp σ.symm (fun i => x i)).trans hx
  exact
    { toFun := fun x => ⟨iso x.1, hsum x.1 x.2⟩
      invFun := fun x => ⟨iso.symm x.1, hsum' x.1 x.2⟩
      left_inv := fun x => Subtype.ext (iso.symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext (iso.apply_symm_apply x.1)
      map_add' := fun x y => Subtype.ext (iso.map_add x.1 y.1)
      map_smul' := fun c x => Subtype.ext (iso.map_smul c x.1)
      norm_map' := fun x => iso.norm_map x.1 }

theorem isoPerm_coord (σ : Equiv.Perm (Fin 6)) (x : EuclideanH) (i : Fin 6) :
    (isoPerm σ x).val i = x.val (σ i) := rfl

/-- All six coordinate permutations preserve the intrinsic volume of any
set, so this part of the equivariance premise is discharged in Mathlib. -/
theorem permutation_invariant_volume (σ : Equiv.Perm (Fin 6))
    (S : Set EuclideanH) :
    volume (isoPerm σ '' S) = volume S := by
  let e := (isoPerm σ).toMeasurableEquiv
  have he : MeasurePreserving e volume volume := (isoPerm σ).measurePreserving
  change volume (e '' S) = volume S
  conv_lhs => rw [← he.map_eq, e.map_apply, Set.preimage_image_eq _ e.injective]

noncomputable def euclidOfCoords (x : HCoord) : EuclideanH :=
  ⟨WithLp.toLp 2 x.1, x.2⟩

theorem euclidOfCoords_coord (x : HCoord) (i : Fin 6) :
    (euclidOfCoords x).val i = x.1 i := rfl

theorem euclidOfCoords_act (σ : Equiv.Perm (Fin 6)) (x : HCoord) :
    euclidOfCoords (actH σ x) = isoPerm σ (euclidOfCoords x) := by
  apply Subtype.ext
  ext i
  rfl

noncomputable def normShape (T : EuclideanH ≃L[ℝ] EuclideanH) (x y : HCoord) : ℝ :=
  inner ℝ (T.toContinuousLinearMap.adjoint (euclidOfCoords x))
    (T.toContinuousLinearMap.adjoint (euclidOfCoords y))

theorem euclidean_projection_basis_decomp (x : HCoord) :
    euclidOfCoords x = ∑ i, x.1 i • euclidOfCoords (toH (coordBasis i)) := by
  apply Subtype.ext
  ext j
  change x.1 j = ∑ i, x.1 i * projH (coordBasis i) j
  have hh (i : Fin 6) : (∑ k : Fin 6, coordBasis i k) = 1 := by
    classical
    unfold coordBasis
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  simp_rw [projH, hh, mul_sub, Finset.sum_sub_distrib]
  have hzero : ∑ i : Fin 6, x.1 i * (1 / 6 : ℝ) = 0 := by
    rw [← Finset.sum_mul, x.2, zero_mul]
  rw [hzero, sub_zero, Finset.sum_eq_single j]
  · simp [coordBasis]
  · intro i _ hij
    simp [coordBasis, hij]
  · simp

theorem quad_normShape (T : EuclideanH ≃L[ℝ] EuclideanH) (x : HCoord) :
    quad (extendMatrix (normShape T)) x.1 =
      ‖T.toContinuousLinearMap.adjoint (euclidOfCoords x)‖ ^ (2 : ℕ) := by
  rw [← real_inner_self_eq_norm_sq]
  have hd := euclidean_projection_basis_decomp x
  conv_rhs =>
    rw [hd]
  change quad (extendMatrix (normShape T)) x.1 =
    inner ℝ (T.toContinuousLinearMap.adjoint (∑ i, x.1 i • euclidOfCoords (toH (coordBasis i))))
      (T.toContinuousLinearMap.adjoint (∑ i, x.1 i • euclidOfCoords (toH (coordBasis i))))
  simp only [_root_.map_sum, map_smul, sum_inner, inner_sum, quad, extendMatrix, normShape]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  let a : ℝ := x.1 i
  let b : ℝ := x.1 j
  let u : EuclideanH := T.toContinuousLinearMap.adjoint (euclidOfCoords (toH (coordBasis i)))
  let v : EuclideanH := T.toContinuousLinearMap.adjoint (euclidOfCoords (toH (coordBasis j)))
  change a * inner ℝ u v * b = inner ℝ (b • v) (a • u)
  have hi : inner ℝ (b • v) (a • u) = b * inner ℝ v (a • u) :=
    real_inner_smul_left v (a • u) b
  have hj : inner ℝ v (a • u) = a * inner ℝ v u := real_inner_smul_right v u a
  calc
    a * inner ℝ u v * b = b * (a * inner ℝ v u) := by
      rw [real_inner_comm u v]
      ring
    _ = b * inner ℝ v (a • u) := congrArg (b * ·) hj.symm
    _ = inner ℝ (b • v) (a • u) := hi.symm

/-- Direct concrete version: permutation-invariance of the centered
ellipsoid as a subset implies it is a true intrinsic Euclidean ball. -/
theorem concrete_permutation_invariant_ellipsoid_is_ball
    (T : EuclideanH ≃L[ℝ] EuclideanH)
    (fixed : ∀ σ : Equiv.Perm (Fin 6),
      isoPerm σ '' (T '' Metric.closedBall (0 : EuclideanH) 1) =
        T '' Metric.closedBall (0 : EuclideanH) 1) :
    ∃ r : ℝ, 0 < r ∧ T '' Metric.closedBall (0 : EuclideanH) 1 =
      Metric.closedBall 0 r := by
  let ell : Set EuclideanH := T '' Metric.closedBall (0 : EuclideanH) 1
  let A := T.toContinuousLinearMap.adjoint
  have hnorm (σ : Equiv.Perm (Fin 6)) (u : EuclideanH) : ‖A (isoPerm σ u)‖ = ‖A u‖ := by
    have h₁ : ReachSupport ell (isoPerm σ u) ‖A (isoPerm σ u)‖ :=
      image_ellipsoid_support T _
    have hu : ReachSupport ell u ‖A u‖ := image_ellipsoid_support T u
    have h₂ : ReachSupport ell (isoPerm σ u) ‖A u‖ := by
      have hf : isoPerm σ '' ell = ell := fixed σ
      rw [← hf]
      constructor
      · rintro _ ⟨y,hy,rfl⟩
        rw [LinearIsometryEquiv.inner_map_map]
        exact hu.1 y hy
      · obtain ⟨y,hy,hy'⟩ := hu.2
        exact ⟨isoPerm σ y, ⟨y,hy,rfl⟩, (LinearIsometryEquiv.inner_map_map _ _ _).trans hy'⟩
    exact reachSupport_unique h₁ h₂
  have hshape : ∀ (σ : Equiv.Perm (Fin 6)) x y,
      normShape T (actH σ x) (actH σ y) = normShape T x y := by
    intro σ x y
    unfold normShape
    rw [euclidOfCoords_act, euclidOfCoords_act]
    let v := euclidOfCoords x
    let w := euclidOfCoords y
    change inner ℝ (A (isoPerm σ v)) (A (isoPerm σ w)) = inner ℝ (A v) (A w)
    have hplus := congrArg (fun t : ℝ => t ^ (2 : ℕ)) (hnorm σ (v + w))
    have hv := congrArg (fun t : ℝ => t ^ (2 : ℕ)) (hnorm σ v)
    have hw := congrArg (fun t : ℝ => t ^ (2 : ℕ)) (hnorm σ w)
    simp only [map_add, norm_add_sq_real] at hplus
    linarith
  have hPos : ∀ x, inH x → x ≠ 0 → 0 < quad (extendMatrix (normShape T)) x := by
    intro x hx h0
    let y : HCoord := ⟨x,hx⟩
    change 0 < quad (extendMatrix (normShape T)) y.1
    rw [quad_normShape]
    have hinj : Function.Injective A := by
      have hh' : T.symm.toContinuousLinearMap.adjoint.comp A = ContinuousLinearMap.id ℝ _ := by
        rw [← ContinuousLinearMap.adjoint_comp]
        have hc : T.toContinuousLinearMap.comp T.symm.toContinuousLinearMap =
            ContinuousLinearMap.id ℝ EuclideanH := by
          apply ContinuousLinearMap.ext
          exact fun a => T.apply_symm_apply a
        rw [hc]
        simp
      intro u v huv
      have hh0 := congrArg (fun f : EuclideanH →L[ℝ] EuclideanH => f u) hh'
      have hh1 := congrArg (fun f : EuclideanH →L[ℝ] EuclideanH => f v) hh'
      change T.symm.toContinuousLinearMap.adjoint (A u) = u at hh0
      change T.symm.toContinuousLinearMap.adjoint (A v) = v at hh1
      rw [huv, hh1] at hh0
      exact hh0.symm
    have hy : euclidOfCoords y ≠ 0 := by
      intro hh
      apply h0
      funext i
      change x i = 0
      exact congrArg (fun v : EuclideanH => v.val i) hh
    apply pow_pos (norm_pos_iff.mpr _) _
    intro hAy
    apply hy
    apply hinj
    simpa using hAy
  obtain ⟨r, hr, hrnorm⟩ := invariant_support_is_ball _ (extended_form_invariant _ hshape) hPos
  refine ⟨r, hr, ellipsoid_eq_ball_of_adjoint_norm T hr ?_⟩
  intro u
  let x : HCoord := ⟨fun i => u.val i, u.2⟩
  have hx : euclidOfCoords x = u := by apply Subtype.ext; ext i; rfl
  have hnr : coordNormSq x.1 = ‖u‖ ^ (2 : ℕ) := (EuclideanSpace.real_norm_sq_eq u.val).symm
  have hh := hrnorm x.1 x.2
  rw [quad_normShape T x, hx, hnr,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hh
  exact hh

/-- The origin-centered ellipsoids admitted by LYZ Definition 2.4,
as sets rather than parametrizing linear maps. -/
def IsCenteredEllipsoid (S : Set EuclideanH) : Prop :=
  ∃ T : EuclideanH ≃L[ℝ] EuclideanH, T '' Metric.closedBall 0 1 = S

noncomputable def intrinsicVolume (S : Set EuclideanH) : ℝ := (volume S).toReal

theorem centered_closedBall (r : ℝ) (hr : 0 < r) :
    IsCenteredEllipsoid (Metric.closedBall 0 r) := by
  let T : EuclideanH ≃L[ℝ] EuclideanH :=
    { toFun := fun x => r • x
      invFun := fun x => r⁻¹ • x
      left_inv := by intro x; change r⁻¹ • (r • x) = x; rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      right_inv := by intro x; change r • (r⁻¹ • x) = x; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      map_add' := fun x y => smul_add r x y
      map_smul' := by intro c x; change r • (c • x) = c • (r • x); exact smul_comm r c x
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨T, ?_⟩
  change r • Metric.closedBall (0 : EuclideanH) 1 = Metric.closedBall 0 r
  rw [smul_unitClosedBall, Real.norm_eq_abs, abs_of_pos hr]

theorem centered_ellipsoid_perm (σ : Equiv.Perm (Fin 6)) {S : Set EuclideanH}
    (hS : IsCenteredEllipsoid S) : IsCenteredEllipsoid (isoPerm σ '' S) := by
  obtain ⟨T,rfl⟩ := hS
  refine ⟨T.trans (isoPerm σ).toContinuousLinearEquiv, ?_⟩
  rw [Set.image_image]
  rfl

/-- Concrete set-valued theorem. The external data are the LYZ optimizer,
its uniqueness, the LYZ affine invariance of feasibility for the body's
coordinate permutations, and the LYZ facet support-measure identification.
Everything concerning the permutation fixed ellipsoid and its actual Haar
volume has been proved above. -/
theorem concrete_john_ball_all_p {F : Type*} [Fintype F] [Nonempty F]
    (w : F → ℝ) (hw : ∑ f, w f = 1) (a : ℝ) (ha : 0 < a)
    (john : JohnIndex → Set EuclideanH)
    (feasible : JohnIndex → Set EuclideanH → Prop)
    (hmax : ∀ p, Maximizer intrinsicVolume
      (fun S => IsCenteredEllipsoid S ∧ feasible p S) (john p))
    (hunique : ∀ p S, Maximizer intrinsicVolume
      (fun S => IsCenteredEllipsoid S ∧ feasible p S) S → S = john p)
    (hFeasible : ∀ p σ S, feasible p S → feasible p (isoPerm σ '' S))
    (facet : ∀ p r, 0 < r →
        (feasible p (Metric.closedBall 0 r) ↔ FacetFeasible p w a r)) :
    ∀ p, john p = Metric.closedBall 0 a ∧ intrinsicVolume (john p) = κ5 * a ^ (5:ℕ) := by
  refine john_ball_all_p w hw a κ5 ha κ5_pos intrinsicVolume
    (Metric.closedBall 0) john (fun p S => IsCenteredEllipsoid S ∧ feasible p S)
    hmax ?_ ?_ (fun _ hr => intrinsic_ball_volume hr)
  · intro p
    have hfix : ∀ σ : Equiv.Perm (Fin 6), isoPerm σ '' (john p) = john p := by
      intro σ
      refine unique_maximizer_fixed intrinsicVolume _ (john p) (hmax p)
        (hunique p) (fun S => isoPerm σ '' S) ?_ ?_
      · intro S
        unfold intrinsicVolume
        rw [permutation_invariant_volume]
      · intro S hS
        exact ⟨centered_ellipsoid_perm σ hS.1, hFeasible p σ S hS.2⟩
    obtain ⟨T,hT⟩ := (hmax p).1.1
    obtain ⟨r,hr,hball⟩ := concrete_permutation_invariant_ellipsoid_is_ball T
      (by simpa only [hT] using hfix)
    exact ⟨r,hr,hT.symm.trans hball⟩
  · intro p r hr
    exact ⟨fun h => (facet p r hr).1 h.2, fun h => ⟨centered_closedBall r hr, (facet p r hr).2 h⟩⟩

end LYZSymmetry

#print axioms LYZSymmetry.intrinsic_ball_volume
#print axioms LYZSymmetry.intrinsic_ball_pair_product

#print axioms LYZSymmetry.ellipsoid_eq_ball_of_adjoint_norm

#print axioms LYZSymmetry.concrete_permutation_invariant_ellipsoid_is_ball

#print axioms LYZSymmetry.concrete_john_ball_all_p

