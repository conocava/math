import JohnVolume
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# 2-level polytopes and the matrix `M_K`

`momentMatrix K` is the matrix `M_K = ∑ α_a a aᵀ` of the paper: the sum runs over the vertices `a`
of the polar body, and `α_a` is the volume of the cone over the facet `{x ∈ K : ⟨a, x⟩ = 1}`
divided by the volume of `K`. We show that it is the second moment operator of `μ_K`.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology Module
open scoped ENNReal NNReal RealInnerProductSpace Gradient ProbabilityTheory

namespace JohnLp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `K` is a 2-level polytope: the convex hull of finitely many points, such that every vertex `w`
of `K` lies on `F_a` or on `-F_a` for every facet `F_a = {x ∈ K : ⟨a, x⟩ = 1}`. The facets
correspond to the vertices `a` of the polar body. -/
structure IsTwoLevel (K : Set E) : Prop where
  polytope : ∃ s : Set E, s.Finite ∧ K = convexHull ℝ s
  level : ∀ a ∈ (polarBody K).extremePoints ℝ, ∀ w ∈ K.extremePoints ℝ, ⟪a, w⟫ = 1 ∨ ⟪a, w⟫ = -1

variable [MeasurableSpace E] [BorelSpace E]

/-- `α_a = |conv({0} ∪ F_a)| / |K|` with `F_a = {x ∈ K : ⟨a, x⟩ = 1}`. -/
noncomputable def coneWeight (K : Set E) (a : E) : ℝ :=
  volume.real (convexHull ℝ (insert 0 {x ∈ K | ⟪a, x⟫ = 1})) / volume.real K

/-- `M_K = ∑ α_a a aᵀ`, the sum over the vertices `a` of the polar body. -/
noncomputable def momentMatrix (K : Set E) : E →L[ℝ] E :=
  ∑ᶠ a ∈ (polarBody K).extremePoints ℝ, coneWeight K a • (innerSL ℝ a).smulRight a

namespace IsSymmBody

variable {K : Set E}

/-- The cone over the facet `F_a` consists of the points of `K` at which `a` is active. -/
lemma cone_eq (hK : IsSymmBody K) {a : E} (ha : a ∈ polarBody K) :
    convexHull ℝ (insert 0 {x ∈ K | ⟪a, x⟫ = 1}) = {x ∈ K | ⟪a, x⟫ = gauge K x} := by
  apply Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro x (rfl | ⟨hx, hx1⟩)
      · exact ⟨hK.zero_mem, by simp⟩
      · refine ⟨hx, le_antisymm (hK.inner_le_gauge ha x) ?_⟩
        rw [hx1]; exact gauge_le_one_of_mem hx
    · intro x hx y hy s t hs ht hst
      refine ⟨hK.convex hx.1 hy.1 hs ht hst, le_antisymm (hK.inner_le_gauge ha _) ?_⟩
      calc gauge K (s • x + t • y) ≤ gauge K (s • x) + gauge K (t • y) := hK.gauge_add_le _ _
        _ = ⟪a, s • x + t • y⟫ := by
          rw [gauge_smul hs, gauge_smul ht, ← hx.2, ← hy.2, inner_add_right,
            real_inner_smul_right, real_inner_smul_right]
  · rintro x ⟨hx, hax⟩
    rcases eq_or_ne x 0 with rfl | h0
    · exact subset_convexHull ℝ _ (mem_insert _ _)
    have hg := hK.gauge_pos h0
    have h1 : (gauge K x)⁻¹ • x ∈ convexHull ℝ (insert 0 {x ∈ K | ⟪a, x⟫ = 1}) :=
      subset_convexHull ℝ _ (mem_insert_of_mem _ ⟨hK.inv_gauge_smul_mem h0, by
        rw [real_inner_smul_right, hax, inv_mul_cancel₀ hg.ne']⟩)
    have h2 : (0 : E) ∈ convexHull ℝ (insert 0 {x ∈ K | ⟪a, x⟫ = 1}) :=
      subset_convexHull ℝ _ (mem_insert _ _)
    have := (convex_convexHull ℝ _) h1 h2 hg.le (sub_nonneg.2 (gauge_le_one_of_mem hx))
      (add_sub_cancel _ _)
    rwa [smul_zero, add_zero, smul_smul, mul_inv_cancel₀ hg.ne', one_smul] at this

/-- The mass of a point of the polar under `μ_K` is the weight `α_a`. -/
theorem gradMeasure_real_singleton (hK : IsSymmBody K) {a : E} (ha : a ∈ polarBody K) :
    (gradMeasure K).real {a} = coneWeight K a := by
  have hmeas : MeasurableSet (∇ (gauge K) ⁻¹' {a}) :=
    measurable_gradient _ (measurableSet_singleton a)
  have h1 : volume (K ∩ ∇ (gauge K) ⁻¹' {a}) = volume {x ∈ K | ⟪a, x⟫ = gauge K x} := by
    refine measure_congr ?_
    filter_upwards [hK.ae_differentiableAt] with x hx
    refine and_congr_right fun _ => ?_
    constructor
    · intro h
      have h' : ∇ (gauge K) x = a := h
      rw [← h']; exact inner_gradient_self hx
    · exact fun h => hK.gradient_eq_of_active hx ha h
  rw [measureReal_def, gradMeasure, Measure.map_apply (measurable_gradient _)
    (measurableSet_singleton a), ProbabilityTheory.cond_apply hK.measurableSet, h1, coneWeight,
    hK.cone_eq ha, ENNReal.toReal_mul, ENNReal.toReal_inv, measureReal_def, measureReal_def,
    div_eq_inv_mul]

/-- At a point of differentiability the gradient of the gauge is a vertex of the polar body. -/
lemma gradient_mem_extremePoints (hK : IsSymmBody K) {x : E}
    (hx : DifferentiableAt ℝ (gauge K) x) :
    ∇ (gauge K) x ∈ (polarBody K).extremePoints ℝ := by
  set l : StrongDual ℝ E := innerSL ℝ x with hl
  have hexp : IsExposed ℝ (polarBody K) {y ∈ polarBody K | ∀ z ∈ polarBody K, l z ≤ l y} :=
    fun _ => ⟨l, rfl⟩
  have hcomp := hexp.isCompact hK.polar.isCompact
  have hne : {y ∈ polarBody K | ∀ z ∈ polarBody K, l z ≤ l y}.Nonempty := by
    obtain ⟨y, hy, hmax⟩ := hK.polar.isCompact.exists_isMaxOn ⟨0, hK.polar.zero_mem⟩
      l.continuous.continuousOn
    exact ⟨y, hy, fun z hz => hmax hz⟩
  obtain ⟨a, ha⟩ := hcomp.extremePoints_nonempty hne
  have ha' := hexp.isExtreme.extremePoints_subset_extremePoints ha
  have hamem := ha.1
  have hact : ⟪a, x⟫ = gauge K x := by
    have h1 : suppFn (polarBody K) x = gauge K x := by
      rw [hK.polar.suppFn_eq_gauge, hK.polar_polar]
    rw [← h1]
    have hg : IsGreatest ((fun y => ⟪y, x⟫) '' polarBody K) ⟪a, x⟫ := by
      refine ⟨⟨a, hamem.1, rfl⟩, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have := hamem.2 z hz
      simp only [hl, innerSL_apply_apply] at this
      simp only
      rwa [real_inner_comm x z, real_inner_comm x a]
    exact hg.csSup_eq.symm
  rw [hK.gradient_eq_of_active hx hamem.1 hact]
  exact ha'

lemma support_subset_extremePoints (hK : IsSymmBody K)
    (hfin : ((polarBody K).extremePoints ℝ).Finite) :
    (gradMeasure K).support ⊆ (polarBody K).extremePoints ℝ := by
  refine Measure.support_subset_of_isClosed hfin.isClosed ?_
  rw [gradMeasure, mem_ae_map_iff (measurable_gradient _).aemeasurable hfin.measurableSet]
  filter_upwards [ae_cond_of_ae hK.ae_differentiableAt] with x hx
  exact hK.gradient_mem_extremePoints hx

/-- For a polytope `K` the second moment operator of `μ_K` is the matrix `M_K` of the paper. -/
theorem secondMoment_eq_momentMatrix (hK : IsSymmBody K)
    (hfin : ((polarBody K).extremePoints ℝ).Finite) :
    secondMoment (gradMeasure K) = momentMatrix K := by
  have := hK.isProbabilityMeasure_gradMeasure
  have hae : ∀ᵐ a ∂(gradMeasure K), a ∈ (hfin.toFinset : Set E) := by
    rw [hfin.coe_toFinset]
    exact ae_of_forall_support fun a ha => hK.support_subset_extremePoints hfin ha
  have hint : Integrable (fun a : E => (innerSL ℝ a : E →L[ℝ] ℝ).smulRight a) (gradMeasure K) :=
    integrable_of_continuous hK.isCompact_support continuous_rankOne
  unfold secondMoment momentMatrix
  rw [← Measure.restrict_eq_self_of_ae_mem hae, setIntegral_finset _ hint.integrableOn,
    finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [hK.gradMeasure_real_singleton (extremePoints_subset (hfin.mem_toFinset.1 ha))]

/-- If the support of `μ_{K*}` is finite then `K` is its convex hull. -/
theorem eq_convexHull_support (hK : IsSymmBody K)
    (hfin : (gradMeasure (polarBody K)).support.Finite) :
    K = convexHull ℝ (gradMeasure (polarBody K)).support := by
  set W := (gradMeasure (polarBody K)).support with hW
  have hclosed : IsClosed (convexHull ℝ W) := hfin.isClosed_convexHull ℝ
  have hprob := hK.polar.isProbabilityMeasure_gradMeasure
  have hne : W.Nonempty := Measure.nonempty_support (IsProbabilityMeasure.ne_zero _)
  have hmem : ∀ {y : E}, y ∈ polarBody K ↔ ∀ w ∈ W, ⟪w, y⟫ ≤ 1 :=
    fun {y} => hK.polar.mem_iff_forall_support
  have hzero : (0 : E) ∈ convexHull ℝ W := by
    by_contra h0
    obtain ⟨f, u, hf1, hf2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ W) hclosed h0
    rw [map_zero] at hf2
    set y := (InnerProductSpace.toDual ℝ E).symm f with hy
    have hfy : ∀ z, f z = ⟪y, z⟫ := fun z => by rw [hy, InnerProductSpace.toDual_symm_apply]
    have hneg : ∀ w ∈ W, ⟪w, y⟫ < 0 := fun w hw => by
      rw [real_inner_comm, ← hfy]; exact (hf1 w (subset_convexHull ℝ _ hw)).trans hf2
    obtain ⟨w₀, hw₀⟩ := hne
    have hy0 : y ≠ 0 := by
      intro h; have := hneg w₀ hw₀; rw [h, inner_zero_right] at this; exact lt_irrefl _ this
    have hyn := norm_pos_iff.2 hy0
    obtain ⟨R, hR, hbd⟩ := hK.polar.exists_bound
    have h1 : ((R + 1) / ‖y‖) • y ∈ polarBody K := by
      rw [hmem]
      intro w hw
      rw [real_inner_smul_right]
      have : (R + 1) / ‖y‖ * ⟪w, y⟫ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (hneg w hw).le
      linarith
    have := hbd _ h1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_cancel₀ _ hyn.ne'] at this
    linarith
  apply Subset.antisymm
  · intro x hx
    by_contra hcon
    obtain ⟨f, u, hf1, hf2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ W) hclosed hcon
    set y := (InnerProductSpace.toDual ℝ E).symm f with hy
    have hfy : ∀ z, f z = ⟪y, z⟫ := fun z => by rw [hy, InnerProductSpace.toDual_symm_apply]
    have hu : 0 < u := by simpa using hf1 0 hzero
    have h1 : u⁻¹ • y ∈ polarBody K := by
      rw [hmem]
      intro w hw
      rw [real_inner_smul_right, inv_mul_le_iff₀ hu, mul_one, real_inner_comm, ← hfy]
      exact (hf1 w (subset_convexHull ℝ _ hw)).le
    have h2 := h1 x hx
    rw [real_inner_smul_right, inv_mul_le_iff₀ hu, mul_one, real_inner_comm, ← hfy] at h2
    linarith
  · refine convexHull_min ?_ hK.convex
    have := hK.polar.support_subset_polar
    rwa [hK.polar_polar] at this

/-- The vertices of a symmetric convex body span the space. -/
lemma span_extremePoints (hK : IsSymmBody K) : Submodule.span ℝ (K.extremePoints ℝ) = ⊤ := by
  set V := Submodule.span ℝ (K.extremePoints ℝ) with hV
  have hsub : K ⊆ V := by
    rw [← closure_convexHull_extremePoints hK.isCompact hK.convex]
    refine closure_minimal ?_ V.isClosed_of_finiteDimensional
    exact convexHull_min Submodule.subset_span V.convex
  rw [eq_top_iff]
  intro x _
  rcases eq_or_ne x 0 with rfl | h0
  · exact V.zero_mem
  have hg := hK.gauge_pos h0
  have := V.smul_mem (gauge K x) (hsub (hK.inv_gauge_smul_mem h0))
  rwa [smul_smul, mul_inv_cancel₀ hg.ne', one_smul] at this

end IsSymmBody

end JohnLp
