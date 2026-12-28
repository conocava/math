import JohnTheorem
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Linear maps

The behaviour of polar bodies, of the measure `μ_K` and of the second moments under invertible
linear maps `T`, between possibly different spaces.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology Module
open scoped ENNReal NNReal RealInnerProductSpace Gradient ProbabilityTheory

namespace JohnLp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Set E}

/-- The adjoint of a linear equivalence as an operator. -/
local notation "adj" T => ContinuousLinearMap.adjoint (T : E →L[ℝ] F)

lemma inner_adj (T : E ≃L[ℝ] F) (a : F) (x : E) : ⟪(adj T) a, x⟫ = ⟪a, T x⟫ := by
  rw [ContinuousLinearMap.adjoint_inner_left]; rfl

lemma IsSymmBody.image (hK : IsSymmBody K) (T : E ≃L[ℝ] F) : IsSymmBody (T '' K) where
  convex := hK.convex.linear_image (T : E →ₗ[ℝ] F)
  isCompact := hK.isCompact.image T.continuous
  nonempty_interior := by
    have : T '' interior K ⊆ interior (T '' K) :=
      (T.toHomeomorph.isOpenMap _ isOpen_interior).subset_interior_iff.2
        (image_mono interior_subset)
    exact (hK.nonempty_interior.image T).mono this
  neg_mem := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, hK.neg_mem x hx, by simp⟩

lemma mem_polar_image {T : E ≃L[ℝ] F} {a : F} :
    a ∈ polarBody (T '' K) ↔ (adj T) a ∈ polarBody K := by
  simp only [polarBody, mem_ofPred_eq, forall_mem_image]
  refine forall₂_congr fun x _ => ?_
  rw [real_inner_comm ((adj T) a) x, inner_adj, real_inner_comm]

lemma gauge_image (T : E ≃L[ℝ] F) (x : E) :
    gauge (T '' K) (T x) = gauge K x := by
  have h : ∀ r : ℝ, r⁻¹ • T x ∈ T '' K ↔ r⁻¹ • x ∈ K := fun r => by
    rw [← map_smul]; exact T.injective.mem_set_image
  rw [gauge_def', gauge_def']
  simp only [h]

lemma gradient_image (T : E ≃L[ℝ] F) {x : E}
    (hx : DifferentiableAt ℝ (gauge (T '' K)) (T x)) :
    ∇ (gauge K) x = (adj T) (∇ (gauge (T '' K)) (T x)) := by
  have h1 := hx.hasGradientAt.hasFDerivAt.comp x (T : E →L[ℝ] F).hasFDerivAt
  have h2 : gauge (T '' K) ∘ T = gauge K := funext fun y => gauge_image T y
  rw [h2] at h1
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h1 using 1
  ext y
  simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply]
  exact inner_adj T _ y

/-- The inverse of the adjoint, `T^(-T)`. -/
noncomputable def dualEquiv (T : E ≃L[ℝ] F) : E ≃L[ℝ] F :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (ContinuousLinearMap.adjoint (T.symm : F →L[ℝ] E)) (adj T)
    (by
      ext x
      refine ext_inner_right ℝ fun y => ?_
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left, inner_adj]
      simp)
    (by
      ext x
      refine ext_inner_right ℝ fun y => ?_
      rw [ContinuousLinearMap.comp_apply, inner_adj, ContinuousLinearMap.adjoint_inner_left]
      simp)

lemma inner_dualEquiv (T : E ≃L[ℝ] F) (x y : E) : ⟪dualEquiv T x, T y⟫ = ⟪x, y⟫ := by
  change ⟪ContinuousLinearMap.adjoint (T.symm : F →L[ℝ] E) x, T y⟫ = _
  rw [ContinuousLinearMap.adjoint_inner_left]; simp

lemma adj_dualEquiv (T : E ≃L[ℝ] F) (x : E) : (adj T) (dualEquiv T x) = x :=
  (dualEquiv T).symm_apply_apply x

/-- `(TK)* = T^(-T) K*`. -/
lemma polar_image (T : E ≃L[ℝ] F) : polarBody (T '' K) = dualEquiv T '' polarBody K := by
  ext a
  rw [mem_polar_image]
  constructor
  · exact fun h => ⟨_, h, (dualEquiv T).apply_symm_apply a⟩
  · rintro ⟨x, hx, rfl⟩; rwa [adj_dualEquiv]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

lemma cond_map (hK : IsSymmBody K) (T : E ≃L[ℝ] F) :
    (ProbabilityTheory.cond (volume : Measure E) K).map T =
      ProbabilityTheory.cond (volume : Measure F) (T '' K) := by
  have hT : Measurable T := T.continuous.measurable
  have hhaar : (Measure.map T (volume : Measure E)).IsAddHaarMeasure :=
    T.isAddHaarMeasure_map volume
  set c := (Measure.map T (volume : Measure E)).addHaarScalarFactor (volume : Measure F) with hc
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by
    have := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
      (Measure.map T (volume : Measure E)) (volume : Measure F)
    exact_mod_cast this.ne'
  have heq : Measure.map T (volume : Measure E) = c • (volume : Measure F) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  have key : ∀ s : Set F, MeasurableSet s →
      (volume : Measure E) (K ∩ T ⁻¹' s) = c * volume (T '' K ∩ s) := by
    intro s hs
    have h1 : K ∩ T ⁻¹' s = T ⁻¹' (T '' K ∩ s) := by
      rw [preimage_inter, preimage_image_eq _ T.injective]
    rw [h1, ← Measure.map_apply hT ((hK.image T).measurableSet.inter hs), heq]
    rfl
  ext s hs
  have h0 := key univ MeasurableSet.univ
  rw [preimage_univ, inter_univ, inter_univ] at h0
  rw [Measure.map_apply hT hs, ProbabilityTheory.cond_apply hK.measurableSet,
    ProbabilityTheory.cond_apply (hK.image T).measurableSet, key s hs, h0,
    ENNReal.mul_inv (Or.inl hc0) (Or.inl ENNReal.coe_ne_top)]
  calc (c : ℝ≥0∞)⁻¹ * (volume (T '' K))⁻¹ * (c * volume (T '' K ∩ s))
      = ((c : ℝ≥0∞)⁻¹ * c) * ((volume (T '' K))⁻¹ * volume (T '' K ∩ s)) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hc0 ENNReal.coe_ne_top, one_mul]

/-- `μ_K` is the image of `μ_{TK}` under the adjoint of `T`. -/
theorem gradMeasure_image (hK : IsSymmBody K) (T : E ≃L[ℝ] F) :
    gradMeasure K = (gradMeasure (T '' K)).map (adj T) := by
  have hT : Measurable T := T.continuous.measurable
  have hadj : Measurable (adj T) := (adj T).continuous.measurable
  have hae : ∀ᵐ x ∂(ProbabilityTheory.cond (volume : Measure E) K),
      DifferentiableAt ℝ (gauge (T '' K)) (T x) := by
    have h1 := IsSymmBody.ae_cond_of_ae (K := T '' K) (hK.image T).ae_differentiableAt
    rw [← cond_map hK T] at h1
    exact ae_of_ae_map hT.aemeasurable h1
  rw [gradMeasure, gradMeasure, ← cond_map hK T,
    Measure.map_map (measurable_gradient _) hT,
    Measure.map_map hadj ((measurable_gradient _).comp hT)]
  refine Measure.map_congr ?_
  filter_upwards [hae] with x hx
  exact gradient_image T hx

/-- `M_K = Tᵀ M_{TK} T` as a quadratic form. -/
theorem inner_secondMoment_image (hK : IsSymmBody K) (T : E ≃L[ℝ] F) (x y : E) :
    ⟪y, secondMoment (gradMeasure K) x⟫ =
      ⟪T y, secondMoment (gradMeasure (T '' K)) (T x)⟫ := by
  have := hK.isProbabilityMeasure_gradMeasure
  have := (hK.image T).isProbabilityMeasure_gradMeasure
  rw [inner_secondMoment hK.isCompact_support, inner_secondMoment (hK.image T).isCompact_support]
  have h : ∫ a, ⟪a, x⟫ * ⟪a, y⟫ ∂(gradMeasure K) =
      ∫ a, ⟪a, x⟫ * ⟪a, y⟫ ∂((gradMeasure (T '' K)).map (adj T)) := by rw [← gradMeasure_image hK T]
  rw [h, integral_map (adj T).continuous.measurable.aemeasurable
    (by fun_prop : Continuous fun a : E => ⟪a, x⟫ * ⟪a, y⟫).aestronglyMeasurable]
  simp only [inner_adj]

end JohnLp
