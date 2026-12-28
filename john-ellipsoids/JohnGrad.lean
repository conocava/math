import JohnBody
import Mathlib.Probability.ConditionalProbability
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The push-forward of normalized Lebesgue measure on `K` under the gradient of the gauge
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology Module
open scoped ENNReal NNReal RealInnerProductSpace Gradient ProbabilityTheory

namespace JohnLp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma measurable_gradient (f : E → ℝ) : Measurable (∇ f) := by
  have : ∇ f = fun x => (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x) := rfl
  rw [this]
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv ℝ f)

/-- `μ_K`: the image of the normalized Lebesgue measure on `K` under `∇(gauge K)`. -/
noncomputable def gradMeasure (K : Set E) : Measure E :=
  Measure.map (∇ (gauge K)) (ProbabilityTheory.cond volume K)

namespace IsSymmBody

variable {K : Set E}

lemma volume_ne_zero (hK : IsSymmBody K) : volume K ≠ 0 := by
  have := isOpen_interior.measure_pos volume hK.nonempty_interior
  exact (this.trans_le (measure_mono interior_subset)).ne'

lemma volume_ne_top (hK : IsSymmBody K) : volume K ≠ ∞ := hK.isCompact.measure_lt_top.ne

lemma measurableSet (hK : IsSymmBody K) : MeasurableSet K := hK.isClosed.measurableSet

lemma isProbabilityMeasure_cond (hK : IsSymmBody K) :
    IsProbabilityMeasure (ProbabilityTheory.cond (volume : Measure E) K) :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite hK.volume_ne_zero hK.volume_ne_top

lemma isProbabilityMeasure_gradMeasure (hK : IsSymmBody K) :
    IsProbabilityMeasure (gradMeasure K) := by
  have := hK.isProbabilityMeasure_cond
  exact (Measure.isProbabilityMeasure_map_iff (measurable_gradient _).aemeasurable).2 this

lemma ae_cond_of_ae {q : E → Prop} (h : ∀ᵐ x ∂(volume : Measure E), q x) :
    ∀ᵐ x ∂(ProbabilityTheory.cond (volume : Measure E) K), q x :=
  ProbabilityTheory.cond_absolutelyContinuous.ae_le h

lemma support_subset_polar (hK : IsSymmBody K) : (gradMeasure K).support ⊆ polarBody K := by
  refine Measure.support_subset_of_isClosed hK.polar.isClosed ?_
  rw [gradMeasure, mem_ae_map_iff (measurable_gradient _).aemeasurable
    hK.polar.isClosed.measurableSet]
  exact Eventually.of_forall fun x => hK.gradient_mem_polar x

lemma isCompact_support (hK : IsSymmBody K) : IsCompact (gradMeasure K).support :=
  hK.polar.isCompact.of_isClosed_subset Measure.isClosed_support hK.support_subset_polar

lemma ae_gradient_mem_support (K : Set E) :
    ∀ᵐ x ∂(ProbabilityTheory.cond (volume : Measure E) K), ∇ (gauge K) x ∈
      (gradMeasure K).support := by
  have h := Measure.support_mem_ae (μ := gradMeasure K)
  rw [gradMeasure, mem_ae_map_iff (measurable_gradient _).aemeasurable
    (Measure.isClosed_support.measurableSet)] at h
  exact h

/-- A closed property which holds almost everywhere on `K` holds on the interior of `K`. -/
lemma forall_interior_of_ae (hK : IsSymmBody K) {q : E → Prop} (hq : IsClosed {x | q x})
    (h : ∀ᵐ x ∂(ProbabilityTheory.cond (volume : Measure E) K), q x) :
    ∀ x ∈ interior K, q x := by
  intro x hx
  by_contra hcon
  have hopen : IsOpen (interior K ∩ {x | q x}ᶜ) := isOpen_interior.inter hq.isOpen_compl
  have hpos := hopen.measure_pos volume ⟨x, hx, hcon⟩
  have h1 : (ProbabilityTheory.cond (volume : Measure E) K) {x | q x}ᶜ = 0 := h
  rw [ProbabilityTheory.cond_apply hK.measurableSet, mul_eq_zero, ENNReal.inv_eq_zero] at h1
  have h2 := h1.resolve_left hK.volume_ne_top
  have h3 : volume (interior K ∩ {x | q x}ᶜ) ≤ volume (K ∩ {x | q x}ᶜ) :=
    measure_mono (inter_subset_inter_left _ interior_subset)
  rw [h2] at h3
  exact absurd hpos (not_lt.2 h3)

/-- `K` is the intersection of the half-spaces `⟨a, x⟩ ≤ 1` with `a` in the support of `μ_K`. -/
theorem mem_iff_forall_support (hK : IsSymmBody K) {x : E} :
    x ∈ K ↔ ∀ a ∈ (gradMeasure K).support, ⟪a, x⟫ ≤ 1 := by
  constructor
  · intro hx a ha
    have := hK.support_subset_polar ha x hx
    rwa [real_inner_comm]
  intro h
  -- a small multiple of `x` lies in the interior
  have hcont : Continuous fun s : ℝ => s • x := by fun_prop
  have h0 : (0 : E) ∈ interior K := mem_interior_iff_mem_nhds.2 hK.mem_nhds
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), s • x ∈ interior K :=
    hcont.continuousAt.eventually_mem (by simpa using isOpen_interior.mem_nhds h0)
  obtain ⟨s, hsK, hs⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hs0 : (0 : ℝ) < s := hs
  have hae : ∀ᵐ z ∂(ProbabilityTheory.cond (volume : Measure E) K),
      gauge K z ≤ s + gauge K (z - s • x) := by
    filter_upwards [ae_cond_of_ae hK.ae_differentiableAt, ae_gradient_mem_support K] with z hz1 hz2
    rw [← inner_gradient_self hz1]
    have h1 := h _ hz2
    have h2 := hK.inner_gradient_le hz1 (z - s • x)
    rw [inner_sub_right, real_inner_smul_right] at h2
    nlinarith
  have hall : gauge K (s • x) ≤ s + gauge K (s • x - s • x) :=
    hK.forall_interior_of_ae (q := fun z => gauge K z ≤ s + gauge K (z - s • x))
      (_root_.isClosed_le hK.continuous_gauge (continuous_const.add
        (hK.continuous_gauge.comp (continuous_id.sub continuous_const)))) hae (s • x) hsK
  rw [sub_self, gauge_zero, add_zero, gauge_smul hs0.le] at hall
  rw [← hK.gauge_le_one_iff]
  exact le_of_mul_le_mul_left (by linarith) hs0

/-- The bipolar theorem for symmetric convex bodies. -/
theorem polar_polar (hK : IsSymmBody K) : polarBody (polarBody K) = K := by
  ext x
  constructor
  · intro hx
    rw [hK.mem_iff_forall_support]
    exact fun a ha => hx a (hK.support_subset_polar ha)
  · intro hx y hy
    rw [real_inner_comm]; exact hy x hx

lemma span_support (hK : IsSymmBody K) :
    Submodule.span ℝ (gradMeasure K).support = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro x hx
  by_contra hx0
  obtain ⟨R, hR, hbd⟩ := hK.exists_bound
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hmem : ((R + 1) / ‖x‖) • x ∈ K := by
    rw [hK.mem_iff_forall_support]
    intro a ha
    rw [real_inner_smul_right, (Submodule.mem_orthogonal _ _).1 hx a (Submodule.subset_span ha)]
    simp
  have := hbd _ hmem
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_cancel₀ _ hxn.ne'] at this
  linarith

/-- Pairings between the supports of `μ_K` and `μ_{K*}` are at most one in absolute value. -/
lemma abs_inner_support_le (hK : IsSymmBody K) :
    ∀ a ∈ (gradMeasure K).support, ∀ w ∈ (gradMeasure (polarBody K)).support, |⟪a, w⟫| ≤ 1 := by
  intro a ha w hw
  have ha' := hK.support_subset_polar ha
  have hw' : w ∈ K := by
    have := hK.polar.support_subset_polar hw
    rwa [hK.polar_polar] at this
  rw [abs_le, real_inner_comm]
  refine ⟨?_, ha' w hw'⟩
  have := ha' _ (hK.neg_mem w hw')
  rw [inner_neg_left] at this
  linarith

end IsSymmBody

end JohnLp
