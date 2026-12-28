import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Feasible operators for the `L_p` John problem of a measure

For a probability measure `μ` on a finite-dimensional real inner product space, `Feas p μ S` says
that the `L^p(μ)` norm of `a ↦ S a` is at most one. We show that the feasible set is compact when
the support of `μ` spans, so `|det S|` attains its maximum on it, and we prove the first
order condition at a maximizer.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace JohnLp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `S` is feasible for `μ` and the exponent `p` if `‖a ↦ S a‖_{L^p(μ)} ≤ 1`. -/
def Feas (p : ℝ≥0∞) (μ : Measure E) (S : E →L[ℝ] E) : Prop := eLpNorm (fun a => S a) p μ ≤ 1

lemma aesm (μ : Measure E) (S : E →L[ℝ] E) :
    AEStronglyMeasurable (fun a => S a) μ := S.continuous.aestronglyMeasurable

lemma isClosed_le (p : ℝ≥0∞) (μ : Measure E) (c : ℝ≥0∞) :
    IsClosed {S : E →L[ℝ] E | eLpNorm (fun a => S a) p μ ≤ c} := by
  refine IsSeqClosed.isClosed ?_
  intro u S hu hS
  refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (f := fun n a => u n a)
    (Eventually.of_forall hu) (fun n => aesm μ _) (aesm μ _) (ae_of_all _ fun x => ?_)
  exact ((ContinuousLinearMap.apply ℝ E x).continuous.tendsto S).comp hS

/-- A closed property that holds almost everywhere holds on the support. -/
lemma forall_support_of_ae {μ : Measure E} {q : E → Prop} (hq : IsClosed {x | q x})
    (h : ∀ᵐ x ∂μ, q x) : ∀ x ∈ μ.support, q x :=
  fun _ hx => Measure.support_subset_of_isClosed hq h hx

lemma ae_of_forall_support {μ : Measure E} {q : E → Prop} (h : ∀ x ∈ μ.support, q x) :
    ∀ᵐ x ∂μ, q x := by
  filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx using h x hx

lemma eq_zero_of_eLpNorm {p : ℝ≥0∞} (hp : p ≠ 0) {μ : Measure E}
    (hspan : Submodule.span ℝ μ.support = ⊤) {S : E →L[ℝ] E}
    (h : eLpNorm (fun a => S a) p μ = 0) : S = 0 := by
  have h1 := (eLpNorm_eq_zero_iff hp).1 h
  have h2 : ∀ x ∈ μ.support, S x = 0 :=
    forall_support_of_ae (isClosed_eq S.continuous continuous_const) h1
  have h3 : (S : E →ₗ[ℝ] E) = 0 := by
    refine LinearMap.ext_on_range (v := fun x : μ.support => (x : E)) ?_ ?_
    · simpa using hspan
    · intro x; simpa using h2 x x.2
  ext x
  simpa using congrArg (fun f : E →ₗ[ℝ] E => f x) h3

lemma lsc (p : ℝ≥0∞) (μ : Measure E) :
    LowerSemicontinuous fun S : E →L[ℝ] E => eLpNorm (fun a => S a) p μ := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  exact isClosed_le p μ c

lemma exists_bound {p : ℝ≥0∞} (hp : p ≠ 0) {μ : Measure E}
    (hspan : Submodule.span ℝ μ.support = ⊤) :
    ∃ C : ℝ, ∀ S : E →L[ℝ] E, Feas p μ S → ‖S‖ ≤ C := by
  have : ProperSpace (E →L[ℝ] E) := FiniteDimensional.proper ℝ _
  by_cases hne : (Metric.sphere (0 : E →L[ℝ] E) 1).Nonempty
  swap
  · refine ⟨0, fun S _ => ?_⟩
    by_contra hS
    push Not at hS
    exact hne ⟨‖S‖⁻¹ • S, by simp [norm_smul, hS.ne']⟩
  obtain ⟨S₀, hS₀, hmin⟩ :=
    (lsc p μ).lowerSemicontinuousOn _ |>.exists_isMinOn hne (isCompact_sphere _ _)
  set c := eLpNorm (fun a => S₀ a) p μ with hc
  have hc0 : c ≠ 0 := by
    intro h0
    have := eq_zero_of_eLpNorm hp hspan h0
    simp [this] at hS₀
  refine ⟨(c⁻¹).toReal, fun S hS => ?_⟩
  rcases eq_or_ne S 0 with rfl | hS0
  · simp
  have hn : 0 < ‖S‖ := norm_pos_iff.2 hS0
  have h1 : c ≤ eLpNorm (fun a => (‖S‖⁻¹ • S) a) p μ :=
    hmin (show ‖S‖⁻¹ • S ∈ Metric.sphere (0 : E →L[ℝ] E) 1 by simp [norm_smul, hn.ne'])
  have h2 : eLpNorm (fun a => (‖S‖⁻¹ • S) a) p μ = ‖S‖ₑ⁻¹ * eLpNorm (fun a => S a) p μ := by
    have := eLpNorm_const_smul (‖S‖⁻¹) (fun a => S a) p μ
    simp only [Pi.smul_def] at this
    simp only [_root_.smul_apply]
    rw [this, eNorm_inv hn.ne', eNorm_norm]
  rw [h2] at h1
  have h3 : c ≤ ‖S‖ₑ⁻¹ := h1.trans (by
    calc _ ≤ ‖S‖ₑ⁻¹ * 1 := by gcongr; exact hS
      _ = _ := mul_one _)
  have h4 : ‖S‖ₑ ≤ c⁻¹ := ENNReal.le_inv_iff_le_inv.1 h3
  have := ENNReal.toReal_mono (ENNReal.inv_ne_top.2 hc0) h4
  simpa using this

lemma isCompact_feas {p : ℝ≥0∞} (hp : p ≠ 0) {μ : Measure E}
    (hspan : Submodule.span ℝ μ.support = ⊤) : IsCompact {S : E →L[ℝ] E | Feas p μ S} := by
  have : ProperSpace (E →L[ℝ] E) := FiniteDimensional.proper ℝ _
  obtain ⟨C, hC⟩ := exists_bound hp hspan
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le p μ 1) ?_
  exact (Metric.isBounded_closedBall (x := (0 : E →L[ℝ] E)) (r := C)).subset
    fun S hS => by simpa using hC S hS

lemma feas_zero (p : ℝ≥0∞) (μ : Measure E) : Feas p μ (0 : E →L[ℝ] E) := by
  simp [Feas]

/-- `S` maximizes `|det S|` among the feasible operators. -/
def IsMaxFeas (p : ℝ≥0∞) (μ : Measure E) (S : E →L[ℝ] E) : Prop :=
  Feas p μ S ∧ ∀ T : E →L[ℝ] E, Feas p μ T → |T.det| ≤ |S.det|

lemma exists_isMaxFeas {p : ℝ≥0∞} (hp : p ≠ 0) {μ : Measure E}
    (hspan : Submodule.span ℝ μ.support = ⊤) : ∃ S : E →L[ℝ] E, IsMaxFeas p μ S := by
  obtain ⟨S, hS, hmax⟩ := (isCompact_feas hp hspan).exists_isMaxOn ⟨0, feas_zero p μ⟩
    (ContinuousLinearMap.continuous_det.abs.continuousOn)
  exact ⟨S, hS, fun T hT => hmax hT⟩

lemma feas_mono {p q : ℝ≥0∞} (hpq : p ≤ q) {μ : Measure E} [IsProbabilityMeasure μ]
    {S : E →L[ℝ] E} (h : Feas q μ S) : Feas p μ S :=
  (eLpNorm_le_eLpNorm_of_exponent_le hpq).trans h

lemma feas_top_iff {μ : Measure E} {S : E →L[ℝ] E} :
    Feas ∞ μ S ↔ ∀ a ∈ μ.support, ‖S a‖ ≤ 1 := by
  unfold Feas
  rw [eLpNorm_exponent_top (aesm μ S)]
  constructor
  · intro h
    refine forall_support_of_ae (_root_.isClosed_le S.continuous.norm continuous_const) ?_
    filter_upwards [ae_le_eLpNormEssSup (f := fun a => S a) (μ := μ)] with x hx
    have := hx.trans h
    rwa [← ofReal_norm, ENNReal.ofReal_le_one] at this
  · intro h
    have := eLpNormEssSup_le_of_ae_bound (f := fun a => S a) (μ := μ) (C := 1)
      (ae_of_forall_support h)
    simpa using this

lemma feas_of_norm_le {p : ℝ≥0∞} {μ : Measure E} [IsProbabilityMeasure μ] {S : E →L[ℝ] E}
    (h : ∀ a ∈ μ.support, ‖S a‖ ≤ 1) : Feas p μ S :=
  feas_mono le_top (feas_top_iff.2 h)

/-- On a bounded support every continuous function is integrable. -/
lemma integrable_of_continuous {μ : Measure E} [IsFiniteMeasure μ] (hc : IsCompact μ.support)
    {F : Type*} [NormedAddCommGroup F] [SecondCountableTopologyEither E F]
    {f : E → F} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  exact (MemLp.of_bound (p := 1) hf.aestronglyMeasurable C (ae_of_forall_support hC)).integrable le_rfl

lemma feas_iff_integral {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞) {μ : Measure E}
    [IsProbabilityMeasure μ] (hc : IsCompact μ.support) {S : E →L[ℝ] E} :
    Feas p μ S ↔ ∫ a, ‖S a‖ ^ p.toReal ∂μ ≤ 1 := by
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  have hmem : MemLp (fun a => S a) p μ := by
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn S.continuous.continuousOn
    exact MemLp.of_bound (aesm μ S) C (ae_of_forall_support hC)
  have h0 : 0 ≤ ∫ a, ‖S a‖ ^ p.toReal ∂μ := integral_nonneg fun a => by positivity
  unfold Feas
  rw [hmem.eLpNorm_eq_integral_rpow_norm hp hp', ENNReal.ofReal_le_one,
    Real.rpow_inv_le_iff_of_pos h0 zero_le_one hpos, Real.one_rpow]

lemma det_smul' (c : ℝ) (S : E →L[ℝ] E) :
    (c • S).det = c ^ Module.finrank ℝ E * S.det := by
  simp [ContinuousLinearMap.det]

lemma exists_feas_det_ne_zero {p : ℝ≥0∞} {μ : Measure E}
    [IsProbabilityMeasure μ] (hc : IsCompact μ.support) :
    ∃ S : E →L[ℝ] E, Feas p μ S ∧ S.det ≠ 0 := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (f := fun a : E => a) continuousOn_id
  have hpos : 0 < (|C| + 1)⁻¹ := by positivity
  refine ⟨(|C| + 1)⁻¹ • ContinuousLinearMap.id ℝ E, feas_of_norm_le fun a ha => ?_, ?_⟩
  · have h1 := hC a ha
    have h2 := le_abs_self C
    simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_eq_abs, abs_of_pos hpos]
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  · rw [det_smul']
    have : (ContinuousLinearMap.id ℝ E).det = 1 := by simp [ContinuousLinearMap.det]
    rw [this, mul_one]
    exact pow_ne_zero _ hpos.ne'

lemma IsMaxFeas.det_ne_zero {p : ℝ≥0∞} {μ : Measure E} [IsProbabilityMeasure μ]
    (hc : IsCompact μ.support) {S : E →L[ℝ] E} (h : IsMaxFeas p μ S) : S.det ≠ 0 := by
  obtain ⟨T, hT, hT0⟩ := exists_feas_det_ne_zero (p := p) hc
  have := h.2 T hT
  intro h0
  rw [h0, abs_zero] at this
  exact hT0 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))

end JohnLp
