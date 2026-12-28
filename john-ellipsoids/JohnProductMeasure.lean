import JohnProduct
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The measures `μ_K` for products and their polars

For `K = K₁ × K₂` with `n = n₁ + n₂` we show
`μ_K = (n₁/n) (μ_{K₁} on the first factor) + (n₂/n) (μ_{K₂} on the second factor)` and
`μ_{K*} = μ_{K₁*} ⊗ μ_{K₂*}`.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology Module WithLp
open scoped ENNReal NNReal RealInnerProductSpace Gradient ProbabilityTheory Pointwise

namespace JohnLp

variable {E₁ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂]
  {K₁ : Set E₁} {K₂ : Set E₂}

lemma measurable_mk : Measurable fun z : E₁ × E₂ => toLp 2 z := continuous_mk.measurable

lemma measurable_ofLp' : Measurable fun z : WithLp 2 (E₁ × E₂) => ofLp z :=
  (prod_continuous_ofLp 2 E₁ E₂).measurable

/-- The uniform distribution on a set of the Euclidean product, in terms of the product measure. -/
lemma cond_toLp {D : Set (E₁ × E₂)} (hD : MeasurableSet D) :
    ProbabilityTheory.cond (volume : Measure (WithLp 2 (E₁ × E₂))) (ofLp ⁻¹' D) =
      (ProbabilityTheory.cond ((volume : Measure E₁).prod (volume : Measure E₂)) D).map
        (fun z => toLp 2 z) := by
  have hmp : MeasurePreserving (fun z : E₁ × E₂ => toLp 2 z) := WithLp.volume_preserving_toLp E₁ E₂
  have hv : ∀ s : Set (WithLp 2 (E₁ × E₂)), MeasurableSet s → volume s =
      ((volume : Measure E₁).prod (volume : Measure E₂)) ((fun z => toLp 2 z) ⁻¹' s) :=
    fun s hs => (hmp.measure_preimage hs.nullMeasurableSet).symm
  have hD' : MeasurableSet (ofLp ⁻¹' D : Set (WithLp 2 (E₁ × E₂))) := measurable_ofLp' hD
  ext s hs
  rw [Measure.map_apply measurable_mk hs, ProbabilityTheory.cond_apply hD',
    ProbabilityTheory.cond_apply hD, hv _ hD', hv _ (hD'.inter hs)]
  rfl

lemma cond_prod (h₁ : IsSymmBody K₁) (h₂ : IsSymmBody K₂) :
    ProbabilityTheory.cond ((volume : Measure E₁).prod (volume : Measure E₂)) (K₁ ×ˢ K₂) =
      (ProbabilityTheory.cond (volume : Measure E₁) K₁).prod
        (ProbabilityTheory.cond (volume : Measure E₂) K₂) := by
  have := h₁.isProbabilityMeasure_cond
  have := h₂.isProbabilityMeasure_cond
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [ProbabilityTheory.cond_apply (h₁.measurableSet.prod h₂.measurableSet),
    ProbabilityTheory.cond_apply h₁.measurableSet, ProbabilityTheory.cond_apply h₂.measurableSet,
    prod_inter_prod, Measure.prod_prod, Measure.prod_prod,
    ENNReal.mul_inv (Or.inl h₁.volume_ne_zero) (Or.inl h₁.volume_ne_top)]
  ring

/-- The uniform distribution on `K₁ × K₂` is the product of the uniform distributions. -/
lemma cond_prodBody (h₁ : IsSymmBody K₁) (h₂ : IsSymmBody K₂) :
    ProbabilityTheory.cond (volume : Measure (WithLp 2 (E₁ × E₂))) (prodBody K₁ K₂) =
      ((ProbabilityTheory.cond (volume : Measure E₁) K₁).prod
        (ProbabilityTheory.cond (volume : Measure E₂) K₂)).map (fun z => toLp 2 z) := by
  rw [← cond_prod h₁ h₂, ← cond_toLp (h₁.measurableSet.prod h₂.measurableSet)]
  rfl

lemma isCone_gradient_preimage {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (K : Set E) (s : Set E) (t : ℝ) (ht : 0 < t) (x : E) :
    t • x ∈ ∇ (gauge K) ⁻¹' s ↔ x ∈ ∇ (gauge K) ⁻¹' s := by
  rw [mem_preimage, mem_preimage, gradient_gauge_smul x ht]

/-- Transfer of almost everywhere statements from the factors. -/
lemma ae_diff_prod (h₁ : IsSymmBody K₁) (h₂ : IsSymmBody K₂) :
    ∀ᵐ z ∂((ProbabilityTheory.cond (volume : Measure E₁) K₁).prod
        (ProbabilityTheory.cond (volume : Measure E₂) K₂)),
      DifferentiableAt ℝ (gauge K₁) z.1 ∧ DifferentiableAt ℝ (gauge K₂) z.2 := by
  have := h₁.isProbabilityMeasure_cond
  have := h₂.isProbabilityMeasure_cond
  have e₁ := (Measure.quasiMeasurePreserving_fst
    (μ := ProbabilityTheory.cond (volume : Measure E₁) K₁)
    (ν := ProbabilityTheory.cond (volume : Measure E₂) K₂)).ae
      (IsSymmBody.ae_cond_of_ae h₁.ae_differentiableAt)
  have e₂ := (Measure.quasiMeasurePreserving_snd
    (μ := ProbabilityTheory.cond (volume : Measure E₁) K₁)
    (ν := ProbabilityTheory.cond (volume : Measure E₂) K₂)).ae
      (IsSymmBody.ae_cond_of_ae h₂.ae_differentiableAt)
  exact e₁.and e₂

variable [Nontrivial E₁] [Nontrivial E₂]

/-- `P(∇g₁(x₁) ∈ s, g₂(x₂) ≤ g₁(x₁)) = μ_{K₁}(s) n₁ / (n₁ + n₂)`. -/
lemma prod_gauge_le (h₁ : IsSymmBody K₁) (h₂ : IsSymmBody K₂) {s : Set E₁}
    (hs : MeasurableSet s) :
    ((ProbabilityTheory.cond (volume : Measure E₁) K₁).prod
        (ProbabilityTheory.cond (volume : Measure E₂) K₂))
      {z | ∇ (gauge K₁) z.1 ∈ s ∧ gauge K₂ z.2 ≤ gauge K₁ z.1} =
    ENNReal.ofReal ((finrank ℝ E₁ : ℝ) / (finrank ℝ E₁ + finrank ℝ E₂)) * gradMeasure K₁ s := by
  have := h₁.isProbabilityMeasure_cond
  have := h₂.isProbabilityMeasure_cond
  have hn : finrank ℝ E₁ ≠ 0 := (finrank_pos (R := ℝ) (M := E₁)).ne'
  have hC : MeasurableSet (∇ (gauge K₁) ⁻¹' s) := measurable_gradient _ hs
  have hmeas : MeasurableSet
      {z : E₁ × E₂ | ∇ (gauge K₁) z.1 ∈ s ∧ gauge K₂ z.2 ≤ gauge K₁ z.1} :=
    (measurable_fst hC).inter (measurableSet_le
      (h₂.continuous_gauge.measurable.comp measurable_snd)
      (h₁.continuous_gauge.measurable.comp measurable_fst))
  rw [Measure.prod_apply hmeas]
  have h3 : ∀ x : E₁, (ProbabilityTheory.cond (volume : Measure E₂) K₂)
      (Prod.mk x ⁻¹' {z : E₁ × E₂ | ∇ (gauge K₁) z.1 ∈ s ∧ gauge K₂ z.2 ≤ gauge K₁ z.1}) =
      (∇ (gauge K₁) ⁻¹' s).indicator (fun x => radial (finrank ℝ E₂) (gauge K₁ x)) x := by
    intro x
    by_cases hx : ∇ (gauge K₁) x ∈ s
    · rw [indicator_of_mem (show x ∈ ∇ (gauge K₁) ⁻¹' s from hx)]
      have h4 := cond_cone_inter h₂ (C := univ) (by simp) (gauge K₁ x)
      rw [measure_univ, one_mul, univ_inter] at h4
      rw [← h4]
      congr 1
      ext y
      simp [hx]
    · rw [indicator_of_notMem (show x ∉ ∇ (gauge K₁) ⁻¹' s from hx)]
      have : Prod.mk x ⁻¹' {z : E₁ × E₂ | ∇ (gauge K₁) z.1 ∈ s ∧ gauge K₂ z.2 ≤ gauge K₁ z.1}
          = ∅ := by
        ext y; simp [hx]
      rw [this, measure_empty]
  simp only [h3]
  rw [lintegral_indicator hC, lintegral_cone h₁ (isCone_gradient_preimage K₁ s)
    (measurable_radial _), lintegral_radial hn, gradMeasure,
    Measure.map_apply (measurable_gradient _) hs, mul_comm]

/-- The measure `μ_K` of a product `K = K₁ × K₂`. -/
theorem gradMeasure_prodBody (h₁ : IsSymmBody K₁) (h₂ : IsSymmBody K₂) :
    gradMeasure (prodBody K₁ K₂) =
      ENNReal.ofReal ((finrank ℝ E₁ : ℝ) / (finrank ℝ E₁ + finrank ℝ E₂)) •
        (gradMeasure K₁).map (fun a => toLp 2 (a, (0 : E₂))) +
      ENNReal.ofReal ((finrank ℝ E₂ : ℝ) / (finrank ℝ E₂ + finrank ℝ E₁)) •
        (gradMeasure K₂).map (fun a => toLp 2 ((0 : E₁), a)) := by
  have hP₁ := h₁.isProbabilityMeasure_cond
  have hP₂ := h₂.isProbabilityMeasure_cond
  have hG₁ := h₁.isProbabilityMeasure_gradMeasure
  have hG₂ := h₂.isProbabilityMeasure_gradMeasure
  have h12 := isSymmBody_prod h₁ h₂
  have hG := h12.isProbabilityMeasure_gradMeasure
  have hm₁ : Measurable fun a : E₁ => toLp 2 (a, (0 : E₂)) :=
    measurable_mk.comp (measurable_id.prodMk measurable_const)
  have hm₂ : Measurable fun a : E₂ => toLp 2 ((0 : E₁), a) :=
    measurable_mk.comp (measurable_const.prodMk measurable_id)
  have hn₁ : (0 : ℝ) < finrank ℝ E₁ := by exact_mod_cast finrank_pos
  have hn₂ : (0 : ℝ) < finrank ℝ E₂ := by exact_mod_cast finrank_pos
  refine Measure.eq_of_le_of_measure_univ_eq ?_ ?_
  · refine Measure.le_iff.2 fun s hs => ?_
    rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.map_apply hm₁ hs, Measure.map_apply hm₂ hs, gradMeasure,
      Measure.map_apply (measurable_gradient _) hs, cond_prodBody h₁ h₂,
      Measure.map_apply measurable_mk (measurable_gradient _ hs),
      ← prod_gauge_le h₁ h₂ (hm₁ hs), ← prod_gauge_le h₂ h₁ (hm₂ hs)]
    have hswap : ((ProbabilityTheory.cond (volume : Measure E₂) K₂).prod
          (ProbabilityTheory.cond (volume : Measure E₁) K₁))
        {z | ∇ (gauge K₂) z.1 ∈ (fun a => toLp 2 ((0 : E₁), a)) ⁻¹' s ∧
          gauge K₁ z.2 ≤ gauge K₂ z.1} =
        ((ProbabilityTheory.cond (volume : Measure E₁) K₁).prod
          (ProbabilityTheory.cond (volume : Measure E₂) K₂))
        {z | ∇ (gauge K₂) z.2 ∈ (fun a => toLp 2 ((0 : E₁), a)) ⁻¹' s ∧
          gauge K₁ z.1 ≤ gauge K₂ z.2} := by
      rw [← Measure.prod_swap, Measure.map_apply measurable_swap]
      · rfl
      · exact (measurable_fst (measurable_gradient _ (hm₂ hs))).inter (measurableSet_le
          (h₁.continuous_gauge.measurable.comp measurable_snd)
          (h₂.continuous_gauge.measurable.comp measurable_fst))
    rw [hswap]
    refine le_trans (measure_mono_ae ?_) (measure_union_le _ _)
    have hd : ∀ᵐ z ∂((ProbabilityTheory.cond (volume : Measure E₁) K₁).prod
        (ProbabilityTheory.cond (volume : Measure E₂) K₂)),
        DifferentiableAt ℝ (gauge (prodBody K₁ K₂)) (toLp 2 z) := by
      have := IsSymmBody.ae_cond_of_ae (K := prodBody K₁ K₂) h12.ae_differentiableAt
      rw [cond_prodBody h₁ h₂] at this
      exact ae_of_ae_map measurable_mk.aemeasurable this
    filter_upwards [hd, ae_diff_prod h₁ h₂] with z hz hz' hzs
    have hzs' : ∇ (gauge (prodBody K₁ K₂)) (toLp 2 z) ∈ s := hzs
    rcases le_total (gauge K₂ z.2) (gauge K₁ z.1) with hle | hle
    · left
      rw [gradient_prodBody_left h₁ h₂ hz hz'.1 hle] at hzs'
      exact ⟨hzs', hle⟩
    · right
      rw [gradient_prodBody_right h₁ h₂ hz hz'.2 hle] at hzs'
      exact ⟨hzs', hle⟩
  · rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.map_apply hm₁ MeasurableSet.univ, Measure.map_apply hm₂ MeasurableSet.univ,
      preimage_univ, preimage_univ, measure_univ, measure_univ, measure_univ, mul_one, mul_one,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have : (finrank ℝ E₁ : ℝ) / (finrank ℝ E₁ + finrank ℝ E₂) +
        (finrank ℝ E₂ : ℝ) / (finrank ℝ E₂ + finrank ℝ E₁) = 1 := by field_simp; ring
    rw [this, ENNReal.ofReal_one]

/-- The measure `μ_{K*}` for a product `K = K₁ × K₂` is the product measure. -/
theorem gradMeasure_polar_prodBody (h₁ : IsSymmBody K₁) (h₂ : IsSymmBody K₂) :
    gradMeasure (polarBody (prodBody K₁ K₂)) =
      ((gradMeasure (polarBody K₁)).prod (gradMeasure (polarBody K₂))).map
        (fun z => toLp 2 z) := by
  have hL₁ := h₁.polar
  have hL₂ := h₂.polar
  have hP₁ := hL₁.isProbabilityMeasure_cond
  have hP₂ := hL₂.isProbabilityMeasure_cond
  have hG₁ := hL₁.isProbabilityMeasure_gradMeasure
  have hG₂ := hL₂.isProbabilityMeasure_gradMeasure
  have h12 := (isSymmBody_prod h₁ h₂).polar
  have hPP := h12.isProbabilityMeasure_cond
  set Q₁ := ProbabilityTheory.cond (volume : Measure E₁) (polarBody K₁) with hQ₁
  set Q₂ := ProbabilityTheory.cond (volume : Measure E₂) (polarBody K₂) with hQ₂
  set D : Set (E₁ × E₂) := {z | gauge (polarBody K₁) z.1 + gauge (polarBody K₂) z.2 ≤ 1} with hD
  have hDm : MeasurableSet D := measurableSet_le
    ((hL₁.continuous_gauge.measurable.comp measurable_fst).add
      (hL₂.continuous_gauge.measurable.comp measurable_snd)) measurable_const
  have hDpre : polarBody (prodBody K₁ K₂) = ofLp ⁻¹' D := by
    ext z
    rw [← h12.gauge_le_one_iff, gauge_polar_prodBody h₁ h₂]; rfl
  have hDsub : D ⊆ polarBody K₁ ×ˢ polarBody K₂ := by
    intro z hz
    have hz' : gauge (polarBody K₁) z.1 + gauge (polarBody K₂) z.2 ≤ 1 := hz
    have g₁ : 0 ≤ gauge (polarBody K₁) z.1 := gauge_nonneg _
    have g₂ : 0 ≤ gauge (polarBody K₂) z.2 := gauge_nonneg _
    exact ⟨hL₁.gauge_le_one_iff.1 (by linarith), hL₂.gauge_le_one_iff.1 (by linarith)⟩
  -- the uniform distribution on the polar
  have hcond : ProbabilityTheory.cond (volume : Measure (WithLp 2 (E₁ × E₂)))
      (polarBody (prodBody K₁ K₂)) = (ProbabilityTheory.cond (Q₁.prod Q₂) D).map
        (fun z => toLp 2 z) := by
    rw [hDpre, cond_toLp hDm, hQ₁, hQ₂, ← cond_prod hL₁ hL₂,
      ProbabilityTheory.cond_cond_eq_cond_inter' (hL₁.measurableSet.prod hL₂.measurableSet) hDm,
      inter_eq_right.2 hDsub]
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top hL₁.volume_ne_top hL₂.volume_ne_top
  have hprobD : IsProbabilityMeasure (ProbabilityTheory.cond (Q₁.prod Q₂) D) := by
    rw [hcond] at hPP
    exact (Measure.isProbabilityMeasure_map_iff measurable_mk.aemeasurable).1 hPP
  have hQD0 : (Q₁.prod Q₂) D ≠ 0 := by
    intro h0
    have h1 := measure_univ (μ := ProbabilityTheory.cond (Q₁.prod Q₂) D)
    rw [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero h0] at h1
    simp at h1
  -- the mass of a product of cones
  set c : ℝ≥0∞ := ∫⁻ t, radial (finrank ℝ E₂) (1 - t) ∂(radialLaw (finrank ℝ E₁)) with hc
  have key : ∀ (s₁ : Set E₁) (s₂ : Set E₂), MeasurableSet s₁ → MeasurableSet s₂ →
      (Q₁.prod Q₂) (D ∩ (∇ (gauge (polarBody K₁)) ⁻¹' s₁) ×ˢ (∇ (gauge (polarBody K₂)) ⁻¹' s₂)) =
        gradMeasure (polarBody K₁) s₁ * gradMeasure (polarBody K₂) s₂ * c := by
    intro s₁ s₂ hs₁ hs₂
    have hC₁ : MeasurableSet (∇ (gauge (polarBody K₁)) ⁻¹' s₁) := measurable_gradient _ hs₁
    have hC₂ : MeasurableSet (∇ (gauge (polarBody K₂)) ⁻¹' s₂) := measurable_gradient _ hs₂
    rw [Measure.prod_apply (hDm.inter (hC₁.prod hC₂))]
    have h3 : ∀ x : E₁, Q₂ (Prod.mk x ⁻¹' (D ∩ (∇ (gauge (polarBody K₁)) ⁻¹' s₁) ×ˢ
        (∇ (gauge (polarBody K₂)) ⁻¹' s₂))) =
        (∇ (gauge (polarBody K₁)) ⁻¹' s₁).indicator (fun x =>
          Q₂ (∇ (gauge (polarBody K₂)) ⁻¹' s₂) *
            radial (finrank ℝ E₂) (1 - gauge (polarBody K₁) x)) x := by
      intro x
      by_cases hx : x ∈ ∇ (gauge (polarBody K₁)) ⁻¹' s₁
      · rw [indicator_of_mem hx, ← cond_cone_inter hL₂ (isCone_gradient_preimage _ s₂)]
        congr 1
        ext y
        have hiff : (x, y) ∈ D ↔ gauge (polarBody K₂) y ≤ 1 - gauge (polarBody K₁) x := by
          rw [hD]
          change gauge (polarBody K₁) x + gauge (polarBody K₂) y ≤ 1 ↔ _
          constructor <;> intro h <;> linarith
        rw [mem_preimage, mem_inter_iff, hiff, mem_prod, mem_inter_iff]
        exact ⟨fun h => ⟨h.2.2, h.1⟩, fun h => ⟨h.2, hx, h.1⟩⟩
      · rw [indicator_of_notMem hx]
        have : Prod.mk x ⁻¹' (D ∩ (∇ (gauge (polarBody K₁)) ⁻¹' s₁) ×ˢ
            (∇ (gauge (polarBody K₂)) ⁻¹' s₂)) = ∅ := by
          ext y
          simp only [mem_preimage, mem_inter_iff, mem_prod, mem_empty_iff_false, iff_false]
          exact fun h => hx h.2.1
        rw [this, measure_empty]
    simp only [h3]
    have hr : Measurable fun t : ℝ => radial (finrank ℝ E₂) (1 - t) :=
      (measurable_radial _).comp (measurable_const.sub measurable_id)
    have hr' : Measurable fun x : E₁ => radial (finrank ℝ E₂) (1 - gauge (polarBody K₁) x) :=
      hr.comp hL₁.continuous_gauge.measurable
    have e := lintegral_cone hL₁ (isCone_gradient_preimage (polarBody K₁) s₁) hr
    beta_reduce at e
    rw [lintegral_indicator hC₁, lintegral_const_mul _ hr', hQ₁, e, ← hc, gradMeasure, gradMeasure,
      Measure.map_apply (measurable_gradient _) hs₁, Measure.map_apply (measurable_gradient _) hs₂]
    ring
  have hcD : (Q₁.prod Q₂) D = c := by
    have := key univ univ MeasurableSet.univ MeasurableSet.univ
    simpa using this
  -- the law of the pair of gradients
  have hpair : (ProbabilityTheory.cond (Q₁.prod Q₂) D).map
      (fun z => (∇ (gauge (polarBody K₁)) z.1, ∇ (gauge (polarBody K₂)) z.2)) =
      (gradMeasure (polarBody K₁)).prod (gradMeasure (polarBody K₂)) := by
    refine (Measure.prod_eq fun s₁ s₂ hs₁ hs₂ => ?_).symm
    have hm : Measurable fun z : E₁ × E₂ =>
        (∇ (gauge (polarBody K₁)) z.1, ∇ (gauge (polarBody K₂)) z.2) :=
      ((measurable_gradient _).comp measurable_fst).prodMk
        ((measurable_gradient _).comp measurable_snd)
    rw [Measure.map_apply hm (hs₁.prod hs₂), ProbabilityTheory.cond_apply hDm]
    have hpre : (fun z : E₁ × E₂ =>
        (∇ (gauge (polarBody K₁)) z.1, ∇ (gauge (polarBody K₂)) z.2)) ⁻¹' (s₁ ×ˢ s₂) =
        (∇ (gauge (polarBody K₁)) ⁻¹' s₁) ×ˢ (∇ (gauge (polarBody K₂)) ⁻¹' s₂) := rfl
    rw [hpre, key s₁ s₂ hs₁ hs₂, hcD, mul_comm _ c, ← mul_assoc,
      ENNReal.inv_mul_cancel (hcD ▸ hQD0) (hcD ▸ measure_ne_top _ _), one_mul]
  have hm : Measurable fun z : E₁ × E₂ =>
      (∇ (gauge (polarBody K₁)) z.1, ∇ (gauge (polarBody K₂)) z.2) :=
    ((measurable_gradient _).comp measurable_fst).prodMk
      ((measurable_gradient _).comp measurable_snd)
  rw [gradMeasure, hcond, Measure.map_map (measurable_gradient _) measurable_mk, ← hpair,
    Measure.map_map measurable_mk hm]
  refine Measure.map_congr ?_
  have hd : ∀ᵐ z ∂(ProbabilityTheory.cond (Q₁.prod Q₂) D),
      DifferentiableAt ℝ (gauge (polarBody (prodBody K₁ K₂))) (toLp 2 z) := by
    have := IsSymmBody.ae_cond_of_ae (K := polarBody (prodBody K₁ K₂)) h12.ae_differentiableAt
    rw [hcond] at this
    exact ae_of_ae_map measurable_mk.aemeasurable this
  have hd' := ProbabilityTheory.cond_absolutelyContinuous (μ := Q₁.prod Q₂) (s := D)
    |>.ae_le (ae_diff_prod hL₁ hL₂)
  filter_upwards [hd, hd'] with z hz hz'
  exact gradient_polar_prodBody h₁ h₂ hz hz'.1 hz'.2

end JohnLp
