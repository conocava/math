import JohnProductMeasure

/-!
# Proposition 1.3: products and `ℓ₁`-sums of extremal bodies
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology Module WithLp
open scoped ENNReal NNReal RealInnerProductSpace Gradient ProbabilityTheory Pointwise

namespace JohnLp

section general

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K : Set E}

/-- The sign condition on the supports as an almost everywhere statement. -/
lemma forall_support_iff_ae {μ ν : Measure E} :
    (∀ a ∈ μ.support, ∀ w ∈ ν.support, |⟪a, w⟫| = 1) ↔ ∀ᵐ a ∂μ, ∀ᵐ w ∂ν, |⟪a, w⟫| = 1 := by
  constructor
  · intro h
    exact ae_of_forall_support fun a ha => ae_of_forall_support fun w hw => h a ha w hw
  · intro h
    have h1 : ∀ᵐ a ∂μ, ∀ w ∈ ν.support, |⟪a, w⟫| = 1 := by
      filter_upwards [h] with a ha
      exact forall_support_of_ae (q := fun w => |⟪a, w⟫| = 1)
        (isClosed_eq (by fun_prop) continuous_const) ha
    refine forall_support_of_ae (q := fun a => ∀ w ∈ ν.support, |⟪a, w⟫| = 1) ?_ h1
    simp only [ofPred_forall]
    exact isClosed_biInter fun w _ => isClosed_eq (by fun_prop) continuous_const

/-- The measure `μ_K` has mean zero. -/
lemma integral_inner_gradMeasure (hK : IsSymmBody K) (x : E) :
    ∫ a, ⟪a, x⟫ ∂(gradMeasure K) = 0 := by
  let T : E ≃L[ℝ] E := ContinuousLinearEquiv.neg ℝ
  have hT : ∀ y, T y = -y := fun y => rfl
  have himg : T '' K = K := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hK.neg_mem z hz
    · intro hy; exact ⟨-y, hK.neg_mem y hy, by rw [hT, neg_neg]⟩
  have h1 := gradMeasure_image hK T
  rw [himg] at h1
  have h2 : ∫ a, ⟪a, x⟫ ∂(gradMeasure K) = -∫ a, ⟪a, x⟫ ∂(gradMeasure K) := by
    conv_lhs => rw [h1]
    rw [integral_map (ContinuousLinearMap.continuous _).measurable.aemeasurable
      (by fun_prop : Continuous fun a : E => ⟪a, x⟫).aestronglyMeasurable, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    simp only
    rw [inner_adj, hT, inner_neg_right]
  linarith

lemma ext_quadratic {A B : E →L[ℝ] E} (h : ∀ x y, ⟪y, A x⟫ = ⟪y, B x⟫) : A = B := by
  ext x; exact ext_inner_left ℝ fun y => h x y

end general

variable {E₁ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] [Nontrivial E₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] [Nontrivial E₂]
  {K₁ : Set E₁} {K₂ : Set E₂}

lemma continuous_inl : Continuous fun a : E₁ => toLp 2 (a, (0 : E₂)) :=
  continuous_mk.comp (continuous_id.prodMk continuous_const)

lemma continuous_inr : Continuous fun a : E₂ => toLp 2 ((0 : E₁), a) :=
  continuous_mk.comp (continuous_const.prodMk continuous_id)

lemma finrank_prod' :
    (finrank ℝ (WithLp 2 (E₁ × E₂)) : ℝ) = finrank ℝ E₁ + finrank ℝ E₂ := by
  have h := LinearEquiv.finrank_eq (WithLp.linearEquiv 2 ℝ (E₁ × E₂))
  rw [h, finrank_prod]; push_cast; rfl

/-- `n M_{μ_K} = (n₁ M_{μ_{K₁}}) ⊕ (n₂ M_{μ_{K₂}})` for `K = K₁ × K₂`. -/
lemma secondMoment_prodBody (h₁ : IsSymmBody K₁) (h₂ : IsSymmBody K₂)
    (z : WithLp 2 (E₁ × E₂)) :
    (finrank ℝ (WithLp 2 (E₁ × E₂)) : ℝ) • secondMoment (gradMeasure (prodBody K₁ K₂)) z =
      toLp 2 ((finrank ℝ E₁ : ℝ) • secondMoment (gradMeasure K₁) z.fst,
        (finrank ℝ E₂ : ℝ) • secondMoment (gradMeasure K₂) z.snd) := by
  have hG₁ := h₁.isProbabilityMeasure_gradMeasure
  have hG₂ := h₂.isProbabilityMeasure_gradMeasure
  have h12 := isSymmBody_prod h₁ h₂
  have hG := h12.isProbabilityMeasure_gradMeasure
  have hn₁ : (0 : ℝ) < finrank ℝ E₁ := by exact_mod_cast finrank_pos
  have hn₂ : (0 : ℝ) < finrank ℝ E₂ := by exact_mod_cast finrank_pos
  refine ext_inner_left ℝ fun y => ?_
  have hc : Continuous fun a : WithLp 2 (E₁ × E₂) => ⟪a, z⟫ * ⟪a, y⟫ := by fun_prop
  have hi := integrable_of_continuous h12.isCompact_support hc
  have hsum := gradMeasure_prodBody h₁ h₂
  rw [hsum] at hi
  have hi₁ := (integrable_add_measure.1 hi).1
  have hi₂ := (integrable_add_measure.1 hi).2
  have hR : ⟪y, toLp 2 ((finrank ℝ E₁ : ℝ) • secondMoment (gradMeasure K₁) z.fst,
        (finrank ℝ E₂ : ℝ) • secondMoment (gradMeasure K₂) z.snd)⟫ =
      (finrank ℝ E₁ : ℝ) * ⟪y.fst, secondMoment (gradMeasure K₁) z.fst⟫ +
        (finrank ℝ E₂ : ℝ) * ⟪y.snd, secondMoment (gradMeasure K₂) z.snd⟫ := by
    rw [inner_prod, ← real_inner_smul_right, ← real_inner_smul_right]; rfl
  rw [hR, real_inner_smul_right, inner_secondMoment h12.isCompact_support,
    inner_secondMoment h₁.isCompact_support, inner_secondMoment h₂.isCompact_support, hsum,
    integral_add_measure hi₁ hi₂, integral_smul_measure, integral_smul_measure,
    integral_map continuous_inl.measurable.aemeasurable hc.aestronglyMeasurable,
    integral_map continuous_inr.measurable.aemeasurable hc.aestronglyMeasurable,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), finrank_prod']
  have e₁ : ∀ a : E₁, ⟪toLp 2 (a, (0 : E₂)), z⟫ * ⟪toLp 2 (a, (0 : E₂)), y⟫ =
      ⟪a, z.fst⟫ * ⟪a, y.fst⟫ := fun a => by simp
  have e₂ : ∀ a : E₂, ⟪toLp 2 ((0 : E₁), a), z⟫ * ⟪toLp 2 ((0 : E₁), a), y⟫ =
      ⟪a, z.snd⟫ * ⟪a, y.snd⟫ := fun a => by simp
  simp only [e₁, e₂, smul_eq_mul]
  field_simp
  ring

/-- `M_{μ_{K*}} = M_{μ_{K₁*}} ⊕ M_{μ_{K₂*}}` for `K = K₁ × K₂`. -/
lemma secondMoment_polar_prodBody (h₁ : IsSymmBody K₁) (h₂ : IsSymmBody K₂)
    (z : WithLp 2 (E₁ × E₂)) :
    secondMoment (gradMeasure (polarBody (prodBody K₁ K₂))) z =
      toLp 2 (secondMoment (gradMeasure (polarBody K₁)) z.fst,
        secondMoment (gradMeasure (polarBody K₂)) z.snd) := by
  have hL₁ := h₁.polar
  have hL₂ := h₂.polar
  have hG₁ := hL₁.isProbabilityMeasure_gradMeasure
  have hG₂ := hL₂.isProbabilityMeasure_gradMeasure
  have h12 := (isSymmBody_prod h₁ h₂).polar
  have hG := h12.isProbabilityMeasure_gradMeasure
  refine ext_inner_left ℝ fun y => ?_
  have hc : Continuous fun a : WithLp 2 (E₁ × E₂) => ⟪a, z⟫ * ⟪a, y⟫ := by fun_prop
  have hR : ⟪y, toLp 2 (secondMoment (gradMeasure (polarBody K₁)) z.fst,
        secondMoment (gradMeasure (polarBody K₂)) z.snd)⟫ =
      ⟪y.fst, secondMoment (gradMeasure (polarBody K₁)) z.fst⟫ +
        ⟪y.snd, secondMoment (gradMeasure (polarBody K₂)) z.snd⟫ := rfl
  rw [hR, inner_secondMoment h12.isCompact_support, inner_secondMoment hL₁.isCompact_support,
    inner_secondMoment hL₂.isCompact_support, gradMeasure_polar_prodBody h₁ h₂,
    integral_map measurable_mk.aemeasurable hc.aestronglyMeasurable]
  set ν₁ := gradMeasure (polarBody K₁) with hν₁
  set ν₂ := gradMeasure (polarBody K₂) with hν₂
  have i₁ : ∀ f : E₁ → ℝ, Continuous f → Integrable f ν₁ := fun f hf =>
    integrable_of_continuous hL₁.isCompact_support hf
  have i₂ : ∀ f : E₂ → ℝ, Continuous f → Integrable f ν₂ := fun f hf =>
    integrable_of_continuous hL₂.isCompact_support hf
  have e : ∀ w : E₁ × E₂, ⟪toLp 2 w, z⟫ * ⟪toLp 2 w, y⟫ =
      ((⟪w.1, z.fst⟫ * ⟪w.1, y.fst⟫) * 1 + 1 * (⟪w.2, z.snd⟫ * ⟪w.2, y.snd⟫)) +
        (⟪w.1, z.fst⟫ * ⟪w.2, y.snd⟫ + ⟪w.1, y.fst⟫ * ⟪w.2, z.snd⟫) := fun w => by
    have : ∀ u : WithLp 2 (E₁ × E₂), ⟪toLp 2 w, u⟫ = ⟪w.1, u.fst⟫ + ⟪w.2, u.snd⟫ := fun u => rfl
    rw [this, this]; ring
  simp only [e]
  have j₁ : Integrable (fun w : E₁ × E₂ => (⟪w.1, z.fst⟫ * ⟪w.1, y.fst⟫) * 1) (ν₁.prod ν₂) :=
    (i₁ (fun a => ⟪a, z.fst⟫ * ⟪a, y.fst⟫) (by fun_prop)).mul_prod (integrable_const (1 : ℝ))
  have j₂ : Integrable (fun w : E₁ × E₂ => 1 * (⟪w.2, z.snd⟫ * ⟪w.2, y.snd⟫)) (ν₁.prod ν₂) :=
    (integrable_const (1 : ℝ)).mul_prod (i₂ (fun a => ⟪a, z.snd⟫ * ⟪a, y.snd⟫) (by fun_prop))
  have j₃ : Integrable (fun w : E₁ × E₂ => ⟪w.1, z.fst⟫ * ⟪w.2, y.snd⟫) (ν₁.prod ν₂) :=
    (i₁ (fun a => ⟪a, z.fst⟫) (by fun_prop)).mul_prod (i₂ (fun a => ⟪a, y.snd⟫) (by fun_prop))
  have j₄ : Integrable (fun w : E₁ × E₂ => ⟪w.1, y.fst⟫ * ⟪w.2, z.snd⟫) (ν₁.prod ν₂) :=
    (i₁ (fun a => ⟪a, y.fst⟫) (by fun_prop)).mul_prod (i₂ (fun a => ⟪a, z.snd⟫) (by fun_prop))
  have s₁ : Integrable (fun w : E₁ × E₂ => (⟪w.1, z.fst⟫ * ⟪w.1, y.fst⟫) * 1 +
      1 * (⟪w.2, z.snd⟫ * ⟪w.2, y.snd⟫)) (ν₁.prod ν₂) := j₁.add j₂
  have s₂ : Integrable (fun w : E₁ × E₂ => ⟪w.1, z.fst⟫ * ⟪w.2, y.snd⟫ +
      ⟪w.1, y.fst⟫ * ⟪w.2, z.snd⟫) (ν₁.prod ν₂) := j₃.add j₄
  rw [integral_add s₁ s₂, integral_add j₁ j₂, integral_add j₃ j₄,
    integral_prod_mul (fun a : E₁ => ⟪a, z.fst⟫ * ⟪a, y.fst⟫) (fun _ : E₂ => (1 : ℝ)),
    integral_prod_mul (fun _ : E₁ => (1 : ℝ)) (fun a : E₂ => ⟪a, z.snd⟫ * ⟪a, y.snd⟫),
    integral_prod_mul (fun a : E₁ => ⟪a, z.fst⟫) (fun a : E₂ => ⟪a, y.snd⟫),
    integral_prod_mul (fun a : E₁ => ⟪a, y.fst⟫) (fun a : E₂ => ⟪a, z.snd⟫),
    hν₁, hν₂, integral_inner_gradMeasure hL₁, integral_inner_gradMeasure hL₁]
  simp

/-- The sign condition for a product is the sign condition for both factors. -/
lemma sign_prodBody (h₁ : IsSymmBody K₁) (h₂ : IsSymmBody K₂) :
    (∀ a ∈ (gradMeasure (prodBody K₁ K₂)).support,
      ∀ w ∈ (gradMeasure (polarBody (prodBody K₁ K₂))).support, |⟪a, w⟫| = 1) ↔
    (∀ a ∈ (gradMeasure K₁).support, ∀ w ∈ (gradMeasure (polarBody K₁)).support, |⟪a, w⟫| = 1) ∧
    (∀ a ∈ (gradMeasure K₂).support, ∀ w ∈ (gradMeasure (polarBody K₂)).support, |⟪a, w⟫| = 1) := by
  have hG₁ := h₁.polar.isProbabilityMeasure_gradMeasure
  have hG₂ := h₂.polar.isProbabilityMeasure_gradMeasure
  have hn₁ : (0 : ℝ) < finrank ℝ E₁ := by exact_mod_cast finrank_pos
  have hn₂ : (0 : ℝ) < finrank ℝ E₂ := by exact_mod_cast finrank_pos
  have hq₁ : ENNReal.ofReal ((finrank ℝ E₁ : ℝ) / (finrank ℝ E₁ + finrank ℝ E₂)) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hq₂ : ENNReal.ofReal ((finrank ℝ E₂ : ℝ) / (finrank ℝ E₂ + finrank ℝ E₁)) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  -- the inner almost everywhere statement
  have hin₁ : ∀ a : E₁, (∀ᵐ w ∂(gradMeasure (polarBody (prodBody K₁ K₂))),
      |⟪toLp 2 (a, (0 : E₂)), w⟫| = 1) ↔ ∀ᵐ w ∂(gradMeasure (polarBody K₁)), |⟪a, w⟫| = 1 := by
    intro a
    have hS : MeasurableSet {w : E₁ | |⟪a, w⟫| = 1} :=
      (isClosed_eq (by fun_prop) continuous_const).measurableSet
    have hS' : MeasurableSet {w : WithLp 2 (E₁ × E₂) | |⟪toLp 2 (a, (0 : E₂)), w⟫| = 1} :=
      (isClosed_eq (by fun_prop) continuous_const).measurableSet
    rw [gradMeasure_polar_prodBody h₁ h₂, ae_map_iff measurable_mk.aemeasurable hS']
    have e : ∀ w : E₁ × E₂, ⟪toLp 2 (a, (0 : E₂)), toLp 2 w⟫ = ⟪a, w.1⟫ := fun w => by
      simp
    simp only [e]
    have hfst : ((gradMeasure (polarBody K₁)).prod (gradMeasure (polarBody K₂))).map Prod.fst =
        gradMeasure (polarBody K₁) := by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    conv_rhs => rw [← hfst]
    rw [ae_map_iff measurable_fst.aemeasurable hS]
  have hin₂ : ∀ a : E₂, (∀ᵐ w ∂(gradMeasure (polarBody (prodBody K₁ K₂))),
      |⟪toLp 2 ((0 : E₁), a), w⟫| = 1) ↔ ∀ᵐ w ∂(gradMeasure (polarBody K₂)), |⟪a, w⟫| = 1 := by
    intro a
    have hS : MeasurableSet {w : E₂ | |⟪a, w⟫| = 1} :=
      (isClosed_eq (by fun_prop) continuous_const).measurableSet
    have hS' : MeasurableSet {w : WithLp 2 (E₁ × E₂) | |⟪toLp 2 ((0 : E₁), a), w⟫| = 1} :=
      (isClosed_eq (by fun_prop) continuous_const).measurableSet
    rw [gradMeasure_polar_prodBody h₁ h₂, ae_map_iff measurable_mk.aemeasurable hS']
    have e : ∀ w : E₁ × E₂, ⟪toLp 2 ((0 : E₁), a), toLp 2 w⟫ = ⟪a, w.2⟫ := fun w => by
      simp
    simp only [e]
    have hsnd : ((gradMeasure (polarBody K₁)).prod (gradMeasure (polarBody K₂))).map Prod.snd =
        gradMeasure (polarBody K₂) := by
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    conv_rhs => rw [← hsnd]
    rw [ae_map_iff measurable_snd.aemeasurable hS]
  -- a closed description of the outer property
  have hclosed : MeasurableSet {a : WithLp 2 (E₁ × E₂) |
      ∀ᵐ w ∂(gradMeasure (polarBody (prodBody K₁ K₂))), |⟪a, w⟫| = 1} := by
    have : {a : WithLp 2 (E₁ × E₂) | ∀ᵐ w ∂(gradMeasure (polarBody (prodBody K₁ K₂))),
        |⟪a, w⟫| = 1} = ⋂ w ∈ (gradMeasure (polarBody (prodBody K₁ K₂))).support,
          {a | |⟪a, w⟫| = 1} := by
      ext a
      simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun h => forall_support_of_ae (q := fun w => |⟪a, w⟫| = 1)
        (isClosed_eq (by fun_prop) continuous_const) h, fun h => ae_of_forall_support h⟩
    rw [this]
    exact (isClosed_biInter fun w _ =>
      isClosed_eq (by fun_prop) continuous_const).measurableSet
  rw [forall_support_iff_ae, forall_support_iff_ae, forall_support_iff_ae,
    gradMeasure_prodBody h₁ h₂, ae_add_measure_iff, Measure.ae_ennreal_smul_measure_iff hq₁,
    Measure.ae_ennreal_smul_measure_iff hq₂, ae_map_iff continuous_inl.measurable.aemeasurable hclosed,
    ae_map_iff continuous_inr.measurable.aemeasurable hclosed]
  simp only [hin₁, hin₂]

/-- **Proposition 1.3, products.** `K₁ × K₂` is extremal if and only if `K₁` and `K₂` are. -/
theorem isExtremal_prodBody (h₁ : IsSymmBody K₁) (h₂ : IsSymmBody K₂) :
    IsExtremal (prodBody K₁ K₂) ↔ IsExtremal K₁ ∧ IsExtremal K₂ := by
  have h12 := isSymmBody_prod h₁ h₂
  have : Nontrivial (WithLp 2 (E₁ × E₂)) := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E₁)
    exact ⟨toLp 2 (x, 0), 0, fun h => hx (congrArg WithLp.fst h)⟩
  rw [isExtremal_iff_measure h12, isExtremal_iff_measure h₁, isExtremal_iff_measure h₂,
    sign_prodBody h₁ h₂, and_and_and_comm]
  refine and_congr_right fun _ => ?_
  set M₁ := secondMoment (gradMeasure K₁)
  set N₁ := secondMoment (gradMeasure (polarBody K₁))
  set M₂ := secondMoment (gradMeasure K₂)
  set N₂ := secondMoment (gradMeasure (polarBody K₂))
  have key : ∀ z : WithLp 2 (E₁ × E₂), ((finrank ℝ (WithLp 2 (E₁ × E₂)) : ℝ) •
      (secondMoment (gradMeasure (prodBody K₁ K₂)) *
        secondMoment (gradMeasure (polarBody (prodBody K₁ K₂))))) z =
      toLp 2 (((finrank ℝ E₁ : ℝ) • (M₁ * N₁)) z.fst, ((finrank ℝ E₂ : ℝ) • (M₂ * N₂)) z.snd) := by
    intro z
    rw [_root_.smul_apply, mul_apply_eq_comp, secondMoment_polar_prodBody h₁ h₂,
      secondMoment_prodBody h₁ h₂]
    rfl
  constructor
  · intro h
    constructor
    · ext x
      have := key (toLp 2 (x, 0))
      rw [h] at this
      exact (congrArg WithLp.fst this).symm
    · ext x
      have := key (toLp 2 (0, x))
      rw [h] at this
      exact (congrArg WithLp.snd this).symm
  · rintro ⟨e₁, e₂⟩
    ext z : 1
    rw [key z, e₁, e₂]
    rfl

/-- **Proposition 1.3, `ℓ₁`-sums.** The `ℓ₁`-sum of `K₁` and `K₂` is extremal if and only if both
bodies are. -/
theorem isExtremal_sumBody (h₁ : IsSymmBody K₁) (h₂ : IsSymmBody K₂) :
    IsExtremal (sumBody K₁ K₂) ↔ IsExtremal K₁ ∧ IsExtremal K₂ := by
  rw [sumBody_eq h₁ h₂, isExtremal_polar (isSymmBody_prod h₁.polar h₂.polar),
    isExtremal_prodBody h₁.polar h₂.polar, isExtremal_polar h₁, isExtremal_polar h₂]

end JohnLp

#print axioms JohnLp.isExtremal_prodBody
#print axioms JohnLp.isExtremal_sumBody
