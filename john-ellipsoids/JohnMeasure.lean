import JohnCore

/-!
# Equality in the polar inequality for measures
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology Module
open scoped ENNReal NNReal RealInnerProductSpace

namespace JohnLp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A continuous function which is at most one on the support and has integral one equals one on
the support. -/
lemma eq_one_of_integral_eq_one {μ : Measure E} [IsProbabilityMeasure μ]
    (hc : IsCompact μ.support) {f : E → ℝ} (hf : Continuous f) (hle : ∀ a ∈ μ.support, f a ≤ 1)
    (hint : ∫ a, f a ∂μ = 1) : ∀ a ∈ μ.support, f a = 1 := by
  have h1 : ∀ᵐ a ∂μ, 0 ≤ 1 - f a := ae_of_forall_support fun a ha => sub_nonneg.2 (hle a ha)
  have hi := integrable_of_continuous hc hf
  have h2 : ∫ a, (1 - f a) ∂μ = 0 := by
    rw [integral_sub (integrable_const _) hi, hint]; simp
  have h3 := (integral_eq_zero_iff_of_nonneg_ae h1 ((integrable_const _).sub hi)).1 h2
  intro a ha
  have : 1 - f a = 0 :=
    forall_support_of_ae (q := fun a => 1 - f a = 0)
      (isClosed_eq (continuous_const.sub hf) continuous_const) h3 a ha
  linarith

lemma inner_secondMoment_self {μ : Measure E} [IsFiniteMeasure μ] (hc : IsCompact μ.support)
    (x : E) : ⟪x, secondMoment μ x⟫ = ∫ a, ⟪a, x⟫ ^ 2 ∂μ := by
  rw [inner_secondMoment hc]; simp only [sq]

lemma abs_eq_one_of_moment {μ : Measure E} [IsProbabilityMeasure μ] (hc : IsCompact μ.support)
    {x : E} (hle : ∀ a ∈ μ.support, |⟪a, x⟫| ≤ 1) (h : ⟪x, secondMoment μ x⟫ = 1) :
    ∀ a ∈ μ.support, |⟪a, x⟫| = 1 := by
  rw [inner_secondMoment_self hc] at h
  intro a ha
  have := eq_one_of_integral_eq_one hc (f := fun a => ⟪a, x⟫ ^ 2) (by fun_prop) (fun a ha => by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hle a ha)) h a ha
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1
    (by rw [sq_abs]; exact this)

lemma moment_eq_one {μ : Measure E} [IsProbabilityMeasure μ] (hc : IsCompact μ.support)
    {x : E} (h : ∀ a ∈ μ.support, |⟪a, x⟫| = 1) : ⟪x, secondMoment μ x⟫ = 1 := by
  rw [inner_secondMoment_self hc]
  have : ∫ a, ⟪a, x⟫ ^ 2 ∂μ = ∫ _a, (1 : ℝ) ∂μ :=
    integral_congr_ae (ae_of_forall_support fun a ha => by
      simp only
      rw [← sq_abs, h a ha, one_pow])
  rw [this]; simp

lemma adjoint_smul' (c : ℝ) (T : E →L[ℝ] E) :
    ContinuousLinearMap.adjoint (c • T) = c • ContinuousLinearMap.adjoint T := by
  simp

lemma adjoint_mul' (T U : E →L[ℝ] E) : ContinuousLinearMap.adjoint (T * U) =
    ContinuousLinearMap.adjoint U * ContinuousLinearMap.adjoint T :=
  ContinuousLinearMap.adjoint_comp T U

lemma adjoint_one' : ContinuousLinearMap.adjoint (1 : E →L[ℝ] E) = 1 :=
  ContinuousLinearMap.adjoint_id

lemma finrank_smul_cn_sq [Nontrivial E] (T : E →L[ℝ] E) :
    (finrank ℝ E : ℝ) • (cn E • (cn E • T)) = T := by
  have hn : (0 : ℝ) < finrank ℝ E := by exact_mod_cast finrank_pos
  rw [smul_smul, smul_smul, mul_assoc, ← sq, cn_sq, mul_inv_cancel₀ hn.ne', one_smul]

/-- Equality for one finite exponent forces the two conditions. -/
theorem conditions_of_eq [Nontrivial E] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hcμ : IsCompact μ.support) (hcν : IsCompact ν.support)
    (hsμ : Submodule.span ℝ μ.support = ⊤) (hsν : Submodule.span ℝ ν.support = ⊤)
    (h : ∀ a ∈ μ.support, ∀ w ∈ ν.support, |⟪a, w⟫| ≤ 1) {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞)
    (heq : detSup p μ * detSup p ν = (finrank ℝ E : ℝ) ^ (-(finrank ℝ E : ℝ) / 2)) :
    (∀ a ∈ μ.support, ∀ w ∈ ν.support, |⟪a, w⟫| = 1) ∧
      (finrank ℝ E : ℝ) • (secondMoment μ * secondMoment ν) = 1 := by
  obtain ⟨S, R, hRS, hSR, hS, hR⟩ := exists_pair hcμ hsμ h
  set S' := cn E • ContinuousLinearMap.adjoint R with hS'
  obtain ⟨S₁, hS₁⟩ := exists_isMaxFeas hp hsμ
  obtain ⟨S₂, hS₂⟩ := exists_isMaxFeas hp hsν
  have hdet := det_pair hSR
  rw [← hS', ← heq, detSup_eq hS₁, detSup_eq hS₂] at hdet
  have hprod : 0 < |S.det| * |S'.det| := by
    rw [hdet]
    exact mul_pos (abs_pos.2 (hS₁.det_ne_zero hcμ)) (abs_pos.2 (hS₂.det_ne_zero hcν))
  have hSpos : 0 < |S.det| := (pos_of_mul_pos_left hprod (abs_nonneg _))
  have hS'pos : 0 < |S'.det| := (pos_of_mul_pos_right hprod (abs_nonneg _))
  have h12 := (mul_eq_mul_iff_eq_and_eq_of_pos (hS₁.2 _ (feas_of_norm_le hS))
    (hS₂.2 _ (feas_of_norm_le hR)) hSpos (abs_pos.2 (hS₂.det_ne_zero hcν))).1 hdet
  have hmaxS : IsMaxFeas p μ S :=
    ⟨feas_of_norm_le hS, fun T hT => (hS₁.2 T hT).trans_eq h12.1.symm⟩
  have hmaxS' : IsMaxFeas p ν S' :=
    ⟨feas_of_norm_le hR, fun T hT => (hS₂.2 T hT).trans_eq h12.2.symm⟩
  have hone := norm_eq_one_of_max hp hp' hcμ hmaxS hS
  have hone' := norm_eq_one_of_max hp hp' hcν hmaxS' hR
  have F1 := frame_of_isotropic hcμ fun e he => isotropic_of_max hp hp' hcμ hmaxS hone he
  have F2 := frame_of_isotropic hcν fun e he => isotropic_of_max hp hp' hcν hmaxS' hone' he
  have F2' : ContinuousLinearMap.adjoint R * secondMoment ν * R = 1 := by
    rw [hS', adjoint_smul', ContinuousLinearMap.adjoint_adjoint] at F2
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, finrank_smul_cn_sq] at F2
    exact F2
  have hadj : ContinuousLinearMap.adjoint S * ContinuousLinearMap.adjoint R = 1 := by
    rw [← adjoint_mul', hRS, adjoint_one']
  have hν : secondMoment ν = ContinuousLinearMap.adjoint S * S := by
    calc secondMoment ν = (ContinuousLinearMap.adjoint S * ContinuousLinearMap.adjoint R) *
          secondMoment ν * (R * S) := by rw [hadj, hRS, one_mul, mul_one]
      _ = ContinuousLinearMap.adjoint S * (ContinuousLinearMap.adjoint R *
          secondMoment ν * R) * S := by simp only [mul_assoc]
      _ = _ := by rw [F2', mul_one]
  constructor
  · intro a ha w hw
    rw [real_inner_comm]
    refine abs_eq_one_of_moment hcν (fun w hw => ?_) ?_ w hw
    · rw [real_inner_comm]; exact h a ha w hw
    · rw [hν, mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right,
        real_inner_self_eq_norm_sq, hone a ha, one_pow]
  · calc (finrank ℝ E : ℝ) • (secondMoment μ * secondMoment ν)
        = R * ((finrank ℝ E : ℝ) • (S * secondMoment μ * ContinuousLinearMap.adjoint S)) * S := by
          rw [hν, mul_smul_comm, smul_mul_assoc]
          congr 1
          calc secondMoment μ * (ContinuousLinearMap.adjoint S * S)
              = (R * S) * secondMoment μ * (ContinuousLinearMap.adjoint S * S) := by
                rw [hRS, one_mul]
            _ = _ := by simp only [mul_assoc]
      _ = 1 := by rw [F1, mul_one, hRS]

/-- The two conditions force equality for every exponent `p ∈ (0, ∞]`. -/
theorem eq_of_conditions [Nontrivial E] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hcμ : IsCompact μ.support) (hcν : IsCompact ν.support)
    (h : ∀ a ∈ μ.support, ∀ w ∈ ν.support, |⟪a, w⟫| = 1)
    (hM : (finrank ℝ E : ℝ) • (secondMoment μ * secondMoment ν) = 1)
    {p : ℝ≥0∞} (hp : p ≠ 0) :
    detSup p μ * detSup p ν = (finrank ℝ E : ℝ) ^ (-(finrank ℝ E : ℝ) / 2) := by
  have hn : (0 : ℝ) < finrank ℝ E := by exact_mod_cast finrank_pos
  obtain ⟨S, hS⟩ := exists_sqrt (secondMoment_isSymmetric hcν) fun x => by
    rw [inner_secondMoment_self hcν]; exact integral_nonneg fun a => sq_nonneg _
  rw [← hS] at hM
  have hdet : S.det ≠ 0 := by
    intro h0
    have := congrArg ContinuousLinearMap.det hM
    rw [det_smul', det_mul', det_mul', h0] at this
    simp [ContinuousLinearMap.det] at this
  obtain ⟨R, hRS, hSR⟩ := exists_inverse hdet
  have hone : ∀ a ∈ μ.support, ‖S a‖ = 1 := by
    intro a ha
    have h1 := moment_eq_one hcν (x := a) fun w hw => by
      rw [real_inner_comm]; exact h a ha w hw
    rw [← hS, mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  have F1 : (finrank ℝ E : ℝ) • (S * secondMoment μ * ContinuousLinearMap.adjoint S) = 1 := by
    calc _ = S * ((finrank ℝ E : ℝ) • (secondMoment μ *
          (ContinuousLinearMap.adjoint S * S))) * R := by
          rw [mul_smul_comm, smul_mul_assoc]
          congr 1
          calc S * secondMoment μ * ContinuousLinearMap.adjoint S =
              S * secondMoment μ * ContinuousLinearMap.adjoint S * (S * R) := by rw [hSR, mul_one]
            _ = _ := by simp only [mul_assoc]
      _ = 1 := by rw [hM, mul_one, hSR]
  have hadj : ContinuousLinearMap.adjoint R * ContinuousLinearMap.adjoint S = 1 := by
    rw [← adjoint_mul', hSR, adjoint_one']
  have hadj' : ContinuousLinearMap.adjoint S * ContinuousLinearMap.adjoint R = 1 := by
    rw [← adjoint_mul', hRS, adjoint_one']
  have hμ : (finrank ℝ E : ℝ) • secondMoment μ = R * ContinuousLinearMap.adjoint R := by
    calc (finrank ℝ E : ℝ) • secondMoment μ
        = ((finrank ℝ E : ℝ) • secondMoment μ) *
          (ContinuousLinearMap.adjoint S * (S * R) * ContinuousLinearMap.adjoint R) := by
          rw [hSR, mul_one, hadj', mul_one]
      _ = ((finrank ℝ E : ℝ) • (secondMoment μ * (ContinuousLinearMap.adjoint S * S))) *
          (R * ContinuousLinearMap.adjoint R) := by
          simp only [smul_mul_assoc, mul_assoc]
      _ = _ := by rw [hM, one_mul]
  set S' := cn E • ContinuousLinearMap.adjoint R with hS'
  have hone' : ∀ w ∈ ν.support, ‖S' w‖ = 1 := by
    intro w hw
    have h1 := moment_eq_one hcμ (x := w) fun a ha => h a ha w hw
    have h2 : ‖S' w‖ ^ 2 = 1 := by
      rw [hS', _root_.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, cn_sq,
        ← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_left,
        ← mul_apply_eq_comp, ← hμ, _root_.smul_apply, real_inner_smul_right, h1, mul_one,
        inv_mul_cancel₀ hn.ne']
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
  have F2 : (finrank ℝ E : ℝ) • (S' * secondMoment ν * ContinuousLinearMap.adjoint S') = 1 := by
    rw [hS', adjoint_smul', ContinuousLinearMap.adjoint_adjoint, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, finrank_smul_cn_sq, ← hS, ← mul_assoc, hadj, one_mul, hSR]
  have hR' : (cn E)⁻¹ • ContinuousLinearMap.adjoint S * S' = 1 := by
    rw [hS', smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ cn_pos.ne', one_smul, hadj']
  rw [detSup_eq (isMaxFeas_of_frame hcμ hRS hone F1 hp),
    detSup_eq (isMaxFeas_of_frame hcν hR' hone' F2 hp), det_pair hSR]

/-- **Equality in the polar inequality for measures.** For `0 < p < ∞`, equality holds if and only
if `|⟨a, w⟩| = 1` on the product of the supports and `n M_μ M_ν = 1`. -/
theorem detSup_mul_detSup_eq_iff [Nontrivial E] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hcμ : IsCompact μ.support) (hcν : IsCompact ν.support)
    (hsμ : Submodule.span ℝ μ.support = ⊤) (hsν : Submodule.span ℝ ν.support = ⊤)
    (h : ∀ a ∈ μ.support, ∀ w ∈ ν.support, |⟪a, w⟫| ≤ 1) {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞) :
    detSup p μ * detSup p ν = (finrank ℝ E : ℝ) ^ (-(finrank ℝ E : ℝ) / 2) ↔
      (∀ a ∈ μ.support, ∀ w ∈ ν.support, |⟪a, w⟫| = 1) ∧
        (finrank ℝ E : ℝ) • (secondMoment μ * secondMoment ν) = 1 :=
  ⟨conditions_of_eq hcμ hcν hsμ hsν h hp hp', fun hh => eq_of_conditions hcμ hcν hh.1 hh.2 hp⟩

/-- Equality for one finite exponent gives equality for every exponent in `(0, ∞]`. -/
theorem detSup_eq_all [Nontrivial E] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hcμ : IsCompact μ.support) (hcν : IsCompact ν.support)
    (hsμ : Submodule.span ℝ μ.support = ⊤) (hsν : Submodule.span ℝ ν.support = ⊤)
    (h : ∀ a ∈ μ.support, ∀ w ∈ ν.support, |⟪a, w⟫| ≤ 1) {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞)
    (heq : detSup p μ * detSup p ν = (finrank ℝ E : ℝ) ^ (-(finrank ℝ E : ℝ) / 2))
    {q : ℝ≥0∞} (hq : q ≠ 0) :
    detSup q μ * detSup q ν = (finrank ℝ E : ℝ) ^ (-(finrank ℝ E : ℝ) / 2) :=
  have hh := conditions_of_eq hcμ hcν hsμ hsν h hp hp' heq
  eq_of_conditions hcμ hcν hh.1 hh.2 hq

/-- Sets with all pairings equal to `±1` are finite if the other set spans. -/
lemma finite_of_abs_inner_eq_one {A B : Set E} (hB : Submodule.span ℝ B = ⊤)
    (h : ∀ a ∈ A, ∀ b ∈ B, |⟪a, b⟫| = 1) : A.Finite := by
  obtain ⟨b, hbB, hbspan, hbli⟩ := exists_linearIndependent ℝ B
  have hfin : Finite b := hbli.setFinite
  let φ : E → (b → ℝ) := fun a x => ⟪a, (x : E)⟫
  have himg : (φ '' A).Finite := by
    refine (Set.Finite.pi' (t := fun _ : b => ({1, -1} : Set ℝ)) fun _ => Set.toFinite _).subset ?_
    rintro _ ⟨a, ha, rfl⟩ x
    have := h a ha x (hbB x.2)
    simpa [φ] using eq_or_eq_neg_of_abs_eq this
  refine himg.of_finite_image fun x _ y _ hxy => ?_
  have h1 : ∀ z ∈ Submodule.span ℝ b, ⟪x - y, z⟫ = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      have := congrFun hxy ⟨z, hz⟩
      simp only [φ] at this
      rw [inner_sub_left, this, sub_self]
    | zero => simp
    | add u v _ _ hu hv => rw [inner_add_right, hu, hv, add_zero]
    | smul c u _ hu => rw [real_inner_smul_right, hu, mul_zero]
  rw [hbspan, hB] at h1
  have h2 := h1 (x - y) trivial
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h2)

/-- In the equality case both supports are finite. -/
theorem supports_finite_of_eq [Nontrivial E] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hcμ : IsCompact μ.support) (hcν : IsCompact ν.support)
    (hsμ : Submodule.span ℝ μ.support = ⊤) (hsν : Submodule.span ℝ ν.support = ⊤)
    (h : ∀ a ∈ μ.support, ∀ w ∈ ν.support, |⟪a, w⟫| ≤ 1) {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞)
    (heq : detSup p μ * detSup p ν = (finrank ℝ E : ℝ) ^ (-(finrank ℝ E : ℝ) / 2)) :
    μ.support.Finite ∧ ν.support.Finite := by
  have hh := (conditions_of_eq hcμ hcν hsμ hsν h hp hp' heq).1
  exact ⟨finite_of_abs_inner_eq_one hsν hh,
    finite_of_abs_inner_eq_one hsμ fun w hw a ha => by rw [real_inner_comm]; exact hh a ha w hw⟩

end JohnLp

#print axioms JohnLp.detSup_mul_detSup_eq_iff
#print axioms JohnLp.detSup_eq_all
#print axioms JohnLp.supports_finite_of_eq
#print axioms JohnLp.le_detSup_mul_detSup
