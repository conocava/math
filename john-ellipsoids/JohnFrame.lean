import JohnFeasible
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Second moments, the first-order condition, and the stretching argument
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology Module
open scoped ENNReal NNReal RealInnerProductSpace

namespace JohnLp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The stretch by the factor `√(1+r)` in the direction of the unit vector `e`. -/
noncomputable def stretch (r : ℝ) (e : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + (Real.sqrt (1 + r) - 1) • (innerSL ℝ e).smulRight e

lemma stretch_apply (r : ℝ) (e b : E) :
    stretch r e b = b + ((Real.sqrt (1 + r) - 1) * ⟪e, b⟫) • e := by
  simp [stretch, smul_smul]

lemma norm_stretch_sq {r : ℝ} (hr : -1 ≤ r) {e : E} (he : ‖e‖ = 1) (b : E) :
    ‖stretch r e b‖ ^ 2 = ‖b‖ ^ 2 + r * ⟪e, b⟫ ^ 2 := by
  have h1 : Real.sqrt (1 + r) ^ 2 = 1 + r := Real.sq_sqrt (by linarith)
  rw [stretch_apply, norm_add_sq_real, inner_smul_right, norm_smul, he, mul_one,
    Real.norm_eq_abs, sq_abs, real_inner_comm e b]
  linear_combination ⟪e, b⟫ ^ 2 * h1

lemma det_stretch {r : ℝ} {e : E} (he : ‖e‖ = 1) :
    (stretch r e).det = Real.sqrt (1 + r) := by
  have h : ((stretch r e : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      LinearMap.transvection ((innerSL ℝ e : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ)
        ((Real.sqrt (1 + r) - 1) • e) := by
    ext b
    simp [stretch, LinearMap.transvection.apply, smul_smul, mul_comm]
  rw [ContinuousLinearMap.det, h, LinearMap.transvection.det]
  simp [he]

lemma det_mul' (S T : E →L[ℝ] E) : (S * T).det = S.det * T.det := by
  simp [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_mul]

/-- One-sided comparison of derivatives. -/
lemma deriv_nonneg_of_right {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) (h0 : f 0 = 0)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ f r) : 0 ≤ f' := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
    (hf.hasDerivWithinAt (s := Ioi 0))
  refine ge_of_tendsto h1 ?_
  filter_upwards [h, self_mem_nhdsWithin] with r hr hr0
  rw [slope_def_field, h0]
  exact div_nonneg (by linarith) (by simpa using (le_of_lt hr0))

/-- The stretching argument in John's theorem. -/
lemma norm_sq_le_of_max {A : Set E} {S : E →L[ℝ] E} (hS : ∀ a ∈ A, ‖S a‖ ≤ 1)
    (hdet : S.det ≠ 0)
    (hmax : ∀ T : E →L[ℝ] E, (∀ a ∈ A, ‖T a‖ ≤ 1) → |T.det| ≤ |S.det|)
    {u : E} (hu : ∀ a ∈ A, |⟪u, S a⟫| ≤ 1) : ‖u‖ ^ 2 ≤ (finrank ℝ E : ℝ) := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  set n : ℝ := (finrank ℝ E : ℝ) with hn
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu0
  set m := ‖u‖ ^ 2 with hm
  have hmpos : 0 < m := by positivity
  set e : E := ‖u‖⁻¹ • u with he_def
  have he : ‖e‖ = 1 := by simp [he_def, norm_smul, hun.ne']
  have key : ∀ r : ℝ, 0 < r → 0 ≤ n / 2 * (r / m) - 1 / 2 * Real.log (1 + r) := by
    intro r hr
    set ρ : ℝ := Real.exp (r / m / 2) with hρ
    have hρpos : 0 < ρ := Real.exp_pos _
    have hfeas : ∀ a ∈ A, ‖(ρ⁻¹ • (stretch r e * S)) a‖ ≤ 1 := by
      intro a ha
      have h1 : ‖stretch r e (S a)‖ ^ 2 ≤ ρ ^ 2 := by
        rw [norm_stretch_sq (by linarith) he]
        have h2 : ⟪e, S a⟫ ^ 2 ≤ 1 / m := by
          rw [he_def, real_inner_smul_left, mul_pow, inv_pow, ← hm, ← sq_abs ⟪u, S a⟫]
          have := hu a ha
          have h3 : |⟪u, S a⟫| ^ 2 ≤ 1 := by
            exact pow_le_one₀ (abs_nonneg _) this
          rw [inv_mul_eq_div]
          gcongr
        have h4 : ‖S a‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hS a ha)
        have h5 : ρ ^ 2 = Real.exp (r / m) := by
          rw [hρ, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
        rw [h5]
        calc ‖S a‖ ^ 2 + r * ⟪e, S a⟫ ^ 2 ≤ 1 + r * (1 / m) := by gcongr
          _ = r / m + 1 := by ring
          _ ≤ _ := Real.add_one_le_exp _
      have h6 := abs_le_of_sq_le_sq h1 hρpos.le
      rw [abs_of_nonneg (norm_nonneg _)] at h6
      rw [_root_.smul_apply, mul_apply_eq_comp, norm_smul, norm_inv, Real.norm_eq_abs,
        abs_of_pos hρpos, inv_mul_le_iff₀ hρpos, mul_one]
      exact h6
    have h7 := hmax _ hfeas
    rw [det_smul', det_mul', det_stretch he, abs_mul, abs_mul, ← mul_assoc,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by positivity)] at h7
    have h8 : (ρ⁻¹ ^ finrank ℝ E) * Real.sqrt (1 + r) ≤ 1 :=
      le_of_mul_le_mul_right (by simpa using h7) (abs_pos.2 hdet)
    have hsq : 0 < Real.sqrt (1 + r) := Real.sqrt_pos.2 (by linarith)
    have h9 := Real.log_nonpos (by positivity) h8
    rw [Real.log_mul (by positivity) hsq.ne', Real.log_pow, Real.log_inv, hρ, Real.log_exp,
      Real.log_sqrt (by linarith)] at h9
    rw [hn]
    linear_combination h9
  have hderiv : HasDerivAt (fun r : ℝ => n / 2 * (r / m) - 1 / 2 * Real.log (1 + r))
      (n / 2 * (1 / m) - 1 / 2 * (1 / (1 + 0))) 0 := by
    refine (((hasDerivAt_id (0 : ℝ)).div_const m).const_mul (n / 2)).sub
      (HasDerivAt.const_mul _ ?_)
    exact ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)
  have h := deriv_nonneg_of_right hderiv (by simp)
    (by filter_upwards [self_mem_nhdsWithin] with r hr using key r hr)
  have h' : 1 ≤ n * (1 / m) := by linarith
  rw [mul_one_div, le_div_iff₀ hmpos] at h'
  linarith

/-- The second moment operator `x ↦ ∫ ⟨a, x⟩ a dμ(a)` of a measure, that is `∫ a aᵀ dμ(a)`. -/
noncomputable def secondMoment (μ : Measure E) : E →L[ℝ] E :=
  ∫ a, (innerSL ℝ a).smulRight a ∂μ

lemma continuous_rankOne : Continuous fun a : E => (innerSL ℝ a : E →L[ℝ] ℝ).smulRight a := by
  fun_prop

lemma inner_secondMoment {μ : Measure E} [IsFiniteMeasure μ] (hc : IsCompact μ.support)
    (x y : E) : ⟪y, secondMoment μ x⟫ = ∫ a, ⟪a, x⟫ * ⟪a, y⟫ ∂μ := by
  have hi : Integrable (fun a : E => (innerSL ℝ a : E →L[ℝ] ℝ).smulRight a) μ :=
    integrable_of_continuous hc continuous_rankOne
  unfold secondMoment
  rw [ContinuousLinearMap.integral_apply hi, ← integral_inner (hi.apply_continuousLinearMap x)]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  simp [inner_smul_right, real_inner_comm]

lemma secondMoment_isSymmetric {μ : Measure E} [IsFiniteMeasure μ] (hc : IsCompact μ.support) :
    (secondMoment μ : E →ₗ[ℝ] E).IsSymmetric := by
  intro x y
  simp only [ContinuousLinearMap.coe_coe]
  rw [real_inner_comm, inner_secondMoment hc, inner_secondMoment hc]
  simp [mul_comm]

end JohnLp
