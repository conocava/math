import JohnFrame
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The isotropy condition: necessary at a maximizer, and sufficient for maximality
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology Module
open scoped ENNReal NNReal RealInnerProductSpace

namespace JohnLp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A scaled form of maximality. -/
lemma det_le_of_integral_le {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞) {μ : Measure E}
    [IsProbabilityMeasure μ] (hc : IsCompact μ.support) {S : E →L[ℝ] E}
    (hmax : IsMaxFeas p μ S) {T : E →L[ℝ] E} {s : ℝ}
    (h : ∫ a, ‖T a‖ ^ p.toReal ∂μ ≤ Real.exp (p.toReal * s)) :
    |T.det| ≤ Real.exp (finrank ℝ E * s) * |S.det| := by
  have hfeas : Feas p μ (Real.exp (-s) • T) := by
    rw [feas_iff_integral hp hp' hc]
    have : ∀ a, ‖(Real.exp (-s) • T) a‖ ^ p.toReal =
        Real.exp (-(p.toReal * s)) * ‖T a‖ ^ p.toReal := by
      intro a
      rw [_root_.smul_apply, norm_smul, Real.norm_eq_abs, Real.abs_exp,
        Real.mul_rpow (Real.exp_pos _).le (norm_nonneg _), ← Real.exp_mul]
      congr 2; ring
    simp_rw [this]
    rw [integral_const_mul]
    calc _ ≤ Real.exp (-(p.toReal * s)) * Real.exp (p.toReal * s) := by gcongr
      _ = 1 := by rw [← Real.exp_add]; simp
  have h1 := hmax.2 _ hfeas
  rw [det_smul', abs_mul, abs_of_nonneg (by positivity), ← Real.exp_natCast_mul] at h1
  calc |T.det| = Real.exp (finrank ℝ E * s) * (Real.exp (finrank ℝ E * -s) * |T.det|) := by
        rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    _ ≤ _ := by gcongr

lemma integrable_rpow {q : ℝ} (hq : 0 < q) {μ : Measure E}
    [IsProbabilityMeasure μ] (hc : IsCompact μ.support) (S : E →L[ℝ] E) :
    Integrable (fun a => ‖S a‖ ^ q) μ :=
  integrable_of_continuous hc (S.continuous.norm.rpow_const fun _ => Or.inr hq.le)

/-- At a maximizer whose values have norm at most one, all values have norm one. -/
lemma norm_eq_one_of_max [Nontrivial E] {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞) {μ : Measure E}
    [IsProbabilityMeasure μ] (hc : IsCompact μ.support) {S : E →L[ℝ] E}
    (hmax : IsMaxFeas p μ S) (hle : ∀ a ∈ μ.support, ‖S a‖ ≤ 1) :
    ∀ a ∈ μ.support, ‖S a‖ = 1 := by
  set q := p.toReal with hq_def
  have hq : 0 < q := ENNReal.toReal_pos hp hp'
  have hn : (0 : ℝ) < finrank ℝ E := by exact_mod_cast finrank_pos
  have hint := integrable_rpow hq hc S
  set ρ := ∫ a, ‖S a‖ ^ q ∂μ with hρ
  have hρ0 : 0 ≤ ρ := integral_nonneg fun a => by positivity
  have hρ1 : 1 ≤ ρ := by
    by_contra hlt
    push Not at hlt
    have h1 : 0 < (ρ + 1) / 2 := by linarith
    have hlog : Real.log ((ρ + 1) / 2) < 0 := Real.log_neg h1 (by linarith)
    have h2 := det_le_of_integral_le hp hp' hc hmax (T := S)
      (s := Real.log ((ρ + 1) / 2) / q) (by
        rw [← hq_def, mul_div_cancel₀ _ hq.ne', Real.exp_log h1, ← hρ]; linarith)
    have h3 : Real.exp (finrank ℝ E * (Real.log ((ρ + 1) / 2) / q)) < 1 := by
      rw [Real.exp_lt_one_iff]
      exact mul_neg_of_pos_of_neg hn (div_neg_of_neg_of_pos hlog hq)
    have h4 : 0 < |S.det| := abs_pos.2 (hmax.det_ne_zero hc)
    nlinarith
  have h1 : ∀ᵐ a ∂μ, 0 ≤ 1 - ‖S a‖ ^ q := by
    refine ae_of_forall_support fun a ha => ?_
    have := Real.rpow_le_one (norm_nonneg (S a)) (hle a ha) hq.le
    linarith
  have h2 : ∫ a, (1 - ‖S a‖ ^ q) ∂μ = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae h1)
    rw [integral_sub (integrable_const _) hint]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
    linarith
  have h3 := (integral_eq_zero_iff_of_nonneg_ae h1 ((integrable_const _).sub hint)).1 h2
  have h4 : ∀ a ∈ μ.support, 1 - ‖S a‖ ^ q = 0 :=
    forall_support_of_ae (isClosed_eq (continuous_const.sub
      (S.continuous.norm.rpow_const fun _ => Or.inr hq.le)) continuous_const) h3
  intro a ha
  have h5 : ‖S a‖ ^ q = 1 := by linarith [h4 a ha]
  calc ‖S a‖ = (‖S a‖ ^ q) ^ q⁻¹ := by rw [Real.rpow_rpow_inv (norm_nonneg _) hq.ne']
    _ = 1 := by rw [h5, Real.one_rpow]

lemma exp_convex_bound {c x : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    Real.exp (c * x) ≤ 1 + c * (Real.exp x - 1) := by
  have := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ x) (sub_nonneg.2 h1) h0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at this
  linarith

/-- First-order condition at a maximizer: the second moments are isotropic. -/
lemma isotropic_of_max {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞) {μ : Measure E}
    [IsProbabilityMeasure μ] (hc : IsCompact μ.support) {S : E →L[ℝ] E}
    (hmax : IsMaxFeas p μ S) (hone : ∀ a ∈ μ.support, ‖S a‖ = 1) {e : E} (he : ‖e‖ = 1) :
    finrank ℝ E * ∫ a, ⟪e, S a⟫ ^ 2 ∂μ = 1 := by
  set q := p.toReal with hq_def
  have hq : 0 < q := ENNReal.toReal_pos hp hp'
  set n : ℝ := (finrank ℝ E : ℝ) with hn
  set m := ∫ a, ⟪e, S a⟫ ^ 2 ∂μ with hm
  have hintm : Integrable (fun a => ⟪e, S a⟫ ^ 2) μ :=
    integrable_of_continuous hc ((continuous_const.inner S.continuous).pow 2)
  have key : ∀ r : ℝ, -1 < r →
      0 ≤ n * (m / q * (Real.exp (q / 2 * r) - 1)) - 1 / 2 * Real.log (1 + r) := by
    intro r hr
    have hpt : ∀ a ∈ μ.support, ‖(stretch r e * S) a‖ ^ q ≤
        1 + ⟪e, S a⟫ ^ 2 * (Real.exp (q / 2 * r) - 1) := by
      intro a ha
      have h1 : ‖stretch r e (S a)‖ ^ 2 = 1 + r * ⟪e, S a⟫ ^ 2 := by
        rw [norm_stretch_sq hr.le he, hone a ha]; ring
      have hc1 : ⟪e, S a⟫ ^ 2 ≤ 1 := by
        have h2 := abs_real_inner_le_norm e (S a)
        rw [he, hone a ha, one_mul] at h2
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h2
      rw [mul_apply_eq_comp]
      calc ‖stretch r e (S a)‖ ^ q = (‖stretch r e (S a)‖ ^ 2) ^ (q / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring
        _ ≤ (Real.exp (r * ⟪e, S a⟫ ^ 2)) ^ (q / 2) := by
            refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
            rw [h1, add_comm]; exact Real.add_one_le_exp _
        _ = Real.exp (⟪e, S a⟫ ^ 2 * (q / 2 * r)) := by
            rw [← Real.exp_mul]; congr 1; ring
        _ ≤ _ := exp_convex_bound (sq_nonneg _) hc1
    have hI : ∫ a, ‖(stretch r e * S) a‖ ^ q ∂μ ≤
        Real.exp (q * (m / q * (Real.exp (q / 2 * r) - 1))) := by
      calc _ ≤ ∫ a, (1 + ⟪e, S a⟫ ^ 2 * (Real.exp (q / 2 * r) - 1)) ∂μ :=
            integral_mono_ae (integrable_rpow hq hc _)
              ((integrable_const _).add (hintm.mul_const _)) (ae_of_forall_support hpt)
        _ = m * (Real.exp (q / 2 * r) - 1) + 1 := by
            rw [integral_add (integrable_const _) (hintm.mul_const _), integral_mul_const]
            simp [hm, add_comm]
        _ ≤ Real.exp (m * (Real.exp (q / 2 * r) - 1)) := Real.add_one_le_exp _
        _ = _ := by congr 1; field_simp
    have h2 := det_le_of_integral_le hp hp' hc hmax hI
    have hsq : 0 < Real.sqrt (1 + r) := Real.sqrt_pos.2 (by linarith)
    rw [det_mul', det_stretch he, abs_mul, abs_of_pos hsq] at h2
    have h3 := le_of_mul_le_mul_right h2 (abs_pos.2 (hmax.det_ne_zero hc))
    have h4 := Real.log_le_log hsq h3
    rw [Real.log_exp, Real.log_sqrt (by linarith)] at h4
    linarith
  have hderiv : HasDerivAt
      (fun r : ℝ => n * (m / q * (Real.exp (q / 2 * r) - 1)) - 1 / 2 * Real.log (1 + r))
      (n * (m / q * (Real.exp (q / 2 * 0) * (q / 2 * 1))) - 1 / 2 * (1 / (1 + 0))) 0 := by
    refine HasDerivAt.sub (HasDerivAt.const_mul _ (HasDerivAt.const_mul _
      (HasDerivAt.sub_const _ ?_))) (HasDerivAt.const_mul _ ?_)
    · exact ((hasDerivAt_id (0 : ℝ)).const_mul (q / 2)).exp
    · exact ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)
  have hmin : IsLocalMin
      (fun r : ℝ => n * (m / q * (Real.exp (q / 2 * r) - 1)) - 1 / 2 * Real.log (1 + r)) 0 := by
    filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with r hr
    simpa using key r hr
  have h := hmin.hasDerivAt_eq_zero hderiv
  simp only [mul_zero, Real.exp_zero] at h
  field_simp at h
  linarith

/-- An isotropic unit-norm configuration is a maximizer. This is the logarithmic form of the
arithmetic-geometric mean argument, and works for every `p > 0`. -/
lemma abs_det_le_one [Nontrivial E] {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞) {μ : Measure E}
    [IsProbabilityMeasure μ] (hc : IsCompact μ.support) {S : E →L[ℝ] E}
    (hone : ∀ a ∈ μ.support, ‖S a‖ = 1)
    (hiso : ∀ e : E, ‖e‖ = 1 → finrank ℝ E * ∫ a, ⟪e, S a⟫ ^ 2 ∂μ = 1)
    {G : E →L[ℝ] E} (hG : Feas p μ (G * S)) : |G.det| ≤ 1 := by
  by_cases hdet : G.det = 0
  · simp [hdet]
  set q := p.toReal with hq_def
  have hq : 0 < q := ENNReal.toReal_pos hp hp'
  set n : ℝ := (finrank ℝ E : ℝ) with hn
  have hinj : ∀ x, G x = 0 → x = 0 := by
    intro x hx
    have := LinearMap.bot_lt_ker_of_det_eq_zero (f := (G : E →ₗ[ℝ] E))
    have hker : LinearMap.ker (G : E →ₗ[ℝ] E) = ⊥ :=
      LinearMap.ker_eq_bot_of_injective
        ((G.toContinuousLinearEquivOfDetNeZero hdet).injective)
    have : x ∈ LinearMap.ker (G : E →ₗ[ℝ] E) := hx
    rwa [hker, Submodule.mem_bot] at this
  have hQ := G.isPositive_adjoint_comp_self
  set Q : E →L[ℝ] E := G.adjoint ∘L G with hQdef
  have hsym : (Q : E →ₗ[ℝ] E).IsSymmetric := hQ.isSymmetric
  set b := hsym.eigenvectorBasis rfl with hb
  set l := hsym.eigenvalues rfl with hl
  have hQb : ∀ i, Q (b i) = l i • b i := fun i => hsym.apply_eigenvectorBasis rfl i
  have hquad : ∀ x, ‖G x‖ ^ 2 = ∑ i, ⟪b i, x⟫ ^ 2 * l i := by
    intro x
    have h1 : ‖G x‖ ^ 2 = ⟪x, Q x⟫ := by
      rw [hQdef, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        real_inner_self_eq_norm_sq]
    rw [h1, ← b.sum_inner_mul_inner x (Q x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : ⟪b i, Q x⟫ = l i * ⟪b i, x⟫ := by
      have := hsym (b i) x
      simp only [ContinuousLinearMap.coe_coe] at this
      rw [← this, hQb, real_inner_smul_left]
    rw [h2, real_inner_comm x (b i)]; ring
  have hlpos : ∀ i, 0 < l i := by
    intro i
    have h1 := hquad (b i)
    have h2 : ∑ j, ⟪b j, b i⟫ ^ 2 * l j = l i := by
      rw [Finset.sum_eq_single i]
      · simp [b.orthonormal.1 i]
      · intro j _ hj; rw [b.orthonormal.2 hj]; ring
      · simp
    rw [h2] at h1
    rw [← h1]
    have : G (b i) ≠ 0 := fun h => by
      have := hinj _ h
      have h3 := b.orthonormal.1 i
      rw [this, norm_zero] at h3; norm_num at h3
    positivity
  have hdetQ : ∏ i, l i = |G.det| ^ 2 := by
    have h1 := hsym.det_eq_prod_eigenvalues rfl
    have h2 : (G : E →ₗ[ℝ] E).normDet = |G.det| := (G : E →ₗ[ℝ] E).normDet_eq_abs_det
    have h3 := G.normDet_sq
    rw [h2] at h3
    have h4 : Q.det = LinearMap.det (Q : E →ₗ[ℝ] E) := rfl
    rw [← hQdef, h4, h1] at h3
    simpa using h3.symm
  have hsum1 : ∀ x : E, ‖x‖ = 1 → ∑ i, ⟪b i, x⟫ ^ 2 = 1 := by
    intro x hx
    have := b.sum_sq_norm_inner_right x
    rw [hx] at this
    simpa using this
  have hpt : ∀ a ∈ μ.support,
      (∑ i, ⟪b i, S a⟫ ^ 2 * (q / 2 * Real.log (l i))) + 1 ≤ ‖(G * S) a‖ ^ q := by
    intro a ha
    set x := S a with hx
    have hx1 := hsum1 x (hone a ha)
    have hGx : 0 < ‖G x‖ := by
      refine norm_pos_iff.2 fun h => ?_
      have := hinj _ h
      have h3 := hone a ha
      rw [← hx, this, norm_zero] at h3; norm_num at h3
    have hy : 0 < ∑ i, ⟪b i, x⟫ ^ 2 * l i := by
      rw [← hquad]; positivity
    have hconc : ∑ i, ⟪b i, x⟫ ^ 2 * Real.log (l i) ≤ Real.log (∑ i, ⟪b i, x⟫ ^ 2 * l i) := by
      have := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := Finset.univ)
        (w := fun i => ⟪b i, x⟫ ^ 2) (p := l) (fun i _ => sq_nonneg _) hx1
        (fun i _ => hlpos i)
      simpa using this
    rw [mul_apply_eq_comp, ← hx]
    have h5 : ‖G x‖ ^ q = Real.exp (q / 2 * Real.log (∑ i, ⟪b i, x⟫ ^ 2 * l i)) := by
      rw [← hquad, Real.log_pow, Real.rpow_def_of_pos hGx]
      congr 1; push_cast; ring
    rw [h5]
    refine le_trans ?_ (Real.add_one_le_exp _)
    have : ∑ i, ⟪b i, x⟫ ^ 2 * (q / 2 * Real.log (l i)) =
        q / 2 * ∑ i, ⟪b i, x⟫ ^ 2 * Real.log (l i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    gcongr
  have hint : ∀ i, Integrable (fun a => ⟪b i, S a⟫ ^ 2 * (q / 2 * Real.log (l i))) μ := fun i =>
    integrable_of_continuous hc
      (((continuous_const.inner S.continuous).pow 2).mul continuous_const)
  have hI := (feas_iff_integral hp hp' hc).1 hG
  have h6 : ∫ a, ((∑ i, ⟪b i, S a⟫ ^ 2 * (q / 2 * Real.log (l i))) + 1) ∂μ ≤ 1 :=
    (integral_mono_ae ((integrable_finsetSum _ fun i _ => hint i).add (integrable_const _))
      (integrable_rpow hq hc _) (ae_of_forall_support hpt)).trans hI
  rw [integral_add (integrable_finsetSum _ fun i _ => hint i) (integrable_const _),
    integral_finsetSum _ (fun i _ => hint i)] at h6
  simp only [integral_mul_const, integral_const, probReal_univ, smul_eq_mul, mul_one] at h6
  have h7 : ∑ i, Real.log (l i) ≤ 0 := by
    have hnpos : 0 < n := by rw [hn]; exact_mod_cast finrank_pos (R := ℝ) (M := E)
    have h8 : ∀ i, (∫ a, ⟪b i, S a⟫ ^ 2 ∂μ) = 1 / n := fun i => by
      have := hiso (b i) (b.orthonormal.1 i)
      rw [eq_div_iff hnpos.ne']; linarith
    simp only [h8] at h6
    rw [← Finset.mul_sum, ← Finset.mul_sum] at h6
    have h9 : 1 / n * (q / 2 * ∑ i, Real.log (l i)) ≤ 0 := by linarith
    by_contra hcon
    push Not at hcon
    have : 0 < 1 / n * (q / 2 * ∑ i, Real.log (l i)) := by positivity
    linarith
  rw [← Real.log_prod (fun i _ => (hlpos i).ne'), hdetQ] at h7
  have h8 : |G.det| ^ 2 ≤ 1 := by
    have hpos : 0 < |G.det| ^ 2 := by positivity
    exact (Real.log_nonpos_iff hpos.le).1 h7
  exact (pow_le_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1 h8

end JohnLp
