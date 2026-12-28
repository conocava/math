import JohnSymmetry
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# The radial part of a uniformly distributed point

For a uniformly distributed point `x` of `K` the gauge `g(x)` satisfies `P(g ≤ r) = r^n` for
`0 ≤ r ≤ 1` and is independent of the direction of `x`, in particular of `∇g(x)`.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology Module
open scoped ENNReal NNReal RealInnerProductSpace Gradient ProbabilityTheory Pointwise

namespace JohnLp

/-- The distribution function `r ↦ r^n` on `[0, 1]`, extended by `0` and `1`. -/
noncomputable def radial (n : ℕ) (r : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((max 0 (min r 1)) ^ n)

lemma radial_of_nonpos {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : r ≤ 0) : radial n r = 0 := by
  have : max 0 (min r 1) = 0 := max_eq_left ((min_le_left _ _).trans hr)
  rw [radial, this, zero_pow hn, ENNReal.ofReal_zero]

lemma radial_of_mem {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    radial n r = ENNReal.ofReal (r ^ n) := by
  rw [radial, min_eq_left hr1, max_eq_right hr]

lemma radial_of_one_le {n : ℕ} {r : ℝ} (hr : 1 ≤ r) : radial n r = 1 := by
  rw [radial, min_eq_right hr, max_eq_right zero_le_one, one_pow, ENNReal.ofReal_one]

lemma measurable_radial (n : ℕ) : Measurable (radial n) := by
  unfold radial; fun_prop

/-- The law of the gauge of a uniformly distributed point: the law of `u^(1/n)`, `u` uniform on
`(0, 1]`. -/
noncomputable def radialLaw (n : ℕ) : Measure ℝ :=
  (volume.restrict (Ioc (0 : ℝ) 1)).map fun u => u ^ ((n : ℝ)⁻¹)

lemma measurable_rpow_inv (n : ℕ) : Measurable fun u : ℝ => u ^ ((n : ℝ)⁻¹) := by fun_prop

instance (n : ℕ) : IsProbabilityMeasure (radialLaw n) := by
  have : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  exact (Measure.isProbabilityMeasure_map_iff (measurable_rpow_inv n).aemeasurable).2 this

lemma radialLaw_Iic {n : ℕ} (hn : n ≠ 0) (r : ℝ) : radialLaw n (Iic r) = radial n r := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [radialLaw, Measure.map_apply (measurable_rpow_inv n) measurableSet_Iic,
    Measure.restrict_apply (measurable_rpow_inv n measurableSet_Iic)]
  rcases le_or_gt r 0 with hr | hr
  · rw [radial_of_nonpos hn hr]
    have : (fun u : ℝ => u ^ ((n : ℝ)⁻¹)) ⁻¹' Iic r ∩ Ioc 0 1 = ∅ := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, _⟩
      have := Real.rpow_pos_of_pos h2 ((n : ℝ)⁻¹)
      linarith
    rw [this, measure_empty]
  · have hiff : ∀ u : ℝ, 0 < u → (u ^ ((n : ℝ)⁻¹) ≤ r ↔ u ≤ r ^ n) := by
      intro u hu
      rw [Real.rpow_inv_le_iff_of_pos hu.le hr.le hn0, Real.rpow_natCast]
    rcases le_total r 1 with hr1 | hr1
    · rw [radial_of_mem hr.le hr1]
      have : (fun u : ℝ => u ^ ((n : ℝ)⁻¹)) ⁻¹' Iic r ∩ Ioc 0 1 = Ioc 0 (r ^ n) := by
        ext u
        simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc]
        constructor
        · rintro ⟨h1, h2, _⟩; exact ⟨h2, (hiff u h2).1 h1⟩
        · rintro ⟨h1, h2⟩
          exact ⟨(hiff u h1).2 h2, h1, h2.trans (pow_le_one₀ hr.le hr1)⟩
      rw [this, Real.volume_Ioc, sub_zero]
    · rw [radial_of_one_le hr1]
      have : (fun u : ℝ => u ^ ((n : ℝ)⁻¹)) ⁻¹' Iic r ∩ Ioc 0 1 = Ioc 0 1 := by
        refine inter_eq_right.2 fun u hu => ?_
        exact (hiff u hu.1).2 (hu.2.trans (one_le_pow₀ hr1))
      rw [this]; simp

/-- `∫ t^m d(t^n) = n / (n + m)` on `[0, 1]`. -/
lemma lintegral_radial {n : ℕ} (hn : n ≠ 0) (m : ℕ) :
    ∫⁻ t, radial m t ∂(radialLaw n) = ENNReal.ofReal (n / (n + m)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [radialLaw, lintegral_map (measurable_radial m) (measurable_rpow_inv n)]
  have h1 : ∫⁻ u in Ioc (0 : ℝ) 1, radial m (u ^ ((n : ℝ)⁻¹)) =
      ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (u ^ ((m : ℝ) / n)) := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    rw [radial_of_mem (Real.rpow_nonneg hu.1.le _) (Real.rpow_le_one hu.1.le hu.2 (by positivity)),
      ← Real.rpow_natCast, ← Real.rpow_mul hu.1.le]
    congr 2; field_simp
  have hint : IntegrableOn (fun u : ℝ => u ^ ((m : ℝ) / n)) (Ioc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_rpow' (by
      have : (0 : ℝ) ≤ (m : ℝ) / n := by positivity
      linarith)
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun u hu => Real.rpow_nonneg hu.1.le _)),
    ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by
      have : (0 : ℝ) ≤ (m : ℝ) / n := by positivity
      linarith))]
  congr 1
  have hne : (m : ℝ) / n + 1 ≠ 0 := by positivity
  rw [Real.one_rpow, Real.zero_rpow hne]
  field_simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Set E}

/-- The gradient of the gauge is homogeneous of degree zero. -/
lemma hasGradientAt_gauge_smul {x a : E} (h : HasGradientAt (gauge K) a x) {t : ℝ} (ht : 0 < t) :
    HasGradientAt (gauge K) a (t • x) := by
  rw [hasGradientAt_iff_hasFDerivAt] at h ⊢
  have h1 : HasFDerivAt (fun y : E => t⁻¹ • y) (t⁻¹ • ContinuousLinearMap.id ℝ E) (t • x) :=
    (hasFDerivAt_id (t • x)).const_smul t⁻¹
  have h2 : HasFDerivAt (gauge K) (InnerProductSpace.toDual ℝ E a) (t⁻¹ • t • x) := by
    rwa [inv_smul_smul₀ ht.ne']
  have h3 := (h2.comp (t • x) h1).const_smul t
  have h4 : (t • (gauge K ∘ fun y : E => t⁻¹ • y)) = gauge K := by
    funext y
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    rw [IsSymmBody.gauge_smul (inv_nonneg.2 ht.le), mul_inv_cancel_left₀ ht.ne']
  have h5 : t • ((InnerProductSpace.toDual ℝ E a) ∘L (t⁻¹ • ContinuousLinearMap.id ℝ E)) =
      InnerProductSpace.toDual ℝ E a := by
    ext y
    simp [ht.ne']
  rw [h5] at h3
  rwa [← h4]

lemma gradient_gauge_smul (x : E) {t : ℝ} (ht : 0 < t) :
    ∇ (gauge K) (t • x) = ∇ (gauge K) x := by
  by_cases hx : DifferentiableAt ℝ (gauge K) x
  · exact (hasGradientAt_gauge_smul hx.hasGradientAt ht).gradient
  · have hx' : ¬ DifferentiableAt ℝ (gauge K) (t • x) := by
      intro h
      apply hx
      have := (hasGradientAt_gauge_smul h.hasGradientAt (inv_pos.2 ht)).differentiableAt
      rwa [inv_smul_smul₀ ht.ne'] at this
    rw [gradient_eq_zero_of_not_differentiableAt hx, gradient_eq_zero_of_not_differentiableAt hx']

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- For a cone `C`: `P(C ∩ {g ≤ r}) = P(C) r^n`. -/
lemma cond_cone_inter (hK : IsSymmBody K) {C : Set E}
    (hcone : ∀ t : ℝ, 0 < t → ∀ x, t • x ∈ C ↔ x ∈ C) (r : ℝ) :
    ProbabilityTheory.cond (volume : Measure E) K (C ∩ {x | gauge K x ≤ r}) =
      ProbabilityTheory.cond (volume : Measure E) K C * radial (finrank ℝ E) r := by
  have hn : finrank ℝ E ≠ 0 := (finrank_pos (R := ℝ) (M := E)).ne'
  rw [ProbabilityTheory.cond_apply hK.measurableSet, ProbabilityTheory.cond_apply hK.measurableSet,
    mul_assoc]
  congr 1
  rcases le_or_gt r 0 with hr | hr
  · rw [radial_of_nonpos hn hr, mul_zero]
    refine measure_mono_null (t := {0}) ?_ (measure_singleton _)
    rintro x ⟨-, -, hx⟩
    by_contra h0
    exact absurd (hK.gauge_pos h0) (not_lt.2 (le_trans hx hr))
  rcases le_total r 1 with hr1 | hr1
  · rw [radial_of_mem hr.le hr1]
    have : K ∩ (C ∩ {x | gauge K x ≤ r}) = r • (K ∩ C) := by
      ext x
      rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne', mem_inter_iff, mem_inter_iff,
        mem_inter_iff, ← hK.gauge_le_one_iff, ← hK.gauge_le_one_iff,
        IsSymmBody.gauge_smul (inv_nonneg.2 hr.le), hcone _ (inv_pos.2 hr), inv_mul_le_iff₀ hr,
        mul_one, mem_ofPred_eq]
      constructor
      · rintro ⟨_, h2, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1.trans hr1, h2, h1⟩
    rw [this, Measure.addHaar_smul, abs_of_nonneg (by positivity), mul_comm]
  · rw [radial_of_one_le hr1, mul_one]
    congr 1
    ext x
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2, (hK.gauge_le_one_iff.2 h1).trans hr1⟩

/-- The gauge of a uniformly distributed point is independent of the direction: on a cone `C`
every function of the gauge integrates to `P(C)` times its integral over the radial law. -/
lemma lintegral_cone (hK : IsSymmBody K) {C : Set E}
    (hcone : ∀ t : ℝ, 0 < t → ∀ x, t • x ∈ C ↔ x ∈ C) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x in C, φ (gauge K x) ∂(ProbabilityTheory.cond (volume : Measure E) K) =
      ProbabilityTheory.cond (volume : Measure E) K C *
        ∫⁻ t, φ t ∂(radialLaw (finrank ℝ E)) := by
  have hn : finrank ℝ E ≠ 0 := (finrank_pos (R := ℝ) (M := E)).ne'
  have := hK.isProbabilityMeasure_cond
  have hg : Measurable (gauge K) := hK.continuous_gauge.measurable
  set P := ProbabilityTheory.cond (volume : Measure E) K with hP
  have hmap : (P.restrict C).map (gauge K) = P C • radialLaw (finrank ℝ E) := by
    refine Measure.ext_of_Iic _ _ fun r => ?_
    rw [Measure.map_apply hg measurableSet_Iic, Measure.restrict_apply (hg measurableSet_Iic),
      inter_comm, _root_.smul_apply, radialLaw_Iic hn, smul_eq_mul]
    exact cond_cone_inter hK hcone r
  rw [← lintegral_map hφ hg, hmap, lintegral_smul_measure, smul_eq_mul]

end JohnLp
