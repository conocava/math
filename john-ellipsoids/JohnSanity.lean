import JohnTheorem

/-!
# Checks of the definitions, and Theorem 1.1 stated for the ellipsoids themselves

* `coneVolume K` is a probability measure carried by the unit sphere, and it gives the unit normal
  `a / ‖a‖` of a facet `F_a` the relative volume `α_a` of the cone over `F_a`.
* For `0 < p < ∞`, `mixedVol p K L = (∫ (h_L / h_K)^p dv_K)^(1/p)`.
* `mixedVol ∞ K L ≤ 1` means `L ⊆ K`, so for `p = ∞` we get the classical John ellipsoid.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology Module
open scoped ENNReal NNReal RealInnerProductSpace Gradient ProbabilityTheory

namespace JohnLp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K L : Set E}

theorem isProbabilityMeasure_coneVolume (hK : IsSymmBody K) :
    IsProbabilityMeasure (coneVolume K) := by
  have := hK.isProbabilityMeasure_cond
  exact (Measure.isProbabilityMeasure_map_iff
    (IsSymmBody.measurable_outerNormal K).aemeasurable).2 this

variable [Nontrivial E]

/-- The cone-volume measure is carried by the unit sphere. -/
theorem ae_norm_eq_one_coneVolume (hK : IsSymmBody K) : ∀ᵐ u ∂(coneVolume K), ‖u‖ = 1 := by
  have hm : MeasurableSet {u : E | ‖u‖ = 1} :=
    (isClosed_eq continuous_norm continuous_const).measurableSet
  rw [coneVolume, ae_map_iff (IsSymmBody.measurable_outerNormal K).aemeasurable hm]
  filter_upwards [hK.ae_good] with x hx
  have := norm_pos_iff.2 (hK.gradient_ne_zero hx.1 hx.2)
  rw [outerNormal, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ this.ne']

/-- If `F_a = {x ∈ K : ⟨a, x⟩ = 1}` is nonempty, `a ∈ K*`, then the cone-volume measure of the unit
normal `a / ‖a‖` is the relative volume of the cone over `F_a`. -/
theorem coneVolume_real_singleton (hK : IsSymmBody K) {a : E} (ha : a ∈ polarBody K)
    (hF : ∃ x ∈ K, ⟪a, x⟫ = 1) : (coneVolume K).real {‖a‖⁻¹ • a} = coneWeight K a := by
  have ha0 : a ≠ 0 := by
    rintro rfl; obtain ⟨x, _, hx⟩ := hF; simp at hx
  have han := norm_pos_iff.2 ha0
  have hs : suppFn K (‖a‖⁻¹ • a) = ‖a‖⁻¹ := by
    obtain ⟨x, hx, hax⟩ := hF
    refine IsGreatest.csSup_eq ⟨⟨x, hx, ?_⟩, ?_⟩
    · simp only
      rw [real_inner_smul_right, real_inner_comm, hax, mul_one]
    · rintro _ ⟨y, hy, rfl⟩
      simp only
      rw [real_inner_smul_right]
      exact mul_le_of_le_one_right (by positivity) (ha y hy)
  rw [← hK.gradMeasure_real_singleton ha, measureReal_def, measureReal_def, coneVolume, gradMeasure,
    Measure.map_apply (IsSymmBody.measurable_outerNormal K) (measurableSet_singleton _),
    Measure.map_apply (measurable_gradient _) (measurableSet_singleton _)]
  congr 1
  refine measure_congr ?_
  filter_upwards [hK.ae_good] with x hx
  change outerNormal K x = ‖a‖⁻¹ • a ↔ ∇ (gauge K) x = a
  constructor
  · intro h
    have h1 := hK.suppFn_outerNormal hx.1 hx.2
    rw [h, hs] at h1
    have h2 := congrArg (fun v => ‖a‖ • v) h
    simp only [outerNormal] at h2
    rwa [← h1, smul_inv_smul₀ han.ne', smul_inv_smul₀ han.ne'] at h2
  · intro h
    rw [outerNormal, h]

/-- `V̄_p(K, L) = (∫ (h_L / h_K)^p dv_K)^(1/p)` for `0 < p < ∞`. -/
theorem mixedVol_eq_integral (hK : IsSymmBody K) (hL : IsEllipsoid L) {p : ℝ≥0∞} (hp : p ≠ 0)
    (hp' : p ≠ ∞) : mixedVol p K L = ENNReal.ofReal
      ((∫ u, (suppFn L u / suppFn K u) ^ p.toReal ∂(coneVolume K)) ^ p.toReal⁻¹) := by
  obtain ⟨T, -, rfl⟩ := hL
  have hG := hK.isProbabilityMeasure_gradMeasure
  have hfin : eLpNorm (fun u => suppFn (T '' Metric.closedBall (0 : E) 1) u / suppFn K u) p
      (coneVolume K) < ∞ := by
    have h1 := hK.mixedVol_ellipsoid p T
    unfold mixedVol at h1
    rw [h1]
    obtain ⟨C, hC⟩ := hK.isCompact_support.exists_bound_of_continuousOn
      (ContinuousLinearMap.adjoint T).continuous.norm.continuousOn
    exact (MemLp.of_bound (ContinuousLinearMap.adjoint T).continuous.norm.aestronglyMeasurable C
      (ae_of_forall_support hC)).eLpNorm_lt_top
  have hmem : MemLp (fun u => suppFn (T '' Metric.closedBall (0 : E) 1) u / suppFn K u) p
      (coneVolume K) := (memLp_iff_eLpNorm_of_ne_zero hp).2 hfin
  unfold mixedVol
  rw [hmem.eLpNorm_eq_integral_rpow_norm hp hp']
  congr 3
  funext u
  rw [Real.norm_of_nonneg]
  refine div_nonneg ?_ ?_
  · rw [suppFn_ellipsoid]; exact norm_nonneg _
  · rw [hK.suppFn_eq_gauge]; exact gauge_nonneg _

/-- For `p = ∞` the constraint says that the ellipsoid is contained in `K`. -/
theorem mixedVol_top_le_one_iff (hK : IsSymmBody K) (hL : IsEllipsoid L) :
    mixedVol ∞ K L ≤ 1 ↔ L ⊆ K := by
  obtain ⟨T, -, rfl⟩ := hL
  rw [hK.mixedVol_ellipsoid, constraint_top_iff]
  constructor
  · rintro h _ ⟨x, hx, rfl⟩
    rw [hK.mem_iff_forall_support]
    intro a ha
    rw [← ContinuousLinearMap.adjoint_inner_left]
    calc _ ≤ ‖ContinuousLinearMap.adjoint T a‖ * ‖x‖ := real_inner_le_norm _ _
      _ ≤ 1 * 1 := by
        gcongr
        · exact h a ha
        · exact mem_closedBall_zero_iff.1 hx
      _ = 1 := one_mul 1
  · intro h a ha
    set v := ContinuousLinearMap.adjoint T a with hv
    rcases eq_or_ne v 0 with h0 | h0
    · rw [h0, norm_zero]; exact zero_le_one
    have hvn := norm_pos_iff.2 h0
    have h1 := hK.mem_iff_forall_support.1 (h ⟨‖v‖⁻¹ • v, by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne'],
      rfl⟩) a ha
    rw [← ContinuousLinearMap.adjoint_inner_left, ← hv, real_inner_smul_right,
      real_inner_self_eq_norm_sq] at h1
    calc ‖v‖ = ‖v‖⁻¹ * ‖v‖ ^ 2 := by field_simp
      _ ≤ 1 := h1

/-- For every exponent `p ∈ (0, ∞]` and all `L_p` John ellipsoids `L` of `K` and `L'` of `K*`:
`ω_n² n^(-n/2) ≤ |L| |L'|`. -/
theorem john_inequality_ellipsoids (hK : IsSymmBody K) {p : ℝ≥0∞} (hp : p ≠ 0) {L L' : Set E}
    (hL : IsJohnEllipsoid p K L) (hL' : IsJohnEllipsoid p (polarBody K) L') :
    ballVol E ^ 2 * (finrank ℝ E : ℝ) ^ (-(finrank ℝ E : ℝ) / 2) ≤
      volume.real L * volume.real L' := by
  rw [hL.volume_eq, hL'.volume_eq]; exact john_inequality hK hp

/-- (a) ⇔ (c) of Theorem 1.1 for the `L_p` John ellipsoids `L` of `K` and `L'` of `K*`. -/
theorem john_equality_ellipsoids (hK : IsSymmBody K) {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞)
    {L L' : Set E} (hL : IsJohnEllipsoid p K L) (hL' : IsJohnEllipsoid p (polarBody K) L') :
    volume.real L * volume.real L' =
        ballVol E ^ 2 * (finrank ℝ E : ℝ) ^ (-(finrank ℝ E : ℝ) / 2) ↔
      IsTwoLevel K ∧ (finrank ℝ E : ℝ) • (momentMatrix K * momentMatrix (polarBody K)) = 1 := by
  rw [hL.volume_eq, hL'.volume_eq]
  exact (john_equality_iff hK hp hp').trans (twoLevel_iff hK)

end JohnLp

/-- Theorem 1.1 in `ℝⁿ`, `n ≥ 1`. -/
theorem JohnLp.john_main_euclidean {n : ℕ} [NeZero n] {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : JohnLp.IsSymmBody K) {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞) :
    List.TFAE [
      johnVol p K * johnVol p (polarBody K) =
        ballVol (EuclideanSpace ℝ (Fin n)) ^ 2 * (n : ℝ) ^ (-(n : ℝ) / 2),
      ∀ q : ℝ≥0∞, q ≠ 0 → johnVol q K * johnVol q (polarBody K) =
        ballVol (EuclideanSpace ℝ (Fin n)) ^ 2 * (n : ℝ) ^ (-(n : ℝ) / 2),
      IsTwoLevel K ∧ (n : ℝ) • (momentMatrix K * momentMatrix (polarBody K)) = 1] := by
  have hfr : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hfr]; exact Nat.pos_of_neZero n)
  have h := JohnLp.john_main hK hp hp'
  rwa [hfr] at h

#print axioms JohnLp.john_equality_ellipsoids
#print axioms JohnLp.john_inequality_ellipsoids
#print axioms JohnLp.john_main_euclidean
#print axioms JohnLp.mixedVol_eq_integral
#print axioms JohnLp.mixedVol_top_le_one_iff
#print axioms JohnLp.coneVolume_real_singleton
