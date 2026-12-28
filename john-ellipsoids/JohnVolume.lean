import JohnGrad
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# `L_p` John ellipsoids

We follow the definitions of Lutwak, Yang and Zhang. For a symmetric convex body `K` let `h_K` be
the support function and `v_K` the cone-volume probability measure. For an origin-centred ellipsoid
`L` put `V̄_p(K, L) = ‖h_L / h_K‖_{L^p(v_K)}`. The `L_p` John ellipsoid of `K` is the origin-centred
ellipsoid of largest volume with `V̄_p(K, L) ≤ 1`.

The cone-volume measure is defined here without the surface area measure: the mass of a set `ω` of
unit vectors is the relative volume of the part of `K` that lies over the boundary points whose
outer unit normal is in `ω`. This is the usual geometric description of `h_K dS_K / (n |K|)`.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology Module
open scoped ENNReal NNReal RealInnerProductSpace Gradient ProbabilityTheory

namespace JohnLp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The support function `h_K(u) = sup {⟨x, u⟩ : x ∈ K}`. -/
noncomputable def suppFn (K : Set E) (u : E) : ℝ := sSup ((fun x => ⟪x, u⟫) '' K)

/-- The outer unit normal of `K` at the boundary point `x / g(x)` below `x`, where `g` is the gauge
of `K`: the normalized gradient of the gauge. See `IsSymmBody.outerNormal_iff`. -/
noncomputable def outerNormal (K : Set E) (x : E) : E := ‖∇ (gauge K) x‖⁻¹ • ∇ (gauge K) x

/-- An origin-centred ellipsoid: the image of the unit ball under an invertible linear map. -/
def IsEllipsoid (L : Set E) : Prop :=
  ∃ T : E →L[ℝ] E, T.det ≠ 0 ∧ L = T '' Metric.closedBall (0 : E) 1

variable [MeasurableSpace E] [BorelSpace E]

/-- The cone-volume probability measure `v_K`, carried by the unit sphere: the distribution of the
outer unit normal at `x / g(x)` when `x` is uniformly distributed in `K`. -/
noncomputable def coneVolume (K : Set E) : Measure E :=
  Measure.map (outerNormal K) (ProbabilityTheory.cond volume K)

/-- `V̄_p(K, L) = ‖h_L / h_K‖_{L^p(v_K)}`, that is `(∫ (h_L / h_K)^p dv_K)^(1/p)` for `0 < p < ∞`
and the essential supremum for `p = ∞`. -/
noncomputable def mixedVol (p : ℝ≥0∞) (K L : Set E) : ℝ≥0∞ :=
  eLpNorm (fun u => suppFn L u / suppFn K u) p (coneVolume K)

/-- `L` is an `L_p` John ellipsoid of `K`. -/
def IsJohnEllipsoid (p : ℝ≥0∞) (K L : Set E) : Prop :=
  (IsEllipsoid L ∧ mixedVol p K L ≤ 1) ∧
    ∀ L', IsEllipsoid L' → mixedVol p K L' ≤ 1 → volume.real L' ≤ volume.real L

/-- The volume of the `L_p` John ellipsoid of `K`. -/
noncomputable def johnVol (p : ℝ≥0∞) (K : Set E) : ℝ :=
  sSup ((fun L => volume.real L) '' {L | IsEllipsoid L ∧ mixedVol p K L ≤ 1})

/-- `johnVol p K` is the volume of every `L_p` John ellipsoid of `K`. -/
theorem IsJohnEllipsoid.volume_eq {p : ℝ≥0∞} {K L : Set E} (h : IsJohnEllipsoid p K L) :
    volume.real L = johnVol p K :=
  have hg : IsGreatest ((fun L => volume.real L) ''
      {L | IsEllipsoid L ∧ mixedVol p K L ≤ 1}) (volume.real L) :=
    ⟨⟨L, h.1, rfl⟩, by rintro _ ⟨L', hL', rfl⟩; exact h.2 L' hL'.1 hL'.2⟩
  hg.csSup_eq.symm

lemma suppFn_ellipsoid (T : E →L[ℝ] E) (u : E) :
    suppFn (T '' Metric.closedBall (0 : E) 1) u = ‖ContinuousLinearMap.adjoint T u‖ := by
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · set v := ContinuousLinearMap.adjoint T u with hv
    refine ⟨T (‖v‖⁻¹ • v), ⟨_, ?_, rfl⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm]
      exact inv_mul_le_one
    · simp only
      rw [← ContinuousLinearMap.adjoint_inner_right, ← hv, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      rcases eq_or_ne ‖v‖ 0 with h0 | h0
      · simp [h0]
      · field_simp
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    simp only
    rw [← ContinuousLinearMap.adjoint_inner_right]
    calc _ ≤ ‖x‖ * ‖ContinuousLinearMap.adjoint T u‖ := real_inner_le_norm _ _
      _ ≤ 1 * ‖ContinuousLinearMap.adjoint T u‖ := by
        gcongr; exact mem_closedBall_zero_iff.1 hx
      _ = _ := one_mul _

lemma volume_ellipsoid (T : E →L[ℝ] E) :
    volume.real (T '' Metric.closedBall (0 : E) 1) =
      volume.real (Metric.closedBall (0 : E) 1) * |T.det| := by
  rw [measureReal_def, Measure.addHaar_image_continuousLinearMap, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), mul_comm]
  rfl

namespace IsSymmBody

variable {K : Set E} {x : E}

lemma bddAbove_image (hK : IsSymmBody K) (u : E) : BddAbove ((fun x => ⟪x, u⟫) '' K) :=
  (hK.isCompact.image (by fun_prop)).bddAbove

lemma le_suppFn (hK : IsSymmBody K) (hx : x ∈ K) (u : E) : ⟪x, u⟫ ≤ suppFn K u :=
  le_csSup (hK.bddAbove_image u) ⟨x, hx, rfl⟩

lemma exists_suppFn (hK : IsSymmBody K) (u : E) : ∃ x ∈ K, suppFn K u = ⟪x, u⟫ := by
  obtain ⟨x, hx, hmax⟩ := hK.isCompact.exists_isMaxOn ⟨0, hK.zero_mem⟩
    (f := fun x => ⟪x, u⟫) (by fun_prop)
  exact ⟨x, hx, IsGreatest.csSup_eq ⟨⟨x, hx, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmax hy⟩⟩

/-- The support function of `K` is the gauge of the polar body. -/
lemma suppFn_eq_gauge (hK : IsSymmBody K) (u : E) : suppFn K u = gauge (polarBody K) u := by
  apply le_antisymm
  · obtain ⟨x, hx, h⟩ := hK.exists_suppFn u
    rw [h]
    exact hK.polar.inner_le_gauge (by rwa [hK.polar_polar]) u
  · have h0 : 0 ≤ suppFn K u := by simpa using hK.le_suppFn hK.zero_mem u
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hpos : 0 < suppFn K u + ε := by linarith
    have hmem : (suppFn K u + ε)⁻¹ • u ∈ polarBody K := by
      intro y hy
      rw [real_inner_smul_right, inv_mul_le_iff₀ hpos, mul_one]
      linarith [hK.le_suppFn hy u]
    have := hK.polar.gauge_le_one_iff.2 hmem
    rwa [gauge_smul (inv_nonneg.2 hpos.le), inv_mul_le_iff₀ hpos, mul_one] at this

lemma continuous_suppFn (hK : IsSymmBody K) : Continuous (suppFn K) := by
  rw [funext hK.suppFn_eq_gauge]; exact hK.polar.continuous_gauge

lemma gradient_ne_zero (hK : IsSymmBody K) (hx : DifferentiableAt ℝ (gauge K) x) (h0 : x ≠ 0) :
    ∇ (gauge K) x ≠ 0 := by
  intro h
  have h1 := inner_gradient_self hx
  rw [h, inner_zero_left] at h1
  exact (hK.gauge_pos h0).ne h1

/-- The support function at the outer unit normal is `1 / ‖∇g‖`. -/
lemma suppFn_outerNormal (hK : IsSymmBody K) (hx : DifferentiableAt ℝ (gauge K) x) (h0 : x ≠ 0) :
    suppFn K (outerNormal K x) = ‖∇ (gauge K) x‖⁻¹ := by
  set a := ∇ (gauge K) x with ha
  have hg := hK.gauge_pos h0
  refine IsGreatest.csSup_eq ⟨⟨_, hK.inv_gauge_smul_mem h0, ?_⟩, ?_⟩
  · simp only [outerNormal]
    rw [← ha, real_inner_smul_right, real_inner_smul_left, real_inner_comm, ha,
      inner_gradient_self hx, inv_mul_cancel₀ hg.ne', mul_one]
  · rintro _ ⟨y, hy, rfl⟩
    simp only [outerNormal]
    rw [← ha, real_inner_smul_right]
    exact mul_le_of_le_one_right (by positivity) (hK.gradient_mem_polar x y hy)

/-- At a point `x ≠ 0` where the gauge is differentiable, `outerNormal K x` is the unique outer unit
normal of `K` at the boundary point `x / g(x)`. By Rademacher's theorem this applies to almost all
`x`, so `coneVolume K` is the cone-volume measure of `K`. -/
theorem outerNormal_iff (hK : IsSymmBody K) (hx : DifferentiableAt ℝ (gauge K) x) (h0 : x ≠ 0)
    {u : E} (hu : ‖u‖ = 1) :
    (∀ y ∈ K, ⟪y, u⟫ ≤ ⟪(gauge K x)⁻¹ • x, u⟫) ↔ u = outerNormal K x := by
  have hg := hK.gauge_pos h0
  constructor
  · intro h
    set s := ⟪(gauge K x)⁻¹ • x, u⟫ with hs
    have hspos : 0 < s := by
      obtain ⟨r, hr, hball⟩ := hK.exists_ball
      have := h (r • u) (hball (by
        rw [mem_closedBall_zero_iff, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hr]))
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu] at this
      linarith
    have hmem : s⁻¹ • u ∈ polarBody K := by
      intro y hy
      rw [real_inner_smul_right, inv_mul_le_iff₀ hspos, mul_one]
      exact h y hy
    have hact : ⟪s⁻¹ • u, x⟫ = gauge K x := by
      have : ⟪x, u⟫ = gauge K x * s := by
        rw [hs, real_inner_smul_left]; field_simp
      rw [real_inner_smul_left, real_inner_comm, this]; field_simp
    have hgrad := hK.gradient_eq_of_active hx hmem hact
    rw [outerNormal, hgrad, norm_smul, hu, mul_one, norm_inv, Real.norm_eq_abs,
      abs_of_pos hspos, inv_inv, smul_smul, mul_inv_cancel₀ hspos.ne', one_smul]
  · rintro rfl y hy
    have h1 := hK.le_suppFn hy (outerNormal K x)
    rw [hK.suppFn_outerNormal hx h0] at h1
    refine h1.trans_eq ?_
    rw [outerNormal, real_inner_smul_right, real_inner_smul_left, real_inner_comm,
      inner_gradient_self hx, inv_mul_cancel₀ hg.ne', mul_one]

lemma measurable_outerNormal (K : Set E) : Measurable (outerNormal K) :=
  (measurable_gradient _).norm.inv.smul (measurable_gradient _)

variable [Nontrivial E]

lemma ae_good (hK : IsSymmBody K) :
    ∀ᵐ x ∂(ProbabilityTheory.cond (volume : Measure E) K),
      DifferentiableAt ℝ (gauge K) x ∧ x ≠ 0 := by
  refine ae_cond_of_ae (hK.ae_differentiableAt.and ?_)
  exact Measure.ae_ne volume 0

/-- For an ellipsoid `T(B)` the quantity `V̄_p(K, T(B))` is the `L^p(μ_K)` norm of `‖T* a‖`. -/
theorem mixedVol_ellipsoid (hK : IsSymmBody K) (p : ℝ≥0∞) (T : E →L[ℝ] E) :
    mixedVol p K (T '' Metric.closedBall (0 : E) 1) =
      eLpNorm (fun a => ‖ContinuousLinearMap.adjoint T a‖) p (gradMeasure K) := by
  unfold mixedVol
  have hm : Measurable fun u => suppFn (T '' Metric.closedBall (0 : E) 1) u / suppFn K u := by
    simp only [suppFn_ellipsoid]
    exact ((ContinuousLinearMap.adjoint T).continuous.norm.measurable).div
      hK.continuous_suppFn.measurable
  rw [coneVolume, gradMeasure, eLpNorm_map_measure hm.aestronglyMeasurable
      (measurable_outerNormal K).aemeasurable,
    eLpNorm_map_measure (ContinuousLinearMap.adjoint T).continuous.norm.aestronglyMeasurable
      (measurable_gradient _).aemeasurable]
  refine eLpNorm_congr_ae ?_
  filter_upwards [hK.ae_good] with x hx
  simp only [Function.comp_apply]
  rw [suppFn_ellipsoid, hK.suppFn_outerNormal hx.1 hx.2, outerNormal, map_smul, norm_smul, norm_inv,
    norm_norm]
  have := norm_pos_iff.2 (hK.gradient_ne_zero hx.1 hx.2)
  field_simp

lemma exists_isJohnEllipsoid_aux (hK : IsSymmBody K) {p : ℝ≥0∞} (hp : p ≠ 0) :
    ∃ L, IsJohnEllipsoid p K L ∧
      volume.real L = volume.real (Metric.closedBall (0 : E) 1) * detSup p (gradMeasure K) := by
  have := hK.isProbabilityMeasure_gradMeasure
  obtain ⟨S, hS⟩ := exists_isMaxFeas hp hK.span_support
  have hdet := hS.det_ne_zero hK.isCompact_support
  refine ⟨ContinuousLinearMap.adjoint S '' Metric.closedBall (0 : E) 1,
    ⟨⟨⟨_, by rwa [det_adjoint], rfl⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [hK.mixedVol_ellipsoid, feas_adjoint_iff, ContinuousLinearMap.adjoint_adjoint]
    exact hS.1
  · rintro _ ⟨T, -, rfl⟩ hT
    rw [hK.mixedVol_ellipsoid, feas_adjoint_iff] at hT
    have h1 := hS.2 _ hT
    rw [volume_ellipsoid, volume_ellipsoid, det_adjoint]
    rw [det_adjoint] at h1
    gcongr
  · rw [volume_ellipsoid, det_adjoint, detSup_eq hS]

/-- The `L_p` John ellipsoid exists for every `p ∈ (0, ∞]`. -/
theorem exists_isJohnEllipsoid (hK : IsSymmBody K) {p : ℝ≥0∞} (hp : p ≠ 0) :
    ∃ L, IsJohnEllipsoid p K L :=
  let ⟨L, hL, _⟩ := hK.exists_isJohnEllipsoid_aux hp
  ⟨L, hL⟩

/-- `|E_p K| = ω_n sup {|det T| : ‖a ↦ ‖T* a‖‖_{L^p(μ_K)} ≤ 1}`. -/
theorem johnVol_eq (hK : IsSymmBody K) {p : ℝ≥0∞} (hp : p ≠ 0) :
    johnVol p K = volume.real (Metric.closedBall (0 : E) 1) * detSup p (gradMeasure K) := by
  obtain ⟨L, hL, h⟩ := hK.exists_isJohnEllipsoid_aux hp
  rw [← hL.volume_eq, h]

end IsSymmBody

end JohnLp
