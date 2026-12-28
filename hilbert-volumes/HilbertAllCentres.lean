import HilbertQ2Certificate
import HilbertExactDensity
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Hilbert ball volumes around all centres

`HilbertQ2Certificate` proves that the Busemann volumes of the Hilbert balls around the marked
centre `0` agree in the two 22-dimensional domains `chartDomain true` and `chartDomain false`.
This file extends the equality to all pairs of centres (Theorem 1.1(i) of the paper).

Let `g` be a linear automorphism of the cone with `g o = affineChart p`. The projective map
`y ↦ g y / τ (g y)` maps the slice domain onto itself, preserves the Hilbert distance, and
preserves the Busemann measure. The last point is the change of variables formula: the tangent
map at `y` carries the indicatrix at `y` onto the indicatrix at the image of `y`, so the density
is divided by exactly the Jacobian.

Conventions, as in the imported modules: the Busemann volume is the integral of
`k / volume (indicatrix)`, where `k` is any constant in `[0,∞]` (the paper takes the volume of the
Euclidean unit ball of `ℝ²²`). That this integral is the Hausdorff measure of the Hilbert metric
is the classical theorem of Busemann. It is not formalized.
-/
namespace HilbertQ2
open Set Matrix MeasureTheory
open scoped BigOperators Matrix ENNReal Pointwise
noncomputable section

/-! ### Balls and profiles around an arbitrary centre -/

/-- The open Hilbert ball of radius `r` around the point `p` of the 22-variable chart. -/
def ballAt (m : Bool) (p : Slice ℝ) (r : ℝ) : Set (Slice ℝ) :=
  {z | affineChart z ∈ cone m ∧ hilbertDistance m (affineChart p) (affineChart z) < r}

/-- The Busemann volume of the open Hilbert ball of radius `r` around `p`, with normalizing
constant `k`: the integral over the ball of `k` divided by the volume of the indicatrix. -/
def busemannProfileAt (k : ℝ≥0∞) (m : Bool) (p : Slice ℝ) (r : ℝ) : ℝ≥0∞ :=
  (volume.withDensity (busemannDensity k m)) (ballAt m p r)

theorem affineChart_eq (z : V) : affineChart z = o + tang z := rfl

theorem affineChart_zero : affineChart (0 : Slice ℝ) = o := by
  rw [affineChart_eq, map_zero, add_zero]

theorem ballAt_zero (m : Bool) (r : ℝ) : ballAt m 0 r = centeredBall m r := by
  unfold ballAt centeredBall
  rw [affineChart_zero]

/-- At the marked centre this is the profile of the earlier modules. -/
theorem busemannProfileAt_zero (k : ℝ≥0∞) (m : Bool) (r : ℝ) :
    busemannProfileAt k m 0 r = busemannProfile k m r := by
  unfold busemannProfileAt busemannProfile
  rw [ballAt_zero]

/-! ### Invariance of the Hilbert distance under cone automorphisms and scaling -/

theorem directionalGauge_smul (m : Bool) (x y : X) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    directionalGauge m (s • x) (t • y) = (t * s⁻¹) * directionalGauge m x y := by
  have hts : 0 < t * s⁻¹ := mul_pos ht (inv_pos.mpr hs)
  have H : gaugeSet m (s • x) (t • y) = (t * s⁻¹) • gaugeSet m x y := by
    ext u
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hts.ne']
    change u • s • x - t • y ∈ cone m ↔ ((t * s⁻¹)⁻¹ • u) • x - y ∈ cone m
    rw [← cone_smul_pos m t ht (((t * s⁻¹)⁻¹ • u) • x - y)]
    have he : t • (((t * s⁻¹)⁻¹ • u) • x - y) = u • s • x - t • y := by
      rw [smul_sub, smul_smul, smul_smul, smul_eq_mul]
      congr 2
      field_simp
    rw [he]
  change sInf (gaugeSet m (s • x) (t • y)) = (t * s⁻¹) * sInf (gaugeSet m x y)
  rw [H, Real.sInf_smul_of_nonneg hts.le, smul_eq_mul]

theorem hilbertDistance_smul (m : Bool) (x y : X) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    hilbertDistance m (s • x) (t • y) = hilbertDistance m x y := by
  unfold hilbertDistance
  rw [directionalGauge_smul m x y s t hs ht, directionalGauge_smul m y x t s ht hs]
  congr 2
  field_simp

theorem gaugeSet_aut (m : Bool) (g : X ≃ₗ[ℝ] X) (hg : ∀ y, g y ∈ cone m ↔ y ∈ cone m)
    (x y : X) : gaugeSet m (g x) (g y) = gaugeSet m x y := by
  ext t
  change t • g x - g y ∈ cone m ↔ t • x - y ∈ cone m
  rw [← map_smul, ← map_sub, hg]

theorem hilbertDistance_aut (m : Bool) (g : X ≃ₗ[ℝ] X) (hg : ∀ y, g y ∈ cone m ↔ y ∈ cone m)
    (x y : X) : hilbertDistance m (g x) (g y) = hilbertDistance m x y := by
  have H (x y : X) : directionalGauge m (g x) (g y) = directionalGauge m x y :=
    congrArg sInf (gaugeSet_aut m g hg x y)
  unfold hilbertDistance
  rw [H, H]

theorem hilbertDistance_project (m : Bool) (g : X ≃ₗ[ℝ] X)
    (hg : ∀ y, g y ∈ cone m ↔ y ∈ cone m) (x y : X) (hx : x ∈ cone m) (hy : y ∈ cone m) :
    hilbertDistance m (project g x) (project g y) = hilbertDistance m x y := by
  unfold project
  rw [hilbertDistance_smul m _ _ _ _ (inv_pos.mpr (tau_pos_cone m _ ((hg x).mpr hx)))
    (inv_pos.mpr (tau_pos_cone m _ ((hg y).mpr hy))), hilbertDistance_aut m g hg]

/-! ### The projective self-map of the slice domain -/

/-- The map `y ↦ g y / τ (g y)` of the trace section, in the 22-variable chart. -/
def projMap (g : X ≃ₗ[ℝ] X) (z : V) : V := readV (project g (affineChart z) - o)

theorem tau_project (g : X ≃ₗ[ℝ] X) (x : X) (h : tau (g x) ≠ 0) : tau (project g x) = 1 := by
  unfold project
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h]

theorem affineChart_projMap (m : Bool) (g : X ≃ₗ[ℝ] X) (hg : ∀ y, g y ∈ cone m ↔ y ∈ cone m)
    (z : V) (hz : z ∈ chartDomain m) :
    affineChart (projMap g z) = project g (affineChart z) := by
  have hp := (tau_pos_cone m _ ((hg _).mpr hz)).ne'
  have h0 : tau (project g (affineChart z) - o) = 0 := by
    rw [map_sub, tau_project g _ hp, tau_o, sub_self]
  rw [affineChart_eq, projMap, tang_read_eq h0, add_sub_cancel]

theorem project_mem_cone (m : Bool) (g : X ≃ₗ[ℝ] X) (hg : ∀ y, g y ∈ cone m ↔ y ∈ cone m)
    (x : X) (hx : x ∈ cone m) : project g x ∈ cone m :=
  (cone_smul_pos m _ (inv_pos.mpr (tau_pos_cone m _ ((hg x).mpr hx))) _).mpr ((hg x).mpr hx)

theorem projMap_mem (m : Bool) (g : X ≃ₗ[ℝ] X) (hg : ∀ y, g y ∈ cone m ↔ y ∈ cone m)
    (z : V) (hz : z ∈ chartDomain m) : projMap g z ∈ chartDomain m := by
  change affineChart (projMap g z) ∈ cone m
  rw [affineChart_projMap m g hg z hz]
  exact project_mem_cone m g hg _ hz

theorem symm_preserves (m : Bool) (g : X ≃ₗ[ℝ] X) (hg : ∀ y, g y ∈ cone m ↔ y ∈ cone m) :
    ∀ y, g.symm y ∈ cone m ↔ y ∈ cone m := by
  intro y
  rw [← hg, g.apply_symm_apply]

theorem project_symm_project (g : X ≃ₗ[ℝ] X) (x : X) (hx : tau x = 1) (h : tau (g x) ≠ 0) :
    project g.symm (project g x) = x := by
  unfold project
  rw [map_smul, g.symm_apply_apply, map_smul, hx, smul_eq_mul, mul_one, inv_inv, smul_smul,
    mul_inv_cancel₀ h, one_smul]

theorem projMap_symm (m : Bool) (g : X ≃ₗ[ℝ] X) (hg : ∀ y, g y ∈ cone m ↔ y ∈ cone m)
    (z : V) (hz : z ∈ chartDomain m) : projMap g.symm (projMap g z) = z := by
  have hp := (tau_pos_cone m _ ((hg _).mpr hz)).ne'
  rw [projMap, affineChart_projMap m g hg z hz, project_symm_project g _ (tau_affineChart z) hp,
    affineChart_eq, add_sub_cancel_left, read_tang]

/-- The projective map carries the ball around `p` onto the ball around the image of `p`. -/
theorem projMap_image_ball (m : Bool) (g : X ≃ₗ[ℝ] X) (hg : ∀ y, g y ∈ cone m ↔ y ∈ cone m)
    (p : V) (hp : p ∈ chartDomain m) (r : ℝ) :
    projMap g '' ballAt m p r = ballAt m (projMap g p) r := by
  ext w
  constructor
  · rintro ⟨z, ⟨hz, hd⟩, rfl⟩
    refine ⟨projMap_mem m g hg z hz, ?_⟩
    rwa [affineChart_projMap m g hg z hz, affineChart_projMap m g hg p hp,
      hilbertDistance_project m g hg _ _ hp hz]
  · rintro ⟨hw, hd⟩
    have hs := symm_preserves m g hg
    refine ⟨projMap g.symm w, ⟨projMap_mem m g.symm hs w hw, ?_⟩, ?_⟩
    · have h := hilbertDistance_project m g.symm hs _ _ (projMap_mem m g hg p hp) hw
      rw [← affineChart_projMap m g.symm hs w hw,
        ← affineChart_projMap m g.symm hs _ (projMap_mem m g hg p hp),
        projMap_symm m g hg p hp] at h
      rwa [h]
    · exact projMap_symm m g.symm hs w hw

/-! ### Its derivative, and the transport of the indicatrices -/

/-- `g` rescaled so that it sends the section point `x` to the section. -/
def rescale (g : X ≃ₗ[ℝ] X) (x : X) (h : tau (g x) ≠ 0) : X ≃ₗ[ℝ] X :=
  g.trans (LinearEquiv.smulOfNeZero ℝ X (tau (g x))⁻¹ (inv_ne_zero h))

theorem rescale_apply (g : X ≃ₗ[ℝ] X) (x : X) (h : tau (g x) ≠ 0) (y : X) :
    rescale g x h y = (tau (g x))⁻¹ • g y := rfl

theorem projectiveDerivative_eq (h : X →ₗ[ℝ] X) (x : X) (hx : tau x = 1) (z : V) :
    projectiveDerivative h x z = readV (h (tang z) - tau (h (tang z)) • x) := by
  rw [← read_tang (projectiveDerivative h x z), tang_projectiveDerivative h x hx]
  rfl

/-- The chain rule for the tangent maps. -/
theorem projectiveDerivative_comp (h k : X →ₗ[ℝ] X) (x y : X) (hx : tau x = 1) (hy : tau y = 1)
    (hxy : h x = y) (z : V) :
    projectiveDerivative h y (projectiveDerivative k x z) =
      projectiveDerivative (h.comp k) y z := by
  rw [projectiveDerivative_eq h y hy, tang_projectiveDerivative k x hx,
    projectiveDerivative_eq _ y hy]
  congr 1
  simp only [LinearMap.comp_apply, map_sub, map_smul, hxy, hy, smul_eq_mul, mul_one, sub_smul]
  abel

theorem hasFDerivAt_projMap (g : X ≃ₗ[ℝ] X) (z : V) (h : tau (g (affineChart z)) ≠ 0) :
    HasFDerivAt (projMap g)
      (LinearMap.toContinuousLinearMap (projectiveDerivative
        (rescale g (affineChart z) h).toLinearMap (project g (affineChart z)))) z := by
  let A : V →L[ℝ] X := LinearMap.toContinuousLinearMap (g.toLinearMap.comp tang)
  let B : V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (tau.comp (g.toLinearMap.comp tang))
  let R : X →L[ℝ] V := LinearMap.toContinuousLinearMap readV
  have hA : HasFDerivAt (fun y : V => g (affineChart y)) A z := by
    have := A.hasFDerivAt (x := z) |>.const_add (g o)
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    change g (o + tang y) = g o + g (tang y)
    rw [map_add]
  have hB : HasFDerivAt (fun y : V => tau (g (affineChart y))) B z := by
    have := B.hasFDerivAt (x := z) |>.const_add (tau (g o))
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    change tau (g (o + tang y)) = tau (g o) + tau (g (tang y))
    rw [map_add, map_add]
  have hI := (hasDerivAt_inv h).comp_hasFDerivAt z hB
  have hS := (hI.smul hA).sub_const (o : X)
  have hF := R.hasFDerivAt.comp z hS
  refine HasFDerivAt.congr_fderiv hF ?_
  apply ContinuousLinearMap.ext
  intro w
  change readV ((tau (g (affineChart z)))⁻¹ • g (tang w) +
    (-(tau (g (affineChart z)) ^ 2)⁻¹ • tau (g (tang w))) • g (affineChart z)) =
    projectiveDerivative _ _ w
  rw [projectiveDerivative_eq _ _ (tau_project g _ h)]
  congr 1
  change _ = (tau (g (affineChart z)))⁻¹ • g (tang w) -
    tau ((tau (g (affineChart z)))⁻¹ • g (tang w)) • (tau (g (affineChart z)))⁻¹ • g (affineChart z)
  rw [sub_eq_add_neg, map_smul, smul_smul, ← neg_smul]
  congr 2
  simp only [smul_eq_mul]
  field_simp

/-- Between two arbitrary points of the section, the tangent map of a cone automorphism is
invertible and multiplies the indicatrix volume by the absolute value of its determinant. -/
theorem indicatrix_volume_between (m : Bool) (h : X ≃ₗ[ℝ] X)
    (hh : ∀ y, h y ∈ cone m ↔ y ∈ cone m) (x y : X) (hx : x ∈ cone m) (htx : tau x = 1)
    (hty : tau y = 1) (hxy : h x = y) :
    LinearMap.det (projectiveDerivative h.toLinearMap y) ≠ 0 ∧
    volume (indicatrixAt m y) =
      ENNReal.ofReal |LinearMap.det (projectiveDerivative h.toLinearMap y)| *
        volume (indicatrixAt m x) := by
  obtain ⟨k, hk, hkc⟩ := homogeneous_cone_at_base m x hx
  have hC : projectiveDerivative (k.trans h).toLinearMap y =
      (projectiveDerivative h.toLinearMap y).comp (projectiveDerivative k.toLinearMap x) := by
    apply LinearMap.ext
    intro z
    exact (projectiveDerivative_comp h.toLinearMap k.toLinearMap x y htx hty hxy z).symm
  have hko : (k.trans h) o = y := by
    change h (k o) = y
    rw [hk, hxy]
  have hD : LinearMap.det (projectiveDerivative (k.trans h).toLinearMap y) ≠ 0 := by
    rw [derivative_det _ y hty hko, ← LinearEquiv.coe_det]
    exact Units.ne_zero _
  have hkh : ∀ z, (k.trans h) z ∈ cone m ↔ z ∈ cone m := fun z => (hh (k z)).trans (hkc z)
  have hp := proper_gauge_at_center cone_iff_schur m
  refine ⟨fun h0 => hD (by rw [hC, LinearMap.det_comp, h0, zero_mul]), ?_⟩
  let : (volume : Measure V).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [← Measure.addHaar_image_linearMap, ← indicatrix_image_of_aut m k hkc x htx hk hp,
    ← indicatrix_image_of_aut m (k.trans h) hkh y hty hko hp, hC, ← Set.image_comp]
  rfl

/-- The density transforms with the Jacobian of the projective map. -/
theorem busemannDensity_projMap (k : ℝ≥0∞) (m : Bool) (g : X ≃ₗ[ℝ] X)
    (hg : ∀ y, g y ∈ cone m ↔ y ∈ cone m) (z : V) (hz : z ∈ chartDomain m)
    (h : tau (g (affineChart z)) ≠ 0) :
    ENNReal.ofReal |LinearMap.det (projectiveDerivative
        (rescale g (affineChart z) h).toLinearMap (project g (affineChart z)))| *
      busemannDensity k m (projMap g z) = busemannDensity k m z := by
  have hp := tau_pos_cone m _ ((hg _).mpr hz)
  have hresc : ∀ y, rescale g (affineChart z) h y ∈ cone m ↔ y ∈ cone m := fun y =>
    (cone_smul_pos m _ (inv_pos.mpr hp) _).trans (hg y)
  obtain ⟨h0, hv⟩ := indicatrix_volume_between m (rescale g (affineChart z) h) hresc
    (affineChart z) (project g (affineChart z)) hz (tau_affineChart z) (tau_project g _ h) rfl
  have hz' : affineChart (projMap g z) ∈ cone m := projMap_mem m g hg z hz
  have hz0 : affineChart z ∈ cone m := hz
  unfold busemannDensity
  rw [ite_eq_left hz', ite_eq_left hz0, affineChart_projMap m g hg z hz, hv, ← mul_div_assoc]
  exact ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.mpr (abs_pos.mpr h0)).ne'
    ENNReal.ofReal_ne_top

/-! ### Measurability of the balls -/

theorem proper_gauge (m : Bool) (x : X) (hx : x ∈ cone m) (y : X) :
    (gaugeSet m x y).Nonempty ∧ BddBelow (gaugeSet m x y) := by
  obtain ⟨k, hk, hkc⟩ := homogeneous_cone_at_base m x hx
  have h := gaugeSet_aut m k hkc o (k.symm y)
  rw [hk, k.apply_symm_apply] at h
  rw [h]
  exact proper_gauge_at_center cone_iff_schur m _

theorem measurable_sInf_family {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] (G : α → Set ℝ) (hG : ∀ a, (G a).Nonempty ∧ BddBelow (G a))
    (ho : ∀ t : ℝ, IsOpen {a | t ∈ G a}) : Measurable fun a => sInf (G a) := by
  apply measurable_of_Iio
  intro s
  have he : (fun a => sInf (G a)) ⁻¹' Iio s = ⋃ t ∈ Iio s, {a | t ∈ G a} := by
    ext a
    simp only [mem_preimage, mem_Iio, mem_iUnion, mem_ofPred_eq, exists_prop]
    rw [csInf_lt_iff (hG a).2 (hG a).1]
    exact ⟨fun ⟨t, h1, h2⟩ => ⟨t, h2, h1⟩, fun ⟨t, h1, h2⟩ => ⟨t, h2, h1⟩⟩
  rw [he]
  exact (isOpen_biUnion fun t _ => ho t).measurableSet

theorem continuous_affineChart : Continuous (affineChart : V → X) :=
  continuous_const.add tang.continuous_of_finiteDimensional

theorem measurableSet_ballAt (m : Bool) (p : V) (hp : p ∈ chartDomain m) (r : ℝ) :
    MeasurableSet (ballAt m p r) := by
  have hc : Continuous fun z : chartDomain m => affineChart z.1 :=
    continuous_affineChart.comp continuous_subtypeVal
  have h1 : Measurable fun z : chartDomain m =>
      sInf (gaugeSet m (affineChart p) (affineChart z.1)) :=
    measurable_sInf_family _ (fun z => proper_gauge m _ hp _) fun t =>
      (cone_open m).preimage (continuous_const.sub hc)
  have h2 : Measurable fun z : chartDomain m =>
      sInf (gaugeSet m (affineChart z.1) (affineChart p)) :=
    measurable_sInf_family _ (fun z => proper_gauge m _ z.2 _) fun t =>
      (cone_open m).preimage ((hc.const_smul t).sub continuous_const)
  have h3 : Measurable fun z : chartDomain m =>
      hilbertDistance m (affineChart p) (affineChart z.1) :=
    (Real.measurable_log.comp (h1.mul h2)).div_const 2
  have h4 := (h3 (measurableSet_Iio (a := r)))
  have he : ballAt m p r = Subtype.val '' ((fun z : chartDomain m =>
      hilbertDistance m (affineChart p) (affineChart z.1)) ⁻¹' Iio r) := by
    ext z
    constructor
    · rintro ⟨hz, hd⟩
      exact ⟨⟨z, hz⟩, hd, rfl⟩
    · rintro ⟨w, hd, rfl⟩
      exact ⟨w.2, hd⟩
  rw [he]
  exact (open_chartDomain m).measurableSet.subtype_image h4

/-! ### Independence of the centre -/

/-- The Busemann volume of a ball does not change under a projective automorphism. -/
theorem busemannProfileAt_projMap (k : ℝ≥0∞) (m : Bool) (g : X ≃ₗ[ℝ] X)
    (hg : ∀ y, g y ∈ cone m ↔ y ∈ cone m) (p : V) (hp : p ∈ chartDomain m) (r : ℝ) :
    busemannProfileAt k m (projMap g p) r = busemannProfileAt k m p r := by
  classical
  let : (volume : Measure V).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hτ (z : V) (hz : z ∈ ballAt m p r) : tau (g (affineChart z)) ≠ 0 :=
    (tau_pos_cone m _ ((hg _).mpr hz.1)).ne'
  let D (z : V) : V →L[ℝ] V := if h : tau (g (affineChart z)) ≠ 0 then
    LinearMap.toContinuousLinearMap (projectiveDerivative
      (rescale g (affineChart z) h).toLinearMap (project g (affineChart z))) else 0
  have hmeas := measurableSet_ballAt m p hp r
  have hD : ∀ z ∈ ballAt m p r, HasFDerivWithinAt (projMap g) (D z) (ballAt m p r) z := by
    intro z hz
    have h := hasFDerivAt_projMap g z (hτ z hz)
    simp only [D, dite_eq_left (hτ z hz)]
    exact h.hasFDerivWithinAt
  have hinj : InjOn (projMap g) (ballAt m p r) := by
    intro z hz w hw he
    rw [← projMap_symm m g hg z hz.1, he, projMap_symm m g hg w hw.1]
  unfold busemannProfileAt
  rw [withDensity_apply', withDensity_apply', ← projMap_image_ball m g hg p hp r,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hmeas hD hinj]
  apply setLIntegral_congr_fun hmeas
  intro z hz
  have h := busemannDensity_projMap k m g hg z hz.1 (hτ z hz)
  simp only [D, dite_eq_left (hτ z hz)]
  exact h

/-- In each of the two domains the volume of a ball does not depend on its centre. -/
theorem busemannProfileAt_eq_center (k : ℝ≥0∞) (m : Bool) (p : Slice ℝ) (r : ℝ)
    (hp : p ∈ chartDomain m) : busemannProfileAt k m p r = busemannProfile k m r := by
  obtain ⟨g, hgo, hg⟩ := homogeneous_cone_at_base m (affineChart p) hp
  have h0 : projMap g 0 = p := by
    rw [projMap, affineChart_zero, project, hgo, tau_affineChart, inv_one, one_smul,
      affineChart_eq, add_sub_cancel_left, read_tang]
  rw [← busemannProfileAt_zero, ← busemannProfileAt_projMap k m g hg 0 (center_chartDomain m) r, h0]

/-- Balls of equal radius have equal Busemann volume, for every centre in the first domain and
every centre in the second domain. -/
theorem all_centres (k : ℝ≥0∞) (p p' : Slice ℝ) (r : ℝ)
    (hp : p ∈ chartDomain true) (hp' : p' ∈ chartDomain false) :
    busemannProfileAt k true p r = busemannProfileAt k false p' r := by
  rw [busemannProfileAt_eq_center k true p r hp, busemannProfileAt_eq_center k false p' r hp',
    identical_busemann_profiles]

/-- The two marked chart neighborhoods are nonempty bounded open convex domains of dimension 22,
with the classical Hilbert metric and Finsler norm. For every radius, every centre in the first
domain and every centre in the second one, the Hilbert balls have the same Busemann volume.
No projective equivalence of the two domains exists. -/
theorem vernicos_yang_all_centres :
    Module.finrank ℝ (Slice ℝ) = 22 ∧
      (∀ m : Bool, (0 : Slice ℝ) ∈ chartDomain m ∧
        IsOpen (chartDomain m) ∧ Convex ℝ (chartDomain m) ∧ Bornology.IsBounded (chartDomain m)) ∧
      (∀ m : Bool, ClassicalChordModel m) ∧
      (∀ (k : ℝ≥0∞) (r : ℝ), ∀ p ∈ chartDomain true, ∀ p' ∈ chartDomain false,
        busemannProfileAt k true p r = busemannProfileAt k false p' r) ∧
      (¬ ∃ g : Point ℝ ≃ₗ[ℝ] Point ℝ, ProjectiveSectionEquiv false true g) := by
  obtain ⟨h1, h2, h3, -, h5⟩ := vernicos_yang_question_two
  exact ⟨h1, h2, h3, fun k r p hp p' hp' => all_centres k p p' r hp hp', h5⟩

/-! ### Sanity checks: the volumes are neither zero nor infinite -/

theorem hilbertDistance_self (m : Bool) (x : X) (hx : x ∈ cone m) : hilbertDistance m x x = 0 := by
  have h : gaugeSet m x x = Ioi 1 := by
    ext t
    change t • x - x ∈ cone m ↔ 1 < t
    have he : t • x - x = (t - 1) • x := by rw [sub_smul, one_smul]
    rw [he]
    constructor
    · intro h
      have h1 := tau_pos_cone m _ h
      rw [map_smul, smul_eq_mul] at h1
      exact sub_pos.mp (pos_of_mul_pos_left h1 (tau_pos_cone m x hx).le)
    · intro h
      exact (cone_smul_pos m _ (sub_pos.mpr h) x).mpr hx
  change Real.log (sInf (gaugeSet m x x) * sInf (gaugeSet m x x)) / 2 = 0
  rw [h, csInf_Ioi, one_mul, Real.log_one, zero_div]

theorem centre_mem_ballAt (m : Bool) (p : V) (hp : p ∈ chartDomain m) (r : ℝ) (hr : 0 < r) :
    p ∈ ballAt m p r :=
  ⟨hp, by rwa [hilbertDistance_self m _ hp]⟩

/-- If `R y - x` lies in the cone, then the indicatrix at `y` contains the one at `x` scaled by
`1/R`. -/
theorem indicatrix_compare (m : Bool) (x y : X) (hx : x ∈ cone m) (hy : y ∈ cone m)
    (htx : tau x = 1) (R : ℝ) (hR : 0 < R) (h : R • y - x ∈ cone m) :
    ENNReal.ofReal (R⁻¹ ^ 22) * volume (indicatrixAt m x) ≤ volume (indicatrixAt m y) := by
  have hG (z : X) (hz : tau z = 0) : directionalGauge m y (R⁻¹ • z) ≤ directionalGauge m x z := by
    have h1 := directionalGauge_smul m y z 1 R⁻¹ one_pos (inv_pos.mpr hR)
    rw [one_smul, inv_one, mul_one] at h1
    rw [h1, inv_mul_le_iff₀ hR, ← smul_eq_mul]
    change sInf (gaugeSet m y z) ≤ R • sInf (gaugeSet m x z)
    rw [← Real.sInf_smul_of_nonneg hR.le]
    refine csInf_le_csInf (proper_gauge m y hy z).2 ((proper_gauge m x hx z).1.image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    have ht0 := threshold_tangent_pos m x z htx hz ht
    have he : (R • t) • y - z = t • (R • y - x) + (t • x - z) := by
      rw [smul_sub, smul_smul, smul_eq_mul, mul_comm R t]
      abel
    change (R • t) • y - z ∈ cone m
    rw [he]
    exact cone_add_real m _ _ ((cone_smul_pos m t ht0 _).mpr h) ht
  have hsub : (R⁻¹ : ℝ) • indicatrixAt m x ⊆ indicatrixAt m y := by
    rintro _ ⟨z, hz, rfl⟩
    change hilbertTangentNorm m x (tang z) < 1 at hz
    change hilbertTangentNorm m y (tang (R⁻¹ • z)) < 1
    refine lt_of_le_of_lt ?_ hz
    have h1 := hG (tang z) (tau_tang z)
    have h2 := hG (-tang z) (by rw [map_neg, tau_tang, neg_zero])
    unfold hilbertTangentNorm
    rw [map_smul, ← smul_neg]
    linarith
  let : (volume : Measure V).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have h3 := measure_mono (μ := (volume : Measure V)) hsub
  rwa [Measure.addHaar_smul, chart_dimension, abs_of_pos (by positivity)] at h3

theorem busemannProfileAt_lt_top (k : ℝ≥0∞) (hk : k ≠ ∞) (m : Bool) (p : V)
    (hp : p ∈ chartDomain m) (r : ℝ) : busemannProfileAt k m p r < ∞ := by
  let : (volume : Measure V).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let R := Real.exp (r * 2)
  have hR : 0 < R := Real.exp_pos _
  let c := ENNReal.ofReal (R⁻¹ ^ 22) * volume (indicatrixAt m (affineChart p))
  have hc : c ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    (indicatrix_pos_finite m _ hp (tau_affineChart p)).1.ne'
  have hb : ∀ z ∈ ballAt m p r, busemannDensity k m z ≤ k / c := by
    rintro z ⟨hz, hd⟩
    have hz1 := proper_gauge m _ hz (affineChart p)
    have hp1 := proper_gauge m _ hp (affineChart z)
    have h1 : 1 ≤ directionalGauge m (affineChart p) (affineChart z) :=
      le_csInf hp1.1 fun t ht =>
        (threshold_unit_trace m _ _ (tau_affineChart p) (tau_affineChart z) ht).le
    have h2 : 1 ≤ directionalGauge m (affineChart z) (affineChart p) :=
      le_csInf hz1.1 fun t ht =>
        (threshold_unit_trace m _ _ (tau_affineChart z) (tau_affineChart p) ht).le
    have h3 : directionalGauge m (affineChart p) (affineChart z) *
        directionalGauge m (affineChart z) (affineChart p) < R :=
      (Real.log_lt_iff_lt_exp (by positivity)).mp ((div_lt_iff₀ two_pos).mp hd)
    have h4 : directionalGauge m (affineChart z) (affineChart p) < R :=
      lt_of_le_of_lt (le_mul_of_one_le_left (by linarith) h1) h3
    obtain ⟨t, ht, htR⟩ := (csInf_lt_iff hz1.2 hz1.1).mp h4
    have hcone : R • affineChart z - affineChart p ∈ cone m := by
      have he : R • affineChart z - affineChart p =
          (R - t) • affineChart z + (t • affineChart z - affineChart p) := by
        rw [sub_smul]
        abel
      rw [he]
      exact cone_add_real m _ _ ((cone_smul_pos m _ (sub_pos.mpr htR) _).mpr hz) ht
    unfold busemannDensity
    rw [ite_eq_left hz]
    exact ENNReal.div_le_div_left (indicatrix_compare m _ _ hp hz (tau_affineChart p) R hR hcone) _
  unfold busemannProfileAt
  rw [withDensity_apply']
  refine (setLIntegral_mono' (measurableSet_ballAt m p hp r) hb).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top (ENNReal.div_lt_top hk hc)
    ((measure_mono (show ballAt m p r ⊆ chartDomain m from fun z hz => hz.1)).trans_lt (chartDomain_bounded m).measure_lt_top)

theorem busemannProfileAt_pos (k : ℝ≥0∞) (hk : k ≠ 0) (m : Bool) (p : V)
    (hp : p ∈ chartDomain m) (r : ℝ) (hr : 0 < r) : 0 < busemannProfileAt k m p r := by
  let : (volume : Measure V).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let R := Real.exp (r / 2)
  have hR : 0 < R := Real.exp_pos _
  have hR1 : 1 < R := Real.one_lt_exp_iff.mpr (by linarith)
  let U : Set V := {z | z ∈ chartDomain m ∧ R • affineChart p - affineChart z ∈ cone m ∧
    R • affineChart z - affineChart p ∈ cone m}
  have hU : IsOpen U := (open_chartDomain m).inter
    (((cone_open m).preimage (continuous_const.sub continuous_affineChart)).inter
      ((cone_open m).preimage ((continuous_affineChart.const_smul R).sub continuous_const)))
  have hpU : p ∈ U := by
    have h : R • affineChart p - affineChart p ∈ cone m := by
      have he : R • affineChart p - affineChart p = (R - 1) • affineChart p := by
        rw [sub_smul, one_smul]
      rw [he]
      exact (cone_smul_pos m _ (sub_pos.mpr hR1) _).mpr hp
    exact ⟨hp, h, h⟩
  have hUb : U ⊆ ballAt m p r := by
    rintro z ⟨hz, h1, h2⟩
    refine ⟨hz, ?_⟩
    have hz1 := proper_gauge m _ hz (affineChart p)
    have hp1 := proper_gauge m _ hp (affineChart z)
    have h3 : 1 ≤ directionalGauge m (affineChart p) (affineChart z) :=
      le_csInf hp1.1 fun t ht =>
        (threshold_unit_trace m _ _ (tau_affineChart p) (tau_affineChart z) ht).le
    have h4 : 1 ≤ directionalGauge m (affineChart z) (affineChart p) :=
      le_csInf hz1.1 fun t ht =>
        (threshold_unit_trace m _ _ (tau_affineChart z) (tau_affineChart p) ht).le
    have h5 : directionalGauge m (affineChart p) (affineChart z) ≤ R := csInf_le hp1.2 h1
    have h6 : directionalGauge m (affineChart z) (affineChart p) ≤ R := csInf_le hz1.2 h2
    have h7 := mul_le_mul h5 h6 (by linarith) hR.le
    have h8 := Real.log_le_log (by positivity) h7
    have h9 : Real.log (R * R) = r := by
      rw [← Real.exp_add, Real.log_exp]
      ring
    unfold hilbertDistance
    linarith
  let c := volume (indicatrixAt m (affineChart p)) / ENNReal.ofReal (R⁻¹ ^ 22)
  have hR0 : ENNReal.ofReal (R⁻¹ ^ 22) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hc : c ≠ ∞ :=
    (ENNReal.div_lt_top (indicatrix_pos_finite m _ hp (tau_affineChart p)).2.ne hR0).ne
  have hb : ∀ z ∈ U, k / c ≤ busemannDensity k m z := by
    rintro z ⟨hz, h1, h2⟩
    have hz' : affineChart z ∈ cone m := hz
    unfold busemannDensity
    rw [ite_eq_left hz']
    apply ENNReal.div_le_div_left
    rw [ENNReal.le_div_iff_mul_le (Or.inl hR0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact indicatrix_compare m _ _ hz hp (tau_affineChart z) R hR h1
  have h1 : 0 < k / c * volume U :=
    ENNReal.mul_pos (ENNReal.div_pos hk hc).ne' (hU.measure_pos _ ⟨p, hpU⟩).ne'
  refine h1.trans_le ?_
  unfold busemannProfileAt
  rw [withDensity_apply', ← setLIntegral_const]
  exact (setLIntegral_mono' hU.measurableSet hb).trans (lintegral_mono_set hUb)

end
end HilbertQ2

#print axioms HilbertQ2.busemannProfileAt_zero
#print axioms HilbertQ2.busemannProfileAt_eq_center
#print axioms HilbertQ2.all_centres
#print axioms HilbertQ2.vernicos_yang_all_centres
#print axioms HilbertQ2.busemannProfileAt_lt_top
#print axioms HilbertQ2.busemannProfileAt_pos
