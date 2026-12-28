import CubeComparator
import ChartMeasure

set_option warningAsError true
open scoped BigOperators ENNReal
open Set MeasureTheory WithLp
namespace YangJohn.IntrinsicCube
open LYZSymmetry YangJohn.ChartMeasure
open YangJohn.CubeComparator

noncomputable section

def ortho : X ≃ᵐ EuclideanH :=
  (MeasurableEquiv.toLp 2 X).trans ob.measurableEquiv.symm

theorem ortho_volume : MeasurePreserving ortho volume volume :=
  ob.measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp (Fin 5))

theorem ortho_inner (x y : X) : inner ℝ (ortho x) (ortho y) = ∑ i, x i * y i := by
  change inner ℝ (ob.repr.symm (toLp 2 x)) (ob.repr.symm (toLp 2 y)) = _
  rw [ob.repr.symm.inner_map_map, PiLp.inner_apply]
  simp [mul_comm]

def intrinsicPolar (S : Set EuclideanH) : Set EuclideanH :=
  {y | ∀ x ∈ S, inner ℝ x y ≤ 1}

def intrinsicCube : Set EuclideanH := ortho '' cube

theorem intrinsicCubePolar : intrinsicPolar intrinsicCube = ortho '' (polar cube) := by
  ext v
  constructor
  · intro hv
    let y := ortho.symm v
    have hy : ortho y = v := ortho.apply_symm_apply v
    refine ⟨y, ?_, hy⟩
    intro x hx
    rw [← ortho_inner, hy]
    exact hv (ortho x) ⟨x,hx,rfl⟩
  · rintro ⟨y,hy,rfl⟩ _ ⟨x,hx,rfl⟩
    rw [ortho_inner]
    exact hy x hx

theorem ortho_img_volume (S : Set X) (hS : MeasurableSet S) : volume (ortho '' S) = volume S := by
  have hm : MeasurableSet (ortho '' S) := ortho.measurableSet_image.mpr hS
  simpa only [ortho.injective.preimage_image] using
    (ortho_volume.measure_preimage hm.nullMeasurableSet).symm

theorem cubeVolume : volume intrinsicCube = ENNReal.ofReal 32 := by
  rw [intrinsicCube, ortho_img_volume cube (by exact measurableSet_Icc), volume_cube]

theorem cubePolarVolume : volume (intrinsicPolar intrinsicCube) = ENNReal.ofReal (32/120 : ℝ) := by
  rw [intrinsicCubePolar, polar_cube, ortho_img_volume, volume_crossPolytope]
  exact (isClosed_le (by fun_prop) continuous_const).measurableSet

theorem actualCubeMahlerProduct :
    (volume intrinsicCube).toReal * (volume (intrinsicPolar intrinsicCube)).toReal = (128/15 : ℝ) := by
  rw [cubeVolume, cubePolarVolume, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  norm_num

def orthoLinear : X ≃L[ℝ] EuclideanH :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 => ℝ)).symm.trans
    ob.repr.symm.toContinuousLinearEquiv

theorem orthoLinear_apply (x : X) : orthoLinear x = ortho x := rfl

theorem intrinsicCube_convex : Convex ℝ intrinsicCube := by
  change Convex ℝ (orthoLinear.toLinearEquiv.toLinearMap '' cube)
  exact (convex_Icc _ _).linear_image _

theorem intrinsicCube_compact : IsCompact intrinsicCube := by
  change IsCompact (orthoLinear '' cube)
  exact isCompact_Icc.image orthoLinear.continuous

theorem intrinsicCube_origin_interior : (0 : EuclideanH) ∈ interior intrinsicCube := by
  have h : (0 : X) ∈ interior cube := by
    change (0 : X) ∈ interior (Icc (-1 : X) 1)
    rw [← Set.pi_univ_Icc, interior_pi_set Set.finite_univ]
    simp [interior_Icc]
  have hh : interior (orthoLinear '' cube) = orthoLinear '' interior cube :=
    (orthoLinear.toHomeomorph.image_interior cube).symm
  change 0 ∈ interior (orthoLinear '' cube)
  rw [hh]
  exact ⟨0, h, map_zero _⟩

theorem intrinsicCube_origin_symmetric {x : EuclideanH} (hx : x ∈ intrinsicCube) :
    -x ∈ intrinsicCube := by
  change x ∈ orthoLinear '' cube at hx
  obtain ⟨y,hy,rfl⟩ := hx
  change -orthoLinear y ∈ orthoLinear '' cube
  refine ⟨-y, ?_, map_neg _ _⟩
  constructor
  · intro i
    have hi := hy.2 i
    change y i ≤ 1 at hi
    change -1 ≤ -y i
    linarith
  · intro i
    have hi := hy.1 i
    change -1 ≤ y i at hi
    change -y i ≤ 1
    linarith

#print axioms intrinsicCube_origin_interior

#print axioms actualCubeMahlerProduct

end
end YangJohn.IntrinsicCube
