import PolarIntrinsic
import IntrinsicCube

set_option warningAsError true
open scoped BigOperators ENNReal
open Set MeasureTheory
namespace YangJohn.MahlerWitness
open LYZSymmetry YangJohn.PolarIntrinsic YangJohn.IntrinsicCube YangJohn.ChartMeasure

noncomputable section

def admissible (S : Set EuclideanH) : Prop :=
  IsCompact S ∧ Convex ℝ S ∧ (0 : EuclideanH) ∈ interior S ∧
    ∀ x ∈ S, -x ∈ S

def volumeProduct (S : Set EuclideanH) : ℝ :=
  volume.real S * volume.real (intrinsicPolar S)

def IsMinimizer (S : Set EuclideanH) : Prop :=
  admissible S ∧ ∀ T, admissible T → volumeProduct S ≤ volumeProduct T

theorem cube_admissible : admissible intrinsicCube :=
  ⟨intrinsicCube_compact, intrinsicCube_convex, intrinsicCube_origin_interior,
    fun _ hx => intrinsicCube_origin_symmetric hx⟩

def sumX : (Fin 5 → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.mul_sum]

theorem projectedBody_eq :
    YangJohn.CubeSlab.projectedBody =
      Icc (-1 : Fin 5 → ℝ) 1 ∩ sumX ⁻¹' Icc (-1 : ℝ) 1 := rfl

theorem body_admissible : admissible body := by
  have hBody : body = chart '' YangJohn.CubeSlab.projectedBody := by
    rw [body_is_image, YangJohn.PolarOrder.chartBody_eq_projectedBody]
  have hAlt : body = chartE.toContinuousLinearEquiv ''
      (Icc (-1 : Fin 5 → ℝ) 1 ∩ sumX ⁻¹' Icc (-1 : ℝ) 1) := by
    rw [hBody, projectedBody_eq]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hAlt]
    exact (isCompact_Icc.inter_right (isClosed_Icc.preimage sumX.continuous_of_finiteDimensional)).image
      chartE.toContinuousLinearEquiv.continuous
  · rw [hBody, projectedBody_eq]
    exact ((convex_Icc _ _).inter ((convex_Icc _ _).linear_preimage sumX)).linear_image chart
  · let U : Set (Fin 5 → ℝ) := (univ : Set (Fin 5)).pi (fun _ => Ioo (-1 : ℝ) 1) ∩
      sumX ⁻¹' Ioo (-1 : ℝ) 1
    have hU : IsOpen U :=
      (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo).inter
        (isOpen_Ioo.preimage sumX.continuous_of_finiteDimensional)
    have hs : chartE.toContinuousLinearEquiv '' U ⊆ body := by
      rw [hAlt]
      apply Set.image_mono
      intro x hx
      exact ⟨⟨fun i => (hx.1 i (mem_univ i)).1.le, fun i => (hx.1 i (mem_univ i)).2.le⟩,
        ⟨hx.2.1.le, hx.2.2.le⟩⟩
    apply (mem_interior_iff_mem_nhds).mpr
    have h0 : (0 : EuclideanH) ∈ chartE.toContinuousLinearEquiv '' U := by
      refine ⟨0, ?_, map_zero _⟩
      simp [U]
    exact Filter.mem_of_superset
      ((chartE.toContinuousLinearEquiv.toHomeomorph.isOpenMap U hU).mem_nhds h0) hs
  · intro x hx
    exact LYZGeometry.neg_K hx

#print axioms body_admissible

theorem cube_volumeProduct : volumeProduct intrinsicCube = (128/15 : ℝ) :=
  actualCubeMahlerProduct

theorem body_volumeProduct : volumeProduct body = (44/5 : ℝ) :=
  hypersimplex_product

theorem body_strict_gap : volumeProduct intrinsicCube < volumeProduct body := by
  rw [cube_volumeProduct, body_volumeProduct]
  norm_num

theorem body_not_Mahler_minimizer : ¬ IsMinimizer body := by
  intro h
  exact (not_le_of_gt body_strict_gap) (h.2 intrinsicCube cube_admissible)

#print axioms body_strict_gap
#print axioms body_not_Mahler_minimizer

end
end YangJohn.MahlerWitness
