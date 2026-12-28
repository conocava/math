import LYZSymmetry
import CubeSlab
import Mathlib.LinearAlgebra.Matrix.SchurComplement

set_option warningAsError true
open scoped BigOperators ENNReal Matrix RealInnerProductSpace
open Set MeasureTheory WithLp
namespace YangJohn.ChartMeasure
open LYZSymmetry YangJohn.CubeSlab

noncomputable section

def chartRaw (x : X) : Fin 6 → ℝ := Fin.snoc x (-∑ i, x i)

theorem chartRaw_sum (x : X) : ∑ j, chartRaw x j = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp only [chartRaw, Fin.snoc_castSucc, Fin.snoc_last, add_neg_cancel]

def chart : X →ₗ[ℝ] EuclideanH where
  toFun x := ⟨toLp 2 (chartRaw x), chartRaw_sum x⟩
  map_add' x y := by
    apply Subtype.ext
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · change chartRaw (x+y) (Fin.last 5) = chartRaw x (Fin.last 5) + chartRaw y (Fin.last 5)
      simp only [chartRaw, Fin.snoc_last, Pi.add_apply, Finset.sum_add_distrib]
      ring
    · simp [chartRaw]
  map_smul' r x := by
    apply Subtype.ext
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · change chartRaw (r • x) (Fin.last 5) = r * chartRaw x (Fin.last 5)
      simp only [chartRaw, Fin.snoc_last, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      ring
    · simp [chartRaw]

theorem chart_bijective : Function.Bijective chart := by
  constructor
  · intro x y h
    funext i
    have hj := congrArg (fun u : EuclideanH => (u : EuclideanSpace ℝ (Fin 6)) i.castSucc) h
    change chartRaw x i.castSucc = chartRaw y i.castSucc at hj
    simpa only [chartRaw, Fin.snoc_castSucc] using hj
  · intro y
    let x : X := fun i => (y : EuclideanSpace ℝ (Fin 6)) i.castSucc
    refine ⟨x, ?_⟩
    apply Subtype.ext
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have h := y.property
      change (∑ j, (y : EuclideanSpace ℝ (Fin 6)) j) = 0 at h
      rw [Fin.sum_univ_castSucc] at h
      change chartRaw x (Fin.last 5) = _
      simp only [chartRaw, Fin.snoc_last, x]
      linarith
    · change chartRaw x i.castSucc = _
      simp [chartRaw, x]

def chartE : X ≃ₗ[ℝ] EuclideanH := LinearEquiv.ofBijective chart chart_bijective

def ob : OrthonormalBasis (Fin 5) ℝ EuclideanH :=
  (stdOrthonormalBasis ℝ EuclideanH).reindex (finCongr finrank_euclideanH)

def linearCoordinates : X →ₗ[ℝ] X :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 => ℝ)).toLinearEquiv.toLinearMap).comp
    (ob.repr.toLinearEquiv.toLinearMap.comp chart)

def matrixCoordinates : Matrix (Fin 5) (Fin 5) ℝ := LinearMap.toMatrix' linearCoordinates

theorem chart_inner (x y : X) : inner ℝ (chart x) (chart y) =
    (∑ i, x i * y i) + (∑ i, x i) * (∑ i, y i) := by
  change inner ℝ (chart x).val (chart y).val = _
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
  change (∑ i : Fin 5, inner ℝ (chartRaw x i.castSucc) (chartRaw y i.castSucc)) +
    inner ℝ (chartRaw x (Fin.last 5)) (chartRaw y (Fin.last 5)) = _
  simp only [chartRaw, Fin.snoc_castSucc, Fin.snoc_last, Real.inner_apply, neg_mul_neg]

theorem coord_gram :
    matrixCoordinatesᵀ * matrixCoordinates =
      1 + Matrix.replicateCol Unit (1 : X) * Matrix.replicateRow Unit (1 : X) := by
  classical
  ext i j
  rw [Matrix.mul_apply]
  simp only [matrixCoordinates, Matrix.transpose_apply, LinearMap.toMatrix'_apply,
    Matrix.add_apply, Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
    Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul]
  have hrepr := (ob.repr.inner_map_map (chart (Pi.single i 1)) (chart (Pi.single j 1)))
  rw [PiLp.inner_apply, chart_inner] at hrepr
  simp only [Real.inner_apply] at hrepr
  change (∑ x, (ob.repr (chart (Pi.single i 1))) x * (ob.repr (chart (Pi.single j 1))) x) = _
  rw [hrepr]
  by_cases h : i = j
  · subst j
    simp [Pi.single_apply]
  · have hsum : (∑ x : Fin 5, (Pi.single i (1:ℝ) : X) x * (Pi.single j (1:ℝ) : X) x) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k = i
      · subst k
        simp [h]
      · simp [Pi.single_apply, hk]
    simp [hsum, h]

theorem determinant_abs : |LinearMap.det linearCoordinates| = Real.sqrt 6 := by
  have h : matrixCoordinates.det ^ 2 = (6 : ℝ) := by
    have hh := congrArg Matrix.det coord_gram
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one_add_replicateCol_mul_replicateRow] at hh
    norm_num [pow_two, dotProduct] at hh ⊢
    exact hh
  have hdet : matrixCoordinates.det = LinearMap.det linearCoordinates :=
    LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 5)) linearCoordinates
  rw [← hdet, ← Real.sqrt_sq_eq_abs, h]

theorem image_volume_chart (S : Set X) (hS : MeasurableSet S) :
    volume (chart '' S) = ENNReal.ofReal (Real.sqrt 6) * volume S := by
  let e : EuclideanH ≃ᵐ X := ob.measurableEquiv.trans (MeasurableEquiv.toLp 2 X).symm
  have hmp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 5)).comp
      ob.measurePreserving_measurableEquiv
  have himg : linearCoordinates '' S = e '' (chart '' S) := by
    rw [image_image]
    rfl
  have hmeas : MeasurableSet (chart '' S) :=
    chartE.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hS
  have he : volume (e '' (chart '' S)) = volume (chart '' S) := by
    have hm : MeasurableSet (e '' (chart '' S)) := e.measurableSet_image.mpr hmeas
    have he' := hmp.measure_preimage hm.nullMeasurableSet
    simpa only [e.injective.preimage_image] using he'.symm
  rw [← he, ← himg, Measure.addHaar_image_linearMap, determinant_abs]

theorem measurable_projectedBody : MeasurableSet projectedBody :=
  measurableSet_Icc.inter (by
    apply measurableSet_Icc.preimage
    fun_prop)

theorem intrinsicProjectedBodyVolume :
    volume (chart '' projectedBody) = ENNReal.ofReal ((88/5 : ℝ) * Real.sqrt 6) := by
  rw [image_volume_chart _ measurable_projectedBody, volume_projectedBody, ← ENNReal.ofReal_mul
    (Real.sqrt_nonneg _), mul_comm]

#print axioms chart_bijective
#print axioms determinant_abs
#print axioms intrinsicProjectedBodyVolume

end
end YangJohn.ChartMeasure
