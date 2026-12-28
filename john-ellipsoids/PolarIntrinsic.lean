import ChartMeasure
import PolarOrder
import LYZGeometry
import CubeComparator
/-! Intrinsic measure of the same concrete body and its genuine ambient-dot
polar in the five-dimensional Euclidean hyperplane; compare to the cube. -/
set_option warningAsError true
open scoped BigOperators ENNReal RealInnerProductSpace
open Set MeasureTheory
namespace YangJohn.PolarIntrinsic
open LYZSymmetry YangJohn.ChartMeasure YangJohn.PolarOrder
noncomputable section

def raw (x : EuclideanH) : Fin 6 → ℝ := fun j => (x : EuclideanSpace ℝ (Fin 6)) j
def body : Set EuclideanH := {x | raw x ∈ LYZGeometry.K}
def polar : Set EuclideanH := {x | raw x ∈ LYZGeometry.polarK}
def relativePolar (d : Set EuclideanH) : Set EuclideanH :=
  {y | ∀ x ∈ d, inner ℝ x y ≤ 1}

theorem raw_chart (z : E) : raw (chart z) = ext6 z := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · change Fin.snoc (α := fun _ : Fin 6 => ℝ) z (-∑ i, z i) (Fin.last 5) = ext6 z (Fin.last 5)
    rw [Fin.snoc_last, ext6_last]
  · change Fin.snoc (α := fun _ : Fin 6 => ℝ) z (-∑ i, z i) i.castSucc = ext6 z i.castSucc
    rw [Fin.snoc_castSucc, ext6_cast]

theorem body_mem (z : E) : chart z ∈ body ↔ z ∈ chartBody := by
  change raw (chart z) ∈ LYZGeometry.K ↔ _
  rw [raw_chart]
  constructor
  · intro h i
    exact abs_le.mpr (h.2 i)
  · intro h
    exact ⟨sum_ext6 z, fun i => abs_le.mp (h i)⟩

theorem polar_mem (z : E) : chart z ∈ polar ↔ z ∈ chartPolar := by
  change raw (chart z) ∈ LYZGeometry.polarK ↔ _
  rw [raw_chart]
  constructor
  · rintro ⟨_,h⟩ x hx
    exact h (ext6 x) ⟨sum_ext6 x, fun i => abs_le.mp (hx i)⟩
  · intro h
    refine ⟨sum_ext6 z, ?_⟩
    intro x hx
    let w : E := fun i => x i.castSucc
    have he : ext6 w = x := ext6_restrict x hx.1
    have hw : w ∈ chartBody := fun i => by rw [he]; exact abs_le.mpr (hx.2 i)
    simpa [he, LYZGeometry.dot] using h w hw

theorem body_is_image : body = chart '' chartBody := by
  ext x
  obtain ⟨z,rfl⟩ := chart_bijective.surjective x
  rw [body_mem]
  exact ⟨fun h => ⟨z,h,rfl⟩, fun ⟨y,hy,h⟩ => chart_bijective.injective h ▸ hy⟩

theorem polar_is_image : polar = chart '' chartPolar := by
  ext x
  obtain ⟨z,rfl⟩ := chart_bijective.surjective x
  rw [polar_mem]
  exact ⟨fun h => ⟨z,h,rfl⟩, fun ⟨y,hy,h⟩ => chart_bijective.injective h ▸ hy⟩

theorem chart_dot (x y : E) : inner ℝ (chart x) (chart y) = LYZGeometry.dot (ext6 x) (ext6 y) := by
  rw [chart_inner, LYZGeometry.dot, Fin.sum_univ_castSucc (fun i : Fin 6 => ext6 x i * ext6 y i)]
  simp only [ext6_cast, ext6_last, neg_mul_neg]

theorem relativePolar_body : relativePolar body = polar := by
  ext y
  obtain ⟨z,rfl⟩ := chart_bijective.surjective y
  rw [polar_mem]
  constructor
  · intro h x hx
    change LYZGeometry.dot (ext6 x) (ext6 z) ≤ 1
    rw [← chart_dot]
    exact h (chart x) ((body_mem x).mpr hx)
  · intro h x hx
    obtain ⟨w,rfl⟩ := chart_bijective.surjective x
    rw [chart_dot]
    exact h w ((body_mem w).mp hx)

theorem measurable_chartPolar : MeasurableSet chartPolar := by
  rw [chartPolar_eq_total]
  exact MeasurableSet.iUnion fun p => chamber_measurable p _ measurable_simplex

theorem intrinsic_body_volume : volume body = ENNReal.ofReal ((88/5 : ℝ) * Real.sqrt 6) := by
  rw [body_is_image, chartBody_eq_projectedBody]
  exact intrinsicProjectedBodyVolume

theorem intrinsic_polar_volume : volume polar = ENNReal.ofReal (Real.sqrt 6 / 12) := by
  rw [polar_is_image, image_volume_chart _ measurable_chartPolar, volume_chartPolar,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg 6)]
  congr 1
  ring

theorem hypersimplex_product :
    volume.real body * volume.real (relativePolar body) = (44/5 : ℝ) := by
  rw [relativePolar_body, measureReal_def, measureReal_def, intrinsic_body_volume,
    intrinsic_polar_volume, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)]

#print axioms hypersimplex_product
end
end YangJohn.PolarIntrinsic
