import LYZGeometry
import ChartMeasure
import PolarOrder
set_option warningAsError true
noncomputable section
open Set MeasureTheory WithLp
open scoped BigOperators ENNReal RealInnerProductSpace
namespace YangJohn.Actual
abbrev E := LYZSymmetry.EuclideanH
abbrev A := LYZGeometry.A
abbrev A5 := LYZGeometry.A5
def coords (y : E) : A := fun i => y.val i
def pack (x:A) (h:LYZGeometry.InH x) : E := ⟨toLp 2 x,h⟩
def body : Set E := {x | coords x ∈ LYZGeometry.K}
def ePolar (S : Set E) : Set E := {y | ∀ x∈S, inner ℝ x y ≤ 1}
abbrev polar := ePolar body

theorem coords_inH (x:E) : LYZGeometry.InH (coords x) := x.2
theorem coords_pack (x:A) (h:LYZGeometry.InH x) : coords (pack x h)=x := rfl
theorem inner_dot (x y:E) : inner ℝ x y = LYZGeometry.dot (coords x) (coords y) := by
  change inner ℝ x.val y.val = _
  rw [PiLp.inner_apply]
  simp [LYZGeometry.dot,coords, mul_comm]

theorem polar_coords (y:E) : y∈polar ↔ coords y ∈ LYZGeometry.polarK := by
  constructor
  · intro hy
    refine ⟨coords_inH y,fun x hx => ?_⟩
    have hmem : pack x hx.1 ∈ body := hx
    have h := hy _ hmem
    rwa [inner_dot,coords_pack] at h
  · intro hh x hx
    rw [inner_dot]; exact hh.2 _ hx

theorem raw_extend (x:A5) : ChartMeasure.chartRaw x = PolarOrder.ext6 x := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [PolarOrder.ext6_last]; exact Fin.snoc_last _ _
  · rw [PolarOrder.ext6_cast]; exact Fin.snoc_castSucc _ _ _

theorem coords_chart (x:A5) : coords (ChartMeasure.chart x) = PolarOrder.ext6 x :=
  raw_extend x

theorem body_chart_mem (x:A5) : ChartMeasure.chart x∈body ↔ x∈PolarOrder.chartBody := by
  change coords (ChartMeasure.chart x) ∈ LYZGeometry.K ↔ _
  rw [coords_chart]
  constructor
  · intro h i; exact abs_le.mpr (h.2 i)
  · intro h; exact ⟨PolarOrder.sum_ext6 x,fun i => abs_le.mp (h i)⟩

theorem body_chart : body=ChartMeasure.chart '' PolarOrder.chartBody := by
  ext y
  constructor
  · intro hy; obtain ⟨x,rfl⟩ := ChartMeasure.chart_bijective.surjective y
    exact ⟨x,(body_chart_mem x).mp hy,rfl⟩
  · rintro ⟨x,hx,rfl⟩; exact (body_chart_mem x).mpr hx

theorem polar_chart_mem (y:A5) : ChartMeasure.chart y∈polar ↔ y∈PolarOrder.chartPolar := by
  constructor
  · intro hy x hx
    have h := hy (ChartMeasure.chart x) ((body_chart_mem x).mpr hx)
    rwa [inner_dot,coords_chart,coords_chart] at h
  · intro hy x hx
    obtain ⟨v,rfl⟩ := ChartMeasure.chart_bijective.surjective x
    rw [inner_dot,coords_chart,coords_chart]
    exact hy v ((body_chart_mem v).mp hx)

theorem polar_chart : polar=ChartMeasure.chart '' PolarOrder.chartPolar := by
  ext y
  constructor
  · intro hy; obtain ⟨z,rfl⟩ := ChartMeasure.chart_bijective.surjective y
    exact ⟨z,(polar_chart_mem z).mp hy,rfl⟩
  · rintro ⟨z,hz,rfl⟩; exact (polar_chart_mem z).mpr hz

theorem measure_body : volume body = ENNReal.ofReal ((88/5:ℝ)*Real.sqrt 6) := by
  rw [body_chart,PolarOrder.chartBody_eq_projectedBody]
  exact ChartMeasure.intrinsicProjectedBodyVolume

theorem measurable_chartPolar : MeasurableSet PolarOrder.chartPolar := by
  rw [PolarOrder.chartPolar_eq_total]
  exact MeasurableSet.iUnion fun p => PolarOrder.chamber_measurable p _ PolarOrder.measurable_simplex

theorem measure_polar : volume polar = ENNReal.ofReal (Real.sqrt 6/12) := by
  rw [polar_chart,ChartMeasure.image_volume_chart _ measurable_chartPolar,PolarOrder.volume_chartPolar,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg 6)]
  congr 1; ring

/-- The actual Mahler volume: intrinsic Lebesgue measure of the explicit
body times intrinsic Lebesgue measure of its inner-product-defined polar. -/
theorem mahler_volume : (volume body).toReal * (volume polar).toReal = 44/5 := by
  rw [measure_body, measure_polar,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have h := Real.sq_sqrt (show (0:ℝ)≤6 by norm_num)
  calc
    (88/5:ℝ)*Real.sqrt 6*(Real.sqrt 6/12) = (22/15)*(Real.sqrt 6)^2 := by ring
    _ = _ := by rw [h]; norm_num

theorem above_cube_number :
    (4:ℝ)^5/(Nat.factorial 5 : ℝ) < (volume body).toReal * (volume polar).toReal := by
  rw [mahler_volume]; norm_num [Nat.factorial]

end YangJohn.Actual
#print axioms YangJohn.Actual.measure_body
#print axioms YangJohn.Actual.measure_polar
#print axioms YangJohn.Actual.mahler_volume
#print axioms YangJohn.Actual.above_cube_number

