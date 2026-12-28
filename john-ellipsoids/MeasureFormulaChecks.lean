import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
Independent certificate for the two analytic volume formulas used by the
five-dimensional John–Mahler counterexample.

The formulas are constants computed exactly here. Identification of these
formulas with Lebesgue measures of the actual polytopes requires the
cube-slice and Cauchy projection steps, and is not assumed as a Lean axiom.
-/

set_option warningAsError true

namespace YangJohn.MeasureFormulaChecks

/-- Alternating inclusion–exclusion count for the central unit six-cube slice,
before multiplying by the section coarea factor and dividing by 5!. -/
def sliceNumerator : ℤ :=
  ∑ k ∈ Finset.range 4, (-1 : ℤ)^k * (Nat.choose 6 k : ℤ) * (3 - (k : ℤ))^5

/-- Sum of the absolute signed sums over all 64 sign vectors. Grouped by the
number of positive signs; each group has multiplicity `choose 6 k`. -/
def projectionNumerator : ℤ :=
  ∑ k ∈ Finset.range 7, (Nat.choose 6 k : ℤ) * |2 * (k : ℤ) - 6|

theorem sliceNumerator_eq : sliceNumerator = 66 := by
  norm_num [sliceNumerator, Finset.sum_range_succ, Nat.choose]

theorem projectionNumerator_eq : projectionNumerator = 120 := by
  norm_num [projectionNumerator, Finset.sum_range_succ, Nat.choose]

noncomputable def bodyVolumeFormula : ℝ :=
  (2 : ℝ)^5 * Real.sqrt 6 * (sliceNumerator : ℝ) / (Nat.factorial 5 : ℝ)

noncomputable def polarVolumeFormula : ℝ :=
  Real.sqrt 6 * (projectionNumerator : ℝ) / (2 * 6 * (Nat.factorial 5 : ℝ))

theorem bodyVolumeFormula_eq : bodyVolumeFormula = (88 / 5 : ℝ) * Real.sqrt 6 := by
  unfold bodyVolumeFormula
  rw [sliceNumerator_eq]
  norm_num [Nat.factorial]; ring

theorem polarVolumeFormula_eq : polarVolumeFormula = Real.sqrt 6 / 12 := by
  unfold polarVolumeFormula
  rw [projectionNumerator_eq]
  norm_num [Nat.factorial]; ring

theorem exactMahlerProductFormulas : bodyVolumeFormula * polarVolumeFormula = (44/5 : ℝ) := by
  rw [bodyVolumeFormula_eq, polarVolumeFormula_eq]
  have h : (Real.sqrt 6)^2 = (6 : ℝ) := Real.sq_sqrt (by norm_num)
  calc
    (88 / 5 : ℝ) * Real.sqrt 6 * (Real.sqrt 6 / 12) =
        (22 / 15 : ℝ) * (Real.sqrt 6)^2 := by ring
    _ = _ := by rw [h]; norm_num

theorem exactCubeComparator : (4 : ℝ)^5 / (Nat.factorial 5 : ℝ) = 128/15 := by
  norm_num [Nat.factorial]

theorem exactGap :
    bodyVolumeFormula * polarVolumeFormula - (4 : ℝ)^5 / (Nat.factorial 5 : ℝ) = 4/15 := by
  rw [exactMahlerProductFormulas, exactCubeComparator]
  norm_num

theorem strictGap : (4 : ℝ)^5 / (Nat.factorial 5 : ℝ) <
    bodyVolumeFormula * polarVolumeFormula := by
  rw [exactMahlerProductFormulas, exactCubeComparator]
  norm_num

theorem normalizedRatio :
    (bodyVolumeFormula * polarVolumeFormula) / ((4 : ℝ)^5 / (Nat.factorial 5 : ℝ)) =
    33/32 := by
  rw [exactMahlerProductFormulas, exactCubeComparator]
  norm_num

#print axioms sliceNumerator_eq
#print axioms projectionNumerator_eq
#print axioms exactMahlerProductFormulas
#print axioms exactGap
#print axioms strictGap
#print axioms normalizedRatio

end YangJohn.MeasureFormulaChecks
