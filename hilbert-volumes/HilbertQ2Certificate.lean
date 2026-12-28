import HilbertBoundaryRecognition
import HilbertCrossRatio

/-!
The explicit two-domain negative answer to Vernicos–Yang (2019), §4,
Question 2, in the classical Hilbert cross-ratio model and Busemann
tangent-volume convention. The Hausdorff/Busemann equivalence is the
classical convention, not a new theorem of this formalization.
-/
set_option warningAsError true
namespace HilbertQ2
open Set
open scoped ENNReal

/-- This verifies that the norm and metric appearing in the measured
profiles are the actual reciprocal-boundary Finsler norm and chord
cross ratio, and that the 22-variable chart is the projective section. -/
structure ClassicalChordModel (m : Bool) : Prop where
  chart : affineChart '' chartDomain m = positiveSection m
  distance : ∀ x y : Point ℝ, x∈positiveSection m → y∈positiveSection m → y≠x →
    let l := sInf (ray m x (y-x))
    let r := sSup (ray m x (y-x))
    ray m x (y-x) = Ioo l r ∧ l < 0 ∧ 1 < r ∧
      hilbertDistance m x y = Real.log (((1-l)/(-l))*(r/(r-1)))/2
  tangent : ∀ x v : Point ℝ, x∈positiveSection m → tau v=0 → v≠0 →
    hilbertTangentNorm m x v = ((-sInf (ray m x v))⁻¹ + (sSup (ray m x v))⁻¹)/2
  tangent_zero : ∀ x : Point ℝ, x∈positiveSection m → hilbertTangentNorm m x 0 = 0

theorem classical_chord_model (m : Bool) : ClassicalChordModel m :=
  ⟨domain_chart_image m, hilbertDistance_cross_ratio m, hilbertTangentNorm_chord m,
    hilbertTangentNorm_zero m⟩

theorem unpointed_projective_inequivalence :
    ¬ ∃ g : Point ℝ ≃ₗ[ℝ] Point ℝ, ProjectiveSectionEquiv false true g :=
  no_projective_of_pointed_rigidity no_pointed_cone_equiv

/-- The marked chart neighborhoods at zero are nonempty bounded open convex
domains of dimension 22. Their complete Busemann volume profiles agree at
every radius. Neither pointed nor unpointed projective equivalence exists. -/
theorem vernicos_yang_question_two :
    Module.finrank ℝ (Slice ℝ) = 22 ∧
      (∀ m : Bool, (0 : Slice ℝ) ∈ chartDomain m ∧
        IsOpen (chartDomain m) ∧ Convex ℝ (chartDomain m) ∧ Bornology.IsBounded (chartDomain m)) ∧
      (∀ m : Bool, ClassicalChordModel m) ∧
      (∀ (k : ℝ≥0∞) (r : ℝ), busemannProfile k true r = busemannProfile k false r) ∧
      (¬ ∃ g : Point ℝ ≃ₗ[ℝ] Point ℝ, ProjectiveSectionEquiv false true g) := by
  refine ⟨chart_dimension,?_,classical_chord_model,identical_busemann_profiles,
    unpointed_projective_inequivalence⟩
  intro m
  exact ⟨center_chartDomain m,open_chartDomain m,convex_chartDomain m,chartDomain_bounded m⟩

end HilbertQ2

#print axioms HilbertQ2.classical_chord_model
#print axioms HilbertQ2.unpointed_projective_inequivalence
#print axioms HilbertQ2.vernicos_yang_question_two
