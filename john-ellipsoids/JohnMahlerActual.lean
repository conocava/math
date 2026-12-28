import JohnMahler
import LYZConeWeights
/-!
# LYZ equality without Mahler minimality, for genuine cone-volume weights

The finite constraint uses the Euclidean volumes of the actual facet cones
over the attained faces of the explicit body and its genuine intrinsic polar.
Neither the normalization nor the maximizing ellipsoids are assumptions.
-/
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace YangJohn.JohnMahler
open LYZSymmetry LYZDirect Actual WitnessFacets Counterexample Sharp
open YangJohn.ActualConeWeights

/-- The actual LYZ polytope specialization for the centered (3,6)-hypersimplex
and its intrinsic polar. There are no free weight, optimizer or volume
premises. The weights displayed below are the Haar volumes of the convex
hulls of the origin with each exposed facet, divided by total body volume. -/
theorem actual_cone_weight_counterexample :
    let w := fun f : PDir => volume.real (FacetCone.cone body (pd f) (height body (pd f))) /
      volume.real body
    let v := fun f : DDir => volume.real (FacetCone.cone polar (dd f) (height polar (dd f))) /
      volume.real polar
    (∀ f, 0 ≤ w f) ∧ (∑ f, w f) = 1 ∧
    (∀ f, 0 ≤ v f) ∧ (∑ f, v f) = 1 ∧
    MahlerWitness.admissible body ∧ MahlerWitness.admissible IntrinsicCube.intrinsicCube ∧
    MahlerWitness.volumeProduct body = (44/5:ℝ) ∧
    MahlerWitness.volumeProduct IntrinsicCube.intrinsicCube = (128/15:ℝ) ∧
    MahlerWitness.volumeProduct IntrinsicCube.intrinsicCube < MahlerWitness.volumeProduct body ∧
    ¬ MahlerWitness.IsMinimizer body ∧
    ∀ p, paperIndex p →
      IsJohn body pd w p (Metric.closedBall 0 (Real.sqrt (6/5))) ∧
      IsJohn polar dd v p (Metric.closedBall 0 (Real.sqrt (1/6))) ∧
      johnVolume body pd w p * johnVolume polar dd v p =
        κ5^2/(Real.sqrt 5)^(5:ℕ) := by
  obtain ⟨had,hn,h⟩ := all_invariant_weights primalProbability polarProbability
  exact ⟨primalProbability.nonneg,primalProbability.total,
    polarProbability.nonneg,polarProbability.total,had,MahlerWitness.cube_admissible,
    MahlerWitness.body_volumeProduct,MahlerWitness.cube_volumeProduct,MahlerWitness.body_strict_gap,hn,h⟩

/-- The same product is obtained for any chosen pair of actual maximizers. -/
theorem actual_cone_weight_any_optimizers (p : JohnIndex) (hp : paperIndex p)
    {J L : Set E}
    (hJ : IsJohn body pd primalConeWeight p J)
    (hL : IsJohn polar dd polarConeWeight p L) :
    intrinsicVolume J * intrinsicVolume L = κ5^2/(Real.sqrt 5)^(5:ℕ) :=
  any_optimizers p hp primalProbability polarProbability hJ hL

#print axioms actual_cone_weight_counterexample
#print axioms actual_cone_weight_any_optimizers

end YangJohn.JohnMahler
