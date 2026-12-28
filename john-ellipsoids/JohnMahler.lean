import LYZSharp
/-!
# A certified five-dimensional counterexample in the normalized polytope formulation

For each exponent 1 ≤ p ≤ ∞, the same centered hypersimplex attains the
lower LYZ John-volume product but is not a symmetric Mahler minimizer. Here
"John volume" is the supremum of the actual Haar volumes of *all* feasible
origin-centered ellipsoids, not the volume of a supplied/candidate ellipsoid.
The sharp balls actually attain those suprema. Permutation-invariant
normalized facet weights are arbitrary; the uniform instance is explicit.
No analytic uniqueness, existence, ellipsoid shape, support or volume
hypothesis is used in the final theorem.
-/
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace YangJohn
namespace JohnMahler
open LYZSymmetry LYZDirect Actual WitnessFacets Counterexample Sharp

/-- A pointwise explicit optimizer and the actual supremal product, uniformly
over every invariant normalized choice of facet weights on each of the two
bodies. LYZ's cone-volume probabilities have this invariance. -/
theorem all_invariant_weights
    (w : ProbabilityWeights (F:=PDir) pe) (v : ProbabilityWeights (F:=DDir) de) :
    MahlerWitness.admissible body ∧ ¬ MahlerWitness.IsMinimizer body ∧
    ∀ p, paperIndex p →
      IsJohn body pd w.w p (Metric.closedBall 0 (Real.sqrt (6/5))) ∧
      IsJohn polar dd v.w p (Metric.closedBall 0 (Real.sqrt (1/6))) ∧
      johnVolume body pd w.w p * johnVolume polar dd v.w p =
        κ5^2/(Real.sqrt 5)^(5:ℕ) := by
  apply all_values_of_spectral_bound _ w v
  intro F inst p hp
  exact ellipsoid_volume_le p (paper_domain hp)

/-- A literally premise-free theorem with explicit weight vectors, the body,
genuine inner-product polar, real cube/crosspolytope comparator, and all p.
It does not assert that either the LYZ inequality or Mahler conjecture fails. -/
theorem explicit_counterexample :
    let w := uniform (F:=PDir) pe
    let v := uniform (F:=DDir) de
    MahlerWitness.admissible body ∧ MahlerWitness.admissible IntrinsicCube.intrinsicCube ∧
    MahlerWitness.volumeProduct body = (44/5:ℝ) ∧
    MahlerWitness.volumeProduct IntrinsicCube.intrinsicCube = (128/15:ℝ) ∧
    MahlerWitness.volumeProduct IntrinsicCube.intrinsicCube < MahlerWitness.volumeProduct body ∧
    ¬ MahlerWitness.IsMinimizer body ∧
    ∀ p, paperIndex p →
      IsJohn body pd w.w p (Metric.closedBall 0 (Real.sqrt (6/5))) ∧
      IsJohn polar dd v.w p (Metric.closedBall 0 (Real.sqrt (1/6))) ∧
      johnVolume body pd w.w p * johnVolume polar dd v.w p =
        κ5^2/(Real.sqrt 5)^(5:ℕ) := by
  obtain ⟨had,hn,h⟩ := all_invariant_weights (uniform (F:=PDir) pe) (uniform (F:=DDir) de)
  exact ⟨had,MahlerWitness.cube_admissible,MahlerWitness.body_volumeProduct,
    MahlerWitness.cube_volumeProduct,MahlerWitness.body_strict_gap,hn,h⟩

/-- The recovered supremal John volumes are the volumes of *any* chosen
maximizers, even without proving that such a set-valued choice is unique. -/
theorem any_optimizers (p : JohnIndex) (hp : paperIndex p)
    (w : ProbabilityWeights (F:=PDir) pe) (v : ProbabilityWeights (F:=DDir) de)
    {J L : Set E} (hJ:IsJohn body pd w.w p J) (hL:IsJohn polar dd v.w p L) :
    intrinsicVolume J * intrinsicVolume L = κ5^2/(Real.sqrt 5)^(5:ℕ) :=
  (johnVolume_eq hJ) ▸ (johnVolume_eq hL) ▸
    ((all_invariant_weights w v).2.2 p hp).2.2

#print axioms all_invariant_weights
#print axioms explicit_counterexample
#print axioms any_optimizers
end JohnMahler
end YangJohn

