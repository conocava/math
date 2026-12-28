import HilbertHaar

/-! Exact algebraic density shape and integration for the two cones.
The expression here is the Schur-complement density from the note.
Identifying it with the actual off-center Busemann density is separate. -/
set_option warningAsError true
namespace HilbertQ2
open MeasureTheory Set Matrix
open scoped BigOperators Matrix ENNReal
noncomputable section

theorem sq_of_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (h : Aᵀ*A=1) (z : ι→ℝ) : sq (A *ᵥ z) = sq z := by
  change (A *ᵥ z) ⬝ᵥ (A *ᵥ z) = z ⬝ᵥ z
  rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

def secondSchur (x : Point ℝ) : ℝ := b x - sq (q x)/(a x)
def shearResidual (m : Bool) (x : Point ℝ) : Spin ℝ :=
  w x - (a x)⁻¹ • (action m (q x) *ᵥ v x)
def thirdSchur (m : Bool) (x : Point ℝ) : ℝ :=
  c x - sq (v x)/(a x) - sq (shearResidual m x)/(secondSchur x)

theorem secondSchur_orbit (x : Point ℝ) : secondSchur (transport x) = secondSchur x := rfl

theorem shearResidual_orbit (x : Point ℝ) :
    shearResidual true (transport x) = rotation (q x) *ᵥ shearResidual false x := by
  change rotation (q x) *ᵥ w x - (a x)⁻¹ • (action true (q x) *ᵥ v x) =
    rotation (q x) *ᵥ (w x - (a x)⁻¹ • (action false (q x) *ᵥ v x))
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, rotation_align]

theorem thirdSchur_orbit (x : Point ℝ) :
    thirdSchur true (transport x) = thirdSchur false x := by
  unfold thirdSchur
  rw [secondSchur_orbit, shearResidual_orbit, sq_of_orthogonal _ (rotation_gram (q x))]
  rfl

def schurFactor (m : Bool) (x : Point ℝ) : ℝ :=
  ((a x * secondSchur x)^7 * (thirdSchur m x)^9)⁻¹

theorem schurFactor_orbit (x : Point ℝ) : schurFactor true (transport x) = schurFactor false x := by
  unfold schurFactor
  rw [secondSchur_orbit, thirdSchur_orbit]
  rfl

/-- The constant k is the background volume of a fixed comparison Euclidean
unit ball in the same chart for both models. -/
def schurDensity (k : ℝ≥0∞) (m : Bool) (x : Slice ℝ) : ℝ≥0∞ :=
  (k / volume (centerIndicatrix m)) * ENNReal.ofReal (schurFactor m (affineChart x))

theorem schurDensity_match (k : ℝ≥0∞) :
    schurDensity k false = schurDensity k true ∘ orbitEquiv := by
  funext x
  unfold schurDensity
  rw [Function.comp_apply, chart_orbit, centerIndicatrix_vol, schurFactor_orbit]

def schurWeightedProfile (k : ℝ≥0∞) (m : Bool) (r : ℝ) : ℝ≥0∞ :=
  (volume.withDensity (schurDensity k m)) (centeredBall m r)

/-- Equality of weighted volumes for the actual cones with the explicitly
defined Schur density; no unidentified free density is used here. -/
theorem schurWeightedProfile_eq (k : ℝ≥0∞) (r : ℝ) :
    schurWeightedProfile k true r = schurWeightedProfile k false r :=
  centeredBall_weighted_of_match r _ _ (schurDensity_match k)

#print axioms shearResidual_orbit
#print axioms schurWeightedProfile_eq
end
end HilbertQ2
