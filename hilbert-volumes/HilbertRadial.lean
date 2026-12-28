import HilbertAlgebra
import Mathlib.LinearAlgebra.Matrix.PosDef

set_option linter.unusedSimpArgs false
namespace HilbertQ2
open Matrix
open scoped BigOperators Matrix
noncomputable section

def transport (x : Point ℝ) : Point ℝ :=
  mkPoint (a x) (b x) (c x) (q x) (v x) (rotation (q x) *ᵥ w x)

def rotateUpper (u : U ℝ) : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℝ :=
  fromBlocks 1 0 0 (rotation u)

def rotatePencil (u : U ℝ) : Matrix PIdx PIdx ℝ := fromBlocks (rotateUpper u) 0 0 1

theorem rotateUpper_orth (u : U ℝ) :
    rotateUpper u * (rotateUpper u)ᵀ = 1 := by
  rw [rotateUpper, block_diag_transpose, block_diag_mul, transpose_one, mul_one, rotation_gram']
  simpa only [one_smul] using (block_diag_one (m:=Fin 8) (n:=Fin 8) (1:ℝ))

theorem rotatePencil_orth (u : U ℝ) :
    rotatePencil u * (rotatePencil u)ᵀ = 1 := by
  rw [rotatePencil, block_diag_transpose, block_diag_mul, transpose_one, one_mul, rotateUpper_orth]
  simpa only [one_smul] using (block_diag_one (m:=Fin 8 ⊕ Fin 8) (n:=Unit) (1:ℝ))

theorem rotate_col (x : Point ℝ) :
    rotateUpper (q x) * colBlock x = colBlock (transport x) := by
  ext i j
  cases i <;>
    simp [rotateUpper, colBlock, transport, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.one_apply, mulVec, dotProduct]

theorem rotate_top (x : Point ℝ) :
    rotateUpper (q x) * upperBlock false x * (rotateUpper (q x))ᵀ =
      upperBlock true (transport x) := by
  have h := congrArg Matrix.transpose (rotation_align (q x))
  simp only [transpose_mul, transpose_transpose] at h
  simp [rotateUpper, upperBlock, transport, fromBlocks_multiply, fromBlocks_transpose,
    h, rotation_align, rotation_gram']

/-- Exact pointwise 17-by-17 congruence for all points, not a sampled identity. -/
theorem pencil_congruence (x : Point ℝ) :
    pencil true (transport x) =
      rotatePencil (q x) * pencil false x * (rotatePencil (q x))ᵀ := by
  have hw := congrArg Matrix.transpose (rotate_col x)
  simp only [transpose_mul] at hw
  let D (y : Point ℝ) : Matrix Unit Unit ℝ := Matrix.of (fun _ _ => c y)
  change fromBlocks (upperBlock true (transport x)) (colBlock (transport x))
      (colBlock (transport x))ᵀ (D (transport x)) =
    fromBlocks (rotateUpper (q x)) 0 0 1 *
      fromBlocks (upperBlock false x) (colBlock x) (colBlock x)ᵀ (D x) *
      (fromBlocks (rotateUpper (q x)) 0 0 (1 : Matrix Unit Unit ℝ))ᵀ
  rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, one_mul, mul_one,
    transpose_zero, transpose_one, rotate_top, rotate_col]
  rw [Matrix.mul_one, Matrix.one_mul, hw]
  rfl

def cone (m : Bool) : Set (Point ℝ) := {x | (pencil m x).PosDef}
def sliceCone (m : Bool) : Set (Point ℝ) := {x ∈ cone m | traceSlice x = 3}

theorem in_cone_transport (x : Point ℝ) :
    transport x ∈ cone true ↔ x ∈ cone false := by
  change (pencil true (transport x)).PosDef ↔ (pencil false x).PosDef
  rw [pencil_congruence]
  have hU : IsUnit (rotatePencil (q x)) :=
    IsUnit.of_mul_eq_one _ (rotatePencil_orth (q x))
  simpa [star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.IsUnit.posDef_star_right_conjugate_iff (x:=pencil false x) hU)

@[simp] theorem trace_transport (x : Point ℝ) : traceSlice (transport x) = traceSlice x := by
  simp [traceSlice, transport]

@[simp] theorem transport_o : transport (o : Point ℝ) = o := by simp [transport,o]

theorem transport_ray (x : Point ℝ) (t : ℝ) :
    transport (o + t • (x-o)) = o + t • (transport x - o) := by
  have H : q (o + t • (x-o)) = t • q x := by
    ext i
    simp [q,o,mkPoint]
  by_cases ht : t = 0
  · simp [ht]
  apply point_ext
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change rotation (q (o+t • (x-o))) *ᵥ w (o+t • (x-o)) =
      (0 : Spin ℝ) + t • (rotation (q x) *ᵥ w x - 0)
    rw [H, rotation_smul t ht]
    have Hw : w (o + t • (x-o)) = t • w x := by
      ext i
      simp [w,o,mkPoint]
    rw [Hw, mulVec_smul, sub_zero, zero_add]

/-- The full chord parameter sets match, with endpoints included or excluded
simultaneously; the equality does not substitute eigenvalue formulas. -/
theorem matching_centered_chords (x : Point ℝ) :
    {t : ℝ | o + t • (x-o) ∈ cone false} =
      {t : ℝ | o + t • (transport x-o) ∈ cone true} := by
  ext t
  change (_ ∈ cone false) ↔ (_ ∈ cone true)
  rw [← transport_ray, in_cone_transport]

/-- The two Funk directional gauges are built from the open ray-parameter
sets. Taking an infimum automatically gives the boundary threshold. -/
def directionalGauge (m : Bool) (x y : Point ℝ) : ℝ :=
  sInf {t : ℝ | t • x - y ∈ cone m}

def hilbertTangentNorm (m : Bool) (x y : Point ℝ) : ℝ :=
  (directionalGauge m x y + directionalGauge m x (-y))/2

def hilbertDistance (m : Bool) (x y : Point ℝ) : ℝ :=
  Real.log (directionalGauge m x y * directionalGauge m y x)/2

theorem gauge_center_pair (x : Point ℝ) :
    directionalGauge false o x = directionalGauge true o (transport x) ∧
    directionalGauge false x o = directionalGauge true (transport x) o := by
  -- Directly transport the homogeneous affine pencils t o - x and t x - o.
  have tr1 (t:ℝ) : transport (t • o-x) = t • o - transport x := by
    have hq : q (t • o - x) = (-1 : ℝ) • q x := by ext i; simp [q,o,mkPoint]
    apply point_ext
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change rotation (q (t • o-x)) *ᵥ w (t • o-x) =
        (t • 0 - rotation (q x) *ᵥ w x)
      rw [hq, rotation_smul (-1) (by norm_num)]
      have hw : w (t • o - x) = -w x := by ext i; simp [w,o,mkPoint]
      rw [hw, mulVec_neg, smul_zero, zero_sub]
  have tr2 (t:ℝ) : transport (t • x-o) = t • transport x - o := by
    by_cases ht : t = 0
    · subst t
      simp only [zero_smul, zero_sub]
      apply point_ext
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · change rotation (0:U ℝ) *ᵥ (0 : Spin ℝ) = 0
        simp
    have hq : q (t • x-o) = t • q x := by ext i; simp [q,o,mkPoint]
    apply point_ext
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change rotation (q (t • x-o)) *ᵥ w (t • x-o) =
        t • (rotation (q x) *ᵥ w x) - 0
      rw [hq, rotation_smul t ht]
      have hw : w (t • x-o) = t • w x := by ext i; simp [w,o,mkPoint]
      rw [hw, mulVec_smul, sub_zero]
  constructor
  · apply congrArg sInf
    ext t
    change (_∈cone false) ↔ (_∈cone true)
    rw [← tr1, in_cone_transport]
  · apply congrArg sInf
    ext t
    change (_∈cone false) ↔ (_∈cone true)
    rw [← tr2, in_cone_transport]

theorem hilbertDistance_center (x : Point ℝ) :
    hilbertDistance false o x = hilbertDistance true o (transport x) := by
  rw [hilbertDistance, hilbertDistance, (gauge_center_pair x).1, (gauge_center_pair x).2]


theorem transport_neg (x : Point ℝ) : transport (-x) = -transport x := by
  have hq : q (-x) = (-1 : ℝ) • q x := by ext i; simp [q]
  apply point_ext
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change rotation (q (-x)) *ᵥ (-(w x)) = -(rotation (q x) *ᵥ w x)
    rw [hq, rotation_smul (-1) (by norm_num), mulVec_neg]

theorem hilbertTangentNorm_center (x : Point ℝ) :
    hilbertTangentNorm false o x = hilbertTangentNorm true o (transport x) := by
  rw [hilbertTangentNorm, hilbertTangentNorm, (gauge_center_pair x).1, (gauge_center_pair (-x)).1,
    transport_neg]

#print axioms pencil_congruence
#print axioms matching_centered_chords
#print axioms hilbertDistance_center
#print axioms hilbertTangentNorm_center
end
end HilbertQ2
