import HilbertCubicTensor
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace

namespace HilbertQ2
open Matrix
open scoped BigOperators Matrix

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

def wt (i : Axis) : ℝ := Sum.elim (fun _ => 1) (fun _ => 2) i

noncomputable def δ (i : Axis) : Point ℝ := Pi.single i 1

@[simp] theorem delta_apply (i j : Axis) :
    δ i j = if i=j then 1 else 0 := by
  classical
  simp [δ, Pi.single_apply, eq_comm]

@[simp] theorem wt_inl (i : Fin 3) : wt (Sum.inl i) = 1 := rfl
@[simp] theorem wt_inr (i : Fin 4 ⊕ (Fin 8 ⊕ Fin 8)) : wt (Sum.inr i) = 2 := rfl

theorem wt_ne_zero (i : Axis) : wt i ≠ 0 := by
  cases i <;> norm_num

theorem δ_decomp (x : Point ℝ) : (∑ i, x i • δ i) = x := by
  classical
  funext j
  simp [Finset.sum_apply, delta_apply, mul_ite, Finset.sum_ite_eq']

theorem paired_weighted (x y : Point ℝ) :
    paired x y = ∑ i, wt i * x i * y i := by
  simp [paired, Fintype.sum_sum_type, Fin.sum_univ_three, a,b,c,q,v,w, dot,
    ← Finset.mul_sum, mul_assoc]
  ring

theorem paired_basis (x : Point ℝ) (i : Axis) : paired x (δ i) = wt i * x i := by
  classical
  rw [paired_weighted]
  simp [delta_apply, mul_ite, Finset.sum_ite_eq]

theorem paired_non_degenerate (x y : Point ℝ)
    (h : ∀ z, paired x z = paired y z) : x = y := by
  funext i
  have he := h (δ i)
  rw [paired_basis, paired_basis] at he
  exact mul_left_cancel₀ (wt_ne_zero i) he

noncomputable def L (m : Bool) (x : Point ℝ) : Point ℝ →ₗ[ℝ] Point ℝ :=
  LinearMap.pi fun i => (wt i)⁻¹ • tensorMap m x (δ i)

theorem L_at (m : Bool) (x y : Point ℝ) (i : Axis) :
    L m x y i = tensor m x y (δ i) / wt i := by
  change (wt i)⁻¹ * tensor m x (δ i) y = _
  rw [tensor_swap23 m x, div_eq_mul_inv, mul_comm]

theorem L_pair (m : Bool) (x y z : Point ℝ) :
    paired (L m x y) z = tensor m x y z := by
  rw [paired_weighted]
  have hwt : ∀ i : Axis,
      wt i * (L m x y) i * z i = z i * tensor m x y (δ i) := by
    intro i
    rw [L_at]
    field_simp [wt_ne_zero i]
  simp_rw [hwt]
  have he : tensorMap m x y z = ∑ i, z i * tensorMap m x y (δ i) := by
    conv_lhs => rw [← δ_decomp z, map_sum]
    simp
  exact he.symm

theorem PointedCubicEquiv.L_preserved (e : PointedCubicEquiv) (x y : Point ℝ) :
    L true (e.linear x) (e.linear y) = e.linear (L false x y) := by
  apply paired_non_degenerate
  intro z
  obtain ⟨z,rfl⟩ := e.linear.surjective z
  rw [L_pair, e.tensor_preserved, e.paired_preserved, L_pair]

noncomputable def lMatrix (m : Bool) (x : Point ℝ) : Matrix Axis Axis ℝ :=
  LinearMap.toMatrix' (L m x)

theorem lMatrix_at (m : Bool) (x : Point ℝ) (i j : Axis) :
    lMatrix m x i j = tensor m x (δ j) (δ i) / wt i := by
  have h : lMatrix m x i j = L m x (δ j) i := rfl
  rw [h,L_at]

theorem delta_mk0 : δ (Sum.inl 0) = mkPoint 1 0 0 0 0 0 := by
  classical
  funext i
  cases i with
  | inl i => fin_cases i <;> simp [delta_apply,mkPoint]
  | inr i => cases i with
    | inl i => simp [delta_apply,mkPoint]
    | inr i => cases i <;> simp [delta_apply,mkPoint]
theorem delta_mk1 : δ (Sum.inl 1) = mkPoint 0 1 0 0 0 0 := by
  classical
  funext i
  cases i with
  | inl i => fin_cases i <;> simp [delta_apply,mkPoint]
  | inr i => cases i with
    | inl i => simp [delta_apply,mkPoint]
    | inr i => cases i <;> simp [delta_apply,mkPoint]
theorem delta_mk2 : δ (Sum.inl 2) = mkPoint 0 0 1 0 0 0 := by
  classical
  funext i
  cases i with
  | inl i => fin_cases i <;> simp [delta_apply,mkPoint]
  | inr i => cases i with
    | inl i => simp [delta_apply,mkPoint]
    | inr i => cases i <;> simp [delta_apply,mkPoint]

theorem delta_mkq (i : Fin 4) :
    δ (Sum.inr (Sum.inl i)) = mkPoint 0 0 0 (Pi.single i 1) 0 0 := by
  classical
  funext j
  cases j with
  | inl j => fin_cases j <;> simp [delta_apply,mkPoint]
  | inr j => cases j with
    | inl j => simp [delta_apply,mkPoint,Pi.single_apply,eq_comm]
    | inr j => cases j <;> simp [delta_apply,mkPoint]

theorem delta_mkv (i : Fin 8) :
    δ (Sum.inr (Sum.inr (Sum.inl i))) = mkPoint 0 0 0 0 (Pi.single i 1) 0 := by
  classical
  funext j
  cases j with
  | inl j => fin_cases j <;> simp [delta_apply,mkPoint]
  | inr j => cases j with
    | inl j => simp [delta_apply,mkPoint]
    | inr j => cases j <;> simp [delta_apply,mkPoint,Pi.single_apply,eq_comm]

theorem delta_mkw (i : Fin 8) :
    δ (Sum.inr (Sum.inr (Sum.inr i))) = mkPoint 0 0 0 0 0 (Pi.single i 1) := by
  classical
  funext j
  cases j with
  | inl j => fin_cases j <;> simp [delta_apply,mkPoint]
  | inr j => cases j with
    | inl j => simp [delta_apply,mkPoint]
    | inr j => cases j <;> simp [delta_apply,mkPoint,Pi.single_apply,eq_comm]

@[simp] theorem dot_single_r_c {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (i : ι) : dot x (Pi.single i 1) = x i := by
  simp [dot, Pi.single_apply, mul_ite, Finset.sum_ite_eq]

@[simp] theorem dot_single_l_c {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (i : ι) : dot (Pi.single i 1) x = x i := by
  rw [dot_swap, dot_single_r_c]

theorem trace_L (m : Bool) (x : Point ℝ) :
    Matrix.trace (lMatrix m x) = 7*a x + 7*b x + 9*c x := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, Fintype.sum_sum_type, Fin.sum_univ_three, lMatrix_at, wt_inl, wt_inr,
    delta_mk0, delta_mk1, delta_mk2, delta_mkq, delta_mkv, delta_mkw]
  simp [tensor, Finset.sum_const]
  ring

noncomputable def pointMatrix (e : PointedCubicEquiv) : Matrix Axis Axis ℝ :=
  LinearMap.toMatrix' e.linear.toLinearMap

noncomputable def pointInvMatrix (e : PointedCubicEquiv) : Matrix Axis Axis ℝ :=
  LinearMap.toMatrix' e.linear.symm.toLinearMap

theorem point_matrices_inv (e : PointedCubicEquiv) :
    pointMatrix e * pointInvMatrix e = 1 ∧ pointInvMatrix e * pointMatrix e = 1 := by
  unfold pointMatrix pointInvMatrix
  constructor <;> rw [← LinearMap.toMatrix'_comp] <;> simp

theorem lMatrix_conjugacy (e : PointedCubicEquiv) (x : Point ℝ) :
    lMatrix true (e.linear x) = pointMatrix e * lMatrix false x * pointInvMatrix e := by
  unfold lMatrix pointMatrix pointInvMatrix
  rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp]
  congr 1
  apply LinearMap.ext
  intro y
  obtain ⟨y,rfl⟩ := e.linear.surjective y
  simp [e.L_preserved]

theorem PointedCubicEquiv.c_preserved (e : PointedCubicEquiv) (x : Point ℝ) :
    c (e.linear x) = c x := by
  have ht := trace_L true (e.linear x)
  rw [lMatrix_conjugacy, Matrix.trace_mul_comm,
    ← mul_assoc, (point_matrices_inv e).2, one_mul, trace_L] at ht
  have hs := e.trace_preserved x
  unfold traceSlice at hs
  linarith

def split3 : Point ℝ := mkPoint 0 0 1 0 0 0

theorem PointedCubicEquiv.split3_fixed (e : PointedCubicEquiv) :
    e.linear split3 = split3 := by
  apply paired_non_degenerate
  intro y
  obtain ⟨y,rfl⟩ := e.linear.surjective y
  have hh (x : Point ℝ) : paired split3 x = c x := by simp [split3, paired]
  rw [e.paired_preserved, hh, hh, e.c_preserved]

theorem split3_action (m : Bool) (y : Point ℝ) :
    L m split3 y = mkPoint 0 0 (c y) 0 ((1/2:ℝ) • v y) ((1/2:ℝ) • w y) := by
  funext i
  rw [L_at]
  rcases i with i|i
  · fin_cases i <;>
      simp [split3, tensor, delta_mk0, delta_mk1, delta_mk2] <;> rfl
  · rcases i with i|i
    · simp [split3, tensor, delta_mkq] <;> rfl
    · rcases i with i|i
      · simp [split3, tensor, delta_mkv, div_eq_mul_inv, mul_comm]
        change v y i * 2⁻¹ = 2⁻¹ * v y i
        exact mul_comm _ _
      · simp [split3, tensor, delta_mkw, div_eq_mul_inv, mul_comm]
        change w y i * 2⁻¹ = 2⁻¹ * w y i
        exact mul_comm _ _

end HilbertQ2

#print axioms HilbertQ2.trace_L
#print axioms HilbertQ2.PointedCubicEquiv.split3_fixed
#print axioms HilbertQ2.split3_action

