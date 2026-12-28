import HilbertAlgebra
import HilbertClifford
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace HilbertQ2
open Matrix
open scoped BigOperators Matrix

set_option linter.unusedSimpArgs false

section Scalars
variable {ι : Type*} [Fintype ι]

theorem dot_swap (x y : ι → ℝ) : dot x y = dot y x := by
  simp [dot, mul_comm]

@[simp] theorem dot_zero_left_c (x : ι → ℝ) : dot 0 x = 0 := by simp [dot]
@[simp] theorem dot_zero_right_c (x : ι → ℝ) : dot x 0 = 0 := by simp [dot]
theorem dot_add_left_c (x y z : ι → ℝ) : dot (x+y) z = dot x z + dot y z := by
  simp [dot, add_mul, Finset.sum_add_distrib]
theorem dot_add_right_c (x y z : ι → ℝ) : dot x (y+z) = dot x y + dot x z := by
  simp [dot, mul_add, Finset.sum_add_distrib]
theorem dot_smul_left_c (r : ℝ) (x y : ι → ℝ) : dot (r • x) y = r * dot x y := by
  unfold dot
  simp [Finset.mul_sum, mul_assoc]
theorem dot_smul_right_c (r : ℝ) (x y : ι → ℝ) : dot x (r • y) = r * dot x y := by
  rw [dot_swap x, dot_smul_left_c, dot_swap y]
end Scalars

@[simp] theorem a_add_c (x y : Point ℝ) : a (x+y) = a x + a y := rfl
@[simp] theorem b_add_c (x y : Point ℝ) : b (x+y) = b x + b y := rfl
@[simp] theorem c_add_c (x y : Point ℝ) : c (x+y) = c x + c y := rfl
@[simp] theorem q_add_c (x y : Point ℝ) : q (x+y) = q x + q y := rfl
@[simp] theorem v_add_c (x y : Point ℝ) : v (x+y) = v x + v y := rfl
@[simp] theorem w_add_c (x y : Point ℝ) : w (x+y) = w x + w y := rfl
@[simp] theorem a_smul_c (r : ℝ) (x : Point ℝ) : a (r • x) = r * a x := rfl
@[simp] theorem b_smul_c (r : ℝ) (x : Point ℝ) : b (r • x) = r * b x := rfl
@[simp] theorem c_smul_c (r : ℝ) (x : Point ℝ) : c (r • x) = r * c x := rfl
@[simp] theorem q_smul_c (r : ℝ) (x : Point ℝ) : q (r • x) = r • q x := rfl
@[simp] theorem v_smul_c (r : ℝ) (x : Point ℝ) : v (r • x) = r • v x := rfl
@[simp] theorem w_smul_c (r : ℝ) (x : Point ℝ) : w (r • x) = r • w x := rfl
@[simp] theorem a_zero_c : a (0 : Point ℝ) = 0 := rfl
@[simp] theorem b_zero_c : b (0 : Point ℝ) = 0 := rfl
@[simp] theorem c_zero_c : c (0 : Point ℝ) = 0 := rfl
@[simp] theorem q_zero_c : q (0 : Point ℝ) = 0 := rfl
@[simp] theorem v_zero_c : v (0 : Point ℝ) = 0 := rfl
@[simp] theorem w_zero_c : w (0 : Point ℝ) = 0 := rfl

noncomputable def triAction (m : Bool) (u : U ℝ) (v w : Spin ℝ) : ℝ :=
  dot w (action m u *ᵥ v)

@[simp] theorem triAction_zero_u (m : Bool) (v w : Spin ℝ) : triAction m 0 v w = 0 := by
  simp [triAction]
@[simp] theorem triAction_zero_v (m : Bool) (u : U ℝ) (w : Spin ℝ) : triAction m u 0 w = 0 := by
  simp [triAction]
@[simp] theorem triAction_zero_w (m : Bool) (u : U ℝ) (v : Spin ℝ) : triAction m u v 0 = 0 := by
  simp [triAction]
theorem triAction_add_u (m : Bool) (u z : U ℝ) (v w : Spin ℝ) :
    triAction m (u+z) v w = triAction m u v w + triAction m z v w := by
  simp [triAction, action_add, Matrix.add_mulVec, dot_add_right_c]
theorem triAction_add_v (m : Bool) (u : U ℝ) (v z w : Spin ℝ) :
    triAction m u (v+z) w = triAction m u v w + triAction m u z w := by
  simp [triAction, Matrix.mulVec_add, dot_add_right_c]
theorem triAction_add_w (m : Bool) (u : U ℝ) (v w z : Spin ℝ) :
    triAction m u v (w+z) = triAction m u v w + triAction m u v z := by
  simp [triAction, dot_add_left_c]
theorem triAction_smul_u (m : Bool) (r : ℝ) (u : U ℝ) (v w : Spin ℝ) :
    triAction m (r • u) v w = r * triAction m u v w := by
  simp [triAction, action_smul, Matrix.smul_mulVec, dot_smul_right_c]
theorem triAction_smul_v (m : Bool) (r : ℝ) (u : U ℝ) (v w : Spin ℝ) :
    triAction m u (r • v) w = r * triAction m u v w := by
  simp [triAction, Matrix.mulVec_smul, dot_smul_right_c]
theorem triAction_smul_w (m : Bool) (r : ℝ) (u : U ℝ) (v w : Spin ℝ) :
    triAction m u v (r • w) = r * triAction m u v w := by
  simp [triAction, dot_smul_left_c]
theorem triAction_v_transpose (m : Bool) (u : U ℝ) (v w : Spin ℝ) :
    triAction m u v w = dot ((action m u)ᵀ *ᵥ w) v := by
  unfold triAction dot
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro _ _
  apply Finset.sum_congr rfl
  intro _ _
  ring

noncomputable def cubicD (m : Bool) (x : Point ℝ) : ℝ :=
  (a x*b x - sq (q x))*c x - b x*sq (v x) - a x*sq (w x) +
    2*triAction m (q x) (v x) (w x)

noncomputable def symS (x : Point ℝ) : ℝ :=
  a x*b x + a x*c x + b x*c x - sq (q x) - sq (v x) - sq (w x)

noncomputable def normQ (x : Point ℝ) : ℝ :=
  a x^2 + b x^2 + c x^2 + 2*(sq (q x) + sq (v x) + sq (w x))

noncomputable def paired (x y : Point ℝ) : ℝ :=
  a x*a y + b x*b y + c x*c y +
    2*(dot (q x) (q y) + dot (v x) (v y) + dot (w x) (w y))

theorem normQ_formula (x : Point ℝ) : normQ x = traceSlice x ^ 2 - 2*symS x := by
  unfold normQ traceSlice symS
  ring

theorem paired_formula (x y : Point ℝ) :
    paired x y = (normQ (x+y) - normQ x - normQ y)/2 := by
  unfold paired normQ sq
  simp only [a_add_c, b_add_c, c_add_c, q_add_c, v_add_c, w_add_c,
    dot_add_left_c, dot_add_right_c]
  rw [dot_swap (q y) (q x), dot_swap (v y) (v x), dot_swap (w y) (w x)]
  ring

theorem cubic_line (m : Bool) (x : Point ℝ) (t : ℝ) :
    cubicD m (x+t • o) = t^3 + traceSlice x*t^2 + symS x*t + cubicD m x := by
  unfold cubicD symS traceSlice
  simp [o]
  ring

theorem traceSlice_eq_eval (m : Bool) (x : Point ℝ) :
    traceSlice x = (cubicD m (x+(1:ℝ) • o) + cubicD m (x+(-1:ℝ) • o))/2 - cubicD m x := by
  rw [cubic_line, cubic_line]
  ring

theorem symS_eq_eval (m : Bool) (x : Point ℝ) :
    symS x = (cubicD m (x+(1:ℝ) • o) - cubicD m (x+(-1:ℝ) • o))/2 - 1 := by
  rw [cubic_line, cubic_line]
  ring

noncomputable def cubicH (m : Bool) (x : Point ℝ) : ℝ :=
  a x^3 + b x^3 + c x^3 + 3*((a x+b x)*sq (q x) +
  (a x+c x)*sq (v x) + (b x+c x)*sq (w x)) + 6*triAction m (q x) (v x) (w x)

theorem cubicH_from_D (m : Bool) (x : Point ℝ) :
    cubicH m x = traceSlice x^3 - 3*traceSlice x*symS x + 3*cubicD m x := by
  unfold cubicH traceSlice symS cubicD
  ring

noncomputable def tensor (m : Bool) (x y z : Point ℝ) : ℝ :=
  a x*a y*a z + b x*b y*b z + c x*c y*c z
  + (a x+b x)*dot (q y) (q z) + (a y+b y)*dot (q x) (q z) + (a z+b z)*dot (q x) (q y)
  + (a x+c x)*dot (v y) (v z) + (a y+c y)*dot (v x) (v z) + (a z+c z)*dot (v x) (v y)
  + (b x+c x)*dot (w y) (w z) + (b y+c y)*dot (w x) (w z) + (b z+c z)*dot (w x) (w y)
  + triAction m (q x) (v y) (w z) + triAction m (q x) (v z) (w y)
  + triAction m (q y) (v x) (w z) + triAction m (q y) (v z) (w x)
  + triAction m (q z) (v x) (w y) + triAction m (q z) (v y) (w x)

theorem tensor_swap12 (m : Bool) (x y z : Point ℝ) : tensor m x y z = tensor m y x z := by
  unfold tensor
  rw [dot_swap (q y) (q x), dot_swap (v y) (v x), dot_swap (w y) (w x)]
  ring

theorem tensor_swap23 (m : Bool) (x y z : Point ℝ) : tensor m x y z = tensor m x z y := by
  unfold tensor
  rw [dot_swap (q z) (q y), dot_swap (v z) (v y), dot_swap (w z) (w y)]
  ring

theorem tensor_add_first (m : Bool) (x y z h : Point ℝ) :
    tensor m (x+y) z h = tensor m x z h + tensor m y z h := by
  simp only [tensor, a_add_c, b_add_c, c_add_c, q_add_c, v_add_c, w_add_c,
    dot_add_left_c, triAction_add_u, triAction_add_v, triAction_add_w]
  ring

theorem tensor_add_second (m : Bool) (x y z h : Point ℝ) :
    tensor m x (y+z) h = tensor m x y h + tensor m x z h := by
  rw [tensor_swap12 m x, tensor_add_first, tensor_swap12 m y, tensor_swap12 m z]

theorem tensor_add_third (m : Bool) (x y z h : Point ℝ) :
    tensor m x y (z+h) = tensor m x y z + tensor m x y h := by
  rw [tensor_swap23 m x y, tensor_add_second, tensor_swap23 m x z, tensor_swap23 m x h]

theorem tensor_smul_third (m : Bool) (r : ℝ) (x y z : Point ℝ) :
    tensor m x y (r • z) = r * tensor m x y z := by
  simp only [tensor, a_smul_c, b_smul_c, c_smul_c, q_smul_c, v_smul_c, w_smul_c,
    dot_smul_right_c, triAction_smul_u, triAction_smul_v, triAction_smul_w]
  ring

theorem tensor_smul_second (m : Bool) (r : ℝ) (x y z : Point ℝ) :
    tensor m x (r • y) z = r * tensor m x y z := by
  rw [tensor_swap23 m x, tensor_smul_third, tensor_swap23 m x z]

noncomputable def tensorMap (m : Bool) (x y : Point ℝ) : Point ℝ →ₗ[ℝ] ℝ where
  toFun := tensor m x y
  map_add' := tensor_add_third m x y
  map_smul' := fun r z => tensor_smul_third m r x y z

theorem tensor_diag (m : Bool) (x : Point ℝ) : tensor m x x x = cubicH m x := by
  unfold tensor cubicH sq
  ring

private theorem canonical_tensor (m : Bool) (x y z : Point ℝ) :
    tensor m x y z = (cubicH m (x+y+z) - cubicH m (x+y) - cubicH m (x+z) -
      cubicH m (y+z) + cubicH m x + cubicH m y + cubicH m z)/6 := by
  simp_rw [← tensor_diag, tensor_add_first, tensor_add_second, tensor_add_third]
  have h₁ : tensor m x z y = tensor m x y z := tensor_swap23 m x z y
  have h₂ : tensor m y x z = tensor m x y z := tensor_swap12 m y x z
  have h₃ : tensor m y z x = tensor m x y z :=
    (tensor_swap23 m y z x).trans h₂
  have h₄ : tensor m z x y = tensor m x y z :=
    (tensor_swap12 m z x y).trans h₁
  have h₅ : tensor m z y x = tensor m x y z :=
    (tensor_swap23 m z y x).trans h₄
  rw [h₁,h₂,h₃,h₄,h₅]
  ring

structure PointedCubicEquiv where
  linear : Point ℝ ≃ₗ[ℝ] Point ℝ
  base : linear o = o
  preservesD : ∀ x, cubicD true (linear x) = cubicD false x

theorem PointedCubicEquiv.trace_preserved (e : PointedCubicEquiv) (x : Point ℝ) :
    traceSlice (e.linear x) = traceSlice x := by
  have hplus : e.linear (x+(1:ℝ) • o) = e.linear x+(1:ℝ) • o := by
    rw [map_add, map_smul, e.base]
  have hminus : e.linear (x+(-1:ℝ) • o) = e.linear x+(-1:ℝ) • o := by
    rw [map_add, map_smul, e.base]
  rw [traceSlice_eq_eval true, traceSlice_eq_eval false, ← hplus, ← hminus,
    e.preservesD, e.preservesD, e.preservesD]

theorem PointedCubicEquiv.symS_preserved (e : PointedCubicEquiv) (x : Point ℝ) :
    symS (e.linear x) = symS x := by
  have hplus : e.linear (x+(1:ℝ) • o) = e.linear x+(1:ℝ) • o := by
    rw [map_add, map_smul, e.base]
  have hminus : e.linear (x+(-1:ℝ) • o) = e.linear x+(-1:ℝ) • o := by
    rw [map_add, map_smul, e.base]
  rw [symS_eq_eval true, symS_eq_eval false, ← hplus, ← hminus,
    e.preservesD, e.preservesD]

theorem PointedCubicEquiv.norm_preserved (e : PointedCubicEquiv) (x : Point ℝ) :
    normQ (e.linear x) = normQ x := by
  simp only [normQ_formula, e.trace_preserved, e.symS_preserved]

theorem PointedCubicEquiv.paired_preserved (e : PointedCubicEquiv) (x y : Point ℝ) :
    paired (e.linear x) (e.linear y) = paired x y := by
  simp only [paired_formula, ← map_add, e.norm_preserved]

theorem PointedCubicEquiv.cubicH_preserved (e : PointedCubicEquiv) (x : Point ℝ) :
    cubicH true (e.linear x) = cubicH false x := by
  simp only [cubicH_from_D, e.trace_preserved, e.symS_preserved, e.preservesD]

theorem PointedCubicEquiv.tensor_preserved (e : PointedCubicEquiv) (x y z : Point ℝ) :
    tensor true (e.linear x) (e.linear y) (e.linear z) = tensor false x y z := by
  simp only [canonical_tensor, ← map_add, e.cubicH_preserved]

end HilbertQ2

#print axioms HilbertQ2.cubic_line
#print axioms HilbertQ2.PointedCubicEquiv.tensor_preserved

