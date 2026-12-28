import HilbertCore
import Mathlib.Tactic

/-! Algebra shared by the centered-ray transport and the two cone
automorphism families. All identities are exact over real coordinates. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
open Matrix
open scoped BigOperators Matrix

namespace HilbertQ2

section Coordinates
variable {R : Type*}

@[simp] theorem a_mk (l m n : R) (u : U R) (p s : Spin R) :
    a (mkPoint l m n u p s) = l := rfl
@[simp] theorem b_mk (l m n : R) (u : U R) (p s : Spin R) :
    b (mkPoint l m n u p s) = m := rfl
@[simp] theorem c_mk (l m n : R) (u : U R) (p s : Spin R) :
    c (mkPoint l m n u p s) = n := rfl
@[simp] theorem q_mk (l m n : R) (u : U R) (p s : Spin R) :
    q (mkPoint l m n u p s) = u := rfl
@[simp] theorem v_mk (l m n : R) (u : U R) (p s : Spin R) :
    v (mkPoint l m n u p s) = p := rfl
@[simp] theorem w_mk (l m n : R) (u : U R) (p s : Spin R) :
    w (mkPoint l m n u p s) = s := rfl

theorem point_eta (x : Point R) : mkPoint (a x) (b x) (c x) (q x) (v x) (w x) = x := by
  funext i
  rcases i with i | i
  · fin_cases i <;> rfl
  · rcases i with i | i
    · rfl
    · cases i <;> rfl

theorem point_ext {x y : Point R} (ha : a x = a y) (hb : b x = b y) (hc : c x = c y)
    (hq : q x = q y) (hv : v x = v y) (hw : w x = w y) : x = y := by
  rw [← point_eta x, ← point_eta y, ha,hb,hc,hq,hv,hw]

end Coordinates

section GenericGram
variable {R : Type*} [CommRing R]

theorem left_mul_transpose (u : U R) : left u * (left u)ᵀ = sq u • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [left, sq, dot, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.sum_univ_four, Matrix.smul_apply, smul_eq_mul] <;> ring

theorem left_transpose_mul (u : U R) : (left u)ᵀ * left u = sq u • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [left, sq, dot, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.sum_univ_four, Matrix.smul_apply, smul_eq_mul] <;> ring

theorem right_mul_transpose (u : U R) : right u * (right u)ᵀ = sq u • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [right, sq, dot, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.sum_univ_four, Matrix.smul_apply, smul_eq_mul] <;> ring

theorem right_transpose_mul (u : U R) : (right u)ᵀ * right u = sq u • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [right, sq, dot, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.sum_univ_four, Matrix.smul_apply, smul_eq_mul] <;> ring

theorem block_diag_mul {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m m R) (C D : Matrix n n R) :
    fromBlocks A 0 0 C * fromBlocks B 0 0 D = fromBlocks (A*B) 0 0 (C*D) := by
  simp [Matrix.fromBlocks_multiply]

theorem block_diag_transpose {m n : Type*}
    (A : Matrix m m R) (B : Matrix n n R) :
    (fromBlocks A 0 0 B)ᵀ = fromBlocks Aᵀ 0 0 Bᵀ := by
  ext i j
  cases i <;> cases j <;> rfl

theorem block_diag_one {m n : Type*} [DecidableEq m] [DecidableEq n] (r : R) :
    fromBlocks (r • (1 : Matrix m m R)) 0 0 (r • (1 : Matrix n n R)) = r • 1 := by
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]

theorem actionRaw_gram (m : Bool) (u : U R) :
    (actionRaw m u)ᵀ * actionRaw m u = sq u • 1 := by
  cases m <;> simp [actionRaw,
    block_diag_transpose, block_diag_mul, left_transpose_mul, right_transpose_mul, block_diag_one]

theorem actionRaw_gram' (m : Bool) (u : U R) :
    actionRaw m u * (actionRaw m u)ᵀ = sq u • 1 := by
  cases m <;> simp [actionRaw,
    block_diag_transpose, block_diag_mul, left_mul_transpose, right_mul_transpose, block_diag_one]

theorem reindex_mul_local {ι η : Type*} [Fintype ι] [Fintype η] (e : ι ≃ η)
    (A B : Matrix ι ι R) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  ext i j
  exact Equiv.sum_comp e.symm (fun k => A (e.symm i) k * B k (e.symm j))

theorem reindex_transpose_local {ι η : Type*} (e : ι ≃ η) (A : Matrix ι ι R) :
    (Matrix.reindex e e A)ᵀ = Matrix.reindex e e Aᵀ := rfl

theorem reindex_one_local {ι η : Type*} [DecidableEq ι] [DecidableEq η]
    (e : ι ≃ η) (r : R) :
    Matrix.reindex e e (r • (1 : Matrix ι ι R)) = r • 1 := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.one_apply, Matrix.smul_apply]

theorem action_gram (m : Bool) (u : U R) :
    (action m u)ᵀ * action m u = sq u • 1 := by
  rw [action, reindex_transpose_local, reindex_mul_local, actionRaw_gram, reindex_one_local]

theorem action_gram' (m : Bool) (u : U R) :
    action m u * (action m u)ᵀ = sq u • 1 := by
  rw [action, reindex_transpose_local, reindex_mul_local, actionRaw_gram', reindex_one_local]

theorem action_add (m : Bool) (u z : U R) :
    action m (u+z) = action m u + action m z := by
  have lm : left (u+z) = left u + left z := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [left, add_comm]
  have rm : right (u+z) = right u + right z := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [right, add_comm]
  have h : actionRaw m (u+z) = actionRaw m u + actionRaw m z := by
    cases m <;> ext i j <;> cases i <;> cases j <;> simp [actionRaw, lm, rm]
  unfold action
  rw [h]
  rfl

theorem action_smul (m : Bool) (t : R) (u : U R) :
    action m (t • u) = t • action m u := by
  have lm : left (t • u) = t • left u := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [left, Matrix.smul_apply, smul_eq_mul, mul_neg]
  have rm : right (t • u) = t • right u := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [right, Matrix.smul_apply, smul_eq_mul, mul_neg]
  have h : actionRaw m (t • u) = t • actionRaw m u := by
    cases m <;> ext i j <;> cases i <;> cases j <;> simp [actionRaw, lm, rm, Matrix.smul_apply]
  unfold action
  rw [h]
  rfl

@[simp] theorem action_zero (m : Bool) : action m (0 : U R) = 0 := by
  simpa using action_smul m (0:R) 0

theorem sq_nonneg_real {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ sq x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem sq_eq_zero_real {ι : Type*} [Fintype ι] (x : ι → ℝ) : sq x = 0 ↔ x = 0 := by
  classical
  constructor
  · intro h
    funext i
    have H := Finset.single_le_sum (f:=fun j => x j*x j) (fun j _ => mul_self_nonneg (x j))
      (Finset.mem_univ i)
    change x i * x i ≤ sq x at H
    rw [h] at H
    change x i = 0
    exact mul_self_eq_zero.mp (le_antisymm H (mul_self_nonneg _))
  · rintro rfl
    simp [sq, dot]

end GenericGram

noncomputable section
def rotation (u : U ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  if u = 0 then 1 else (sq u)⁻¹ • (action true u * (action false u)ᵀ)

theorem rotation_align (u : U ℝ) : rotation u * action false u = action true u := by
  by_cases h : u=0
  · subst u
    simp [rotation]
  have hu : sq u ≠ 0 := fun e => h ((sq_eq_zero_real u).mp e)
  rw [rotation, ite_eq_right h, smul_mul_assoc, mul_assoc, action_gram, Matrix.mul_smul, mul_one,
    smul_smul, inv_mul_cancel₀ hu, one_smul]

theorem crossed_gram (A B : Matrix (Fin 8) (Fin 8) ℝ) (k : ℝ)
    (hL : A * Aᵀ = k • 1) (hR : Bᵀ * B = k • 1) :
    (A * Bᵀ) * (B * Aᵀ) = (k*k) • 1 := by
  rw [mul_assoc, ← mul_assoc Bᵀ B, hR, Matrix.smul_mul, one_mul, Matrix.mul_smul,
    hL, smul_smul]

theorem inv_sq_smul (k : ℝ) (hk : k ≠ 0) :
    (k⁻¹ * k⁻¹) • ((k*k) • (1 : Matrix (Fin 8) (Fin 8) ℝ)) = 1 := by
  rw [smul_smul]
  have h : (k⁻¹ * k⁻¹) * (k*k) = 1 := by field_simp
  rw [h, one_smul]

theorem rotation_gram (u : U ℝ) :
    (rotation u)ᵀ * rotation u = 1 := by
  by_cases h : u=0
  · subst u; simp [rotation]
  have hu : sq u ≠ 0 := fun e => h ((sq_eq_zero_real u).mp e)
  rw [rotation, ite_eq_right h, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.smul_mul, Matrix.mul_smul]
  have hh := crossed_gram (action false u) (action true u) (sq u)
    (action_gram' false u) (action_gram true u)
  rw [hh]
  simpa only [smul_smul, mul_assoc] using inv_sq_smul _ hu

theorem rotation_gram' (u : U ℝ) :
    rotation u * (rotation u)ᵀ = 1 := by
  by_cases h : u=0
  · subst u; simp [rotation]
  have hu : sq u ≠ 0 := fun e => h ((sq_eq_zero_real u).mp e)
  rw [rotation, ite_eq_right h, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.smul_mul, Matrix.mul_smul]
  have hh := crossed_gram (action true u) (action false u) (sq u)
    (action_gram' true u) (action_gram false u)
  rw [hh]
  simpa only [smul_smul, mul_assoc] using inv_sq_smul _ hu

theorem sq_smul_real {ι : Type*} [Fintype ι] (r : ℝ) (x : ι → ℝ) : sq (r • x) = (r*r) * sq x := by
  simp only [sq, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Scale invariance is why the point-dependent conjugacy transports *entire*
centered chords, even though it is not a linear map of all points. -/
theorem rotation_smul (r : ℝ) (hr : r ≠ 0) (u : U ℝ) :
    rotation (r • u) = rotation u := by
  by_cases hu : u=0
  · subst u; simp
  have hz : r • u ≠ 0 := smul_ne_zero hr hu
  have hq : sq u ≠ 0 := fun e => hu ((sq_eq_zero_real u).mp e)
  rw [rotation, ite_eq_right hz, rotation, ite_eq_right hu, sq_smul_real, action_smul,
    action_smul, Matrix.transpose_smul, smul_mul_assoc, Matrix.mul_smul, smul_smul,
    smul_smul]
  congr 1
  field_simp
end
end HilbertQ2
