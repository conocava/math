import HilbertCore
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
Exact inequivalence certificate for the two 22-dimensional examples.
Instead of orienting all frames, it distinguishes the two Clifford systems
by the existence of a nonzero universal anticommuter.
-/
namespace HilbertQ2
open Matrix
open scoped BigOperators Matrix

abbrev SIdx := Fin 8 ⊕ Fin 8
abbrev SmallS := Fin 4 ⊕ Fin 4

def J {R : Type*} [CommRing R] (mixed : Bool) (t : R) (u : U R) :
    Matrix SIdx SIdx R :=
  Matrix.fromBlocks (t • (1 : Matrix (Fin 8) (Fin 8) R)) (action mixed u)ᵀ
    (action mixed u) ((-t) • (1 : Matrix (Fin 8) (Fin 8) R))

private def cc : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,0,0,0; 0,-1,0,0; 0,0,-1,0; 0,0,0,-1]
private def swapRaw : Matrix SmallS SmallS ℝ := Matrix.fromBlocks 0 cc cc 0
private noncomputable def reindex8 :
    Matrix SmallS SmallS ℝ ≃ₐ[ℝ] Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv
noncomputable def swapConj : Matrix (Fin 8) (Fin 8) ℝ := reindex8 swapRaw
noncomputable def anti : Matrix SIdx SIdx ℝ := Matrix.fromBlocks 0 swapConj (-swapConj) 0

private theorem cc_left (u : U ℝ) : cc * left u = (right u)ᵀ * cc := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cc, left, right, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem cc_right (u : U ℝ) : cc * right u = (left u)ᵀ * cc := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cc, left, right, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem cc_leftT (u : U ℝ) : cc * (left u)ᵀ = right u * cc := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cc, left, right, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem cc_rightT (u : U ℝ) : cc * (right u)ᵀ = left u * cc := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cc, left, right, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem cc_sq : cc * cc = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cc, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

private theorem swapConj_sq : swapConj * swapConj = 1 := by
  unfold swapConj
  rw [← map_mul, ← map_one reindex8]
  congr 1
  simp [swapRaw, Matrix.fromBlocks_multiply, cc_sq, Matrix.fromBlocks_one]

private theorem swapConj_C (u : U ℝ) :
    swapConj * action true u = (action true u)ᵀ * swapConj := by
  change reindex8 swapRaw * reindex8 (actionRaw true u) =
    (reindex8 (actionRaw true u))ᵀ * reindex8 swapRaw
  have ht : (reindex8 (actionRaw true u))ᵀ = reindex8 (actionRaw true u)ᵀ := rfl
  rw [ht, ← map_mul, ← map_mul]
  congr 1
  simp [swapRaw, actionRaw, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    cc_left, cc_right]

private theorem swapConj_CT (u : U ℝ) :
    swapConj * (action true u)ᵀ = action true u * swapConj := by
  change reindex8 swapRaw * (reindex8 (actionRaw true u))ᵀ =
    reindex8 (actionRaw true u) * reindex8 swapRaw
  have ht : (reindex8 (actionRaw true u))ᵀ = reindex8 (actionRaw true u)ᵀ := rfl
  rw [ht, ← map_mul, ← map_mul]
  congr 1
  simp [swapRaw, actionRaw, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    cc_leftT, cc_rightT]

theorem anti_sq : anti * anti = -1 := by
  unfold anti
  simp [Matrix.fromBlocks_multiply, swapConj_sq, ← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]

theorem anti_ne_zero : anti ≠ 0 := by
  intro hz
  have h := anti_sq
  rw [hz, Matrix.zero_mul] at h
  have he := congrArg (fun M : Matrix SIdx SIdx ℝ => M (Sum.inl 0) (Sum.inl 0)) h
  norm_num at he

theorem anti_J_true (t : ℝ) (u : U ℝ) : anti * J true t u = -(J true t u * anti) := by
  unfold anti J
  simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg, swapConj_C, swapConj_CT,
    Matrix.smul_mul, Matrix.mul_smul]

def hu {R : Type*} [Zero R] [One R] (i : Fin 4) : U R := fun j => if j=i then 1 else 0

noncomputable def gam (i : Fin 5) : Matrix SIdx SIdx ℝ :=
  Fin.cases (J false 1 0) (fun i => J false 0 (hu i)) i

private theorem Lzero : left (0 : U ℝ) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [left]

private theorem Czero : action false (0 : U ℝ) = 0 := by
  change reindex8 (actionRaw false 0) = 0
  simp [actionRaw, Lzero]

private theorem Lreal : left (hu (0 : Fin 4) : U ℝ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [left, hu, Matrix.one_apply]

private theorem Lskew (i : Fin 3) :
    (left (hu i.succ : U ℝ))ᵀ = -left (hu i.succ) := by
  ext x y
  fin_cases i <;> fin_cases x <;> fin_cases y <;>
    norm_num [left, hu, Matrix.transpose_apply]

private theorem Creal : action false (hu (0 : Fin 4) : U ℝ) = 1 := by
  change reindex8 (actionRaw false (hu 0)) = 1
  simp [actionRaw, Lreal, Matrix.fromBlocks_one]

private theorem Cskew (i : Fin 3) :
    (action false (hu i.succ : U ℝ))ᵀ = -action false (hu i.succ) := by
  change reindex8 (actionRaw false (hu i.succ))ᵀ = -reindex8 (actionRaw false (hu i.succ))
  rw [← map_neg]
  congr 1
  simp [actionRaw, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg, Lskew]

private theorem Lijk :
    left (hu (1 : Fin 4) : U ℝ) * left (hu (2 : Fin 4)) * left (hu (3 : Fin 4)) = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [left, hu, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

private theorem Cijk :
    action false (hu (1 : Fin 4) : U ℝ) * action false (hu (2 : Fin 4)) *
      action false (hu (3 : Fin 4)) = -1 := by
  change reindex8 (actionRaw false (hu 1)) * reindex8 (actionRaw false (hu 2)) *
    reindex8 (actionRaw false (hu 3)) = -1
  rw [← map_mul, ← map_mul, ← map_one reindex8, ← map_neg]
  congr 1
  simp [actionRaw, Matrix.fromBlocks_multiply, Lijk, ← Matrix.fromBlocks_one,
    Matrix.fromBlocks_neg]

private theorem gam0 : gam 0 =
    Matrix.fromBlocks (1 : Matrix (Fin 8) (Fin 8) ℝ) 0 0 (-1) := by
  change J false 1 0 = _
  simp [J, Czero]

private theorem gam1 : gam 1 =
    Matrix.fromBlocks (0 : Matrix (Fin 8) (Fin 8) ℝ) 1 1 0 := by
  change J false 0 (hu 0) = _
  simp [J, Creal]

private theorem gamImag (i : Fin 3) : gam i.succ.succ =
    Matrix.fromBlocks (0 : Matrix (Fin 8) (Fin 8) ℝ)
      (-(action false (hu i.succ))) (action false (hu i.succ)) 0 := by
  change J false 0 (hu i.succ) = _
  simp [J, Cskew]

def word5 {M : Type*} [Mul M] (x0 x1 x2 x3 x4 : M) : M := x0 * x1 * x2 * x3 * x4

/-- For the all-left system this ordered fivefold product is the identity. -/
theorem gam_product : word5 (gam 0) (gam 1) (gam 2) (gam 3) (gam 4) = 1 := by
  rw [word5, gam0, gam1,
    show gam 2 = _ from gamImag 0, show gam 3 = _ from gamImag 1,
    show gam 4 = _ from gamImag 2]
  simp [Matrix.fromBlocks_multiply, Cijk, Matrix.fromBlocks_one]

private theorem anticomm_mul {M : Type*} [Ring M] {s x y : M}
    (hx : s*x = -(x*s)) (hy : s*y = -(y*s)) :
    s*(x*y) = (x*y)*s := by
  calc
    s*(x*y) = (s*x)*y := (mul_assoc _ _ _).symm
    _ = -(x*(s*y)) := by rw [hx, neg_mul, mul_assoc]
    _ = (x*y)*s := by rw [hy, mul_neg, neg_neg, mul_assoc]

private theorem commute_mul_anti {M : Type*} [Ring M] {s x y : M}
    (hx : s*x = x*s) (hy : s*y = -(y*s)) :
    s*(x*y) = -((x*y)*s) := by
  rw [← mul_assoc, hx, mul_assoc, hy, mul_neg, mul_assoc]

theorem anti_odd_word (t : Fin 5 → ℝ) (u : Fin 5 → U ℝ) :
    anti * word5 (J true (t 0) (u 0)) (J true (t 1) (u 1)) (J true (t 2) (u 2))
        (J true (t 3) (u 3)) (J true (t 4) (u 4)) =
      -(word5 (J true (t 0) (u 0)) (J true (t 1) (u 1)) (J true (t 2) (u 2))
        (J true (t 3) (u 3)) (J true (t 4) (u 4)) * anti) := by
  unfold word5
  exact commute_mul_anti (anticomm_mul (commute_mul_anti
    (anticomm_mul (anti_J_true _ _) (anti_J_true _ _)) (anti_J_true _ _))
    (anti_J_true _ _)) (anti_J_true _ _)

private theorem odd_word_ne_one (t : Fin 5 → ℝ) (u : Fin 5 → U ℝ) :
    word5 (J true (t 0) (u 0)) (J true (t 1) (u 1)) (J true (t 2) (u 2))
        (J true (t 3) (u 3)) (J true (t 4) (u 4)) ≠ 1 := by
  intro he
  have hanti := anti_odd_word t u
  rw [he, mul_one, one_mul] at hanti
  apply anti_ne_zero
  ext i j
  have he' := congrArg (fun M : Matrix SIdx SIdx ℝ => M i j) hanti
  change anti i j = -(anti i j) at he'
  change anti i j = 0
  linarith

/-- No invertible matrix can simultaneously conjugate the five all-left
generators into the mixed family, even allowing arbitrary mixed vectors. -/
theorem no_clifford_intertwiner
    (G H : Matrix SIdx SIdx ℝ) (hGH : G*H=1) (hHG : H*G=1)
    (t : Fin 5 → ℝ) (u : Fin 5 → U ℝ)
    (inter : ∀ i : Fin 5, J true (t i) (u i) = G * gam i * H) :
    False := by
  apply odd_word_ne_one t u
  rw [word5, inter 0, inter 1, inter 2, inter 3, inter 4]
  have cancel (A B : Matrix SIdx SIdx ℝ) :
      (G*A*H)*(G*B*H) = G*(A*B)*H := by
    calc
      (G*A*H)*(G*B*H) = G*A*(H*G)*B*H := by simp only [mul_assoc]
      _ = _ := by rw [hHG, mul_one, mul_assoc G]
  rw [cancel, cancel, cancel, cancel]
  change G * word5 (gam 0) (gam 1) (gam 2) (gam 3) (gam 4) * H = 1
  rw [gam_product, mul_one, hGH]

end HilbertQ2

#print axioms HilbertQ2.anti_J_true
#print axioms HilbertQ2.gam_product
#print axioms HilbertQ2.no_clifford_intertwiner

