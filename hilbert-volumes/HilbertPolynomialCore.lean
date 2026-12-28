import HilbertCubicRigidity
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Real cubics, as polynomial expressions over any real algebra. -/
namespace HilbertQ2
open Matrix
open scoped Matrix BigOperators
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

def algEntry {R : Type} [CommRing R] [Algebra ℝ R] (m : Bool) (u : U R)
    (k j : Fin 8) : R :=
  ∑ i : Fin 4, u i * algebraMap ℝ R (action m (hu i) k j)

def algTri {R : Type} [CommRing R] [Algebra ℝ R] (m : Bool) (u : U R) (v w : Spin R) : R :=
  ∑ k, w k * ∑ j, algEntry m u k j * v j

def algH {R : Type} [CommRing R] [Algebra ℝ R] (x : Point R) : R := a x * b x - sq (q x)

def algF {R : Type} [CommRing R] [Algebra ℝ R] (m : Bool) (x : Point R) : R :=
  b x * sq (v x) + a x * sq (w x) - 2 * algTri m (q x) (v x) (w x)

def algD {R : Type} [CommRing R] [Algebra ℝ R] (m : Bool) (x : Point R) : R :=
  algH x * c x - algF m x

def algAct {R : Type} [CommRing R] [Algebra ℝ R] (g : Point ℝ ≃ₗ[ℝ] Point ℝ)
    (x : Point R) : Point R := fun i => ∑ j, x j * algebraMap ℝ R (g (δ j) i)

theorem algEntry_real (m : Bool) (u : U ℝ) (k j : Fin 8) :
    algEntry m u k j = action m u k j := by
  have he : (∑ i : Fin 4, u i • hu i) = u := by
    funext j
    simp [Finset.sum_apply, hu, Pi.smul_apply, smul_eq_mul, mul_ite, eq_comm]
  let A : U ℝ →ₗ[ℝ] Matrix (Fin 8) (Fin 8) ℝ :=
    { toFun := action m, map_add' := action_add m, map_smul' := action_smul m }
  have h := congrArg (fun y : U ℝ => A y k j) he
  change _ = action m u k j at h
  simp only [algEntry, Algebra.algebraMap_self, RingHom.id_apply]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  exact h

theorem algTri_real (m : Bool) (u : U ℝ) (v w : Spin ℝ) :
    algTri m u v w = triAction m u v w := by
  simp only [algTri, algEntry_real, triAction, dot, Matrix.mulVec, dotProduct]

theorem algD_real (m : Bool) (x : Point ℝ) : algD m x = cubicD m x := by
  simp only [algD,algF,algH,algTri_real,cubicD]
  ring

theorem algAct_real (g : Point ℝ ≃ₗ[ℝ] Point ℝ) (x : Point ℝ) : algAct g x = g x := by
  have he := congrArg (fun y : Point ℝ => g y) (δ_decomp x)
  funext i
  have h := congrFun he i
  simpa only [algAct, Algebra.algebraMap_self,RingHom.id_apply,map_sum,
    map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h

section Hom
variable {R S : Type} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S]
variable (f : R →ₐ[ℝ] S)

theorem sq_map_alg {ι : Type} [Fintype ι] (x : ι → R) :
    f (sq x) = sq (fun i => f (x i)) := by simp [sq, dot, map_sum]

theorem algH_map (x : Point R) : f (algH x) = algH (fun i => f (x i)) := by
  simp only [algH, map_sub, map_mul, sq_map_alg]
  rfl

theorem algF_map (m : Bool) (x : Point R) :
    f (algF m x) = algF m (fun i => f (x i)) := by
  simp only [algF, algTri, algEntry, map_sub,map_add,map_mul,map_ofNat,map_sum,
    AlgHom.commutes,sq_map_alg]
  rfl

theorem algD_map (m : Bool) (x : Point R) :
    f (algD m x) = algD m (fun i => f (x i)) := by
  simp only [algD,map_sub,map_mul,algH_map,algF_map]
  rfl

theorem algAct_map (g : Point ℝ ≃ₗ[ℝ] Point ℝ) (x : Point R) :
    (fun i => f (algAct g x i)) = algAct g (fun i => f (x i)) := by
  funext i
  simp only [algAct, map_sum,map_mul,AlgHom.commutes]
end Hom

section Scalar
variable {R : Type} [CommRing R] [Algebra ℝ R]

theorem algAct_smul (g : Point ℝ ≃ₗ[ℝ] Point ℝ) (x : Point R) (t : R) :
    algAct g (t • x) = t • algAct g x := by
  funext i
  simp only [algAct,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem a_smul_alg (t : R) (x : Point R) : a (t • x) = t * a x := rfl
theorem b_smul_alg (t : R) (x : Point R) : b (t • x) = t * b x := rfl
theorem c_smul_alg (t : R) (x : Point R) : c (t • x) = t * c x := rfl
theorem q_smul_alg (t : R) (x : Point R) : q (t • x) = t • q x := rfl
theorem v_smul_alg (t : R) (x : Point R) : v (t • x) = t • v x := rfl
theorem w_smul_alg (t : R) (x : Point R) : w (t • x) = t • w x := rfl

theorem alg_sq_smul {ι : Type} [Fintype ι] (t : R) (x : ι → R) :
    sq (t • x) = t^2 * sq x := by
  simp only [sq,dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem algTri_smul (m : Bool) (u : U R) (v w : Spin R) (t : R) :
    algTri m (t • u) (t • v) (t • w) = t^3 * algTri m u v w := by
  unfold algTri algEntry
  simp only [Pi.smul_apply,smul_eq_mul]
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem algD_smul (m : Bool) (x : Point R) (t : R) : algD m (t • x) = t^3*algD m x := by
  simp only [algD,algH,algF,a_smul_alg,b_smul_alg,c_smul_alg,q_smul_alg,v_smul_alg,w_smul_alg,
    alg_sq_smul,algTri_smul]
  ring
end Scalar

end
end HilbertQ2

