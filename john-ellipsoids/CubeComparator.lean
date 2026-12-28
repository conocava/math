import SimplexMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option warningAsError true
open scoped BigOperators ENNReal Matrix
open Set MeasureTheory

namespace YangJohn.CubeComparator
open SimplexMeasure

abbrev X := Fin 5 → ℝ

def cube : Set X := Icc (-1) 1
def crossPolytope : Set X := {x | ∑ i, |x i| ≤ 1}
def polar (S : Set X) : Set X := {y | ∀ x ∈ S, ∑ i, x i * y i ≤ 1}

theorem polar_cube : polar cube = crossPolytope := by
  ext y
  constructor
  · intro hy
    let x : X := fun i => if 0 ≤ y i then 1 else -1
    have hx : x ∈ cube := by
      change ((-1 : X) ≤ x ∧ x ≤ 1)
      constructor <;> intro i <;> dsimp [x] <;> split <;> norm_num
    have h := hy x hx
    change ∑ i, |y i| ≤ 1
    convert h using 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 ≤ y i
    · simp [x, hi, abs_of_nonneg hi]
    · simp [x, hi, abs_of_neg (lt_of_not_ge hi)]
  · intro hy x hx
    have H : ∀ i, x i * y i ≤ |y i| := by
      intro i
      have hn : -1 ≤ x i := hx.1 i
      have hp : x i ≤ 1 := hx.2 i
      by_cases hi : 0 ≤ y i
      · simpa [abs_of_nonneg hi] using mul_le_mul_of_nonneg_right hp hi
      · simpa [abs_of_neg (lt_of_not_ge hi)] using mul_le_mul_of_nonpos_right hn (le_of_not_ge hi)
    exact (Finset.sum_le_sum fun i _ => H i).trans hy

def sign (s : Fin 5 → Bool) (i : Fin 5) : ℝ := if s i then 1 else -1

theorem abs_sign (s : Fin 5 → Bool) (i : Fin 5) : |sign s i| = 1 := by
  simp only [sign]
  split <;> norm_num

theorem sign_sq (s : Fin 5 → Bool) (i : Fin 5) : (sign s i)^2 = 1 := by
  simp only [sign]
  split <;> norm_num

def sector (s : Fin 5 → Bool) : Set X :=
  crossPolytope ∩ {x | ∀ i, 0 ≤ sign s i * x i}

theorem sector_closed (s : Fin 5 → Bool) : IsClosed (sector s) := by
  have hp : IsClosed crossPolytope := isClosed_le (by fun_prop) continuous_const
  have hset : {x : X | ∀ i, 0 ≤ sign s i * x i} = ⋂ i, {x | 0 ≤ sign s i * x i} := by
    ext x
    simp
  rw [sector, hset]
  exact hp.inter (isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop))

def D (s : Fin 5 → Bool) : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal (sign s)

theorem D_apply (s : Fin 5 → Bool) (x : X) (i : Fin 5) :
    ((D s).mulVecLin x) i = sign s i * x i := by
  change (Matrix.diagonal (sign s) *ᵥ x) i = _
  exact Matrix.mulVec_diagonal _ _ _

theorem abs_det_D (s : Fin 5 → Bool) : |(D s).det| = 1 := by
  rw [D, Matrix.det_diagonal, Finset.abs_prod]
  simp [abs_sign]

theorem sector_image (s : Fin 5 → Bool) :
    sector s = (D s).mulVecLin '' stdSimplexLE 5 1 := by
  have hss : ∀ x : X, ∑ i, |(D s).mulVecLin x i| = ∑ i, |x i| := by
    intro x
    apply Finset.sum_congr rfl
    intro i _
    simp [D_apply, abs_mul, abs_sign]
  have hp : ∀ (x : X) i, sign s i * ((D s).mulVecLin x) i = x i := by
    intro x i
    rw [D_apply, ← mul_assoc, ← pow_two, sign_sq, one_mul]
  ext y
  constructor
  · intro hy
    refine ⟨(D s).mulVecLin y, ⟨fun i => by rw [D_apply]; exact hy.2 i, ?_⟩, ?_⟩
    · calc
        ∑ i, (D s).mulVecLin y i = ∑ i, |(D s).mulVecLin y i| := by
          apply Finset.sum_congr rfl
          intro i _
          exact (abs_of_nonneg (by rw [D_apply]; exact hy.2 i)).symm
        _ = _ := hss y
        _ ≤ _ := hy.1
    · funext i
      rw [D_apply, hp]
  · rintro ⟨x, hx, rfl⟩
    constructor
    · change ∑ i, |(D s).mulVecLin x i| ≤ 1
      rw [hss]
      simpa only [abs_of_nonneg (hx.1 _)] using hx.2
    · intro i
      rw [hp]
      exact hx.1 i

theorem sector_vol (s : Fin 5 → Bool) : volume (sector s) = ENNReal.ofReal (1/120 : ℝ) := by
  rw [sector_image, Measure.addHaar_image_linearMap, Matrix.det_mulVecLin, abs_det_D,
    ENNReal.ofReal_one, one_mul, volume_stdSimplexLE _ _ (by norm_num)]
  norm_num [Nat.factorial]

theorem sector_aedisjoint : Pairwise (fun a b => AEDisjoint (volume : Measure X) (sector a) (sector b)) := by
  intro a b hab
  classical
  have H : ∃ i, a i ≠ b i := by
    by_contra! hin
    exact hab (funext hin)
  obtain ⟨i, hi⟩ := H
  apply measure_mono_null _ (Measure.pi_hyperplane (fun _ : Fin 5 => (volume : Measure ℝ)) i 0)
  intro x hx
  have ha : 0 ≤ sign a i * x i := hx.1.2 i
  have hb : 0 ≤ sign b i * x i := hx.2.2 i
  change x i = 0
  cases e : a i <;> cases f : b i
  all_goals simp [e, f] at hi
  all_goals simp [sign, e, f] at ha hb
  all_goals linarith

theorem sector_cover : (⋃ s, sector s) = crossPolytope := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hx
    exact hs.1
  · intro hx
    classical
    let s : Fin 5 → Bool := fun i => decide (0 ≤ x i)
    apply Set.mem_iUnion.mpr
    refine ⟨s, hx, fun i => ?_⟩
    by_cases h : 0 ≤ x i
    · simp [sign, s, h]
    · simp [sign, s, h]
      exact le_of_not_ge h

theorem volume_crossPolytope : volume crossPolytope = ENNReal.ofReal (32/120 : ℝ) := by
  rw [← sector_cover, measure_iUnion₀ sector_aedisjoint (fun s => (sector_closed s).measurableSet.nullMeasurableSet),
    tsum_fintype]
  simp_rw [sector_vol]
  rw [← ENNReal.ofReal_sum_of_nonneg]
  · norm_num [Fintype.card_fun]
  · intro s hs
    positivity

theorem volume_cube : volume cube = ENNReal.ofReal (32 : ℝ) := by
  rw [cube, Real.volume_Icc_pi, ← ENNReal.ofReal_prod_of_nonneg]
  · norm_num
  · intro i hi
    norm_num

theorem actualEuclideanCubeProduct :
    (volume cube).toReal * (volume (polar cube)).toReal = (128/15 : ℝ) := by
  rw [polar_cube, volume_cube, volume_crossPolytope, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num)]
  norm_num

#print axioms actualEuclideanCubeProduct

end YangJohn.CubeComparator
