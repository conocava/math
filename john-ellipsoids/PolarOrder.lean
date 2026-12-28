import SimplexMeasure
import CubeSlab
import Mathlib.Data.Fin.Tuple.Sort
/-! The polar volume of the central six-cube section in the first-five-coordinate
chart. This proof establishes the measure of a set defined from the full
polar inequality; it does not postulate a triangulation or projection theorem.
Original derivation: partition the sum-zero hyperplane by coordinate order;
use weights (1,2,3,2,1) on successive gaps and the median support bound. -/
open MeasureTheory Matrix Set
open scoped BigOperators ENNReal
namespace YangJohn.PolarOrder
noncomputable section
set_option linter.unusedSimpArgs false

abbrev E := Fin 5 → ℝ
abbrev S := Equiv.Perm (Fin 6)
def ext6 {R : Type*} [AddCommGroup R] (x : Fin 5 → R) (i : Fin 6) : R :=
  if h : i.val < 5 then x ⟨i.val,h⟩ else -∑ j, x j
@[simp] theorem ext6_cast {R : Type*} [AddCommGroup R] (x : Fin 5 → R) (i : Fin 5) :
    ext6 x i.castSucc = x i := by simp [ext6]
@[simp] theorem ext6_last {R : Type*} [AddCommGroup R] (x : Fin 5 → R) :
    ext6 x (Fin.last 5) = -∑ i, x i := by simp [ext6]
@[simp] theorem sum_ext6 {R : Type*} [AddCommGroup R] (x : Fin 5 → R) :
    ∑ i, ext6 x i = 0 := by rw [Fin.sum_univ_castSucc]; simp [ext6]
theorem ext6_restrict {R : Type*} [AddCommGroup R] (f : Fin 6 → R) (hf : ∑ i, f i = 0) :
    ext6 (fun i : Fin 5 => f i.castSucc) = f := by
  ext i
  refine Fin.lastCases ?_ (fun j => by simp) i
  rw [Fin.sum_univ_castSucc] at hf
  rw [ext6_last]
  exact neg_eq_of_add_eq_zero_right hf

def chartRow (i : Fin 6) (j : Fin 5) : ℤ :=
  ext6 (fun t : Fin 5 => if t = j then 1 else 0) i
def PR (p : S) : Matrix (Fin 5) (Fin 5) ℤ := fun i j => chartRow (p i.castSucc) j
theorem row_mul (p : S) (i : Fin 6) (j : Fin 5) :
    ∑ k, chartRow i k * PR p k j = chartRow (p i) j := by
  refine Fin.lastCases ?_ (fun t => ?_) i
  · have H := Equiv.sum_comp p (fun t => chartRow t j)
    have H0 : ∑ t, chartRow t j = 0 := sum_ext6 _
    rw [H0, Fin.sum_univ_castSucc] at H
    have hh (k : Fin 5) : chartRow (Fin.last 5) k = -1 := by simp [chartRow, ext6]
    simp only [hh, neg_one_mul, Finset.sum_neg_distrib]
    exact neg_eq_of_add_eq_zero_right H
  · simp [chartRow, PR, Finset.sum_ite_eq']
theorem PR_mul (p : S) : PR p * PR p.symm = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ k, chartRow (p i.castSucc) k * PR p.symm k j) = _
  rw [row_mul]
  simp [chartRow, Matrix.one_apply]
theorem PR_det_unit (p : S) : (PR p).det = 1 ∨ (PR p).det = -1 := by
  apply Int.isUnit_iff.mp
  apply isUnit_iff_exists_inv.mpr
  exact ⟨(PR p.symm).det, by rw [← Matrix.det_mul, PR_mul, Matrix.det_one]⟩

def BM : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-1,1,0,0,0; 0,-2,2,0,0; 0,0,-3,3,0; 0,0,0,-2,2; -1,-1,-1,-1,-2]
theorem BM_det : BM.det = -72 := by
  norm_num [BM, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Matrix.det_fin_zero]
  decide +kernel
def gapMatrix (p : S) : Matrix (Fin 5) (Fin 5) ℝ :=
  (Int.castRingHom ℝ).mapMatrix (BM * PR p)
theorem gapMatrix_det (p : S) : |(gapMatrix p).det| = 72 := by
  rw [gapMatrix, ← RingHom.map_det, Matrix.det_mul, BM_det]
  rcases PR_det_unit p with h | h <;> rw [h] <;> norm_num

def w : Fin 5 → ℝ := ![1,2,3,2,1]
theorem wpos (i : Fin 5) : 0 < w i := by fin_cases i <;> norm_num [w]
def gaps (v : Fin 6 → ℝ) (i : Fin 5) : ℝ := w i * (v i.succ - v i.castSucc)
def unGapped (p : S) (x : E) (i : Fin 5) : ℝ := ext6 x (p i.castSucc)

theorem row_apply (a : Fin 6) (x : E) :
    (∑ j, (chartRow a j : ℝ) * x j) = ext6 x a := by
  refine Fin.lastCases ?_ (fun i => ?_) a
  · simp [chartRow, ext6, Finset.sum_neg_distrib]
  · simp [chartRow, Finset.sum_ite_eq', ite_mul]

theorem gapMatrix_apply (p : S) (x : E) :
    (gapMatrix p) *ᵥ x = gaps (ext6 x ∘ p) := by
  have hr : ((Int.castRingHom ℝ).mapMatrix (PR p)) *ᵥ x = unGapped p x := by
    ext i
    exact row_apply (p i.castSucc) x
  have h0 := ext6_restrict (ext6 x ∘ p) (by simpa [Function.comp_def] using Equiv.sum_comp p (ext6 x))
  change ext6 (unGapped p x) = ext6 x ∘ p at h0
  rw [gapMatrix, RingHom.map_mul, ← Matrix.mulVec_mulVec, hr, ← h0]
  generalize unGapped p x = z
  ext i
  fin_cases i <;>
    simp [BM, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.of_apply, gaps, w,
      ext6, Fin.sum_univ_five] <;> ring

def simplex : Set E := YangJohn.SimplexMeasure.stdSimplexLE 5 1
def bd : Set E := ⋃ i : Fin 5, {x : E | x i = 0}
def simplexOpen : Set E := simplex \ bd
theorem measurable_simplex : MeasurableSet simplex := YangJohn.SimplexMeasure.measurable_stdSimplexLE ..
theorem measurable_bd : MeasurableSet bd := MeasurableSet.iUnion (fun i => (isClosed_eq (continuous_apply i) continuous_const).measurableSet)
theorem measurable_simplexOpen : MeasurableSet simplexOpen := measurable_simplex.diff measurable_bd
theorem volume_bd : volume bd = 0 := by
  apply measure_iUnion_null
  intro i
  exact Measure.pi_hyperplane (fun _ : Fin 5 => (volume : Measure ℝ)) i 0
theorem volume_simplex : volume simplex = ENNReal.ofReal (1/120 : ℝ) := by
  rw [simplex, YangJohn.SimplexMeasure.volume_stdSimplexLE 5 1 (by norm_num)]
  norm_num [Nat.factorial]
theorem volume_simplexOpen : volume simplexOpen = ENNReal.ofReal (1/120 : ℝ) :=
 (measure_sdiff_null volume_bd).trans volume_simplex

def chamber (p : S) (z : Set E) : Set E := (gapMatrix p).mulVecLin ⁻¹' z
theorem chamber_measurable (p : S) (z : Set E) (hz : MeasurableSet z) : MeasurableSet (chamber p z) :=
 ((gapMatrix p).mulVecLin.continuous_on_pi.measurable hz)
theorem chamber_volume (p : S) (z : Set E) (hz : MeasurableSet z)
    (hv : volume z = ENNReal.ofReal (1/120 : ℝ)) :
    volume (chamber p z) = ENNReal.ofReal (1/8640 : ℝ) := by
  have hd := gapMatrix_det p
  have hn : (gapMatrix p).det ≠ 0 := fun hh => by simp [hh] at hd
  rw [chamber, ← Measure.map_apply (gapMatrix p).mulVecLin.continuous_on_pi.measurable hz,
    Real.map_matrix_volume_pi_eq_smul_volume_pi hn, smul_apply, hv, smul_eq_mul, abs_inv, hd,
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem chamber_mem_iff (p : S) (x : E) :
    x ∈ chamber p simplex ↔ Monotone (ext6 x ∘ p) ∧ ∑ i, gaps (ext6 x ∘ p) i ≤ 1 := by
  change ((∀ i, 0 ≤ ((gapMatrix p) *ᵥ x) i) ∧ (∑ i, ((gapMatrix p) *ᵥ x) i) ≤ 1) ↔ _
  rw [gapMatrix_apply]
  constructor
  · rintro ⟨h,hv⟩
    refine ⟨Fin.monotone_iff_le_succ.mpr (fun i => ?_), hv⟩
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (wpos i)).mp (h i))
  · rintro ⟨h,hv⟩
    exact ⟨fun i => mul_nonneg (wpos i).le (sub_nonneg.mpr (Fin.monotone_iff_le_succ.mp h i)),hv⟩

theorem open_strict (p : S) (x : E) (hx : x ∈ chamber p simplexOpen) : StrictMono (ext6 x ∘ p) := by
  have h : x ∈ chamber p simplex := hx.1
  have hm := (chamber_mem_iff p x).mp h
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  apply lt_of_le_of_ne (Fin.monotone_iff_le_succ.mp hm.1 i)
  intro he
  apply hx.2
  refine Set.mem_iUnion.mpr ⟨i, ?_⟩
  change ((gapMatrix p) *ᵥ x) i = 0
  rw [gapMatrix_apply, gaps, he, sub_self, mul_zero]

theorem disjoint_open : Pairwise (Function.onFun Disjoint (fun p : S => chamber p simplexOpen)) := by
  intro p q hpq
  refine Set.disjoint_left.mpr (fun x hp hq => hpq ?_)
  have h1 := open_strict p x hp
  have h2 := open_strict q x hq
  have hinj : Function.Injective (ext6 x) := by
    intro a b hab
    have H : p.symm a = p.symm b := h1.injective (by simpa using hab)
    simpa using congrArg p H
  have heq := Tuple.unique_monotone h1.monotone h2.monotone
  apply Equiv.ext
  intro i
  exact hinj (congrFun heq i)

def total : Set E := ⋃ p : S, chamber p simplex
theorem volume_total : volume total = ENNReal.ofReal (1/12 : ℝ) := by
  have cc : Fintype.card S = 720 := by norm_num [S,Fintype.card_perm,Nat.factorial]
  have hh (f : S → ENNReal) (hf : ∀ i, f i = ENNReal.ofReal (1/8640 : ℝ)) :
      ∑' i, f i = ENNReal.ofReal (1/12 : ℝ) := by
    simp only [hf, tsum_fintype, Finset.sum_const, Finset.card_univ, cc, nsmul_eq_mul]
    change (720 : ENNReal) * ENNReal.ofReal (1 / 8640 : ℝ) = _
    rw [show (720 : ENNReal) = ENNReal.ofReal (720 : ℝ) by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  apply le_antisymm
  · exact (measure_iUnion_le _).trans_eq (hh _ fun p => chamber_volume p _ measurable_simplex volume_simplex)
  · have hsub : (⋃ p : S, chamber p simplexOpen) ⊆ total := by
      intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨p,h⟩
      exact Set.mem_iUnion.mpr ⟨p,h.1⟩
    have hvol := measure_iUnion (μ := volume) disjoint_open (fun p => chamber_measurable p _ measurable_simplexOpen)
    rw [hh _ fun p => chamber_volume p _ measurable_simplexOpen volume_simplexOpen] at hvol
    exact hvol ▸ measure_mono hsub

def chartBody : Set E := {x | ∀ i, |ext6 x i| ≤ 1}
def chartPolar : Set E := {y | ∀ x ∈ chartBody, ∑ i, ext6 x i * ext6 y i ≤ 1}
def score (f : Fin 6 → ℝ) := -f 0 - f 1 - f 2 + f 3 + f 4 + f 5
def bal : Fin 6 → ℝ := ![-1,-1,-1,1,1,1]
theorem score_eq (v : Fin 6 → ℝ) : ∑ i, gaps v i = score v := by
  simp [Fin.sum_univ_five, gaps, w,score]
  ring
theorem bal_score (v : Fin 6 → ℝ) : ∑ i, bal i * v i = score v := by
  simp [Fin.sum_univ_six, bal,score]
  ring
theorem ball_bound (v : Fin 6 → ℝ) (hv : Monotone v) (u : Fin 6 → ℝ)
    (hu : ∑ i, u i = 0) (hub : ∀ i, |u i| ≤ 1) : ∑ i, u i * v i ≤ score v := by
  have hs : (∑ i, u i * (v i - v 2)) = ∑ i, u i * v i := by
    simp [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hu]
  have hpoint (i : Fin 6) : u i * (v i - v 2) ≤ |v i - v 2| := by
    calc
      _ ≤ |u i * (v i - v 2)| := le_abs_self _
      _ = |u i| * |v i - v 2| := abs_mul .. 
      _ ≤ 1 * |v i - v 2| := mul_le_mul_of_nonneg_right (hub i) (abs_nonneg _)
      _ = _ := one_mul _
  rw [← hs]
  apply (Finset.sum_le_sum (fun i _ => hpoint i)).trans_eq
  rw [Fin.sum_univ_six]
  simp [score, abs_of_nonpos (sub_nonpos.mpr (hv (by decide : (0:Fin 6) ≤ 2))),
    abs_of_nonpos (sub_nonpos.mpr (hv (by decide : (1:Fin 6) ≤ 2))),
    abs_of_nonneg (sub_nonneg.mpr (hv (by decide : (2:Fin 6) ≤ 3))),
    abs_of_nonneg (sub_nonneg.mpr (hv (by decide : (2:Fin 6) ≤ 4))),
    abs_of_nonneg (sub_nonneg.mpr (hv (by decide : (2:Fin 6) ≤ 5)))]
  ring
theorem bal_sum : ∑ i, bal i = 0 := by norm_num [Fin.sum_univ_six, bal]
theorem bal_abs (i : Fin 6) : |bal i| ≤ 1 := by fin_cases i <;> norm_num [bal]

theorem chartPolar_eq_total : chartPolar = total := by
  ext y
  constructor
  · intro hy
    let p := Tuple.sort (ext6 y)
    apply Set.mem_iUnion.mpr
    refine ⟨p, (chamber_mem_iff p y).mpr ⟨Tuple.monotone_sort _, ?_⟩⟩
    let u : Fin 6 → ℝ := bal ∘ p.symm
    have su : ∑ i, u i = 0 := (Equiv.sum_comp p.symm bal).trans bal_sum
    let x : E := fun i => u i.castSucc
    have he : ext6 x = u := ext6_restrict _ su
    have hx : x ∈ chartBody := by
      intro i
      rw [he]
      exact bal_abs _
    have H := hy x hx
    rw [he, ← Equiv.sum_comp p (fun i => u i * ext6 y i)] at H
    rw [score_eq, ← bal_score]
    simpa [u,Function.comp_def] using H
  · rintro hy x hx
    rcases Set.mem_iUnion.mp hy with ⟨p,hp⟩
    obtain ⟨hm,hs⟩ := (chamber_mem_iff p y).mp hp
    rw [score_eq] at hs
    have HB := ball_bound (ext6 y ∘ p) hm (ext6 x ∘ p)
      ((Equiv.sum_comp p _).trans (sum_ext6 x)) (fun i => hx (p i))
    rw [← Equiv.sum_comp p (fun i => ext6 x i * ext6 y i)]
    exact HB.trans hs

/-- Lebesgue five-volume in the first five ambient coordinates. By definition
the polar uses the ambient Euclidean dot product on the embedded sum-zero chart. -/
theorem volume_chartPolar : volume chartPolar = ENNReal.ofReal (1/12 : ℝ) := by
  rw [chartPolar_eq_total, volume_total]
#print axioms volume_chartPolar

theorem chartBody_eq_projectedBody : chartBody = YangJohn.CubeSlab.projectedBody := by
  ext x
  change (∀ i, |ext6 x i| ≤ 1) ↔ ((-1 : E) ≤ x ∧ x ≤ 1) ∧ (-1 ≤ ∑ i, x i ∧ ∑ i, x i ≤ 1)
  constructor
  · intro h
    have hj (i : Fin 5) : -1 ≤ x i ∧ x i ≤ 1 := by
      simpa only [ext6_cast, abs_le] using h i.castSucc
    have hsum := h (Fin.last 5)
    rw [ext6_last, abs_neg, abs_le] at hsum
    exact ⟨⟨fun i => (hj i).1,fun i => (hj i).2⟩,hsum⟩
  · rintro ⟨⟨hl,hr⟩,hs⟩ i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [ext6_last,abs_neg,abs_le] using hs
    · rw [ext6_cast, abs_le]
      exact ⟨hl j, hr j⟩

theorem volume_chartBody : volume chartBody = ENNReal.ofReal (88/5 : ℝ) := by
  rw [chartBody_eq_projectedBody]
  exact YangJohn.CubeSlab.volume_projectedBody
#print axioms volume_chartBody

end
end YangJohn.PolarOrder
