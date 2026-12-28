import JohnMeasure
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Symmetric convex bodies, polars, and the gradient of the gauge
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology Module
open scoped ENNReal NNReal RealInnerProductSpace Gradient Pointwise

namespace JohnLp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- An origin-symmetric convex body: a compact convex set `K = -K` with nonempty interior. -/
structure IsSymmBody (K : Set E) : Prop where
  convex : Convex ℝ K
  isCompact : IsCompact K
  nonempty_interior : (interior K).Nonempty
  neg_mem : ∀ x ∈ K, -x ∈ K

/-- The polar body `K* = {y : ⟨x, y⟩ ≤ 1 for all x ∈ K}`. -/
def polarBody (K : Set E) : Set E := {y | ∀ x ∈ K, ⟪x, y⟫ ≤ 1}

namespace IsSymmBody

variable {K : Set E}

lemma mem_nhds (hK : IsSymmBody K) : K ∈ 𝓝 (0 : E) := by
  obtain ⟨x, hx⟩ := hK.nonempty_interior
  have hneg : -x ∈ interior K := by
    have h1 : -interior K ⊆ K := fun y hy => by
      simpa using hK.neg_mem _ (interior_subset (Set.mem_neg.1 hy))
    exact interior_maximal h1 isOpen_interior.neg (by simpa using hx)
  have h0 : (0 : E) ∈ interior K := by
    have := hK.convex.interior hx hneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa using this
  exact mem_interior_iff_mem_nhds.1 h0

lemma zero_mem (hK : IsSymmBody K) : (0 : E) ∈ K := mem_of_mem_nhds hK.mem_nhds

lemma absorbent (hK : IsSymmBody K) : Absorbent ℝ K := absorbent_nhds_zero hK.mem_nhds

lemma exists_ball (hK : IsSymmBody K) : ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : E) r ⊆ K := by
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hK.mem_nhds
  exact ⟨r, hr, h⟩

lemma exists_bound (hK : IsSymmBody K) : ∃ R : ℝ, 0 < R ∧ ∀ x ∈ K, ‖x‖ ≤ R := by
  obtain ⟨R, hR⟩ := hK.isCompact.isBounded.exists_norm_le
  exact ⟨max R 1, by positivity, fun x hx => (hR x hx).trans (le_max_left _ _)⟩

lemma isClosed (hK : IsSymmBody K) : IsClosed K := hK.isCompact.isClosed

lemma gauge_le_one_iff (hK : IsSymmBody K) {x : E} : gauge K x ≤ 1 ↔ x ∈ K := by
  rw [gauge_le_one_iff_mem_closure hK.convex hK.mem_nhds, hK.isClosed.closure_eq]

lemma gauge_pos (hK : IsSymmBody K) {x : E} (hx : x ≠ 0) : 0 < gauge K x :=
  (_root_.gauge_pos hK.absorbent (NormedSpace.isVonNBounded_of_isBounded ℝ
    hK.isCompact.isBounded)).2 hx

lemma gauge_neg (hK : IsSymmBody K) (x : E) : gauge K (-x) = gauge K x :=
  _root_.gauge_neg hK.neg_mem x

lemma gauge_add_le (hK : IsSymmBody K) (x y : E) : gauge K (x + y) ≤ gauge K x + gauge K y :=
  _root_.gauge_add_le hK.convex hK.absorbent x y

lemma gauge_smul {t : ℝ} (ht : 0 ≤ t) (x : E) : gauge K (t • x) = t * gauge K x := by
  rw [gauge_smul_of_nonneg ht, smul_eq_mul]

lemma continuous_gauge (hK : IsSymmBody K) : Continuous (gauge K) :=
  _root_.continuous_gauge hK.convex hK.mem_nhds

lemma inv_gauge_smul_mem (hK : IsSymmBody K) {x : E} (hx : x ≠ 0) :
    (gauge K x)⁻¹ • x ∈ K := by
  have := hK.gauge_pos hx
  rw [← hK.gauge_le_one_iff, gauge_smul (by positivity), inv_mul_cancel₀ this.ne']

/-- Elements of the polar are dominated by the gauge. -/
lemma inner_le_gauge (hK : IsSymmBody K) {a : E} (ha : a ∈ polarBody K) (y : E) :
    ⟪a, y⟫ ≤ gauge K y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hpos := hK.gauge_pos hy
  have h1 := ha _ (hK.inv_gauge_smul_mem hy)
  rw [real_inner_smul_left, inv_mul_le_iff₀ hpos, mul_one, real_inner_comm] at h1
  exact h1

lemma mem_polar_of_le_gauge {a : E} (h : ∀ y, ⟪a, y⟫ ≤ gauge K y) :
    a ∈ polarBody K := fun x hx => by
  rw [real_inner_comm]; exact (h x).trans (gauge_le_one_of_mem hx)

/-- The polar of a symmetric convex body is a symmetric convex body. -/
lemma polar (hK : IsSymmBody K) : IsSymmBody (polarBody K) := by
  obtain ⟨r, hr, hball⟩ := hK.exists_ball
  obtain ⟨R, hR, hbd⟩ := hK.exists_bound
  have hclosed : IsClosed (polarBody K) := by
    have : polarBody K = ⋂ x ∈ K, {y | ⟪x, y⟫ ≤ 1} := by ext y; simp [polarBody]
    rw [this]
    exact isClosed_biInter fun x _ => _root_.isClosed_le (by fun_prop) continuous_const
  have hsub : polarBody K ⊆ Metric.closedBall 0 r⁻¹ := by
    intro y hy
    rw [mem_closedBall_zero_iff]
    rcases eq_or_ne y 0 with rfl | hy0
    · simp; positivity
    have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy0
    have h1 := hy ((r / ‖y‖) • y) (hball (by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        div_mul_cancel₀ _ hyn.ne']))
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at h1
    rw [← one_div, le_div_iff₀ hr]
    calc ‖y‖ * r = r / ‖y‖ * ‖y‖ ^ 2 := by field_simp
      _ ≤ 1 := h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab z hz
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc a * ⟪z, x⟫ + b * ⟪z, y⟫ ≤ a * 1 + b * 1 := by
          gcongr
          · exact hx z hz
          · exact hy z hz
      _ = 1 := by rw [mul_one, mul_one, hab]
  · exact (isCompact_closedBall _ _).of_isClosed_subset hclosed hsub
  · refine ⟨0, mem_interior_iff_mem_nhds.2 ?_⟩
    refine Filter.mem_of_superset (Metric.closedBall_mem_nhds 0 (inv_pos.2 hR)) ?_
    intro y hy x hx
    rw [mem_closedBall_zero_iff] at hy
    calc ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm _ _
      _ ≤ R * R⁻¹ := by gcongr; exact hbd x hx
      _ = 1 := mul_inv_cancel₀ hR.ne'
  · intro y hy x hx
    have := hy _ (hK.neg_mem x hx)
    rwa [inner_neg_left, ← inner_neg_right] at this

/-! ### The gradient of the gauge -/

variable {x : E}

/-- `⟨∇g(x), y⟩ ≤ g(y)`. -/
lemma inner_gradient_le (hK : IsSymmBody K) (hx : DifferentiableAt ℝ (gauge K) x) (y : E) :
    ⟪∇ (gauge K) x, y⟫ ≤ gauge K y := by
  have hgrad := hx.hasGradientAt.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => x + t • y) y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add x
  have h1 : HasDerivAt (fun t : ℝ => gauge K (x + t • y)) ⟪∇ (gauge K) x, y⟫ 0 := by
    have hg' : HasFDerivAt (gauge K) (InnerProductSpace.toDual ℝ E (∇ (gauge K) x))
        (x + (0 : ℝ) • y) := by simpa using hgrad
    have := hg'.comp_hasDerivAt (0 : ℝ) hline
    simpa [Function.comp_def] using this
  have h2 : HasDerivAt (fun t : ℝ => t * gauge K y - (gauge K (x + t • y) - gauge K x))
      (1 * gauge K y - ⟪∇ (gauge K) x, y⟫) 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul_const _).sub (h1.sub_const _)
  have h3 := deriv_nonneg_of_right h2 (by simp) (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) ≤ t := le_of_lt ht
    have := hK.gauge_add_le x (t • y)
    rw [gauge_smul ht'] at this
    linarith)
  linarith

/-- Euler's relation `⟨∇g(x), x⟩ = g(x)`. -/
lemma inner_gradient_self (hx : DifferentiableAt ℝ (gauge K) x) :
    ⟪∇ (gauge K) x, x⟫ = gauge K x := by
  have hgrad := hx.hasGradientAt.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => x + t • x) x 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const x).const_add x
  have h1 : HasDerivAt (fun t : ℝ => gauge K (x + t • x)) ⟪∇ (gauge K) x, x⟫ 0 := by
    have hg' : HasFDerivAt (gauge K) (InnerProductSpace.toDual ℝ E (∇ (gauge K) x))
        (x + (0 : ℝ) • x) := by simpa using hgrad
    have := hg'.comp_hasDerivAt (0 : ℝ) hline
    simpa [Function.comp_def] using this
  have h2 : HasDerivAt (fun t : ℝ => (1 + t) * gauge K x) (1 * gauge K x) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const _
  have h3 : (fun t : ℝ => gauge K (x + t • x)) =ᶠ[𝓝 0] fun t : ℝ => (1 + t) * gauge K x := by
    filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
    rw [← gauge_smul (by linarith), add_smul, one_smul]
  have := (h1.congr_of_eventuallyEq h3.symm).unique h2
  rw [this, one_mul]

/-- `∇g(x) ∈ K*` for every `x` (at points without a derivative `∇g(x) = 0` by convention). -/
lemma gradient_mem_polar (hK : IsSymmBody K) (x : E) : ∇ (gauge K) x ∈ polarBody K := by
  by_cases hx : DifferentiableAt ℝ (gauge K) x
  · exact mem_polar_of_le_gauge (hK.inner_gradient_le hx)
  · rw [gradient_eq_zero_of_not_differentiableAt hx]
    exact hK.polar.zero_mem

/-- If `a ∈ K*` is active at `x`, that is `⟨a, x⟩ = g(x)`, then `∇g(x) = a`. -/
lemma gradient_eq_of_active (hK : IsSymmBody K) (hx : DifferentiableAt ℝ (gauge K) x) {a : E}
    (ha : a ∈ polarBody K) (hax : ⟪a, x⟫ = gauge K x) : ∇ (gauge K) x = a := by
  have hgrad := hx.hasGradientAt.hasFDerivAt
  have h1 : HasFDerivAt (fun y => gauge K y - ⟪a, y⟫)
      (InnerProductSpace.toDual ℝ E (∇ (gauge K) x) - innerSL ℝ a) x :=
    hgrad.sub (innerSL ℝ a).hasFDerivAt
  have h2 : IsLocalMin (fun y => gauge K y - ⟪a, y⟫) x := by
    refine Eventually.of_forall fun y => ?_
    simp only [hax, sub_self]
    linarith [hK.inner_le_gauge ha y]
  have h3 := h2.hasFDerivAt_eq_zero h1
  refine ext_inner_right ℝ fun y => ?_
  have := congrArg (fun f : E →L[ℝ] ℝ => f y) h3
  simp only [sub_apply, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, zero_apply]
    at this
  linarith

lemma ae_differentiableAt [MeasurableSpace E] [BorelSpace E] (hK : IsSymmBody K) :
    ∀ᵐ x ∂(volume : Measure E), DifferentiableAt ℝ (gauge K) x := by
  obtain ⟨C, hC⟩ := hK.convex.lipschitz_gauge hK.mem_nhds
  exact hC.ae_differentiableAt

end IsSymmBody

end JohnLp
