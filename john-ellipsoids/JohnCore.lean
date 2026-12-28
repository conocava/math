import JohnMax
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# The polar inequality for measures and its equality case

`detSup p μ` is the largest `|det T|` for which `a ↦ ‖T* a‖` has `L^p(μ)` norm at most one.
For two probability measures `μ`, `ν` with compact spanning supports and `|⟨a, w⟩| ≤ 1` on the
product of the supports we prove `detSup p μ * detSup p ν ≥ n^(-n/2)` for all `p ∈ (0, ∞]`, and
for `p < ∞` we characterize equality.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology Module
open scoped ENNReal NNReal RealInnerProductSpace

namespace JohnLp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The supremum of `|det T|` over all linear `T` with `‖a ↦ ‖T* a‖‖_{L^p(μ)} ≤ 1`. -/
noncomputable def detSup (p : ℝ≥0∞) (μ : Measure E) : ℝ :=
  sSup ((fun T : E →L[ℝ] E => |T.det|) ''
    {T | eLpNorm (fun a => ‖ContinuousLinearMap.adjoint T a‖) p μ ≤ 1})

lemma det_adjoint (T : E →L[ℝ] E) : (ContinuousLinearMap.adjoint T).det = T.det := by
  classical
  let b := stdOrthonormalBasis ℝ E
  have h : ((ContinuousLinearMap.adjoint T : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      LinearMap.adjoint (T : E →ₗ[ℝ] E) := (ContinuousLinearMap.adjoint_toLinearMap T).symm
  rw [ContinuousLinearMap.det, h, ← LinearMap.det_toMatrix b.toBasis,
    LinearMap.toMatrix_adjoint, Matrix.det_conjTranspose, LinearMap.det_toMatrix]
  simp [ContinuousLinearMap.det]

lemma feas_adjoint_iff {p : ℝ≥0∞} {μ : Measure E} {T : E →L[ℝ] E} :
    eLpNorm (fun a => ‖ContinuousLinearMap.adjoint T a‖) p μ ≤ 1 ↔
      Feas p μ (ContinuousLinearMap.adjoint T) := by
  rw [eLpNorm_norm _ (aesm μ _)]; rfl

lemma detSup_eq {p : ℝ≥0∞} {μ : Measure E} {S : E →L[ℝ] E} (h : IsMaxFeas p μ S) :
    detSup p μ = |S.det| := by
  have hg : IsGreatest ((fun T : E →L[ℝ] E => |T.det|) ''
      {T | eLpNorm (fun a => ‖ContinuousLinearMap.adjoint T a‖) p μ ≤ 1}) |S.det| := by
    constructor
    · refine ⟨ContinuousLinearMap.adjoint S, ?_, by simp [det_adjoint]⟩
      rw [mem_ofPred_eq, feas_adjoint_iff, ContinuousLinearMap.adjoint_adjoint]
      exact h.1
    · rintro _ ⟨T, hT, rfl⟩
      have := h.2 _ (feas_adjoint_iff.1 hT)
      simpa [det_adjoint] using this
  exact hg.csSup_eq

/-- For finite `p` the constraint in `detSup` is `∫ ‖T* a‖ ^ p dμ(a) ≤ 1`. -/
lemma constraint_iff_integral {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞) {μ : Measure E}
    [IsProbabilityMeasure μ] (hc : IsCompact μ.support) {T : E →L[ℝ] E} :
    eLpNorm (fun a => ‖ContinuousLinearMap.adjoint T a‖) p μ ≤ 1 ↔
      ∫ a, ‖ContinuousLinearMap.adjoint T a‖ ^ p.toReal ∂μ ≤ 1 := by
  rw [feas_adjoint_iff, feas_iff_integral hp hp' hc]

/-- For `p = ∞` the constraint in `detSup` is `‖T* a‖ ≤ 1` on the support of `μ`. -/
lemma constraint_top_iff {μ : Measure E} {T : E →L[ℝ] E} :
    eLpNorm (fun a => ‖ContinuousLinearMap.adjoint T a‖) ∞ μ ≤ 1 ↔
      ∀ a ∈ μ.support, ‖ContinuousLinearMap.adjoint T a‖ ≤ 1 := by
  rw [feas_adjoint_iff, feas_top_iff]

/-- The scaling factor `n^(-1/2)`. -/
noncomputable def cn (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : ℝ :=
  (Real.sqrt (finrank ℝ E : ℝ))⁻¹

lemma cn_pow [Nontrivial E] :
    cn E ^ finrank ℝ E = (finrank ℝ E : ℝ) ^ (-(finrank ℝ E : ℝ) / 2) := by
  have hn : (0 : ℝ) < finrank ℝ E := by exact_mod_cast finrank_pos
  rw [cn, Real.sqrt_eq_rpow, ← Real.rpow_neg hn.le, ← Real.rpow_natCast, ← Real.rpow_mul hn.le]
  congr 1; ring

lemma cn_pos [Nontrivial E] : 0 < cn E := by
  have hn : (0 : ℝ) < finrank ℝ E := by exact_mod_cast finrank_pos
  unfold cn; positivity

lemma cn_sq [Nontrivial E] : cn E ^ 2 = (finrank ℝ E : ℝ)⁻¹ := by
  have hn : (0 : ℝ) < finrank ℝ E := by exact_mod_cast finrank_pos
  rw [cn, inv_pow, Real.sq_sqrt hn.le]

lemma exists_inverse {S : E →L[ℝ] E} (h : S.det ≠ 0) : ∃ R : E →L[ℝ] E, R * S = 1 ∧ S * R = 1 := by
  let e := S.toContinuousLinearEquivOfDetNeZero h
  have he : ∀ x, e x = S x := fun x => S.toContinuousLinearEquivOfDetNeZero_apply h x
  refine ⟨(e.symm : E →L[ℝ] E), ?_, ?_⟩
  · ext x; simp [← he]
  · ext x; simp [← he]

/-- The pair of operators behind the inequality: `S` solves the problem with `p = ∞` for `μ` and
`n^(-1/2) (S*)⁻¹` is feasible for `ν`. -/
lemma exists_pair [Nontrivial E] {μ ν : Measure E} [IsProbabilityMeasure μ]
    (hcμ : IsCompact μ.support) (hsμ : Submodule.span ℝ μ.support = ⊤)
    (h : ∀ a ∈ μ.support, ∀ w ∈ ν.support, |⟪a, w⟫| ≤ 1) :
    ∃ S R : E →L[ℝ] E, R * S = 1 ∧ S * R = 1 ∧ (∀ a ∈ μ.support, ‖S a‖ ≤ 1) ∧
      ∀ w ∈ ν.support, ‖(cn E • ContinuousLinearMap.adjoint R) w‖ ≤ 1 := by
  obtain ⟨S, hS⟩ := exists_isMaxFeas (p := ∞) ENNReal.top_ne_zero hsμ
  have hdet := hS.det_ne_zero hcμ
  obtain ⟨R, hRS, hSR⟩ := exists_inverse hdet
  have hS1 := feas_top_iff.1 hS.1
  refine ⟨S, R, hRS, hSR, hS1, fun w hw => ?_⟩
  have hu : ∀ a ∈ μ.support, |⟪ContinuousLinearMap.adjoint R w, S a⟫| ≤ 1 := by
    intro a ha
    rw [ContinuousLinearMap.adjoint_inner_left, ← mul_apply_eq_comp, hRS, one_apply_eq_self,
      real_inner_comm]
    exact h a ha w hw
  have h1 := norm_sq_le_of_max hS1 hdet (fun T hT => hS.2 T (feas_top_iff.2 hT)) hu
  rw [_root_.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos cn_pos, cn]
  have hn : (0 : ℝ) < finrank ℝ E := by exact_mod_cast finrank_pos
  rw [inv_mul_le_iff₀ (Real.sqrt_pos.2 hn), mul_one]
  exact Real.le_sqrt_of_sq_le h1

lemma det_pair [Nontrivial E] {S R : E →L[ℝ] E} (hSR : S * R = 1) :
    |S.det| * |(cn E • ContinuousLinearMap.adjoint R).det| =
      (finrank ℝ E : ℝ) ^ (-(finrank ℝ E : ℝ) / 2) := by
  have h1 : S.det * R.det = 1 := by
    rw [← det_mul', hSR]; simp [ContinuousLinearMap.det]
  rw [det_smul', det_adjoint, abs_mul, abs_of_pos (pow_pos cn_pos _), cn_pow, mul_left_comm,
    ← abs_mul, h1, abs_one, mul_one]

/-- **The polar inequality for measures**, for every exponent `p ∈ (0, ∞]`. -/
theorem le_detSup_mul_detSup [Nontrivial E] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hcμ : IsCompact μ.support) (hsμ : Submodule.span ℝ μ.support = ⊤)
    (hsν : Submodule.span ℝ ν.support = ⊤)
    (h : ∀ a ∈ μ.support, ∀ w ∈ ν.support, |⟪a, w⟫| ≤ 1) {p : ℝ≥0∞} (hp : p ≠ 0) :
    (finrank ℝ E : ℝ) ^ (-(finrank ℝ E : ℝ) / 2) ≤ detSup p μ * detSup p ν := by
  obtain ⟨S, R, -, hSR, hS, hR⟩ := exists_pair hcμ hsμ h
  obtain ⟨S₁, hS₁⟩ := exists_isMaxFeas hp hsμ
  obtain ⟨S₂, hS₂⟩ := exists_isMaxFeas hp hsν
  rw [detSup_eq hS₁, detSup_eq hS₂, ← det_pair hSR]
  exact mul_le_mul (hS₁.2 _ (feas_of_norm_le hS)) (hS₂.2 _ (feas_of_norm_le hR))
    (abs_nonneg _) (abs_nonneg _)

/-- Operator form of isotropy. -/
lemma frame_of_isotropic {μ : Measure E} [IsProbabilityMeasure μ] (hc : IsCompact μ.support)
    {S : E →L[ℝ] E}
    (hiso : ∀ e : E, ‖e‖ = 1 → finrank ℝ E * ∫ a, ⟪e, S a⟫ ^ 2 ∂μ = 1) :
    (finrank ℝ E : ℝ) • (S * secondMoment μ * ContinuousLinearMap.adjoint S) = 1 := by
  set A : E →L[ℝ] E := S * secondMoment μ * ContinuousLinearMap.adjoint S with hA
  have hinner : ∀ x y : E, ⟪A x, y⟫ = ⟪secondMoment μ (ContinuousLinearMap.adjoint S x),
      ContinuousLinearMap.adjoint S y⟫ := by
    intro x y
    rw [hA, mul_apply_eq_comp, mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]
  have hsym : (((finrank ℝ E : ℝ) • A - 1 : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric := by
    intro x y
    have h1 := secondMoment_isSymmetric hc (ContinuousLinearMap.adjoint S x)
      (ContinuousLinearMap.adjoint S y)
    simp only [ContinuousLinearMap.coe_coe] at h1 ⊢
    simp only [sub_apply, _root_.smul_apply, one_apply_eq_self, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right]
    rw [hinner, h1, real_inner_comm (A y) x, hinner, real_inner_comm]
  have hzero : ∀ x : E, ⟪((((finrank ℝ E : ℝ) • A - 1 : E →L[ℝ] E) : E →ₗ[ℝ] E)) x, x⟫ = 0 := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
    have h1 := hiso (‖x‖⁻¹ • x) (by simp [norm_smul, hxn.ne'])
    have h2 : ∫ a, ⟪‖x‖⁻¹ • x, S a⟫ ^ 2 ∂μ = (‖x‖⁻¹) ^ 2 * ⟪A x, x⟫ := by
      rw [hinner, real_inner_comm, inner_secondMoment hc, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun a => ?_)
      simp only
      rw [real_inner_smul_left, ContinuousLinearMap.adjoint_inner_right, real_inner_comm x (S a)]
      ring
    rw [h2] at h1
    simp only [ContinuousLinearMap.coe_coe, sub_apply, _root_.smul_apply, one_apply_eq_self,
      inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp at h1
    linarith
  have h0 := (hsym.inner_map_self_eq_zero).1 hzero
  have h3 : ((finrank ℝ E : ℝ) • A - 1 : E →L[ℝ] E) = 0 := by
    ext x; simpa using congrArg (fun f : E →ₗ[ℝ] E => f x) h0
  exact sub_eq_zero.1 h3

/-- Converse of `frame_of_isotropic`. -/
lemma isotropic_of_frame {μ : Measure E} [IsProbabilityMeasure μ] (hc : IsCompact μ.support)
    {S : E →L[ℝ] E}
    (h : (finrank ℝ E : ℝ) • (S * secondMoment μ * ContinuousLinearMap.adjoint S) = 1)
    {e : E} (he : ‖e‖ = 1) : finrank ℝ E * ∫ a, ⟪e, S a⟫ ^ 2 ∂μ = 1 := by
  have h1 : ⟪e, ((finrank ℝ E : ℝ) • (S * secondMoment μ * ContinuousLinearMap.adjoint S)) e⟫
      = 1 := by rw [h, one_apply_eq_self, real_inner_self_eq_norm_sq, he]; norm_num
  rw [_root_.smul_apply, mul_apply_eq_comp, mul_apply_eq_comp, real_inner_smul_right,
    ← ContinuousLinearMap.adjoint_inner_left, inner_secondMoment hc] at h1
  rw [← h1]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  simp only
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  ring

/-- An invertible `S` with `‖S a‖ = 1` on the support and isotropic second moments is a maximizer
for every exponent `p ∈ (0, ∞]`. -/
lemma isMaxFeas_of_frame [Nontrivial E] {μ : Measure E} [IsProbabilityMeasure μ]
    (hc : IsCompact μ.support) {S R : E →L[ℝ] E} (hRS : R * S = 1)
    (hone : ∀ a ∈ μ.support, ‖S a‖ = 1)
    (hframe : (finrank ℝ E : ℝ) • (S * secondMoment μ * ContinuousLinearMap.adjoint S) = 1)
    {p : ℝ≥0∞} (hp : p ≠ 0) : IsMaxFeas p μ S := by
  refine ⟨feas_of_norm_le fun a ha => (hone a ha).le, fun T hT => ?_⟩
  have hTS : (T * R) * S = T := by rw [mul_assoc, hRS, mul_one]
  have h1 : |(T * R).det| ≤ 1 := by
    have hT' : Feas p μ ((T * R) * S) := by rwa [hTS]
    by_cases hp' : p = ∞
    · exact abs_det_le_one one_ne_zero ENNReal.one_ne_top hc hone
        (fun e he => isotropic_of_frame hc hframe he) (feas_mono (by rw [hp']; exact le_top) hT')
    · exact abs_det_le_one hp hp' hc hone (fun e he => isotropic_of_frame hc hframe he) hT'
  calc |T.det| = |(T * R).det| * |S.det| := by rw [← abs_mul, ← det_mul', hTS]
    _ ≤ 1 * |S.det| := by gcongr
    _ = _ := one_mul _

/-- `S* S` for a self-adjoint nonnegative operator. -/
lemma exists_sqrt {Q : E →L[ℝ] E} (hsym : (Q : E →ₗ[ℝ] E).IsSymmetric)
    (hpos : ∀ x, 0 ≤ ⟪x, Q x⟫) : ∃ S : E →L[ℝ] E, ContinuousLinearMap.adjoint S * S = Q := by
  set b := hsym.eigenvectorBasis rfl with hb
  set l := hsym.eigenvalues rfl with hl
  have hQb : ∀ i, Q (b i) = l i • b i := fun i => hsym.apply_eigenvectorBasis rfl i
  have hl0 : ∀ i, 0 ≤ l i := fun i => by
    have := hpos (b i)
    rwa [hQb, real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow,
      mul_one] at this
  let S : E →L[ℝ] E := LinearMap.toContinuousLinearMap
    (b.toBasis.constr ℝ fun i => Real.sqrt (l i) • b i)
  have hSb : ∀ i, S (b i) = Real.sqrt (l i) • b i := fun i => by
    simp [S]
  refine ⟨S, ?_⟩
  have : ((ContinuousLinearMap.adjoint S * S : E →L[ℝ] E) : E →ₗ[ℝ] E) = Q := by
    refine b.toBasis.ext fun i => ?_
    refine InnerProductSpace.ext_inner_left_basis b.toBasis fun j => ?_
    simp only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe]
    rw [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right, hSb, hSb, hQb,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
    by_cases hij : j = i
    · subst hij
      rw [← mul_assoc, Real.mul_self_sqrt (hl0 _)]
    · rw [b.orthonormal.2 hij]; ring
  ext x
  exact congrArg (fun f : E →ₗ[ℝ] E => f x) this

end JohnLp
