import JohnLinear

/-!
# Proposition 1.2: 2-level polytopes with an irreducible symmetry group are extremal
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology Module
open scoped ENNReal NNReal RealInnerProductSpace Gradient ProbabilityTheory

namespace JohnLp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K : Set E}

/-- `K` is extremal if it has equality in the polar inequality for every exponent in `(0, ∞]`.
By `john_main` it is enough to have equality for one finite exponent. -/
def IsExtremal (K : Set E) : Prop :=
  ∀ q : ℝ≥0∞, q ≠ 0 → johnVol q K * johnVol q (polarBody K) =
    ballVol E ^ 2 * (finrank ℝ E : ℝ) ^ (-(finrank ℝ E : ℝ) / 2)

theorem isExtremal_iff [Nontrivial E] (hK : IsSymmBody K) : IsExtremal K ↔
    IsTwoLevel K ∧ (finrank ℝ E : ℝ) • (momentMatrix K * momentMatrix (polarBody K)) = 1 :=
  (john_main hK one_ne_zero ENNReal.one_ne_top).out 2 3

/-- Extremality of `K` in terms of the measures `μ_K` and `μ_{K*}`. -/
theorem isExtremal_iff_measure [Nontrivial E] (hK : IsSymmBody K) : IsExtremal K ↔
    (∀ a ∈ (gradMeasure K).support, ∀ w ∈ (gradMeasure (polarBody K)).support, |⟪a, w⟫| = 1) ∧
      (finrank ℝ E : ℝ) •
        (secondMoment (gradMeasure K) * secondMoment (gradMeasure (polarBody K))) = 1 :=
  (isExtremal_iff hK).trans (twoLevel_iff hK).symm

lemma isExtremal_polar (hK : IsSymmBody K) : IsExtremal (polarBody K) ↔ IsExtremal K := by
  unfold IsExtremal
  rw [hK.polar_polar]
  simp only [mul_comm]

/-- For a measure with spanning support the second moment operator is invertible. -/
lemma secondMoment_det_ne_zero {μ : Measure E} [IsProbabilityMeasure μ]
    (hc : IsCompact μ.support) (hs : Submodule.span ℝ μ.support = ⊤) :
    (secondMoment μ).det ≠ 0 := by
  intro h0
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ LinearMap.ker (secondMoment μ : E →ₗ[ℝ] E), x ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0)
  have h1 : ∫ a, ⟪a, x⟫ ^ 2 ∂μ = 0 := by
    rw [← inner_secondMoment_self hc]
    have : secondMoment μ x = 0 := hx
    rw [this, inner_zero_right]
  have h2 := (integral_eq_zero_iff_of_nonneg (fun a => sq_nonneg ⟪a, x⟫)
    (integrable_of_continuous hc (by fun_prop))).1 h1
  have h3 : ∀ a ∈ μ.support, ⟪a, x⟫ ^ 2 = 0 :=
    forall_support_of_ae (q := fun a => ⟪a, x⟫ ^ 2 = 0)
      (isClosed_eq (by fun_prop) continuous_const) h2
  have h4 : x ∈ (Submodule.span ℝ μ.support)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem z hz => exact pow_eq_zero_iff two_ne_zero |>.1 (h3 z hz)
    | zero => simp
    | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
    | smul c u _ hu => rw [real_inner_smul_left, hu, mul_zero]
  rw [hs, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at h4
  exact hx0 h4

/-- `∫ ⟨a, A a⟩ dμ(a) = tr(A M_μ)`, written in an orthonormal basis. -/
lemma integral_inner_eq_trace {μ : Measure E} [IsProbabilityMeasure μ] (hc : IsCompact μ.support)
    (A : E →L[ℝ] E) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    ∫ a, ⟪a, A a⟫ ∂μ = ∑ i, ⟪b i, (A * secondMoment μ) (b i)⟫ := by
  have h1 : ∀ i, ⟪b i, (A * secondMoment μ) (b i)⟫ = ∫ a, ⟪a, b i⟫ * ⟪b i, A a⟫ ∂μ := by
    intro i
    rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left, inner_secondMoment hc]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    simp only
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm (A a) (b i)]
  simp only [h1]
  rw [← integral_finsetSum _ fun i _ => integrable_of_continuous hc (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  simp only
  rw [b.sum_inner_mul_inner]

/-- If `|⟨a, w⟩| = 1` on the supports then `tr (M_{μ_{K*}} M_{μ_K}) = 1`. So a scalar product
`M_{μ_{K*}} M_{μ_K} = c` can only have `c = 1 / n`. -/
lemma scalar_eq {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hcμ : IsCompact μ.support) (hcν : IsCompact ν.support)
    (h : ∀ a ∈ μ.support, ∀ w ∈ ν.support, |⟪a, w⟫| = 1) {c : ℝ}
    (hc : secondMoment ν * secondMoment μ = c • 1) : finrank ℝ E * c = 1 := by
  have h1 : ∫ a, ⟪a, secondMoment ν a⟫ ∂μ = 1 := by
    have : ∫ a, ⟪a, secondMoment ν a⟫ ∂μ = ∫ _a, (1 : ℝ) ∂μ :=
      integral_congr_ae (ae_of_forall_support fun a ha => moment_eq_one hcν fun w hw => by
        rw [real_inner_comm]; exact h a ha w hw)
    rw [this]; simp
  rw [integral_inner_eq_trace hcμ _ (stdOrthonormalBasis ℝ E), hc] at h1
  have h2 : ∀ i, ⟪stdOrthonormalBasis ℝ E i, (c • (1 : E →L[ℝ] E)) (stdOrthonormalBasis ℝ E i)⟫
      = c := fun i => by
    rw [_root_.smul_apply, one_apply_eq_self, real_inner_smul_right, real_inner_self_eq_norm_sq,
      (stdOrthonormalBasis ℝ E).orthonormal.1 i, one_pow, mul_one]
  simp only [h2] at h1
  simpa using h1

lemma mul_comm_eq_one {M N : E →L[ℝ] E} {c : ℝ} (h : c • (N * M) = 1) : c • (M * N) = 1 := by
  have hdet : M.det ≠ 0 := by
    intro h0
    have := congrArg ContinuousLinearMap.det h
    rw [det_smul', det_mul', h0] at this
    simp [ContinuousLinearMap.det] at this
  obtain ⟨R, hRM, hMR⟩ := exists_inverse hdet
  calc c • (M * N) = M * (c • (N * M)) * R := by
        rw [mul_smul_comm, smul_mul_assoc]; congr 1
        calc M * N = M * N * (M * R) := by rw [hMR, mul_one]
          _ = _ := by simp only [mul_assoc]
    _ = 1 := by rw [h, mul_one, hMR]

/-- The product of two second moment operators has a real eigenvector. -/
lemma exists_eigenvector [Nontrivial E] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hcμ : IsCompact μ.support) (hcν : IsCompact ν.support)
    (hsν : Submodule.span ℝ ν.support = ⊤) :
    ∃ (c : ℝ) (x : E), x ≠ 0 ∧ secondMoment ν (secondMoment μ x) = c • x := by
  obtain ⟨S, hS⟩ := exists_sqrt (secondMoment_isSymmetric hcν) fun x => by
    rw [inner_secondMoment_self hcν]; exact integral_nonneg fun a => sq_nonneg _
  have hdet : (ContinuousLinearMap.adjoint S).det ≠ 0 := by
    intro h0
    have := secondMoment_det_ne_zero hcν hsν
    rw [← hS, det_mul', h0, zero_mul] at this
    exact this rfl
  obtain ⟨R, hRS, -⟩ := exists_inverse hdet
  set A : E →L[ℝ] E := S * secondMoment μ * ContinuousLinearMap.adjoint S with hA
  have hsym : (A : E →ₗ[ℝ] E).IsSymmetric := by
    intro x y
    have h1 := secondMoment_isSymmetric hcμ (ContinuousLinearMap.adjoint S x)
      (ContinuousLinearMap.adjoint S y)
    simp only [ContinuousLinearMap.coe_coe] at h1 ⊢
    rw [hA, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
      ← ContinuousLinearMap.adjoint_inner_right, h1, ContinuousLinearMap.adjoint_inner_left]
  let i : Fin (finrank ℝ E) := ⟨0, finrank_pos⟩
  set v := hsym.eigenvectorBasis rfl i with hv
  have hAv : A v = hsym.eigenvalues rfl i • v := hsym.apply_eigenvectorBasis rfl i
  refine ⟨hsym.eigenvalues rfl i, ContinuousLinearMap.adjoint S v, ?_, ?_⟩
  · intro h0
    have h1 : v = 0 := by
      calc v = (R * ContinuousLinearMap.adjoint S) v := by rw [hRS, one_apply_eq_self]
        _ = 0 := by rw [mul_apply_eq_comp, h0, map_zero]
    have h2 := (hsym.eigenvectorBasis rfl).orthonormal.1 i
    rw [← hv, h1, norm_zero] at h2
    norm_num at h2
  · calc secondMoment ν (secondMoment μ (ContinuousLinearMap.adjoint S v))
        = ContinuousLinearMap.adjoint S (A v) := by
          rw [← hS, hA]; simp only [mul_apply_eq_comp]
      _ = _ := by rw [hAv, map_smul]

/-- **Proposition 1.2.** An origin-symmetric 2-level polytope whose group of linear symmetries acts
irreducibly is extremal. -/
theorem isExtremal_of_irreducible [Nontrivial E] (hK : IsSymmBody K) (h2 : IsTwoLevel K)
    (hirr : ∀ V : Submodule ℝ E,
      (∀ g : E ≃L[ℝ] E, g '' K = K → ∀ v ∈ V, g v ∈ V) → V = ⊥ ∨ V = ⊤) : IsExtremal K := by
  have hP1 := hK.isProbabilityMeasure_gradMeasure
  have hP2 := hK.polar.isProbabilityMeasure_gradMeasure
  have hsign : ∀ a ∈ (gradMeasure K).support, ∀ w ∈ (gradMeasure (polarBody K)).support,
      |⟪a, w⟫| = 1 := by
    have habs : ∀ a ∈ (polarBody K).extremePoints ℝ, ∀ w ∈ K.extremePoints ℝ, |⟪a, w⟫| = 1 :=
      fun a ha w hw => by rcases h2.level a ha w hw with h | h <;> simp [h]
    have f1 : ((polarBody K).extremePoints ℝ).Finite :=
      finite_of_abs_inner_eq_one hK.span_extremePoints habs
    have f2 : ((polarBody (polarBody K)).extremePoints ℝ).Finite := by
      rw [hK.polar_polar]
      exact finite_of_abs_inner_eq_one hK.polar.span_extremePoints fun w hw a ha => by
        rw [real_inner_comm]; exact habs a ha w hw
    have s1 := hK.support_subset_extremePoints f1
    have s2 := hK.polar.support_subset_extremePoints f2
    rw [hK.polar_polar] at s2
    exact fun a ha w hw => habs a (s1 ha) w (s2 hw)
  set M := secondMoment (gradMeasure K) with hM
  set N := secondMoment (gradMeasure (polarBody K)) with hN
  have hcomm : ∀ g : E ≃L[ℝ] E, g '' K = K → ∀ v, N (M (g v)) = g (N (M v)) := by
    intro g hg v
    have hg' : dualEquiv g '' polarBody K = polarBody K := by rw [← polar_image, hg]
    have h1 : ∀ v, M (g v) = dualEquiv g (M v) := by
      intro v
      refine ext_inner_left ℝ fun y => ?_
      obtain ⟨z, rfl⟩ := g.surjective y
      have := inner_secondMoment_image hK g v z
      rw [hg] at this
      rw [← this, real_inner_comm (dualEquiv g (M v)) (g z), inner_dualEquiv, real_inner_comm]
    have h3 : ∀ u, N (dualEquiv g u) = g (N u) := by
      intro u
      refine ext_inner_left ℝ fun y => ?_
      obtain ⟨z, rfl⟩ := (dualEquiv g).surjective y
      have := inner_secondMoment_image hK.polar (dualEquiv g) u z
      rw [hg'] at this
      rw [← this, inner_dualEquiv]
    rw [h1, h3]
  obtain ⟨c, x, hx0, hx⟩ := exists_eigenvector hK.isCompact_support hK.polar.isCompact_support
    hK.polar.span_support
  set V : Submodule ℝ E := LinearMap.ker ((N * M - c • 1 : E →L[ℝ] E) : E →ₗ[ℝ] E) with hV
  have hmem : ∀ v, v ∈ V ↔ N (M v) = c • v := by
    intro v
    rw [hV, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, mul_apply_eq_comp,
      _root_.smul_apply, one_apply_eq_self, sub_eq_zero]
  have htop : V = ⊤ := by
    refine (hirr V fun g hg v hv => ?_).resolve_left fun h0 => ?_
    · rw [hmem] at hv ⊢
      rw [hcomm g hg, hv, map_smul]
    · have : x ∈ V := (hmem x).2 hx
      rw [h0, Submodule.mem_bot] at this
      exact hx0 this
  have hscal : N * M = c • 1 := by
    ext v
    have : v ∈ V := by rw [htop]; trivial
    rw [mul_apply_eq_comp, (hmem v).1 this, _root_.smul_apply, one_apply_eq_self]
  have hc := scalar_eq hK.isCompact_support hK.polar.isCompact_support hsign hscal
  rw [isExtremal_iff_measure hK]
  refine ⟨hsign, mul_comm_eq_one ?_⟩
  rw [← hN, ← hM, hscal, smul_smul, hc, one_smul]

end JohnLp

#print axioms JohnLp.isExtremal_of_irreducible
#print axioms JohnLp.isExtremal_iff
