import JohnSums

/-!
# Linear invariance, symmetric segments, and Hanner polytopes

Extremality is invariant under invertible linear maps, and every one-dimensional symmetric body is
extremal. Together with Proposition 1.3 this gives the first statement of Theorem 1.4 (i): every
Hanner polytope is extremal.

Not proved here: that there are no other extremal bodies for `n ≤ 4`, and parts (ii) and (iii) of
Theorem 1.4.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology Module WithLp
open scoped ENNReal NNReal RealInnerProductSpace Gradient ProbabilityTheory Pointwise

namespace JohnLp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {K : Set E}

/-- The support of `μ_K` consists of images `T* a` of points `a` in the support of `μ_{TK}`. -/
lemma support_image (hK : IsSymmBody K) (T : E ≃L[ℝ] F) :
    (gradMeasure K).support ⊆
      ContinuousLinearMap.adjoint (T : E →L[ℝ] F) '' (gradMeasure (T '' K)).support := by
  have hc : IsCompact (ContinuousLinearMap.adjoint (T : E →L[ℝ] F) ''
      (gradMeasure (T '' K)).support) :=
    (hK.image T).isCompact_support.image (ContinuousLinearMap.continuous _)
  refine Measure.support_subset_of_isClosed hc.isClosed ?_
  rw [gradMeasure_image hK T, mem_ae_map_iff
    (ContinuousLinearMap.continuous _).measurable.aemeasurable hc.isClosed.measurableSet]
  exact Filter.mem_of_superset Measure.support_mem_ae (subset_preimage_image _ _)

lemma isExtremal_of_image [Nontrivial E] [Nontrivial F] (hK : IsSymmBody K) (T : E ≃L[ℝ] F)
    (h : IsExtremal (T '' K)) : IsExtremal K := by
  have hdual : IsSymmBody (polarBody K) := hK.polar
  have hpol : polarBody (T '' K) = dualEquiv T '' polarBody K := polar_image T
  rw [isExtremal_iff_measure (hK.image T), hpol] at h
  rw [isExtremal_iff_measure hK]
  have hfr : finrank ℝ E = finrank ℝ F := T.toLinearEquiv.finrank_eq
  constructor
  · intro a ha w hw
    obtain ⟨a', ha', rfl⟩ := support_image hK T ha
    obtain ⟨w', hw', rfl⟩ := support_image hdual (dualEquiv T) hw
    have e : ⟪ContinuousLinearMap.adjoint (T : E →L[ℝ] F) a',
        ContinuousLinearMap.adjoint (dualEquiv T : E →L[ℝ] F) w'⟫ = ⟪a', w'⟫ := by
      rw [real_inner_comm, inner_adj, real_inner_comm]
      congr 1
      exact (dualEquiv T).apply_symm_apply a'
    rw [e]
    exact h.1 a' ha' w' hw'
  · refine ext_quadratic fun x y => ?_
    set N := secondMoment (gradMeasure (polarBody K)) with hN
    have h1 : T (N x) = secondMoment (gradMeasure (dualEquiv T '' polarBody K)) (dualEquiv T x) := by
      refine ext_inner_left ℝ fun u => ?_
      obtain ⟨z, rfl⟩ := (dualEquiv T).surjective u
      rw [inner_dualEquiv, hN, inner_secondMoment_image hdual (dualEquiv T)]
    have h2 := congrArg (fun A : F →L[ℝ] F => A (dualEquiv T x)) h.2
    simp only [_root_.smul_apply, mul_apply_eq_comp, one_apply_eq_self] at h2
    rw [_root_.smul_apply, mul_apply_eq_comp, one_apply_eq_self, real_inner_smul_right,
      inner_secondMoment_image hK T, h1, hfr, ← real_inner_smul_right, h2, real_inner_comm,
      inner_dualEquiv, real_inner_comm]

/-- Extremality is invariant under invertible linear maps. -/
theorem isExtremal_image [Nontrivial E] [Nontrivial F] (hK : IsSymmBody K) (T : E ≃L[ℝ] F) :
    IsExtremal (T '' K) ↔ IsExtremal K := by
  refine ⟨isExtremal_of_image hK T, fun h => ?_⟩
  refine isExtremal_of_image (hK.image T) T.symm ?_
  have : T.symm '' (T '' K) = K := by
    rw [← image_comp]; simp
  rwa [this]

/-- On the support of `μ_K` the support function of `K` equals one. -/
lemma suppFn_eq_one_of_mem_support [Nontrivial E] (hK : IsSymmBody K) :
    ∀ a ∈ (gradMeasure K).support, suppFn K a = 1 := by
  refine forall_support_of_ae (q := fun a => suppFn K a = 1)
    (isClosed_eq hK.continuous_suppFn continuous_const) ?_
  have hm : MeasurableSet {a | suppFn K a = 1} :=
    (isClosed_eq hK.continuous_suppFn continuous_const).measurableSet
  rw [gradMeasure, ae_map_iff (measurable_gradient _).aemeasurable hm]
  filter_upwards [hK.ae_good] with x hx
  have hg := hK.gauge_pos hx.2
  refine le_antisymm ?_ ?_
  · obtain ⟨y, hy, e⟩ := hK.exists_suppFn (∇ (gauge K) x)
    rw [e]; exact hK.gradient_mem_polar x y hy
  · have h1 := hK.le_suppFn (hK.inv_gauge_smul_mem hx.2) (∇ (gauge K) x)
    rwa [real_inner_smul_left, real_inner_comm, IsSymmBody.inner_gradient_self hx.1,
      inv_mul_cancel₀ hg.ne'] at h1

/-- Every one-dimensional symmetric convex body (a symmetric segment) is extremal. -/
theorem isExtremal_of_finrank_eq_one [Nontrivial E] (hK : IsSymmBody K) (h1 : finrank ℝ E = 1) :
    IsExtremal K := by
  have hP1 := hK.isProbabilityMeasure_gradMeasure
  have hP2 := hK.polar.isProbabilityMeasure_gradMeasure
  obtain ⟨c, x, hx0, hx⟩ := exists_eigenvector hK.isCompact_support hK.polar.isCompact_support
    hK.polar.span_support
  have hspan : ∀ v : E, ∃ t : ℝ, t • x = v := (finrank_eq_one_iff_of_ne_zero' x hx0).1 h1
  have hsign : ∀ a ∈ (gradMeasure K).support, ∀ w ∈ (gradMeasure (polarBody K)).support,
      |⟪a, w⟫| = 1 := by
    intro a ha w hw
    obtain ⟨u, hu, e₁⟩ := hK.exists_suppFn a
    obtain ⟨v, hv, e₂⟩ := hK.polar.exists_suppFn w
    rw [suppFn_eq_one_of_mem_support hK a ha] at e₁
    rw [suppFn_eq_one_of_mem_support hK.polar w hw] at e₂
    have h3 : |⟪u, v⟫| ≤ 1 := by
      rw [abs_le]
      refine ⟨?_, hv u hu⟩
      have := hv _ (hK.neg_mem u hu)
      rw [inner_neg_left] at this; linarith
    have h4 := hK.abs_inner_support_le a ha w hw
    have h5 : ⟪u, v⟫ * ⟪a, w⟫ = 1 := by
      obtain ⟨ta, rfl⟩ := hspan a
      obtain ⟨tw, rfl⟩ := hspan w
      obtain ⟨tu, rfl⟩ := hspan u
      obtain ⟨tv, rfl⟩ := hspan v
      simp only [real_inner_smul_left, real_inner_smul_right] at e₁ e₂ ⊢
      calc _ = (tu * (ta * ⟪x, x⟫)) * (tv * (tw * ⟪x, x⟫)) := by ring
        _ = 1 := by
          have e₁' : tu * (ta * ⟪x, x⟫) = 1 := by linarith
          have e₂' : tv * (tw * ⟪x, x⟫) = 1 := by linarith
          rw [e₁', e₂', one_mul]
    have h6 : |⟪u, v⟫| * |⟪a, w⟫| = 1 := by rw [← abs_mul, h5, abs_one]
    refine le_antisymm h4 ?_
    calc (1 : ℝ) = |⟪u, v⟫| * |⟪a, w⟫| := h6.symm
      _ ≤ 1 * |⟪a, w⟫| := by gcongr
      _ = _ := one_mul _
  have hscal : secondMoment (gradMeasure (polarBody K)) * secondMoment (gradMeasure K) = c • 1 := by
    ext v
    obtain ⟨t, rfl⟩ := hspan v
    rw [mul_apply_eq_comp, map_smul, map_smul, hx, _root_.smul_apply, one_apply_eq_self,
      smul_comm]
  have hc := scalar_eq hK.isCompact_support hK.polar.isCompact_support hsign hscal
  rw [isExtremal_iff_measure hK]
  refine ⟨hsign, mul_comm_eq_one ?_⟩
  rw [hscal, smul_smul, hc, one_smul]

/-! ### Hanner polytopes -/

/-- A symmetric convex body together with its Euclidean space of positive dimension. -/
structure EuclideanBody where
  /-- the ambient space -/
  V : Type
  [normedAddCommGroup : NormedAddCommGroup V]
  [innerProductSpace : InnerProductSpace ℝ V]
  [finiteDimensional : FiniteDimensional ℝ V]
  [measurableSpace : MeasurableSpace V]
  [borelSpace : BorelSpace V]
  [nontrivial : Nontrivial V]
  /-- the body -/
  body : Set V
  isSymmBody : IsSymmBody body

namespace EuclideanBody

attribute [instance] normedAddCommGroup innerProductSpace finiteDimensional measurableSpace
  borelSpace nontrivial

lemma nontrivial_withLp (E₁ E₂ : Type) [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    [Nontrivial E₁] : Nontrivial (WithLp 2 (E₁ × E₂)) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E₁)
  exact ⟨toLp 2 (x, 0), 0, fun h => hx (congrArg WithLp.fst h)⟩

/-- The segment `[-1, 1]` in the real line. -/
noncomputable def segment : EuclideanBody where
  V := ℝ
  body := Icc (-1) 1
  isSymmBody :=
    { convex := convex_Icc _ _
      isCompact := isCompact_Icc
      nonempty_interior := ⟨0, by rw [interior_Icc]; norm_num⟩
      neg_mem := fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩ }

/-- The product (`ℓ_∞`-sum) of two bodies. -/
noncomputable def prod (A B : EuclideanBody) : EuclideanBody :=
  have := nontrivial_withLp A.V B.V
  { V := WithLp 2 (A.V × B.V)
    body := prodBody A.body B.body
    isSymmBody := isSymmBody_prod A.isSymmBody B.isSymmBody }

/-- The `ℓ₁`-sum of two bodies. -/
noncomputable def sum (A B : EuclideanBody) : EuclideanBody :=
  have := nontrivial_withLp A.V B.V
  { V := WithLp 2 (A.V × B.V)
    body := sumBody A.body B.body
    isSymmBody := isSymmBody_sum A.isSymmBody B.isSymmBody }

/-- Hanner polytopes: obtained from symmetric segments by repeated `ℓ_∞`-sums and `ℓ₁`-sums, up to
invertible linear maps. -/
inductive IsHanner : EuclideanBody → Prop
  | segment : IsHanner segment
  | prod {A B : EuclideanBody} : IsHanner A → IsHanner B → IsHanner (A.prod B)
  | sum {A B : EuclideanBody} : IsHanner A → IsHanner B → IsHanner (A.sum B)
  | image {A B : EuclideanBody} (T : A.V ≃L[ℝ] B.V) (h : B.body = T '' A.body) :
      IsHanner A → IsHanner B

/-- **Theorem 1.4 (i), first statement.** Every Hanner polytope is extremal. -/
theorem IsHanner.isExtremal {A : EuclideanBody} (h : IsHanner A) : IsExtremal A.body := by
  induction h with
  | segment => exact isExtremal_of_finrank_eq_one EuclideanBody.segment.isSymmBody (finrank_self ℝ)
  | @prod A B _ _ hA hB => exact (isExtremal_prodBody A.isSymmBody B.isSymmBody).2 ⟨hA, hB⟩
  | @sum A B _ _ hA hB => exact (isExtremal_sumBody A.isSymmBody B.isSymmBody).2 ⟨hA, hB⟩
  | @image A B T h _ hA => rw [h]; exact (isExtremal_image A.isSymmBody T).2 hA

end EuclideanBody

end JohnLp

#print axioms JohnLp.isExtremal_image
#print axioms JohnLp.isExtremal_of_finrank_eq_one
#print axioms JohnLp.EuclideanBody.IsHanner.isExtremal
