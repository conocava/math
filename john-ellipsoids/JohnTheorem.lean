import JohnPolytope

/-!
# Equality in the Lutwak-Yang-Zhang polar inequality for `L_p` John ellipsoids

Main results, for an origin-symmetric convex body `K` in an `n`-dimensional real inner product
space `E`, `n ≥ 1`:

* `john_inequality`: `ω_n² n^(-n/2) ≤ |E_p K| |E_p K*|` for every `p ∈ (0, ∞]`;
* `john_equality`: for `0 < p < ∞` equality holds if and only if `|⟨a, w⟩| = 1` for all `a`, `w` in
  the supports of `μ_K` and `μ_{K*}` and `n M_{μ_K} M_{μ_{K*}} = 1`; in that case
  `K = conv (supp μ_{K*})` and `K* = conv (supp μ_K)` with finite supports;
* `john_main`: Theorem 1.1 of the paper, the equivalence of (a), (b) and (c).
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology Module
open scoped ENNReal NNReal RealInnerProductSpace Gradient ProbabilityTheory

namespace JohnLp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The volume `ω_n` of the unit ball. -/
noncomputable def ballVol (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : ℝ :=
  volume.real (Metric.closedBall (0 : E) 1)

lemma ballVol_pos : 0 < ballVol E := by
  unfold ballVol
  rw [measureReal_def]
  exact ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 one_pos).ne'
    measure_closedBall_lt_top.ne

variable [Nontrivial E] {K : Set E}

lemma johnVol_mul (hK : IsSymmBody K) {p : ℝ≥0∞} (hp : p ≠ 0) :
    johnVol p K * johnVol p (polarBody K) = ballVol E ^ 2 *
      (detSup p (gradMeasure K) * detSup p (gradMeasure (polarBody K))) := by
  rw [hK.johnVol_eq hp, hK.polar.johnVol_eq hp, ballVol]; ring

/-- **The Lutwak-Yang-Zhang lower bound**, for every exponent `p ∈ (0, ∞]`. -/
theorem john_inequality (hK : IsSymmBody K) {p : ℝ≥0∞} (hp : p ≠ 0) :
    ballVol E ^ 2 * (finrank ℝ E : ℝ) ^ (-(finrank ℝ E : ℝ) / 2) ≤
      johnVol p K * johnVol p (polarBody K) := by
  have := hK.isProbabilityMeasure_gradMeasure
  have := hK.polar.isProbabilityMeasure_gradMeasure
  rw [johnVol_mul hK hp]
  gcongr
  exact le_detSup_mul_detSup hK.isCompact_support hK.span_support hK.polar.span_support
    hK.abs_inner_support_le hp

lemma john_equality_iff (hK : IsSymmBody K) {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞) :
    johnVol p K * johnVol p (polarBody K) =
        ballVol E ^ 2 * (finrank ℝ E : ℝ) ^ (-(finrank ℝ E : ℝ) / 2) ↔
      (∀ a ∈ (gradMeasure K).support, ∀ w ∈ (gradMeasure (polarBody K)).support, |⟪a, w⟫| = 1) ∧
        (finrank ℝ E : ℝ) •
          (secondMoment (gradMeasure K) * secondMoment (gradMeasure (polarBody K))) = 1 := by
  have := hK.isProbabilityMeasure_gradMeasure
  have := hK.polar.isProbabilityMeasure_gradMeasure
  rw [johnVol_mul hK hp, mul_right_inj' (pow_pos ballVol_pos 2).ne']
  exact detSup_mul_detSup_eq_iff hK.isCompact_support hK.polar.isCompact_support
    hK.span_support hK.polar.span_support hK.abs_inner_support_le hp hp'

lemma supports_finite (hK : IsSymmBody K)
    (h : ∀ a ∈ (gradMeasure K).support, ∀ w ∈ (gradMeasure (polarBody K)).support,
      |⟪a, w⟫| = 1) :
    (gradMeasure K).support.Finite ∧ (gradMeasure (polarBody K)).support.Finite :=
  ⟨finite_of_abs_inner_eq_one hK.polar.span_support h,
    finite_of_abs_inner_eq_one hK.span_support fun w hw a ha => by
      rw [real_inner_comm]; exact h a ha w hw⟩

/-- **Equality in the polar inequality, measure form.** For `0 < p < ∞`, equality holds if and only
if `|⟨a, w⟩| = 1` on `supp μ_K × supp μ_{K*}` and `n M_{μ_K} M_{μ_{K*}} = 1`. In that case both
supports are finite, `K = conv (supp μ_{K*})` and `K* = conv (supp μ_K)`. -/
theorem john_equality (hK : IsSymmBody K) {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞) :
    (johnVol p K * johnVol p (polarBody K) =
        ballVol E ^ 2 * (finrank ℝ E : ℝ) ^ (-(finrank ℝ E : ℝ) / 2) ↔
      (∀ a ∈ (gradMeasure K).support, ∀ w ∈ (gradMeasure (polarBody K)).support, |⟪a, w⟫| = 1) ∧
        (finrank ℝ E : ℝ) •
          (secondMoment (gradMeasure K) * secondMoment (gradMeasure (polarBody K))) = 1) ∧
    (johnVol p K * johnVol p (polarBody K) =
        ballVol E ^ 2 * (finrank ℝ E : ℝ) ^ (-(finrank ℝ E : ℝ) / 2) →
      (gradMeasure K).support.Finite ∧ (gradMeasure (polarBody K)).support.Finite ∧
        K = convexHull ℝ (gradMeasure (polarBody K)).support ∧
        polarBody K = convexHull ℝ (gradMeasure K).support) := by
  refine ⟨john_equality_iff hK hp hp', fun h => ?_⟩
  obtain ⟨h1, h2⟩ := supports_finite hK ((john_equality_iff hK hp hp').1 h).1
  refine ⟨h1, h2, hK.eq_convexHull_support h2, ?_⟩
  have := hK.polar.eq_convexHull_support
  rw [hK.polar_polar] at this
  exact this h1

/-- Condition (c) of Theorem 1.1 in terms of the measures `μ_K` and `μ_{K*}`. -/
lemma twoLevel_iff (hK : IsSymmBody K) :
    ((∀ a ∈ (gradMeasure K).support, ∀ w ∈ (gradMeasure (polarBody K)).support, |⟪a, w⟫| = 1) ∧
        (finrank ℝ E : ℝ) •
          (secondMoment (gradMeasure K) * secondMoment (gradMeasure (polarBody K))) = 1) ↔
      IsTwoLevel K ∧ (finrank ℝ E : ℝ) • (momentMatrix K * momentMatrix (polarBody K)) = 1 := by
  constructor
  · rintro ⟨h, hM⟩
    obtain ⟨h1, h2⟩ := supports_finite hK h
    have hKW := hK.eq_convexHull_support h2
    have hKW' := hK.polar.eq_convexHull_support
    rw [hK.polar_polar] at hKW'
    replace hKW' := hKW' h1
    have e1 : K.extremePoints ℝ ⊆ (gradMeasure (polarBody K)).support := by
      conv_lhs => rw [hKW]
      exact extremePoints_convexHull_subset
    have e2 : (polarBody K).extremePoints ℝ ⊆ (gradMeasure K).support := by
      conv_lhs => rw [hKW']
      exact extremePoints_convexHull_subset
    refine ⟨⟨⟨_, h2, hKW⟩, fun a ha w hw => eq_or_eq_neg_of_abs_eq (h a (e2 ha) w (e1 hw))⟩, ?_⟩
    rw [← hK.secondMoment_eq_momentMatrix (h1.subset e2),
      ← hK.polar.secondMoment_eq_momentMatrix (by rw [hK.polar_polar]; exact h2.subset e1)]
    exact hM
  · rintro ⟨h, hM⟩
    have habs : ∀ a ∈ (polarBody K).extremePoints ℝ, ∀ w ∈ K.extremePoints ℝ, |⟪a, w⟫| = 1 :=
      fun a ha w hw => by rcases h.level a ha w hw with h | h <;> simp [h]
    have f1 : ((polarBody K).extremePoints ℝ).Finite :=
      finite_of_abs_inner_eq_one hK.span_extremePoints habs
    have f2 : (K.extremePoints ℝ).Finite :=
      finite_of_abs_inner_eq_one hK.polar.span_extremePoints fun w hw a ha => by
        rw [real_inner_comm]; exact habs a ha w hw
    have f2' : ((polarBody (polarBody K)).extremePoints ℝ).Finite := by rwa [hK.polar_polar]
    have s1 := hK.support_subset_extremePoints f1
    have s2 := hK.polar.support_subset_extremePoints f2'
    rw [hK.polar_polar] at s2
    refine ⟨fun a ha w hw => habs a (s1 ha) w (s2 hw), ?_⟩
    rw [hK.secondMoment_eq_momentMatrix f1, hK.polar.secondMoment_eq_momentMatrix f2']
    exact hM

/-- **Theorem 1.1.** Let `K` be an origin-symmetric convex body and `0 < p < ∞`. Equivalent are
(a) `|E_p K| |E_p K*| = ω_n² n^(-n/2)`;
(b) `|E_q K| |E_q K*| = ω_n² n^(-n/2)` for every `q ∈ (0, ∞]`;
(c) `K` is a 2-level polytope and `n M_K M_{K*}` is the identity. -/
theorem john_main (hK : IsSymmBody K) {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞) :
    List.TFAE [
      johnVol p K * johnVol p (polarBody K) =
        ballVol E ^ 2 * (finrank ℝ E : ℝ) ^ (-(finrank ℝ E : ℝ) / 2),
      ∀ q : ℝ≥0∞, q ≠ 0 → johnVol q K * johnVol q (polarBody K) =
        ballVol E ^ 2 * (finrank ℝ E : ℝ) ^ (-(finrank ℝ E : ℝ) / 2),
      IsTwoLevel K ∧ (finrank ℝ E : ℝ) • (momentMatrix K * momentMatrix (polarBody K)) = 1] := by
  tfae_have 1 ↔ 3 := (john_equality_iff hK hp hp').trans (twoLevel_iff hK)
  tfae_have 2 → 1 := fun h => h p hp
  tfae_have 1 → 2 := by
    intro h q hq
    have := hK.isProbabilityMeasure_gradMeasure
    have := hK.polar.isProbabilityMeasure_gradMeasure
    obtain ⟨h1, h2⟩ := (john_equality_iff hK hp hp').1 h
    rw [johnVol_mul hK hq, eq_of_conditions hK.isCompact_support hK.polar.isCompact_support h1 h2 hq]
  tfae_finish

end JohnLp

#print axioms JohnLp.john_inequality
#print axioms JohnLp.john_equality
#print axioms JohnLp.john_main
#print axioms JohnLp.IsSymmBody.exists_isJohnEllipsoid
#print axioms JohnLp.IsSymmBody.outerNormal_iff
