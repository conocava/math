import LYZCounterexample
import LYZDirect
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped BigOperators RealInnerProductSpace
namespace YangJohn.Sharp
open LYZSymmetry LYZDirect YangJohn.Actual YangJohn.WitnessFacets YangJohn.Counterexample

/-- The literal support-ratio constraint agrees with its linear-algebra
version for every centered ellipsoid, including actual containment at infinity. -/
theorem spectral_iff {F : Type*} [Fintype F] (P : Set E)
    (d : F→E) (a:ℝ) (ha:0<a) (hh : ∀ f, height P (d f)=a)
    (hp : ∀ y, y∈P ↔ ∀ f, inner ℝ (d f) y ≤ height P (d f))
    (w:F→ℝ) (p : JohnIndex) (T:E ≃L[ℝ] E) :
    feasible P d w p (T '' Metric.closedBall 0 1) ↔ spectralSupport p w d a T := by
  have sup (f:F) := image_ellipsoid_support T (d f)
  have eq (f:F) := height_of_reach (sup f)
  cases p with
  | finite q hq =>
    simp only [feasible,spectralSupport,eq,hh]
  | infinity =>
    change (T '' Metric.closedBall 0 1 ⊆ P) ↔ ∀ f, ‖T.toContinuousLinearMap.adjoint (d f)‖ / a ≤ 1
    constructor
    · intro h f
      obtain ⟨x,hx,he⟩ := (sup f).2
      have hi := (hp x).mp (h hx) f
      rw [he,hh f] at hi
      exact (div_le_iff₀ ha).mpr (by simpa using hi)
    · intro h x hx; apply (hp x).mpr
      intro f; rw [hh f]
      exact ((sup f).1 x hx).trans (by simpa using (div_le_iff₀ ha).mp (h f))

theorem paper_domain {p : JohnIndex} (hp:paperIndex p) :
    ∀ q hq, p=JohnIndex.finite q hq → 1 ≤ q := by
  intro q hq he; subst p; exact hp

def IsJohn {F : Type*} [Fintype F] (P : Set E) (d : F → E)
    (w : F→ℝ) (p : JohnIndex) (J : Set E) : Prop :=
  Maximizer intrinsicVolume (fun S => IsCenteredEllipsoid S ∧ feasible P d w p S) J

/-- Any two solutions of the maximum problem have the same volume, without
assuming uniqueness of either the set or its parametrization. -/
theorem john_eq_volume {F : Type*} [Fintype F] (P : Set E) (d : F→E)
    (w:F→ℝ) (p:JohnIndex) {J L:Set E}
    (hJ : IsJohn P d w p J) (hL:IsJohn P d w p L) :
    intrinsicVolume J = intrinsicVolume L := le_antisymm (hL.2 _ hJ.1) (hJ.2 _ hL.1)

theorem ball_maximizes_of_bound {F : Type*} [Fintype F] [Nonempty F]
    (P : Set E) (d : F→E) (hu : ∀ f, ‖d f‖=1) (a:ℝ) (ha:0<a)
    (hh : ∀ f, height P (d f)=a)
    (hpres : ∀ y, y∈P ↔ ∀ f, inner ℝ (d f) y ≤ height P (d f))
    {e : Equiv.Perm (Fin 6) → F ≃ F} (w : ProbabilityWeights e)
    (p:JohnIndex) (upper : ∀ T:E≃L[ℝ]E, spectralSupport p w.w d a T →
       intrinsicVolume (T '' Metric.closedBall 0 1) ≤ κ5 * a^(5:ℕ)) :
    IsJohn P d w.w p (Metric.closedBall 0 a) := by
  refine ⟨⟨centered_closedBall a ha,(ball_feasible P d hu a ha hh hpres w.w w.total p a ha).mpr le_rfl⟩,?_⟩
  rintro J ⟨⟨T,rfl⟩,hfeas⟩
  rw [show intrinsicVolume (Metric.closedBall (0:E) a) = κ5 * a^(5:ℕ) from intrinsic_ball_volume ha]
  exact upper T ((spectral_iff P d a ha hh hpres w.w p T).mp hfeas)


/-- Volume of the L_p John ellipsoid on a polytope is the supremal
intrinsic Lebesgue volume among *all* feasible centered ellipsoids. This
formulation does not depend on choosing an optimizer. -/
def johnVolume {F:Type*} [Fintype F] (P:Set E) (d:F→E) (w:F→ℝ) (p:JohnIndex) : ℝ :=
  sSup (intrinsicVolume '' {J : Set E | IsCenteredEllipsoid J ∧ feasible P d w p J})

theorem johnVolume_eq {F:Type*} [Fintype F] {P:Set E} {d:F→E} {w:F→ℝ} {p:JohnIndex}
    {J:Set E} (hJ:IsJohn P d w p J) : johnVolume P d w p = intrinsicVolume J := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨J,hJ.1,rfl⟩,?_⟩
  rintro _ ⟨L,hL,rfl⟩
  exact hJ.2 _ hL

/-- Reduction to a pointwise linear-ellipsoid spectral bound. All data below
could be extracted from cone volumes, but the conclusion actually holds for
*every* invariant probability distribution on the real facet normals. -/
theorem all_values_of_spectral_bound
    (upper : ∀ {F:Type} [Fintype F], ∀ (p:JohnIndex), paperIndex p →
      ∀ (w:F→ℝ), (∀f,0≤w f) → (∑f,w f)=1 → ∀ (n:F→E), (∀f,‖n f‖=1) →
      IsIsotropic w n → ∀ (a:ℝ),0<a → ∀ T:E≃L[ℝ]E, spectralSupport p w n a T →
        intrinsicVolume (T '' Metric.closedBall 0 1) ≤ κ5*a^(5:ℕ))
    (w : ProbabilityWeights (F:=PDir) pe) (v : ProbabilityWeights (F:=DDir) de) :
    MahlerWitness.admissible body ∧ ¬ MahlerWitness.IsMinimizer body ∧
    ∀ p, paperIndex p →
      IsJohn body pd w.w p (Metric.closedBall 0 (Real.sqrt (6/5))) ∧
      IsJohn polar dd v.w p (Metric.closedBall 0 (Real.sqrt (1/6))) ∧
      johnVolume body pd w.w p * johnVolume polar dd v.w p =
        κ5^2/(Real.sqrt 5)^(5:ℕ) := by
  refine ⟨MahlerWitness.body_admissible,MahlerWitness.body_not_Mahler_minimizer,?_⟩
  intro p hp
  have hK := ball_maximizes_of_bound body pd pd_unit _ (by positivity) primal_height
    primal_presentation w p (upper p hp w.w w.nonneg w.total pd pd_unit
      (isIsotropic_of_invariant w.w pd w.total pd_unit pe pd_perm w.invariant) _ (by positivity))
  have hD := ball_maximizes_of_bound polar dd dd_unit _ (by positivity) polar_height
    polar_presentation v p (upper p hp v.w v.nonneg v.total dd dd_unit
      (isIsotropic_of_invariant v.w dd v.total dd_unit de dd_perm v.invariant) _ (by positivity))
  refine ⟨hK,hD,?_⟩
  rw [johnVolume_eq hK,johnVolume_eq hD]
  exact intrinsic_ball_pair_product (by positivity) (by positivity)
    (Real.sq_sqrt (by norm_num)) (Real.sq_sqrt (by norm_num))

#print axioms all_values_of_spectral_bound

#print axioms spectral_iff
#print axioms ball_maximizes_of_bound
end YangJohn.Sharp

