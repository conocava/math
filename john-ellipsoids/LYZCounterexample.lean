import LYZFacets
/-!
# The centered (3,6)-hypersimplex and the equality question after LYZ §7, Thm 7.1

All sets below live in the same actual Euclidean five-plane. The constraint
is defined, not left as a free predicate: it is the normalized L_p
support-ratio mean at the complete set of unit facet normals, or actual
set inclusion at infinity. The volume is mathlib's intrinsic Lebesgue measure.
The named external analytic input is the existence and uniqueness of the LYZ
maximizer (LYZ Theorem 2.2 and endpoint), not its shape, volume, or radius.
The polytope specialization of LYZ (1.14) uses normalized cone volumes as
weights; any permutation-invariant probability weights work here.
-/
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal RealInnerProductSpace
namespace YangJohn.Counterexample
open LYZSymmetry YangJohn.Actual YangJohn.WitnessFacets

/-- Concrete normalized polytope L_p constraint, including actual
ellipsoid containment for the endpoint. -/
def feasible {F : Type*} [Fintype F] (P : Set E) (d : F → E)
    (w : F→ℝ) (p : JohnIndex) (S : Set E) : Prop :=
  match p with
  | .finite q _ => (∑ f, w f * (height S (d f) / height P (d f))^q) ^ q⁻¹ ≤ 1
  | .infinity => S ⊆ P

/-- The only optimizer interface: LYZ's own constrained maximum and uniqueness.
Neither the radius nor the shape of its maximizer are hypotheses. -/
def IsUniqueJohn {F : Type*} [Fintype F] (P : Set E) (d : F → E)
    (w : F→ℝ) (p : JohnIndex) (J : Set E) : Prop :=
  let admissible S := IsCenteredEllipsoid S ∧ feasible P d w p S
  Maximizer intrinsicVolume admissible J ∧
      ∀ S, Maximizer intrinsicVolume admissible S → S=J

structure ProbabilityWeights {F : Type*} [Fintype F] (e : Equiv.Perm (Fin 6) → F ≃ F) where
  w : F → ℝ
  nonneg : ∀ f, 0 ≤ w f
  total : ∑ f, w f = 1
  invariant : ∀ σ f, w (e σ f) = w f

/-- Per normal, the genuine cone-volume probability is an instance of these
requirements whenever it is invariant under the body's permutations. -/
def uniform {F : Type*} [Fintype F] [Nonempty F] (e : Equiv.Perm (Fin 6) → F ≃ F) :
    ProbabilityWeights e where
  w _ := (Fintype.card F : ℝ)⁻¹
  nonneg _ := by positivity
  total := by simp [nsmul_eq_mul, Nat.ne_of_gt Fintype.card_pos]
  invariant _ _ := rfl

theorem feasible_perm {F : Type*} [Fintype F] {P : Set E} (d : F→E)
    {e : Equiv.Perm (Fin 6) → F ≃ F} (w : ProbabilityWeights e)
    (hd : ∀ σ f, d (e σ f) = isoPerm σ (d f))
    (hP : ∀ σ, isoPerm σ '' P = P) (p : JohnIndex) (S : Set E) (σ : Equiv.Perm (Fin 6))
    (hS : feasible P d w.w p S) : feasible P d w.w p (isoPerm σ '' S) := by
  cases p with
  | infinity =>
    change S ⊆ P at hS
    change isoPerm σ '' S ⊆ P
    rw [← hP σ]; exact image_mono hS
  | finite q _ =>
    change (∑ f, w.w f * (height (isoPerm σ '' S) (d f) / height P (d f))^q)^q⁻¹ ≤ 1
    have rewriteSum := Equiv.sum_comp (e σ)
      (fun f => w.w f * (height (isoPerm σ '' S) (d f) / height P (d f)) ^ q)
    rw [←rewriteSum]
    have term (f:F) : w.w (e σ f) *
        (height (isoPerm σ '' S) (d (e σ f)) / height P (d (e σ f)))^q =
        w.w f * (height S (d f) / height P (d f))^q := by
      rw [w.invariant,hd,perm_height]
      have hden := perm_height σ P (d f)
      rw [hP] at hden
      rw [hden]
    change (∑ f, w.w (e σ f) *
        (height (isoPerm σ '' S) (d (e σ f)) / height P (d (e σ f)))^q)^q⁻¹ ≤ 1
    simp_rw [term]
    exact hS

theorem ball_feasible {F : Type*} [Fintype F] [Nonempty F] (P : Set E)
    (d : F→E) (hu : ∀ f, ‖d f‖=1) (a:ℝ) (ha:0<a)
    (hh : ∀ f, height P (d f)=a)
    (hp : ∀ y, y∈P ↔ ∀ f, inner ℝ (d f) y ≤ height P (d f))
    (w:F→ℝ) (hw:∑ f,w f=1) (p : JohnIndex) (r:ℝ) (hr:0<r) :
    feasible P d w p (Metric.closedBall 0 r) ↔ r≤a := by
  cases p with
  | finite q hq =>
    change (∑ f, w f * (height (Metric.closedBall 0 r) (d f) / height P (d f))^q)^q⁻¹ ≤ 1 ↔ _
    have h (f:F) := sball_support hr.le (hu f)
    simp_rw [h,hh]
    exact finiteFacetNorm_feasible q hq w hw hr.le ha
  | infinity =>
    change (Metric.closedBall 0 r ⊆ P) ↔ r ≤ a
    constructor
    · intro h
      obtain ⟨f⟩ := ‹Nonempty F›
      have hmem : r • d f ∈ Metric.closedBall (0:E) r := by
        simp [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hu]
      have hhi := ((hp _).mp (h hmem) f)
      change inner ℝ (d f) (r • d f) ≤ height P (d f) at hhi
      rw [real_inner_smul_right (d f) (d f) r,real_inner_self_eq_norm_sq,hu,hh] at hhi
      simpa using hhi
    · intro hra y hy; apply (hp _).mpr
      intro f; rw [hh]
      have hy' : ‖y‖ ≤ r := by simpa using hy
      calc
        inner ℝ (d f) y ≤ ‖d f‖ * ‖y‖ := real_inner_le_norm _ _
        _ ≤ a := by rw [hu,one_mul]; exact hy'.trans hra

/-- The all-p reasoning is pointwise in the index. It does not assume the
existence or uniqueness of an optimizer at unneeded p outside the paper's range. -/
theorem john_radius {F : Type*} [Fintype F] [Nonempty F] {P : Set E}
    (d : F→E) (hu : ∀ f, ‖d f‖=1) (a:ℝ) (ha:0<a)
    (hh : ∀ f, height P (d f)=a)
    (hpres : ∀ y, y∈P ↔ ∀ f, inner ℝ (d f) y ≤ height P (d f))
    {e : Equiv.Perm (Fin 6) → F ≃ F} (w : ProbabilityWeights e)
    (hd : ∀ σ f, d (e σ f) = isoPerm σ (d f))
    (hP : ∀ σ, isoPerm σ '' P = P) (p : JohnIndex)
    {J : Set E} (hJ : IsUniqueJohn P d w.w p J) :
    J = Metric.closedBall 0 a := by
  let eligible S := IsCenteredEllipsoid S ∧ feasible P d w.w p S
  have hmax : Maximizer intrinsicVolume eligible J := hJ.1
  have hf (σ : Equiv.Perm (Fin 6)) : isoPerm σ '' J = J := by
    refine unique_maximizer_fixed intrinsicVolume eligible J hmax hJ.2
      (fun S => isoPerm σ '' S) ?_ ?_
    · intro S; unfold intrinsicVolume; rw [permutation_invariant_volume]
    · intro S hs
      exact ⟨centered_ellipsoid_perm σ hs.1, feasible_perm d w hd hP p S σ hs.2⟩
  obtain ⟨T,hT⟩ := hmax.1.1
  obtain ⟨r,hr,he⟩ := concrete_permutation_invariant_ellipsoid_is_ball T
    (by simpa only [hT] using hf)
  apply (maximal_ball_has_radius intrinsicVolume eligible (Metric.closedBall 0) ha κ5_pos
      (show (5:ℕ)≠0 by decide) hmax ⟨r,hr,hT.symm.trans he⟩
      (fun _ ht => intrinsic_ball_volume ht) ?_).1
  intro t ht
  have hb := ball_feasible P d hu a ha hh hpres w.w w.total p t ht
  exact ⟨fun h => hb.mp h.2,fun h => ⟨centered_closedBall t ht,hb.mpr h⟩⟩

/-- The exact conditional identification: any actual LYZ maximizers of the
explicit, invariantly weighted polytope problems are these two actual balls. -/
theorem john_balls (p:JohnIndex) (w:ProbabilityWeights (F:=PDir) pe) (v:ProbabilityWeights (F:=DDir) de)
    {J L:Set E} (hJ:IsUniqueJohn body pd w.w p J)
    (hL:IsUniqueJohn polar dd v.w p L) :
    J = Metric.closedBall 0 (Real.sqrt (6/5)) ∧
    L = Metric.closedBall 0 (Real.sqrt (1/6)) :=
  ⟨john_radius pd pd_unit _ (by positivity) primal_height primal_presentation w
      pd_perm body_symmetric p hJ,
    john_radius dd dd_unit _ (by positivity) polar_height polar_presentation v
      dd_perm polar_symmetric p hL⟩

/-- The single body, its genuine polar, strict equal-index LYZ lower equality
and failure of global symmetric-Mahler minimality. The only two analytic
premises describe the *actual maximizers*, and assert no radius/volume. -/
theorem counterexample_at (p:JohnIndex) (w:ProbabilityWeights (F:=PDir) pe) (v:ProbabilityWeights (F:=DDir) de)
    {J L:Set E} (hJ:IsUniqueJohn body pd w.w p J)
    (hL:IsUniqueJohn polar dd v.w p L) :
    MahlerWitness.admissible body ∧
    intrinsicVolume J * intrinsicVolume L = κ5 ^ 2 / (Real.sqrt 5) ^ (5:ℕ) ∧
    MahlerWitness.volumeProduct body = 44/5 ∧
    MahlerWitness.volumeProduct IntrinsicCube.intrinsicCube = 128/15 ∧
    ¬ MahlerWitness.IsMinimizer body := by
  obtain ⟨rfl,rfl⟩ := john_balls p w v hJ hL
  refine ⟨MahlerWitness.body_admissible,intrinsic_ball_pair_product
      (by positivity) (by positivity) ?_ ?_,MahlerWitness.body_volumeProduct,
      MahlerWitness.cube_volumeProduct,MahlerWitness.body_not_Mahler_minimizer⟩ <;>
    exact Real.sq_sqrt (by norm_num)

/-- Exactly 1 ≤ p < ∞, plus infinity, as stated in LYZ's Theorem 7.1. -/
def paperIndex : JohnIndex → Prop
  | .finite p _ => 1 ≤ p
  | .infinity => True

/-- One body works at every paper index simultaneously, upon identifying
the published unique John operators with their finite-polytope definition. -/
theorem all_p_counterexample (w:ProbabilityWeights (F:=PDir) pe) (v:ProbabilityWeights (F:=DDir) de)
    (J L:JohnIndex→Set E)
    (hJ:∀ p,paperIndex p → IsUniqueJohn body pd w.w p (J p))
    (hL:∀ p,paperIndex p → IsUniqueJohn polar dd v.w p (L p)) :
    MahlerWitness.admissible body ∧ ¬ MahlerWitness.IsMinimizer body ∧
    ∀ p, paperIndex p → intrinsicVolume (J p) * intrinsicVolume (L p) =
      κ5 ^ 2 / (Real.sqrt 5) ^ (5:ℕ) :=
  ⟨MahlerWitness.body_admissible,MahlerWitness.body_not_Mahler_minimizer,
    fun p hp => (counterexample_at p w v (hJ p hp) (hL p hp)).2.1⟩

#print axioms john_balls
#print axioms counterexample_at
#print axioms all_p_counterexample
end YangJohn.Counterexample

