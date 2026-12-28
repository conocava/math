import LYZCounterexample
import FacetDistinct
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
/-! Cone volume of the actual facets. For a finite equal-height slab
presentation of a bounded polytope, the maximum-score region of each normal is
exactly the cone over its facet. Distinct normals tie only in a null hyperplane.
This produces the normalized geometric weights without postulating any weights. -/
set_option warningAsError true
open Set MeasureTheory
open scoped BigOperators ENNReal RealInnerProductSpace
namespace YangJohn.FacetCone
noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {F : Type*} {P : Set X} {d : F → X} {a : ℝ}

/-- The part of the supporting hyperplane occupied by the body. -/
def facet (P : Set X) (u : X) (a : ℝ) : Set X :=
  {x | x ∈ P ∧ inner ℝ u x = a}

/-- Euclidean cone from the origin to the actual exposed facet. -/
def cone (P : Set X) (u : X) (a : ℝ) : Set X :=
  convexHull ℝ (insert 0 (facet P u a))

/-- V_P's atomic weight at the facet normal, divided by the total volume. -/
def weight [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    (P : Set X) (u : X) (a : ℝ) : ℝ :=
  volume.real (cone P u a) / volume.real P

def presentation (P : Set X) (d : F → X) (a : ℝ) : Prop :=
  ∀ x, x∈P ↔ ∀ f, inner ℝ (d f) x ≤ a

def radial (P : Set X) (d : F → X) (f : F) : Set X :=
  {x | x∈P ∧ ∀ g, inner ℝ (d g) x ≤ inner ℝ (d f) x}

theorem closed_body (hp : presentation P d a) : IsClosed P := by
  have H : P = ⋂ i, {x | inner ℝ (d i) x ≤ a} := by
    ext x
    simpa only [mem_iInter, mem_ofPred_eq] using hp x
  rw [H]
  exact isClosed_iInter (fun _ => isClosed_le (continuous_const.inner continuous_id) continuous_const)

theorem convex_body (hp : presentation P d a) : Convex ℝ P := by
  intro x hx y hy b c hb hc hbc
  apply (hp _).mpr
  intro j
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc
    _ ≤ b * a + c * a := add_le_add
      (mul_le_mul_of_nonneg_left ((hp _).mp hx j) hb)
      (mul_le_mul_of_nonneg_left ((hp _).mp hy j) hc)
    _ = a := by rw [← add_mul, hbc, one_mul]

theorem closed_radial (hp : presentation P d a) (i : F) : IsClosed (radial P d i) := by
  have H : radial P d i = P ∩ ⋂ j, {x | inner ℝ (d j) x ≤ inner ℝ (d i) x} := by
    ext x
    simp [radial]
  rw [H]
  exact (closed_body hp).inter (isClosed_iInter fun _ =>
    isClosed_le (continuous_const.inner continuous_id) (continuous_const.inner continuous_id))

theorem convex_radial (hp : presentation P d a) (i : F) : Convex ℝ (radial P d i) := by
  intro x hx y hy b c hb hc hbc
  refine ⟨convex_body hp hx.1 hy.1 hb hc hbc, ?_⟩
  intro j
  simp only [inner_add_right, real_inner_smul_right]
  exact add_le_add (mul_le_mul_of_nonneg_left (hx.2 j) hb)
    (mul_le_mul_of_nonneg_left (hy.2 j) hc)

/-- If every slab score were nonpositive on x, the whole ray through x would lie
in P. Thus every nonzero x has a strictly positive maximum score. -/
theorem positive_score (hp : presentation P d a) (ha : 0 < a)
    (hbd : Bornology.IsBounded P) (x : X) (hx : x ≠ 0) :
    ∃ f, 0 < inner ℝ (d f) x := by
  by_contra! H
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : X)).mp hbd
  let t : ℝ := (max r 0 + 1) / ‖x‖
  have ht : 0 < t := div_pos (by linarith [le_max_right r 0]) (norm_pos_iff.mpr hx)
  have hm : t • x ∈ P := (hp _).mpr fun f => by
    rw [real_inner_smul_right]
    exact (mul_nonpos_of_nonneg_of_nonpos ht.le (H f)).trans ha.le
  have h := hr hm
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at h
  dsimp only [t] at h
  rw [div_mul_cancel₀ _ (norm_pos_iff.mpr hx).ne'] at h
  linarith [le_max_left r 0]

theorem zero_radial (hp : presentation P d a) (ha : 0 < a) (i : F) :
    (0 : X) ∈ radial P d i :=
  ⟨(hp _).mpr (fun _ => by simpa using ha.le), by intro j; simp⟩

/-- A radial max-cell equals the convex hull of the origin and its true facet. -/
theorem cone_eq_radial (hp : presentation P d a) (ha : 0 < a)
    (hbd : Bornology.IsBounded P) (i : F) : cone P (d i) a = radial P d i := by
  apply Set.Subset.antisymm
  · apply convexHull_min _ (convex_radial hp i)
    intro x hx
    rcases mem_insert_iff.mp hx with rfl | h
    · exact zero_radial hp ha i
    · refine ⟨h.1,?_⟩
      intro j
      calc
        inner ℝ (d j) x ≤ a := (hp _).mp h.1 j
        _ = inner ℝ (d i) x := h.2.symm
  · intro x hx
    by_cases h0 : x = 0
    · subst x
      exact subset_convexHull ℝ _ (mem_insert _ _)
    obtain ⟨j,hj⟩ := positive_score hp ha hbd x h0
    let b := inner ℝ (d i) x
    have hb : 0 < b := hj.trans_le (hx.2 j)
    have hab : b ≤ a := (hp _).mp hx.1 i
    let y := (a / b) • x
    have hf : y ∈ facet P (d i) a := by
      refine ⟨(hp _).mpr (fun j => ?_),?_⟩
      · change inner ℝ (d j) ((a / b) • x) ≤ a
        rw [real_inner_smul_right, ← div_mul_cancel₀ a hb.ne']
        have h : a / b * inner ℝ (d j) x ≤ a / b * b :=
          mul_le_mul_of_nonneg_left (hx.2 j) (div_nonneg ha.le hb.le)
        simpa only [div_mul_cancel₀ _ hb.ne'] using h
      · change inner ℝ (d i) ((a / b) • x) = a
        rw [real_inner_smul_right]
        exact div_mul_cancel₀ _ hb.ne'
    have hy : y ∈ cone P (d i) a := subset_convexHull ℝ _ (mem_insert_of_mem _ hf)
    have hz : (0 : X) ∈ cone P (d i) a := subset_convexHull ℝ _ (mem_insert _ _)
    have hs : (b/a) • y ∈ cone P (d i) a :=
      (convex_convexHull ℝ _).smul_mem_of_zero_mem hz hy
        ⟨div_nonneg hb.le ha.le,(div_le_one ha).mpr hab⟩
    have hratio : (b/a) * (a/b) = 1 := by field_simp
    simpa only [y, smul_smul, hratio, one_smul] using hs

theorem cover_radial [Fintype F] [Nonempty F] :
    (⋃ i, radial P d i) = P := by
  classical
  ext x
  constructor
  · rintro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact hi.1
  · intro hx
    obtain ⟨i, _, h⟩ := Finset.exists_max_image Finset.univ (fun j => inner ℝ (d j) x) Finset.univ_nonempty
    exact mem_iUnion.mpr ⟨i, hx, fun j => h j (Finset.mem_univ _)⟩

variable [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]

/-- The equality of two different linear scores cuts out a null hyperplane. -/
theorem measure_tie (u v : X) (hne : u ≠ v) :
    volume {x : X | inner ℝ u x = inner ℝ v x} = 0 := by
  let L : X →ₗ[ℝ] ℝ := innerₗ X (u - v)
  have hl (x : X) : L x = inner ℝ u x - inner ℝ v x := by
    change inner ℝ (u - v) x = _
    exact inner_sub_left ..
  have kproper : L.ker ≠ ⊤ := by
    intro h
    have hm : (u-v) ∈ L.ker := by rw [h]; trivial
    have he : L (u-v) = 0 := LinearMap.mem_ker.mp hm
    change inner ℝ (u-v) (u-v) = 0 at he
    rw [real_inner_self_eq_norm_sq] at he
    have hn : ‖u-v‖ = 0 := by nlinarith [norm_nonneg (u-v)]
    exact (sub_ne_zero.mpr hne) (norm_eq_zero.mp hn)
  have hg : {x : X | inner ℝ u x = inner ℝ v x} = (L.ker : Set X) := by
    ext x
    simp [hl, sub_eq_zero]
  rw [hg]
  exact Measure.addHaar_submodule volume _ kproper

theorem radial_aeDisjoint (hd : Function.Injective d) :
    Pairwise (Function.onFun (AEDisjoint (volume : Measure X)) (radial P d)) := by
  intro i j h
  apply measure_mono_null _ (measure_tie (d i) (d j) (hd.ne h))
  intro x hx
  exact le_antisymm (hx.2.2 i) (hx.1.2 j)

theorem volume_subne_top {A : Set X} (hA : Bornology.IsBounded A) : volume A ≠ ∞ := by
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : X)).mp hA
  exact ne_top_of_le_ne_top (measure_closedBall_lt_top.ne) (measure_mono hr)

theorem sum_cone_volume [Fintype F] [Nonempty F]
    (hp : presentation P d a) (ha : 0 < a) (hbd : Bornology.IsBounded P)
    (hd : Function.Injective d) :
    (∑ i, volume (cone P (d i) a)) = volume P := by
  simp_rw [cone_eq_radial hp ha hbd]
  have H := measure_iUnion₀ (μ := (volume : Measure X)) (radial_aeDisjoint (P:=P) hd)
    (fun i => (closed_radial hp i).measurableSet.nullMeasurableSet)
  rw [cover_radial, tsum_fintype] at H
  exact H.symm

theorem weight_nonneg (P : Set X) (u : X) (a : ℝ) : 0 ≤ weight P u a :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem weight_total [Fintype F] [Nonempty F]
    (hp : presentation P d a) (ha : 0 < a) (hbd : Bornology.IsBounded P)
    (hd : Function.Injective d) (hv : volume P ≠ 0) :
    (∑ i, weight P (d i) a) = 1 := by
  have hne : volume P ≠ ∞ := volume_subne_top hbd
  have hc (i : F) : volume (cone P (d i) a) ≠ ∞ := by
    rw [cone_eq_radial hp ha hbd]
    exact ne_top_of_le_ne_top hne (measure_mono (fun _ h => h.1))
  simp only [weight, measureReal_def]
  rw [← Finset.sum_div, ← ENNReal.toReal_sum (fun i _ => hc i), sum_cone_volume hp ha hbd hd]
  exact div_self (ENNReal.toReal_ne_zero.mpr ⟨hv,hne⟩)

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem facet_transport (T : X ≃ₗᵢ[ℝ] X) (P : Set X) (u : X) (a : ℝ) :
    T '' facet P u a = facet (T '' P) (T u) a := by
  ext y
  constructor
  · rintro ⟨x,⟨hx,he⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,by rwa [T.inner_map_map]⟩
  · rintro ⟨⟨x,hx,rfl⟩,he⟩
    exact ⟨x,⟨hx,by rwa [T.inner_map_map] at he⟩,rfl⟩

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem cone_transport (T : X ≃ₗᵢ[ℝ] X) (P : Set X) (u : X) (a : ℝ) :
    T '' cone P u a = cone (T '' P) (T u) a := by
  rw [cone, ← show ⇑T.toLinearEquiv.toLinearMap = ⇑T from rfl,
    LinearMap.image_convexHull, image_insert_eq]
  change convexHull ℝ (insert (T 0) (T '' facet P u a)) = _
  rw [map_zero, facet_transport]
  rfl

theorem measure_transport (T : X ≃ₗᵢ[ℝ] X) (P : Set X) : volume (T '' P) = volume P := by
  let e := T.toMeasurableEquiv
  have hp : MeasurePreserving e volume volume := T.measurePreserving
  change volume (e '' P) = volume P
  conv_lhs => rw [← hp.map_eq, e.map_apply, Set.preimage_image_eq _ e.injective]

theorem weight_transport (T : X ≃ₗᵢ[ℝ] X) (P : Set X) (u : X) (a : ℝ) :
    weight (T '' P) (T u) a = weight P u a := by
  unfold weight
  rw [← cone_transport, measureReal_def, measureReal_def, measureReal_def, measureReal_def,
    measure_transport, measure_transport]

end
end YangJohn.FacetCone

namespace YangJohn.ActualConeWeights
open LYZSymmetry LYZGeometry YangJohn.Actual YangJohn.WitnessFacets
open YangJohn.FacetCone YangJohn.Counterexample
noncomputable section

theorem body_bounded : Bornology.IsBounded body := by
  apply (Metric.isBounded_iff_subset_closedBall (0 : E)).mpr
  refine ⟨Real.sqrt 6, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [normSq, Real.sq_sqrt (by norm_num)]
  change coords x ∈ K at hx
  calc
    sqNorm (coords x) = ∑ i, coords x i ^ 2 := by simp [sqNorm, dot, pow_two]
    _ ≤ ∑ _ : Fin 6, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨hl,hr⟩ := hx.2 i
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) ((show 0 ≤ coords x i + 1 by linarith))]
    _ = 6 := by norm_num

theorem unit_ball_subset_body : Metric.closedBall (0:E) 1 ⊆ body := by
  intro x hx
  apply (primal_presentation x).mpr
  intro f
  rw [primal_height]
  have h1 : (1 : ℝ) ≤ Real.sqrt (6/5) := by
    exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hc := real_inner_le_norm (pd f) x
  rw [pd_unit, one_mul] at hc
  exact hc.trans ((by simpa using hx : ‖x‖ ≤ 1).trans h1)

theorem polar_bounded : Bornology.IsBounded polar := by
  apply (Metric.isBounded_iff_subset_closedBall (0 : E)).mpr
  refine ⟨1, fun y hy => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases h0 : y = 0
  · simp [h0]
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr h0
  let x : E := ‖y‖⁻¹ • y
  have hx : x ∈ Metric.closedBall (0:E) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, show x = ‖y‖⁻¹ • y from rfl, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  have he := hy x (unit_ball_subset_body hx)
  change inner ℝ (‖y‖⁻¹ • y) y ≤ 1 at he
  rw [real_inner_smul_left y y ‖y‖⁻¹, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
    inv_mul_cancel₀ hn.ne', one_mul] at he
  exact he

theorem body_presentation : presentation body pd (Real.sqrt (6/5)) := by
  intro x; simpa only [primal_height] using primal_presentation x
theorem polar_presentation_equal : presentation polar dd (Real.sqrt (1/6)) := by
  intro x; simpa only [polar_height] using polar_presentation x

theorem body_volume_ne_zero : volume body ≠ 0 := by
  rw [measure_body]
  exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
theorem polar_volume_ne_zero : volume polar ≠ 0 := by
  rw [measure_polar]
  exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'

def primalConeWeight (f : PDir) := weight body (pd f) (height body (pd f))
def polarConeWeight (f : DDir) := weight polar (dd f) (height polar (dd f))

theorem primal_invariant (σ : Equiv.Perm I) (f : PDir) :
    primalConeWeight (pe σ f) = primalConeWeight f := by
  unfold primalConeWeight
  rw [primal_height (pe σ f), primal_height f, pd_perm σ f]
  nth_rw 1 [← body_symmetric σ]
  exact weight_transport (isoPerm σ) body _ _

theorem polar_invariant (σ : Equiv.Perm I) (f : DDir) :
    polarConeWeight (de σ f) = polarConeWeight f := by
  unfold polarConeWeight
  rw [polar_height (de σ f), polar_height f, dd_perm σ f]
  nth_rw 1 [← polar_symmetric σ]
  exact weight_transport (isoPerm σ) polar _ _

/-- Genuine atomic cone probabilities at the actual attained primal facets. -/
def primalProbabilityOfInjective (hp : Function.Injective pd) : ProbabilityWeights (F:=PDir) pe where
  w := primalConeWeight
  nonneg f := weight_nonneg .. 
  total := by
    simp only [primalConeWeight, primal_height]
    exact weight_total body_presentation (by positivity) body_bounded hp body_volume_ne_zero
  invariant := primal_invariant

/-- Genuine atomic cone probabilities at the actual attained polar facets. -/
def polarProbabilityOfInjective (hp : Function.Injective dd) : ProbabilityWeights (F:=DDir) de where
  w := polarConeWeight
  nonneg f := weight_nonneg ..
  total := by
    simp only [polarConeWeight, polar_height]
    exact weight_total polar_presentation_equal (by positivity) polar_bounded hp polar_volume_ne_zero
  invariant := polar_invariant

/-- The actual primal cone-volume probability, with no premises. -/
def primalProbability : ProbabilityWeights (F:=PDir) pe :=
  primalProbabilityOfInjective FacetDistinct.pd_injective

/-- The actual polar cone-volume probability, with no premises. -/
def polarProbability : ProbabilityWeights (F:=DDir) de :=
  polarProbabilityOfInjective FacetDistinct.dd_injective

/-- The previously established equality and strict Mahler gap specialize to
measured facet-cone weights. Only the identification of J and L as the
unique LYZ optimizers is invoked as the published external input. -/
theorem all_p_counterexample_with_measured_weights
    (J L : JohnIndex → Set E)
    (hJ : ∀ p, paperIndex p → IsUniqueJohn body pd primalConeWeight p (J p))
    (hL : ∀ p, paperIndex p → IsUniqueJohn polar dd polarConeWeight p (L p)) :
    MahlerWitness.admissible body ∧ ¬ MahlerWitness.IsMinimizer body ∧
    ∀ p, paperIndex p → intrinsicVolume (J p) * intrinsicVolume (L p) =
      κ5 ^ 2 / (Real.sqrt 5) ^ (5:ℕ) :=
  all_p_counterexample primalProbability polarProbability J L hJ hL

end
end YangJohn.ActualConeWeights

#print axioms YangJohn.FacetCone.cone_eq_radial
#print axioms YangJohn.FacetCone.weight_total
#print axioms YangJohn.ActualConeWeights.primalProbability
#print axioms YangJohn.ActualConeWeights.polarProbability
#print axioms YangJohn.ActualConeWeights.all_p_counterexample_with_measured_weights
