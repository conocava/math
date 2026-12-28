import HilbertSchurWeight
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice

/-! Radial projection does not change the ambient automorphism determinant
when the source and target both have trace 3 and the chosen lift sends the
source to the target. The tangent unit ball is transported by that
derivative, proven directly using shifted cone thresholds. -/
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace HilbertQ2
open MeasureTheory Set Matrix
open scoped BigOperators Matrix ENNReal
noncomputable section

abbrev V := Slice ℝ
abbrev X := Point ℝ
abbrev ProdBasisIdx := SliceBase ⊕ Fin 8

def vBasis : Module.Basis ProdBasisIdx ℝ V :=
  (Pi.basisFun ℝ SliceBase).prod (Pi.basisFun ℝ (Fin 8))

def tau : X →ₗ[ℝ] ℝ where
  toFun x := traceSlice x / 3
  map_add' x y := by simp [traceSlice,a,b,c]; ring
  map_smul' s x := by simp [traceSlice,a,b,c]; ring

def tang : V →ₗ[ℝ] X where
  toFun := makeTangential
  map_add' x y := by
    apply point_ext
    · rfl
    · rfl
    · change -(x.1 (Sum.inl 0)+y.1 (Sum.inl 0)+(x.1 (Sum.inl 1)+y.1 (Sum.inl 1))) = _
      change -(x.1 (Sum.inl 0)+y.1 (Sum.inl 0)+(x.1 (Sum.inl 1)+y.1 (Sum.inl 1))) =
        -(x.1 (Sum.inl 0)+x.1 (Sum.inl 1)) + -(y.1 (Sum.inl 0)+y.1 (Sum.inl 1))
      ring
    · rfl
    · rfl
    · rfl
  map_smul' s x := by
    apply point_ext
    · rfl
    · rfl
    · change -(s*x.1 (Sum.inl 0)+s*x.1 (Sum.inl 1)) =
        s * -(x.1 (Sum.inl 0)+x.1 (Sum.inl 1))
      ring
    · rfl
    · rfl
    · rfl

def readV : X →ₗ[ℝ] V where
  toFun := readTangential
  map_add' x y := by ext (i | (i | i)) <;> rfl
  map_smul' s x := by ext (i | (i | i)) <;> rfl

@[simp] theorem tau_o : tau o = 1 := by norm_num [tau,traceSlice,o]
@[simp] theorem tau_tang (z : V) : tau (tang z) = 0 := by
  change (z.1 (Sum.inl 0) + z.1 (Sum.inl 1) + -(z.1 (Sum.inl 0) + z.1 (Sum.inl 1)))/3 = 0
  ring
@[simp] theorem read_tang (z : V) : readV (tang z) = z := by
  rcases z with ⟨f,w⟩
  apply Prod.ext
  · funext i
    rcases i with i | i
    · fin_cases i <;> rfl
    · cases i <;> rfl
  · rfl

theorem tang_read_eq {x : X} (h : tau x = 0) : tang (readV x) = x := by
  apply point_ext
  · rfl
  · rfl
  · change -(a x + b x) = c x
    change (a x+b x+c x)/3 = 0 at h
    linarith
  · rfl
  · rfl
  · rfl

def splitAt (x : X) (hx : tau x = 1) : (ℝ × V) ≃ₗ[ℝ] X where
  toFun p := p.1 • x + tang p.2
  invFun y := (tau y, readV (y - tau y • x))
  left_inv p := by
    have h1 : tau (p.1 • x + tang p.2) = p.1 := by simp [hx]
    refine Prod.ext h1 ?_
    change readV ((p.1 • x + tang p.2) - (tau (p.1 • x + tang p.2)) • x) = p.2
    rw [h1, add_comm, add_sub_cancel_right, read_tang]
  right_inv y := by
    have h0 : tau (y - tau y • x) = 0 := by simp [hx]
    change tau y • x + tang (readV (y - tau y • x)) = y
    rw [tang_read_eq h0, add_comm, sub_add_cancel]
  map_add' p q := by
    simp [add_smul, map_add]
    abel
  map_smul' t p := by simp [smul_add, smul_smul]

theorem det_first_axis (G : (ℝ × V) →ₗ[ℝ] ℝ × V)
    (h : ∀ t : ℝ, G (t,0) = (t,0)) :
    LinearMap.det G =
      LinearMap.det ((LinearMap.snd ℝ ℝ V).comp (G.comp (LinearMap.inr ℝ ℝ V))) := by
  let b := Module.Basis.singleton Unit ℝ
  have H1 : (LinearMap.fst ℝ ℝ V).comp (G.comp (LinearMap.inl ℝ ℝ V)) = LinearMap.id := by
    apply LinearMap.ext
    intro t
    change (G (t,0)).1 = t
    rw [h]
  have H2 : (LinearMap.snd ℝ ℝ V).comp (G.comp (LinearMap.inl ℝ ℝ V)) = 0 := by
    apply LinearMap.ext
    intro t
    change (G (t,0)).2 = 0
    rw [h]
  rw [← LinearMap.det_toMatrix (b.prod vBasis), LinearMap.toMatrix_prod_eq_fromBlocks]
  simp only [← LinearMap.comp_assoc, H1, H2, LinearMap.toMatrix_id, map_zero,
    det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, LinearMap.det_toMatrix]

def subtractSlope (r : V) : (ℝ × V) →ₗ[ℝ] ℝ × V :=
  (LinearMap.fst ℝ ℝ V).prod (LinearMap.snd ℝ ℝ V - (LinearMap.fst ℝ ℝ V).smulRight r)

theorem det_subtractSlope (r : V) : LinearMap.det (subtractSlope r) = 1 := by
  let b := Module.Basis.singleton Unit ℝ
  rw [← LinearMap.det_toMatrix (b.prod vBasis), LinearMap.toMatrix_prod_eq_fromBlocks]
  have H1 : (LinearMap.fst ℝ ℝ V).comp ((subtractSlope r).comp (LinearMap.inl ℝ ℝ V)) = LinearMap.id := by
    apply LinearMap.ext
    intro t
    rfl
  have H2 : (LinearMap.fst ℝ ℝ V).comp ((subtractSlope r).comp (LinearMap.inr ℝ ℝ V)) = 0 := by
    apply LinearMap.ext
    intro t
    rfl
  have H3 : (LinearMap.snd ℝ ℝ V).comp ((subtractSlope r).comp (LinearMap.inr ℝ ℝ V)) = LinearMap.id := by
    apply LinearMap.ext
    intro t
    change t - (0 : ℝ) • r = t
    simp
  simp only [← LinearMap.comp_assoc, H1, H2, H3, LinearMap.toMatrix_id, map_zero,
    det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

def splitLift (g : X →ₗ[ℝ] X) : (ℝ × V) →ₗ[ℝ] ℝ × V :=
  (splitAt o tau_o).symm.toLinearMap.comp (g.comp (splitAt o tau_o).toLinearMap)

theorem det_splitLift (g : X →ₗ[ℝ] X) :
    LinearMap.det (splitLift g) = LinearMap.det g := by
  exact LinearMap.det_conj g (splitAt o tau_o).symm

def adjustedLift (g : X →ₗ[ℝ] X) (x : X) : (ℝ × V) →ₗ[ℝ] ℝ × V :=
  (subtractSlope (readV (x-o))).comp (splitLift g)

def tauSlope (g : X →ₗ[ℝ] X) (z : V) : ℝ := tau (g (tang z))

def projectiveDerivative (g : X →ₗ[ℝ] X) (x : X) : V →ₗ[ℝ] V :=
  (LinearMap.snd ℝ ℝ V).comp ((adjustedLift g x).comp (LinearMap.inr ℝ ℝ V))

theorem adjustedLift_first (g : X →ₗ[ℝ] X) (x : X) (hx : tau x = 1) (hg : g o = x)
    (t : ℝ) : adjustedLift g x (t,0) = (t,0) := by
  have ht : tau (g (t • o)) = t := by simp [hg,hx]
  have hR : readV (g (t • o) - t • o) = t • readV (x-o) := by
    rw [map_smul, hg, ← smul_sub, map_smul]
  change (tau (g (t • o + tang 0)), readV (g (t • o + tang 0) - tau (g (t • o + tang 0)) • o)
    - tau (g (t • o + tang 0)) • readV (x-o)) = _
  rw [map_zero, add_zero, ht, hR, sub_self]

theorem tang_projectiveDerivative (g : X →ₗ[ℝ] X) (x : X) (hx : tau x = 1) (z : V) :
    tang (projectiveDerivative g x z) = g (tang z) - tauSlope g z • x := by
  have h0 : tau (g (tang z) - tauSlope g z • x) = 0 := by simp [tauSlope,hx]
  have H : projectiveDerivative g x z = readV (g (tang z)-tauSlope g z • x) := by
    change readV (g ((0:ℝ) • o + tang z)- tau (g ((0:ℝ) • o + tang z)) • o) -
      tau (g ((0:ℝ) • o + tang z)) • readV (x-o) = _
    simp [tauSlope, smul_sub]
  rw [H, tang_read_eq h0]

/-- The projectivization has the same determinant on the trace chart as the
lift on the ambient space, when the lift is normalized to hit the target. -/
theorem derivative_det (g : X →ₗ[ℝ] X) (x : X) (hx : tau x = 1) (hg : g o = x) :
    LinearMap.det (projectiveDerivative g x) = LinearMap.det g := by
  change LinearMap.det ((LinearMap.snd ℝ ℝ V).comp ((adjustedLift g x).comp (LinearMap.inr ℝ ℝ V))) = _
  rw [← det_first_axis _ (adjustedLift_first g x hx hg)]
  change LinearMap.det ((subtractSlope _).comp (splitLift g)) = _
  rw [LinearMap.det_comp, det_subtractSlope, one_mul, det_splitLift]

def gaugeSet (m : Bool) (x y : X) : Set ℝ := {t : ℝ | t • x - y ∈ cone m}

theorem gaugeSet_shift (m : Bool) (g : X →ₗ[ℝ] X)
    (hcone : ∀ y, g y ∈ cone m ↔ y ∈ cone m)
    (x : X) (hg : g o = x) (y : X) (t : ℝ) :
    gaugeSet m x (g y - t • x) = (fun r : ℝ => r-t) '' gaugeSet m o y := by
  ext r
  have H : r • x - (g y - t • x) = g ((r+t) • o-y) := by
    rw [map_sub, map_smul, hg, add_smul]
    abel
  change r • x - (g y-t • x) ∈ cone m ↔ _
  rw [H,hcone]
  constructor
  · intro h
    exact ⟨r+t,h,add_sub_cancel_right r t⟩
  · rintro ⟨s,hs,he⟩
    have hEq : r+t = s := by linarith
    change s • o-y ∈ cone m at hs
    simpa only [hEq] using hs

theorem directionalGauge_shift (m : Bool) (g : X →ₗ[ℝ] X)
    (hcone : ∀ y, g y ∈ cone m ↔ y ∈ cone m)
    (x : X) (hg : g o = x) (y : X) (t : ℝ)
    (hne : (gaugeSet m o y).Nonempty) (hbdd : BddBelow (gaugeSet m o y)) :
    directionalGauge m x (g y - t • x) = directionalGauge m o y - t := by
  change sInf (gaugeSet m x (g y-t • x)) = sInf (gaugeSet m o y)-t
  rw [gaugeSet_shift m g hcone x hg y t]
  exact ((OrderIso.addRight (-t)).map_csInf' hne hbdd).symm

theorem tangentGauge_transport (m : Bool) (g : X →ₗ[ℝ] X)
    (hcone : ∀ y, g y ∈ cone m ↔ y ∈ cone m)
    (x : X) (hx : tau x = 1) (hg : g o = x)
    (hproper : ∀ y : X, (gaugeSet m o y).Nonempty ∧ BddBelow (gaugeSet m o y))
    (z : V) :
    hilbertTangentNorm m x (tang (projectiveDerivative g x z)) =
      hilbertTangentNorm m o (tang z) := by
  rw [tang_projectiveDerivative g x hx]
  unfold hilbertTangentNorm
  let l := tauSlope g z
  have h1 := directionalGauge_shift m g hcone x hg (tang z) l
    (hproper _).1 (hproper _).2
  have h2 := directionalGauge_shift m g hcone x hg (-tang z) (-l)
    (hproper _).1 (hproper _).2
  change (directionalGauge m x (g (tang z)-l • x) +
    directionalGauge m x (-(g (tang z)-l • x)))/2 = _
  rw [h1, show -(g (tang z)-l • x) = g (-tang z) - (-l) • x by simp [sub_eq_add_neg, add_comm], h2]
  ring

def indicatrixAt (m : Bool) (x : X) : Set V :=
  {z | hilbertTangentNorm m x (tang z) < 1}

theorem indicatrix_image_of_aut (m : Bool) (g : X ≃ₗ[ℝ] X)
    (hcone : ∀ y, g y ∈ cone m ↔ y ∈ cone m)
    (x : X) (hx : tau x = 1) (hg : g o = x)
    (hproper : ∀ y : X, (gaugeSet m o y).Nonempty ∧ BddBelow (gaugeSet m o y)) :
    (projectiveDerivative g.toLinearMap x) '' centerIndicatrix m = indicatrixAt m x := by
  have hdet : LinearMap.det (projectiveDerivative g.toLinearMap x) ≠ 0 := by
    rw [derivative_det _ x hx hg, ← LinearEquiv.coe_det]
    exact Units.ne_zero _
  let e := (projectiveDerivative g.toLinearMap x).equivOfDetNeZero hdet
  ext y
  obtain ⟨z,rfl⟩ := e.surjective y
  change (e z ∈ e '' centerIndicatrix m) ↔ _
  constructor
  · rintro ⟨u,hu,he⟩
    have h := e.injective he
    subst u
    change hilbertTangentNorm m x (tang (projectiveDerivative g.toLinearMap x z)) < 1
    rw [tangentGauge_transport m g.toLinearMap hcone x hx hg hproper]
    exact hu
  · intro hy
    change hilbertTangentNorm m x (tang (projectiveDerivative g.toLinearMap x z)) < 1 at hy
    rw [tangentGauge_transport m g.toLinearMap hcone x hx hg hproper] at hy
    exact ⟨z,hy,rfl⟩

theorem indicatrix_volume_of_aut (m : Bool) (g : X ≃ₗ[ℝ] X)
    (hcone : ∀ y, g y ∈ cone m ↔ y ∈ cone m)
    (x : X) (hx : tau x = 1) (hg : g o = x)
    (hproper : ∀ y : X, (gaugeSet m o y).Nonempty ∧ BddBelow (gaugeSet m o y)) :
    volume (indicatrixAt m x) = ENNReal.ofReal |LinearMap.det g.toLinearMap| * volume (centerIndicatrix m) := by
  let : (volume : Measure V).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [← indicatrix_image_of_aut m g hcone x hx hg hproper, Measure.addHaar_image_linearMap,
    derivative_det _ x hx hg]


theorem tau_affineChart (z : V) : tau (affineChart z) = 1 := by
  change tau (o + tang z) = 1
  rw [map_add, tau_o, tau_tang, add_zero]

open scoped Classical in
def busemannDensity (k : ℝ≥0∞) (m : Bool) (z : V) : ℝ≥0∞ :=
  if affineChart z ∈ cone m then k / volume (indicatrixAt m (affineChart z)) else 0

def busemannProfile (k : ℝ≥0∞) (m : Bool) (r : ℝ) : ℝ≥0∞ :=
  (volume.withDensity (busemannDensity k m)) (centeredBall m r)

/-- A concrete cone-automorphism bridge is all that is needed to identify
the *actual off-center* indicatrix volumes: at corresponding points, it
suffices to exhibit normalized linear lifts with equal absolute determinants. -/
def MatchedAutomorphisms : Prop :=
  ∀ x ∈ cone false, tau x = 1 →
    ∃ gA gB : X ≃ₗ[ℝ] X, gA o = x ∧ gB o = transport x ∧
    (∀ y, gA y ∈ cone false ↔ y ∈ cone false) ∧
    (∀ y, gB y ∈ cone true ↔ y ∈ cone true) ∧
    |LinearMap.det gA.toLinearMap| = |LinearMap.det gB.toLinearMap|

theorem actual_busemannProfile_of_matchedAutomorphisms
    (hproper : ∀ m : Bool, ∀ y : X, (gaugeSet m o y).Nonempty ∧ BddBelow (gaugeSet m o y))
    (hmatched : MatchedAutomorphisms) (k : ℝ≥0∞) (r : ℝ) :
    busemannProfile k true r = busemannProfile k false r := by
  apply centeredBall_weighted_of_match
  funext z
  let x := affineChart z
  have ht : tau x = 1 := tau_affineChart z
  have ht' : tau (transport x) = 1 := by
    change traceSlice (transport x) / 3 = 1
    rw [trace_transport]
    exact ht
  have H : affineChart (orbitEquiv z) ∈ cone true ↔ x ∈ cone false := by
    rw [chart_orbit, in_cone_transport]
  unfold busemannDensity
  rw [Function.comp_apply]
  by_cases h : x ∈ cone false
  · rw [ite_eq_left h, ite_eq_left (H.mpr h)]
    obtain ⟨gA,gB,hA,hB,hconeA,hconeB,hdet⟩ := hmatched x h ht
    rw [chart_orbit, indicatrix_volume_of_aut false gA hconeA _ ht hA (hproper false),
      indicatrix_volume_of_aut true gB hconeB _ ht' hB (hproper true), hdet, centerIndicatrix_vol]
  · rw [ite_eq_right h, ite_eq_right (fun e => h (H.mp e))]

#print axioms actual_busemannProfile_of_matchedAutomorphisms

#print axioms derivative_det
#print axioms indicatrix_volume_of_aut
end
end HilbertQ2
