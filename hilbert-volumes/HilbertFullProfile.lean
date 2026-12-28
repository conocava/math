import HilbertShears
import HilbertConeSchur

/-! Nonempty, bounded-below Funk threshold sets at the marked point. This
part uses the strict Schur characterization, known independently for the
two pencils, and avoids a spectral/numerical estimate. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace HilbertQ2
open Matrix Set
open scoped BigOperators Matrix ENNReal
noncomputable section

theorem sq_sub_bound {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    sq (u-v) ≤ 2 * (sq u + sq v) := by
  calc
    sq (u-v) ≤ ∑ i, 2 * (u i*u i + v i*v i) := by
      apply Finset.sum_le_sum
      intro i _
      change (u i-v i)*(u i-v i) ≤ _
      nlinarith [sq_nonneg (u i+v i)]
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]; rfl

theorem sq_action_real (m : Bool) (u : U ℝ) (z : Spin ℝ) :
    sq (action m u *ᵥ z) = sq u * sq z := by
  change (action m u *ᵥ z) ⬝ᵥ (action m u *ᵥ z) = sq u * (z ⬝ᵥ z)
  rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, action_gram,
    Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul]
  rfl

theorem bddBelow_gaugeSet_at_center (hc : SchurCriterion) (m : Bool) (y : X) :
    BddBelow (gaugeSet m o y) := by
  refine ⟨a y, fun t ht => ?_⟩
  have ha := ((hc m (t • o-y)).mp ht).1
  change 0 < t * 1-a y at ha
  rw [mul_one] at ha
  exact (sub_pos.mp ha).le

theorem nonempty_gaugeSet_at_center (hc : SchurCriterion) (m : Bool) (y : X) :
    (gaugeSet m o y).Nonempty := by
  let U2 := sq (q y)
  let V2 := sq (v y)
  let W2 := sq (w y)
  let T : ℝ := |a y| + |b y| + |c y| + U2 + V2 + 2*(W2+U2*V2) + 2
  have hU : 0 ≤ U2 := sq_nonneg_real _
  have hV : 0 ≤ V2 := sq_nonneg_real _
  have hW : 0 ≤ W2 := sq_nonneg_real _
  have hUV := mul_nonneg hU hV
  let z : X := T • o-y
  have ha : a z = T - a y := by change T*1-a y=_; ring
  have hb : b z = T - b y := by change T*1-b y=_; ring
  have hcc : c z = T - c y := by change T*1-c y=_; ring
  have hU' : sq (q z) = U2 := by
    change sq (T • (0 : U ℝ)-q y) = _
    simp [sq_neg_real,U2]
  have hV' : sq (v z) = V2 := by
    change sq (T • (0 : Spin ℝ)-v y) = _
    simp [sq_neg_real,V2]
  have hW' : sq (w z) = W2 := by
    change sq (T • (0 : Spin ℝ)-w y) = _
    simp [sq_neg_real,W2]
  have a1 : 1 ≤ a z := by
    rw [ha]
    unfold T
    linarith [le_abs_self (a y), abs_nonneg (b y), abs_nonneg (c y)]
  have b1 : U2+1 ≤ b z := by
    rw [hb]
    unfold T
    linarith [le_abs_self (b y), abs_nonneg (a y), abs_nonneg (c y)]
  have c1 : V2+2*(W2+U2*V2)+1 ≤ c z := by
    rw [hcc]
    unfold T
    linarith [le_abs_self (c y), abs_nonneg (a y), abs_nonneg (b y)]
  have a0 : 0 < a z := by linarith
  have b2 : 1 ≤ secondSchur z := by
    have h := div_le_self hU a1
    rw [secondSchur,hU']
    linarith
  have b0 : 0 < secondSchur z := by linarith
  have inv1 : (a z)⁻¹ ≤ 1 := by
    have h := one_div_le_one_div_of_le (show (0:ℝ)<1 by norm_num) a1
    simpa only [one_div, inv_one] using h
  have inv0 : 0 ≤ (a z)⁻¹ := inv_nonneg.mpr a0.le
  have hinvSq : (a z)⁻¹ * (a z)⁻¹ ≤ 1 := by
    calc
      _ ≤ (a z)⁻¹ * 1 := mul_le_mul_of_nonneg_left inv1 inv0
      _ ≤ 1 := by simpa using inv1
  have hinner : sq ((a z)⁻¹ • (action m (q z) *ᵥ v z)) ≤ U2*V2 := by
    rw [sq_smul_real,sq_action_real,hU',hV']
    exact (mul_le_mul_of_nonneg_right hinvSq hUV).trans_eq (one_mul _)
  have hres : sq (shearResidual m z) ≤ 2*(W2+U2*V2) := by
    have h := sq_sub_bound (w z) ((a z)⁻¹ • (action m (q z) *ᵥ v z))
    change sq (shearResidual m z) ≤ _ at h
    linarith [h, hinner, hW']
  have hk := div_le_self (sq_nonneg_real (shearResidual m z)) b2
  refine ⟨T,(hc _ _).mpr ⟨a0,b0,?_⟩⟩
  rw [thirdSchur,hV']
  linarith [hk, div_le_self hV a1, hres, c1]

theorem proper_gauge_at_center (hc : SchurCriterion) (m : Bool) (y : X) :
    (gaugeSet m o y).Nonempty ∧ BddBelow (gaugeSet m o y) :=
  ⟨nonempty_gaugeSet_at_center hc m y, bddBelow_gaugeSet_at_center hc m y⟩

/-- With the concrete strict Schur criterion, all off-center tangent Haar
volumes and hence Busemann integrals agree. The sole argument is the earlier
matrix-positive-definite characterization of these two cone pencils. -/
theorem busemann_profile_of_schur (hc : SchurCriterion) (k : ℝ≥0∞) (r : ℝ) :
    busemannProfile k true r = busemannProfile k false r :=
  actual_busemannProfile_of_matchedAutomorphisms (proper_gauge_at_center hc)
    (matchedAutomorphisms_of_schur hc) k r


/-- The actual Busemann measures, using the reciprocals of the actual tangent
Haar volumes, agree on the entire radial ball profiles of the two explicit
positive-definite pencils. No analytic or algebraic premise remains. -/
theorem identical_busemann_profiles (k : ℝ≥0∞) (r : ℝ) :
    busemannProfile k true r = busemannProfile k false r :=
  busemann_profile_of_schur cone_iff_schur k r

/-- Normalized linear cone automorphisms exhibit homogeneity of either
trace-three slice. Their projectivizations act transitively. -/
theorem homogeneous_cone_at_base (m : Bool) (x : X) (hx : x ∈ cone m) :
    ∃ g : X ≃ₗ[ℝ] X, g o = x ∧ ∀ y, g y ∈ cone m ↔ y ∈ cone m := by
  obtain ⟨ha,hq,hz⟩ := (cone_iff_schur m x).mp hx
  exact ⟨fromCenter m x ha hq hz,fromCenter_o m x ha hq hz,
    fromCenter_preserves cone_iff_schur m x ha hq hz⟩

#print axioms identical_busemann_profiles
#print axioms homogeneous_cone_at_base
#print axioms proper_gauge_at_center
#print axioms busemann_profile_of_schur
end
end HilbertQ2
