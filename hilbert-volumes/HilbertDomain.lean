import HilbertProjective
import HilbertBoundary

/-! The trace-three sets really are nonempty bounded open convex domains in
a 22-dimensional affine chart. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace HilbertQ2
open Set Matrix MeasureTheory
open scoped BigOperators Matrix ENNReal
noncomputable section

def chartDomain (m : Bool) : Set V := affineChart ⁻¹' cone m

theorem chart_dimension : Module.finrank ℝ V = 22 := by
  norm_num [V,Slice,SliceBase,Spin,Module.finrank_prod,Module.finrank_pi,Fintype.card_sum]

theorem convex_chartDomain (m : Bool) : Convex ℝ (chartDomain m) := by
  intro x hx y hy r s hr hs hsum
  change affineChart (r • x+s • y) ∈ cone m
  have h := convex_cone m hx hy hr hs hsum
  have H : affineChart (r • x+s • y) = r • affineChart x+s • affineChart y := by
    change o + tang (r • x+s • y) = r • (o+tang x)+s • (o+tang y)
    simp only [map_add,map_smul,smul_add]
    have he : r • (o : X) + s • o = o := by rw [← add_smul,hsum,one_smul]
    nth_rw 1 [←he]
    abel
  rw [H]
  exact h

theorem open_chartDomain (m : Bool) : IsOpen (chartDomain m) :=
  (cone_open m).preimage (continuous_const.add tang.continuous_of_finiteDimensional)

theorem center_cone (m : Bool) : (o : X) ∈ cone m := by
  apply (cone_iff_schur m o).mpr
  simp [o, secondSchur, thirdSchur, shearResidual, sq,dot]

theorem center_chartDomain (m : Bool) : (0 : V) ∈ chartDomain m := by
  change o + tang 0 ∈ cone m
  rw [map_zero,add_zero]
  exact center_cone m

theorem trace_pos_cone (m : Bool) (x : X) (hx : x∈cone m) : 0 < traceSlice x := by
  obtain ⟨ha,hq,hz⟩ := (cone_iff_schur m x).mp hx
  have h1 := div_nonneg (sq_nonneg_real (q x)) ha.le
  have h2 := div_nonneg (sq_nonneg_real (v x)) ha.le
  have h3 := div_nonneg (sq_nonneg_real (shearResidual m x)) hq.le
  unfold thirdSchur at hz
  unfold secondSchur at hq
  unfold traceSlice
  linarith

theorem cone_coordinate_bounds (m : Bool) (x : X) (hx : x∈cone m) (ht : traceSlice x=3) :
    (0 < a x ∧ a x ≤ 3) ∧ (0 < b x ∧ b x ≤ 3) ∧ (0 < c x ∧ c x ≤ 3) ∧
    sq (q x) ≤ 9 ∧ sq (v x) ≤ 9 ∧ sq (w x) ≤ 36 := by
  obtain ⟨ha,hq,hz⟩ := (cone_iff_schur m x).mp hx
  have hp : secondSchur x ≤ b x := sub_le_self _ (div_nonneg (sq_nonneg_real _) ha.le)
  have hb := hq.trans_le hp
  have hv := div_nonneg (sq_nonneg_real (v x)) ha.le
  have hw := div_nonneg (sq_nonneg_real (shearResidual m x)) hq.le
  have hc : 0 < c x := by
    unfold thirdSchur at hz
    linarith
  change a x+b x+c x=3 at ht
  have ha3 : a x ≤ 3 := by linarith
  have hb3 : b x ≤ 3 := by linarith
  have hc3 : c x ≤ 3 := by linarith
  have hu1 : sq (q x) ≤ a x * b x := by
    rw [mul_comm]
    apply (div_le_iff₀ ha).mp
    unfold secondSchur at hq
    linarith
  have hv1 : sq (v x) ≤ a x * c x := by
    rw [mul_comm]
    apply (div_le_iff₀ ha).mp
    unfold thirdSchur at hz
    linarith
  have hwr : sq (shearResidual m x) ≤ 9 := by
    have h : sq (shearResidual m x) ≤ c x * secondSchur x := by
      apply (div_le_iff₀ hq).mp
      unfold thirdSchur at hz
      linarith
    exact h.trans (by nlinarith [mul_le_mul hc3 (hp.trans hb3) hq.le (show (0:ℝ)≤3 by norm_num)])
  have hsm : sq ((a x)⁻¹ • (action m (q x) *ᵥ v x)) ≤ 9 := by
    rw [sq_smul_real,sq_action_real]
    have h := mul_le_mul hu1 hv1 (sq_nonneg_real _) (mul_nonneg ha.le hb.le)
    have hh := mul_le_mul_of_nonneg_left h (mul_nonneg (inv_nonneg.mpr ha.le) (inv_nonneg.mpr ha.le))
    have hh' : (a x)⁻¹ * (a x)⁻¹ * (a x * b x * (a x * c x)) = b x*c x := by
      field_simp
      <;> ring
    rw [hh'] at hh
    exact hh.trans (by nlinarith [mul_le_mul hb3 hc3 hc.le (show (0:ℝ)≤3 by norm_num)])
  have hsum : sq (w x) ≤ 2*(sq (shearResidual m x) + sq ((a x)⁻¹ • (action m (q x) *ᵥ v x))) := by
    have h := sq_sub_bound (shearResidual m x) (-(a x)⁻¹ • (action m (q x) *ᵥ v x))
    have he : shearResidual m x - (-(a x)⁻¹) • (action m (q x) *ᵥ v x) = w x := by
      simp [shearResidual,neg_smul]
    rwa [he, neg_smul, sq_neg_real] at h
  refine ⟨⟨ha,ha3⟩,⟨hb,hb3⟩,⟨hc,hc3⟩,hu1.trans ?_,hv1.trans ?_, by linarith⟩
  · nlinarith [mul_le_mul ha3 hb3 hb.le (show (0:ℝ)≤3 by norm_num)]
  · nlinarith [mul_le_mul ha3 hc3 hc.le (show (0:ℝ)≤3 by norm_num)]

theorem abs_component_le {ι : Type*} [Fintype ι] (x : ι→ℝ) (i : ι)
    (r : ℝ) (hr : 0 ≤ r) (hx : sq x ≤ r*r) : |x i| ≤ r := by
  classical
  have hi : x i*x i ≤ sq x := Finset.single_le_sum
    (f := fun j => x j*x j) (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  apply (sq_le_sq₀ (abs_nonneg _) hr).mp
  rw [sq_abs, pow_two, pow_two]
  exact hi.trans hx

theorem chartDomain_bounded (m : Bool) : Bornology.IsBounded (chartDomain m) := by
  have sub : chartDomain m ⊆
      Set.Icc ((-6 : SliceBase → ℝ),(-6 : Spin ℝ)) ((6 : SliceBase → ℝ),(6 : Spin ℝ)) := by
    intro z hz
    let x := affineChart z
    have hx : x∈cone m := hz
    have htrace : traceSlice x = 3 := by
      have h := tau_affineChart z
      change traceSlice x/3=1 at h
      linarith
    obtain ⟨ha,hb,_,hU,hV,hW⟩ := cone_coordinate_bounds m x hx htrace
    have bounds (i : SliceBase) : |z.1 i| ≤ 6 := by
      rcases i with i|(i|i)
      · fin_cases i
        · change |z.1 (Sum.inl (0:Fin 2))| ≤ 6
          have he : a x = 1 + z.1 (Sum.inl 0) := rfl
          rw [he] at ha
          exact abs_le.mpr ⟨by linarith [ha.1],by linarith [ha.2]⟩
        · change |z.1 (Sum.inl (1:Fin 2))| ≤ 6
          have he : b x = 1 + z.1 (Sum.inl 1) := rfl
          rw [he] at hb
          exact abs_le.mpr ⟨by linarith [hb.1],by linarith [hb.2]⟩
      · have h : |q x i| ≤ 6 := abs_component_le _ _ _ (by norm_num) (by nlinarith)
        simpa [x,affineChart,q,o,mkPoint,makeTangential] using h
      · have h : |v x i| ≤ 6 := abs_component_le _ _ _ (by norm_num) (by nlinarith)
        simpa [x,affineChart,v,o,mkPoint,makeTangential] using h
    have boundsW (i : Fin 8) : |z.2 i| ≤ 6 := by
      have h : |w x i| ≤ 6 := abs_component_le _ _ _ (by norm_num) (by nlinarith)
      simpa [x,affineChart,w,o,mkPoint,makeTangential] using h
    refine ⟨⟨fun i => ?_, fun i => ?_⟩,⟨fun i => ?_, fun i => ?_⟩⟩
    · exact ((abs_le).mp (bounds i)).1
    · exact ((abs_le).mp (boundsW i)).1
    · exact ((abs_le).mp (bounds i)).2
    · exact ((abs_le).mp (boundsW i)).2
  exact (Metric.isBounded_Icc _ _).subset sub

#print axioms chart_dimension
#print axioms open_chartDomain
#print axioms chartDomain_bounded
#print axioms convex_chartDomain
end
end HilbertQ2
