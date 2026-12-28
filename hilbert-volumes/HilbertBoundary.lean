import HilbertConeSchur
import HilbertCubicRigidity

/-! The cubic implicit equation is valid on the entire real boundary,
and its positive-upper-block graph lies on that boundary. -/
namespace HilbertQ2
open Matrix Set Filter
open scoped Matrix Topology
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

private theorem cont_a : Continuous (a : Point ℝ → ℝ) := continuous_apply _
private theorem cont_b : Continuous (b : Point ℝ → ℝ) := continuous_apply _
private theorem cont_c : Continuous (c : Point ℝ → ℝ) := continuous_apply _
private theorem cont_q (i : Fin 4) : Continuous (fun x : Point ℝ => q x i) := continuous_apply _
private theorem cont_v (i : Fin 8) : Continuous (fun x : Point ℝ => v x i) := continuous_apply _
private theorem cont_w (i : Fin 8) : Continuous (fun x : Point ℝ => w x i) := continuous_apply _
attribute [local fun_prop] cont_a cont_b cont_c cont_q cont_v cont_w

theorem continuous_schurH : Continuous schurH := by unfold schurH sq dot; fun_prop
theorem continuous_schurF (m : Bool) : Continuous (schurF m) := by
  have hm : Continuous (fun x : Point ℝ => action m (q x)) :=
    (continuous_action m).comp (continuous_pi cont_q)
  have hr (i : Fin 8) : Continuous (fun x : Point ℝ => action m (q x) i) :=
    (continuous_apply i).comp hm
  have h (i j : Fin 8) : Continuous (fun x : Point ℝ => action m (q x) i j) :=
    (continuous_apply j).comp (hr i)
  unfold schurF triAction sq dot
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

theorem continuous_cubicD (m : Bool) : Continuous (cubicD m) := by
  change Continuous (fun x : Point ℝ => cubicD m x)
  simp_rw [cubic_schur]
  exact (continuous_schurH.mul cont_c).sub (continuous_schurF m)

theorem cone_open (m : Bool) : IsOpen (cone m) := by
  have ha : IsOpen {x : Point ℝ | 0 < a x} := isOpen_lt continuous_const cont_a
  have hh : IsOpen {x : Point ℝ | 0 < schurH x} :=
    isOpen_lt continuous_const continuous_schurH
  have hD : IsOpen {x : Point ℝ | 0 < cubicD m x} :=
    isOpen_lt continuous_const (continuous_cubicD m)
  convert ha.inter (hh.inter hD) using 1
  ext x
  exact cone_iff_cubic m x

private theorem axioms_closure_nonneg {m : Bool} {x : Point ℝ} (hx : x ∈ closure (cone m))
    {f : Point ℝ → ℝ} (hf : Continuous f) (hp : ∀ y ∈ cone m, 0 ≤ f y) :
    0 ≤ f x := by
  have hs : cone m ⊆ {y | 0 ≤ f y} := fun y hy => hp y hy
  exact closure_minimal hs (isClosed_le continuous_const hf) hx

theorem schurF_nonneg_of_schurH_zero (m : Bool) (x : Point ℝ)
    (ha : 0 ≤ a x) (hb : 0 ≤ b x) (hh : schurH x = 0) : 0 ≤ schurF m x := by
  rcases eq_or_lt_of_le ha with ha0 | hap
  · have ha := ha0.symm
    have hq : sq (q x) = 0 := by simpa [schurH, ha] using hh
    rw [sq_eq_zero_real] at hq
    simp [schurF,ha,hq,mul_nonneg hb (sq_nonneg_real (v x))]
  · have h := (schurF_square m x).resolve_right hap.ne'
    rw [hh, zero_mul, sub_zero] at h
    have h' : 0 ≤ a x * schurF m x := by
      rw [← h]
      exact mul_nonneg (sq_nonneg_real _) (sq_nonneg _)
    exact nonneg_of_mul_nonneg_right h' hap

theorem cubic_zero_boundary (m : Bool) (x : Point ℝ) (hx : x ∈ frontier (cone m)) :
    cubicD m x = 0 := by
  have hc : x ∈ closure (cone m) := hx.1
  have ho : x ∉ cone m := by
    simpa only [(cone_open m).interior_eq] using hx.2
  have hD : 0 ≤ cubicD m x := axioms_closure_nonneg hc (continuous_cubicD m)
    (fun y hy => ((cone_iff_cubic m y).1 hy).2.2.le)
  have ha : 0 ≤ a x := axioms_closure_nonneg hc cont_a
    (fun y hy => ((cone_iff_cubic m y).1 hy).1.le)
  have hb : 0 ≤ b x := axioms_closure_nonneg hc cont_b (fun y hy => by
    have hyA := ((cone_iff_cubic m y).1 hy).1
    have hyH := ((cone_iff_cubic m y).1 hy).2.1
    unfold schurH at hyH
    have hprod : 0 < a y * b y := lt_of_le_of_lt (sq_nonneg_real _) (sub_pos.mp hyH)
    exact (pos_of_mul_pos_right hprod hyA.le).le)
  have hh : 0 ≤ schurH x := axioms_closure_nonneg hc continuous_schurH
    (fun y hy => ((cone_iff_cubic m y).1 hy).2.1.le)
  apply le_antisymm _ hD
  rcases eq_or_lt_of_le hh with hzero | hpos
  · have hf := schurF_nonneg_of_schurH_zero m x ha hb hzero.symm
    simpa [cubic_schur,hzero.symm] using neg_nonpos.mpr hf
  · have hap : 0 < a x := by
      by_contra! hf
      have h0 : a x = 0 := le_antisymm hf ha
      unfold schurH at hpos
      rw [h0,zero_mul,zero_sub] at hpos
      exact (not_lt_of_ge (sq_nonneg_real _)) (neg_pos.mp hpos)
    exact le_of_not_gt (fun hd => ho ((cone_iff_cubic m x).2 ⟨hap,hpos,hd⟩))

theorem cubic_graph_boundary (m : Bool) (x : Point ℝ)
    (ha : 0 < a x) (hh : 0 < schurH x) (hd : cubicD m x = 0) :
    x ∈ frontier (cone m) := by
  have h1 : Tendsto (fun t : ℝ => x + t • split3) (𝓝[>] 0) (𝓝 x) := by
    have hcont : Continuous (fun t : ℝ => x + t • split3) := by fun_prop
    have ht := hcont.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)
    change Tendsto _ _ (𝓝 (x + (0:ℝ) • split3)) at ht
    simpa using ht
  have hevent : ∀ᶠ t in 𝓝[>] (0:ℝ), x + t • split3 ∈ cone m := by
    filter_upwards [@self_mem_nhdsWithin ℝ _ 0 (Ioi 0)] with t ht
    have ht' : 0 < t := ht
    rw [cone_iff_cubic]
    have hHa : schurH (x + t • split3) = schurH x := by simp [schurH,split3]
    have hFa : schurF m (x + t • split3) = schurF m x := by simp [schurF,split3]
    have hDa : cubicD m (x + t • split3) = cubicD m x + t * schurH x := by
      rw [cubic_schur m (x + t • split3), cubic_schur m x, hHa, hFa]
      simp [split3]
      ring
    exact ⟨by simpa [split3] using ha, by simpa [hHa] using hh,
      by rw [hDa,hd,zero_add]; exact mul_pos ht' hh⟩
  refine ⟨mem_closure_of_tendsto h1 hevent, ?_⟩
  rw [(cone_open m).interior_eq, cone_iff_cubic, hd]
  exact fun h => (lt_irrefl (0:ℝ)) h.2.2

noncomputable def cubicGraph (m : Bool) (x : Point ℝ) : Point ℝ :=
  mkPoint (a x) (b x) (schurF m x / schurH x) (q x) (v x) (w x)

theorem cubicGraph_boundary (m : Bool) (x : Point ℝ)
    (ha : 0 < a x) (hh : 0 < schurH x) :
    cubicGraph m x ∈ frontier (cone m) := by
  apply cubic_graph_boundary
  · simpa [cubicGraph] using ha
  · simpa [cubicGraph,schurH] using hh
  · rw [cubic_schur]
    unfold cubicGraph schurH schurF
    simp only [a_mk,b_mk,c_mk,q_mk,v_mk,w_mk]
    field_simp [show a x * b x - sq (q x) ≠ 0 from hh.ne']
    ring

theorem graph_polynomial_vanishing (g : Point ℝ ≃ₗ[ℝ] Point ℝ)
    (hg : g '' cone false = cone true) (x : Point ℝ)
    (ha : 0 < a x) (hh : 0 < schurH x) :
    cubicD true (g (cubicGraph false x)) = 0 := by
  apply cubic_zero_boundary
  have hhom : IsHomeomorph (g : Point ℝ → Point ℝ) :=
    g.toContinuousLinearEquiv.toHomeomorph.isHomeomorph
  rw [← hg, ← hhom.image_frontier]
  exact ⟨_, cubicGraph_boundary false x ha hh, rfl⟩

end HilbertQ2
#print axioms HilbertQ2.cubic_zero_boundary
#print axioms HilbertQ2.graph_polynomial_vanishing

