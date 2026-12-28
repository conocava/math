import HilbertDomain
import Mathlib.Topology.Order.IntermediateValue

/-! The cone-order logarithm and the symmetrized threshold norm used in the
measure proof equal the classical chord cross ratio and the reciprocal-
boundary Hilbert Finsler norm in these explicit positive sections. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace HilbertQ2
open Set Matrix
open scoped BigOperators Matrix
noncomputable section

def ray (m : Bool) (x v : X) : Set ℝ :=
  {t | x + t • v ∈ cone m}

theorem ray_open (m : Bool) (x v : X) : IsOpen (ray m x v) :=
  (cone_open m).preimage (by fun_prop)

theorem ray_convex (m : Bool) (x v : X) : Convex ℝ (ray m x v) := by
  intro r hr s hs p q hp hq hpq
  have H := convex_cone m hr hs hp hq hpq
  have he : x + (p • r + q • s) • v = p • (x + r • v) + q • (x + s • v) := by
    simp only [smul_eq_mul, smul_add, add_smul, smul_smul]
    have h : p • x + q • x = x := by rw [← add_smul,hpq,one_smul]
    nth_rw 1 [← h]
    abel
  change x + (p • r + q • s) • v ∈ cone m
  rw [he]
  exact H

theorem coord_abs_bound (m : Bool) (x : X) (hx : x ∈ cone m) (ht : tau x = 1) (i : Axis) :
    |x i| ≤ 6 := by
  have H : traceSlice x = 3 := by change traceSlice x / 3 = 1 at ht; linarith
  obtain ⟨ha,hb,hc,hu,hv,hw⟩ := cone_coordinate_bounds m x hx H
  rcases i with i | i
  · fin_cases i
    · change |a x| ≤ 6
      rw [abs_of_pos ha.1]
      linarith [ha.2]
    · change |b x| ≤ 6
      rw [abs_of_pos hb.1]
      linarith [hb.2]
    · change |c x| ≤ 6
      rw [abs_of_pos hc.1]
      linarith [hc.2]
  · rcases i with i | (i | i)
    · exact abs_component_le (q x) i 6 (by norm_num) (by linarith)
    · exact abs_component_le (v x) i 6 (by norm_num) (by linarith)
    · exact abs_component_le (w x) i 6 (by norm_num) (by linarith)

theorem ray_bounded_both (m : Bool) (x v : X) (hx : tau x = 1) (hv : tau v = 0) (hn : v ≠ 0) :
    BddBelow (ray m x v) ∧ BddAbove (ray m x v) := by
  have hi : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  obtain ⟨i,hi⟩ := hi
  let C := (6 + |x i|) / |v i|
  have hB : ∀ t ∈ ray m x v, |t| ≤ C := by
    intro t ht
    have hτ : tau (x + t • v) = 1 := by simp [hx,hv]
    have hh := coord_abs_bound m (x+t • v) ht hτ i
    change |x i+t*v i| ≤ 6 at hh
    have h2 : |t*v i| ≤ 6+|x i| := by
      calc
        |t*v i| = |(x i+t*v i)-x i| := by congr 1; ring
        _ ≤ |x i+t*v i| + |x i| := by
          simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (x i+t*v i) 0 (x i)
        _ ≤ 6+|x i| := add_le_add hh le_rfl
    apply (le_div_iff₀ (abs_pos.mpr hi)).mpr
    rwa [←abs_mul]
  exact ⟨⟨-C, fun t ht => ((abs_le).mp (hB t ht)).1⟩,⟨C,fun t ht => ((abs_le).mp (hB t ht)).2⟩⟩

theorem strict_endpoints_of_open {s : Set ℝ} (ho : IsOpen s) (hl : BddBelow s) (hr : BddAbove s)
    (x : ℝ) (hx : x∈s) : sInf s < x ∧ x < sSup s := by
  obtain ⟨a,b,⟨hax,hxb⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hx)
  obtain ⟨y,hy,hxy⟩ := exists_between hax
  obtain ⟨z,hxz,hz⟩ := exists_between hxb
  exact ⟨(csInf_le hl (hsub ⟨hy,hxy.trans hxb⟩)).trans_lt hxy,
    hxz.trans_le (le_csSup hr (hsub ⟨hax.trans hxz,hz⟩))⟩

theorem ray_eq_Ioo (m : Bool) (x v : X) (hx : x∈positiveSection m) (hv : tau v=0) (hn : v ≠ 0) :
    ray m x v = Set.Ioo (sInf (ray m x v)) (sSup (ray m x v)) := by
  have HH := ray_bounded_both m x v hx.2 hv hn
  have h0 : (0 : ℝ) ∈ ray m x v := by simpa [ray] using hx.1
  have hc : IsConnected (ray m x v) :=
    ⟨⟨0,h0⟩,(ray_convex m x v).isPreconnected⟩
  exact Set.Subset.antisymm (fun t ht => strict_endpoints_of_open (ray_open m x v) HH.1 HH.2 t ht)
    (hc.Ioo_csInf_csSup_subset HH.1 HH.2)

theorem threshold_unit_trace (m : Bool) (x y : X) (hx : tau x = 1) (hy : tau y=1)
    {t : ℝ} (h : t∈gaugeSet m x y) : 1 < t := by
  have hg := tau_pos_cone m _ h
  rw [map_sub, map_smul, hx,hy,smul_eq_mul,mul_one,sub_pos] at hg
  exact hg

theorem centered_negative_threshold (m : Bool) (x y : X) (hx : tau x=1) (hy : tau y=1)
    (l r : ℝ) (hl : l < 0) (hr : 1 < r) (hc : ray m x (y-x) = Ioo l r) :
    gaugeSet m x y = Ioi (1-l⁻¹) := by
  ext t
  have hthreshold : 1 < 1-l⁻¹ := by linarith [inv_lt_zero.mpr hl]
  by_cases ht : 1 < t
  · have hT : 0 < t-1 := sub_pos.mpr ht
    have he : (t-1) • (x + (-(t-1)⁻¹) • (y-x)) = t • x-y := by
      rw [smul_add,smul_smul,mul_neg,mul_inv_cancel₀ hT.ne', neg_one_smul,sub_smul,one_smul]
      abel
    have htH : (t ∈ gaugeSet m x y) ↔ (-(t-1)⁻¹) ∈ ray m x (y-x) := by
      change t • x-y∈cone m ↔ _
      rw [←he, cone_smul_pos m _ hT]
      rfl
    rw [htH,hc]
    have hR : -(t-1)⁻¹ < r := (neg_lt_zero.mpr (inv_pos.mpr hT)).trans (by linarith)
    change (l < -(t-1)⁻¹ ∧ -(t-1)⁻¹ < r) ↔ 1-l⁻¹ < t
    rw [and_iff_left hR]
    have H : l < -(t-1)⁻¹ ↔ (t-1)⁻¹ < -l := by
      constructor <;> intro h <;> linarith
    rw [H,inv_lt_iff_one_lt_mul₀ hT, mul_comm, ← inv_lt_iff_one_lt_mul₀ (neg_pos.mpr hl), inv_neg]
    constructor <;> intro h <;> linarith
  · constructor
    · intro h
      exact (ht (threshold_unit_trace m x y hx hy h)).elim
    · intro h
      exact (ht (hthreshold.trans h)).elim

theorem centered_positive_threshold (m : Bool) (x y : X) (hx : tau x=1) (hy : tau y=1)
    (l r : ℝ) (hl : l < 0) (hr : 1 < r) (hc : ray m x (y-x) = Ioo l r) :
    gaugeSet m y x = Ioi (r/(r-1)) := by
  ext t
  have hthreshold : 1 < r/(r-1) := (lt_div_iff₀ (sub_pos.mpr hr)).mpr (by linarith)
  by_cases ht : 1 < t
  · have hT : 0 < t-1 := sub_pos.mpr ht
    have he : (t-1) • (x + (t/(t-1)) • (y-x)) = t • y-x := by
      have hMul : (t-1)*(t/(t-1)) = t := by field_simp
      rw [smul_add,smul_smul,hMul,sub_smul,one_smul,smul_sub]
      abel
    have htH : (t ∈ gaugeSet m y x) ↔ t/(t-1) ∈ ray m x (y-x) := by
      change t • y-x∈cone m ↔ _
      rw [←he, cone_smul_pos m _ hT]
      rfl
    rw [htH,hc]
    have hL : l < t/(t-1) := hl.trans (div_pos (by linarith) hT)
    change (l < t/(t-1) ∧ t/(t-1) < r) ↔ r/(r-1) < t
    rw [and_iff_right hL, div_lt_iff₀ hT, div_lt_iff₀ (sub_pos.mpr hr)]
    constructor <;> intro h <;> nlinarith
  · constructor
    · intro h
      exact (ht (threshold_unit_trace m y x hy hx h)).elim
    · intro h
      exact (ht (hthreshold.trans h)).elim

/-- For distinct points of one section, recover the actual classical cross
ratio of the two boundary endpoints from the formal cone-order distance. -/
theorem hilbertDistance_cross_ratio (m : Bool) (x y : X)
    (hx : x∈positiveSection m) (hy : y∈positiveSection m) (hne : y≠x) :
    let l := sInf (ray m x (y-x))
    let r := sSup (ray m x (y-x))
    ray m x (y-x) = Ioo l r ∧ l < 0 ∧ 1 < r ∧
      hilbertDistance m x y = Real.log (((1-l)/(-l))*(r/(r-1)))/2 := by
  dsimp only
  let l := sInf (ray m x (y-x))
  let r := sSup (ray m x (y-x))
  have hτ : tau (y-x)=0 := by rw [map_sub,hy.2,hx.2,sub_self]
  have hc := ray_eq_Ioo m x (y-x) hx hτ (sub_ne_zero.mpr hne)
  have h0 : (0:ℝ) ∈ ray m x (y-x) := by simpa [ray] using hx.1
  have h1 : (1:ℝ) ∈ ray m x (y-x) := by simpa [ray,add_comm] using hy.1
  have hl : l < 0 := ((show _ ∈ Ioo l r by rw [←hc]; exact h0) : (0:ℝ)∈Ioo l r).1
  have hr : 1 < r := ((show _ ∈ Ioo l r by rw [←hc]; exact h1) : (1:ℝ)∈Ioo l r).2
  refine ⟨hc,hl,hr,?_⟩
  have hneg := centered_negative_threshold m x y hx.2 hy.2 l r hl hr hc
  have hpos := centered_positive_threshold m x y hx.2 hy.2 l r hl hr hc
  change Real.log (sInf (gaugeSet m x y) * sInf (gaugeSet m y x))/2 =
    Real.log (((1-l)/(-l))*(r/(r-1)))/2
  rw [hneg,hpos,csInf_Ioi,csInf_Ioi]
  congr 3
  field_simp [ne_of_lt hl]
  <;> ring


theorem threshold_tangent_pos (m : Bool) (x z : X) (hx : tau x = 1) (hz : tau z=0)
    {t : ℝ} (h : t∈gaugeSet m x z) : 0 < t := by
  have hg := tau_pos_cone m _ h
  rwa [map_sub, map_smul, hx,hz,smul_eq_mul,mul_one,sub_zero] at hg

/-- The direction-specific Funk thresholds are the reciprocals of the two
ordinary affine boundary parameters. -/
theorem directionGauge_reciprocals (m : Bool) (x v : X)
    (hx : x∈positiveSection m) (hv : tau v=0) (hne : v≠0) :
    let l := sInf (ray m x v)
    let r := sSup (ray m x v)
    directionalGauge m x v = (-l)⁻¹ ∧ directionalGauge m x (-v) = r⁻¹ := by
  dsimp only
  let l := sInf (ray m x v)
  let r := sSup (ray m x v)
  have hc : ray m x v = Set.Ioo l r := ray_eq_Ioo m x v hx hv hne
  have h0 : (0:ℝ)∈ray m x v := by simpa [ray] using hx.1
  have hlr : (0:ℝ)∈Ioo l r := hc ▸ h0
  have hl := hlr.1
  have hr := hlr.2
  have hf : gaugeSet m x v=Ioi (-l)⁻¹ := by
    ext t
    by_cases ht : 0 < t
    · have he : t • (x+(-t⁻¹) • v) = t • x-v := by
        rw [smul_add,smul_smul,mul_neg,mul_inv_cancel₀ ht.ne',neg_one_smul,sub_eq_add_neg]
      have HH : (t∈gaugeSet m x v) ↔ -t⁻¹ ∈ ray m x v := by
        change t • x-v∈cone m ↔ _
        rw [←he, cone_smul_pos m _ ht]
        rfl
      rw [HH,hc]
      have hR : -t⁻¹ < r := (neg_lt_zero.mpr (inv_pos.mpr ht)).trans hr
      change ((l < -t⁻¹) ∧ -t⁻¹ < r) ↔ (-l)⁻¹<t
      rw [and_iff_left hR]
      have hN : l < -t⁻¹ ↔ t⁻¹ < -l := by constructor <;> intro h <;> linarith
      rw [hN, inv_lt_comm₀ ht (neg_pos.mpr hl)]
    · constructor
      · intro h
        exact (ht (threshold_tangent_pos m x v hx.2 hv h)).elim
      · intro h
        exact (ht ((inv_pos.mpr (neg_pos.mpr hl)).trans h)).elim
  have hneg : tau (-v)=0 := by rw [map_neg, hv,neg_zero]
  have hb : gaugeSet m x (-v)=Ioi r⁻¹ := by
    ext t
    by_cases ht : 0 < t
    · have he : t • (x+t⁻¹ • v) = t • x-(-v) := by
        rw [smul_add,smul_smul,mul_inv_cancel₀ ht.ne',one_smul,sub_neg_eq_add]
      have HH : (t∈gaugeSet m x (-v)) ↔ t⁻¹ ∈ ray m x v := by
        change t • x-(-v)∈cone m ↔ _
        rw [←he, cone_smul_pos m _ ht]
        rfl
      rw [HH,hc]
      have hL : l < t⁻¹ := hl.trans (inv_pos.mpr ht)
      change ((l < t⁻¹) ∧ t⁻¹ < r) ↔ r⁻¹<t
      rw [and_iff_right hL, inv_lt_comm₀ ht hr]
    · constructor
      · intro h
        exact (ht (threshold_tangent_pos m x (-v) hx.2 hneg h)).elim
      · intro h
        exact (ht ((inv_pos.mpr hr).trans h)).elim
  change sInf (gaugeSet m x v) = (-l)⁻¹ ∧ sInf (gaugeSet m x (-v)) = r⁻¹
  rw [hf,hb,csInf_Ioi,csInf_Ioi]
  exact ⟨rfl,rfl⟩

/-- The norm in the volume theorem is precisely the half-sum of reciprocal
chord lengths, i.e. the usual Hilbert Finsler indicatrix. -/
theorem hilbertTangentNorm_chord (m : Bool) (x v : X)
    (hx : x∈positiveSection m) (hv : tau v=0) (hne : v≠0) :
    hilbertTangentNorm m x v = ((-sInf (ray m x v))⁻¹ + (sSup (ray m x v))⁻¹)/2 := by
  obtain ⟨h1,h2⟩ := directionGauge_reciprocals m x v hx hv hne
  rw [hilbertTangentNorm,h1,h2]

theorem hilbertTangentNorm_zero (m : Bool) (x : X) (hx : x∈positiveSection m) :
    hilbertTangentNorm m x 0 = 0 := by
  have h : gaugeSet m x 0 = Set.Ioi 0 := by
    ext t
    constructor
    · intro h
      exact threshold_tangent_pos m x 0 hx.2 (map_zero _) h
    · intro h
      change t • x-0∈cone m
      rw [sub_zero]
      exact (cone_smul_pos m _ h _).mpr hx.1
  unfold hilbertTangentNorm
  rw [neg_zero]
  change (sInf (gaugeSet m x 0)+sInf (gaugeSet m x 0))/2=0
  rw [h,csInf_Ioi]
  norm_num

/-- The 22-variable affine chart is exactly the positive trace section. -/
theorem domain_chart_image (m : Bool) : affineChart '' chartDomain m = positiveSection m := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨hz,tau_affineChart z⟩
  · intro hx
    have hτ : tau (x-o) = 0 := by rw [map_sub,hx.2,tau_o,sub_self]
    let z := readV (x-o)
    have he : affineChart z = x := by
      change o + tang (readV (x-o)) = x
      rw [tang_read_eq hτ]
      abel
    refine ⟨z,?_,he⟩
    change affineChart z∈cone m
    rw [he]
    exact hx.1

#print axioms directionGauge_reciprocals
#print axioms hilbertTangentNorm_chord
#print axioms domain_chart_image

#print axioms hilbertDistance_cross_ratio
end
end HilbertQ2
