import HilbertBoundary
import HilbertPolynomialSymbol

/-! An open boundary graph determines the normalized cubic. -/
namespace HilbertQ2
open Matrix Set MvPolynomial
open scoped BigOperators
noncomputable section
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

theorem cutChart_smul {R : Type} [CommRing R] (t : R) (y : RestAxis → R) (z : R) :
    t • cutChart y z = cutChart (fun i => t*y i) (t*z) := by
  apply point_ext <;> rfl

def clearGraph (g : Point ℝ ≃ₗ[ℝ] Point ℝ) : RestPoly :=
  algD true (algAct g (cutChart (fun i => polyH * X i) polyF))

private def searchBox : RestAxis → Set ℝ
  | Sum.inl _ => Ioo (1 / 2) (3 / 2)
  | Sum.inr (Sum.inl _) => Ioo (-(1 / 8)) (1 / 8)
  | Sum.inr (Sum.inr _) => univ

private theorem searchBox_infinite (i : RestAxis) : (searchBox i).Infinite := by
  rcases i with i|i
  · apply Set.Ioo_infinite
    norm_num
  · cases i
    · apply Set.Ioo_infinite
      norm_num
    · exact Set.infinite_univ

theorem cleared_graph_zero (g : Point ℝ ≃ₗ[ℝ] Point ℝ)
    (hg : g '' cone false = cone true) : clearGraph g = 0 := by
  apply MvPolynomial.funext_set searchBox searchBox_infinite
  intro y hy
  change (MvPolynomial.aeval y) (clearGraph g) = 0
  let x := cutChart y 0
  have ha' : (1/2:ℝ) < a x := (hy (Sum.inl 0) (mem_univ _)).1
  have hb' : (1/2:ℝ) < b x := (hy (Sum.inl 1) (mem_univ _)).1
  have ha : 0 < a x := by linarith
  have hq (i : Fin 4) : (q x i)^2 ≤ (1/8:ℝ)^2 := by
    have hyi := hy (Sum.inr (Sum.inl i)) (mem_univ _)
    change -(1/8:ℝ) < q x i ∧ q x i < 1/8 at hyi
    have h1 : 0 ≤ (q x i + 1/8) := by linarith [hyi.1]
    have h2 : 0 ≤ (1/8 - q x i) := by linarith [hyi.2]
    nlinarith [mul_nonneg h1 h2]
  have hsq : sq (q x) ≤ 1/16 := by
    unfold sq dot
    rw [Fin.sum_univ_four]
    nlinarith [hq 0,hq 1,hq 2,hq 3]
  have hprod : 1/4 < a x * b x := by
    have h1 : (1/2:ℝ)*(1/2) < a x * b x :=
      mul_lt_mul ha' hb'.le (by norm_num) (by linarith)
    norm_num at h1 ⊢
    exact h1
  have hh : 0 < schurH x := by unfold schurH; linarith
  have hH : 0 < algH x := hh
  have heF : algF false x = schurF false x := by simp only [algF,schurF,algTri_real]
  rw [clearGraph,algD_map,algAct_map,chart_map_alg]
  simp only [map_mul,MvPolynomial.aeval_X,h_eval,f_eval]
  change algD true (algAct g (cutChart (fun i => algH x * y i) (algF false x))) = 0
  have hchart : cutChart (fun i => algH x * y i) (algF false x) =
      algH x • cubicGraph false x := by
    have hgraph : cubicGraph false x = cutChart y (algF false x / algH x) := by
      calc
        cubicGraph false x = cutChart y (schurF false x / schurH x) := by
          simp only [cubicGraph, x, cutChart, a_mk, b_mk, q_mk, v_mk, w_mk]
        _ = cutChart y (algF false x / algH x) :=
          congrArg (cutChart y) (congrArg₂ (· / ·) heF.symm (show schurH x = algH x from rfl))
    rw [hgraph,cutChart_smul,mul_div_cancel₀ _ hH.ne']
  rw [hchart,algAct_smul,algD_smul,algAct_real,algD_real,
    graph_polynomial_vanishing g hg x ha hh,mul_zero]

theorem separateC_on_G (g : Point ℝ ≃ₗ[ℝ] Point ℝ) :
    separateC (polyG g) = algD true
      (algAct g (cutChart (fun j => Polynomial.C (X j : RestPoly)) Polynomial.X)) := by
  change separateC.toAlgHom (algD true (algAct g fullVars)) = _
  rw [algD_map,algAct_map,fullVars,chart_map_alg]
  simp only [AlgEquiv.coe_toAlgHom,separate_eval_X,separate_eval_none]

theorem polyD_dvd_G (g : Point ℝ ≃ₗ[ℝ] Point ℝ) (hg : g '' cone false = cone true) :
    polyD ∣ polyG g := by
  let K := FractionRing RestPoly
  let ϕ : RestPoly →ₐ[ℝ] K := IsScalarTower.toAlgHom ℝ RestPoly K
  have hp : ϕ polyH ≠ 0 := by
    change (algebraMap RestPoly K) polyH ≠ 0
    simpa only [map_zero] using (IsFractionRing.injective RestPoly K).ne polyH_ne_zero
  let s : K := ϕ polyF / ϕ polyH
  let A : Polynomial RestPoly →ₐ[ℝ] K := (Polynomial.aeval s).restrictScalars ℝ
  have hA_C (p : RestPoly) : A (Polynomial.C p) = ϕ p := Polynomial.aeval_C s p
  have hA_X : A Polynomial.X = s := Polynomial.aeval_X s
  have ha : A (separateC (polyG g)) =
      algD true (algAct g (cutChart (fun i => ϕ (X i)) s)) := by
    rw [separateC_on_G,algD_map,algAct_map,chart_map_alg]
    simp only [hA_C,hA_X]
  have hb := congrArg (fun z => ϕ z) (cleared_graph_zero g hg)
  rw [map_zero,clearGraph,algD_map,algAct_map,chart_map_alg] at hb
  simp only [map_mul] at hb
  have hsc : cutChart (fun i => ϕ polyH * ϕ (X i)) (ϕ polyF) =
      ϕ polyH • cutChart (fun i => ϕ (X i)) s := by
    rw [cutChart_smul]
    simp [s,hp, mul_div_cancel₀]
  rw [hsc,algAct_smul,algD_smul] at hb
  have hs : A (separateC (polyG g)) = 0 :=
    ha.trans ((mul_eq_zero.mp hb).resolve_left (pow_ne_zero _ hp))
  have hroot : Polynomial.IsRoot ((separateC (polyG g)).map (algebraMap RestPoly K)) s := by
    rw [Polynomial.IsRoot,Polynomial.eval_map_algebraMap]
    exact hs
  have hdvd := Polynomial.dvd_iff_isRoot.2 hroot
  have hlin : (separateC polyD).map (algebraMap RestPoly K) =
      Polynomial.C (ϕ polyH) * (Polynomial.X - Polynomial.C s) := by
    rw [separateC_on_D,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_C,Polynomial.map_X]
    change Polynomial.C (ϕ polyH) * Polynomial.X - Polynomial.C (ϕ polyF) =
      Polynomial.C (ϕ polyH) * (Polynomial.X - Polynomial.C s)
    rw [mul_sub,← Polynomial.C_mul]
    simp [s,hp,mul_div_cancel₀]
  have hdiv : (separateC polyD).map (algebraMap RestPoly K) ∣
      (separateC (polyG g)).map (algebraMap RestPoly K) := by
    obtain ⟨q,hq⟩ := hdvd
    refine ⟨Polynomial.C ((ϕ polyH)⁻¹) * q,?_⟩
    rw [hlin,hq]
    calc
      (Polynomial.X - Polynomial.C s) * q =
        Polynomial.C (ϕ polyH) * Polynomial.C ((ϕ polyH)⁻¹) *
          ((Polynomial.X - Polynomial.C s) * q) := by
        rw [← Polynomial.C_mul,mul_inv_cancel₀ hp,Polynomial.C_1,one_mul]
      _ = Polynomial.C (ϕ polyH) * (Polynomial.X - Polynomial.C s) *
          (Polynomial.C ((ϕ polyH)⁻¹) * q) := by ring
  have hdiv' := (Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map K
    separated_cubic_primitive).2 hdiv
  obtain ⟨q,hq⟩ := hdiv'
  refine ⟨separateC.symm q, separateC.injective ?_⟩
  rwa [map_mul,AlgEquiv.apply_symm_apply]

theorem cone_recognizes_cubic (g : Point ℝ ≃ₗ[ℝ] Point ℝ) (ho : g o = o)
    (hg : g '' cone false = cone true) : ∀ x, cubicD true (g x) = cubicD false x := by
  obtain ⟨r,hr⟩ := polyD_dvd_G g hg
  have hnr : r ≠ 0 := by
    intro h
    apply polyG_ne_zero g ho
    rw [hr,h,mul_zero]
  have hd := polyD_homogeneous.totalDegree polyD_ne_zero
  have he := (polyG_homogeneous g).totalDegree (polyG_ne_zero g ho)
  rw [hr,MvPolynomial.totalDegree_mul_of_isDomain polyD_ne_zero hnr,hd] at he
  have hz : r.totalDegree = 0 := by omega
  have hconst := (MvPolynomial.totalDegree_eq_zero_iff_eq_C (p := r)).1 hz
  rw [hconst] at hr
  have hmono := congrArg (fun z : FullPoly => MvPolynomial.aeval
    (fun i => i.elim (c (o : Point ℝ)) (cutRead (o : Point ℝ))) z) hr
  rw [map_mul,g_eval,d_eval,ho,D_o,D_o,MvPolynomial.aeval_C,Algebra.algebraMap_self,
    RingHom.id_apply,one_mul] at hmono
  rw [← hmono, MvPolynomial.C_1,mul_one] at hr
  intro x
  rw [← g_eval g x,hr,d_eval]

theorem no_pointed_cone_equiv :
    ¬ ∃ g : Point ℝ ≃ₗ[ℝ] Point ℝ, g o = o ∧ g '' cone false = cone true := by
  rintro ⟨g,ho,hg⟩
  exact no_pointed_cubic_equiv.false ⟨g,ho,cone_recognizes_cubic g ho hg⟩

end
end HilbertQ2
#print axioms HilbertQ2.no_pointed_cone_equiv

