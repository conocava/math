import HilbertPolynomialCore

/-! Symbolic encodings and primality of the explicit boundary cubic. -/
namespace HilbertQ2
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

abbrev RestAxis := Fin 2 ⊕ (Fin 4 ⊕ (Fin 8 ⊕ Fin 8))
abbrev RestPoly := MvPolynomial RestAxis ℝ
abbrev FullPoly := MvPolynomial (Option RestAxis) ℝ

def cutChart {R : Type} (x : RestAxis → R) (z : R) : Point R :=
  mkPoint (x (Sum.inl 0)) (x (Sum.inl 1)) z (fun i => x (Sum.inr (Sum.inl i)))
    (fun i => x (Sum.inr (Sum.inr (Sum.inl i)))) (fun i => x (Sum.inr (Sum.inr (Sum.inr i))))

def cutRead {R : Type} (x : Point R) : RestAxis → R :=
  Sum.elim ![a x,b x] (Sum.elim (q x) (Sum.elim (v x) (w x)))

theorem chart_read (x : Point ℝ) : cutChart (cutRead x) (c x) = x :=
  point_eta x

theorem chart_map_alg {R S : Type} [CommRing R] [Algebra ℝ R]
    [CommRing S] [Algebra ℝ S] (f : R →ₐ[ℝ] S) (x : RestAxis → R) (z : R) :
    (fun i => f (cutChart x z i)) = cutChart (fun i => f (x i)) (f z) := by
  apply point_ext <;> rfl

def restVars : Point RestPoly := cutChart X 0
def fullVars : Point FullPoly := cutChart (fun i => X (some i)) (X none)
def polyH : RestPoly := algH restVars
def polyF : RestPoly := algF false restVars
def polyD : FullPoly := algD false fullVars
def polyG (g : Point ℝ ≃ₗ[ℝ] Point ℝ) : FullPoly := algD true (algAct g fullVars)

theorem h_eval (y : RestAxis → ℝ) :
    MvPolynomial.aeval y polyH = algH (cutChart y 0) := by
  rw [polyH,algH_map,restVars,chart_map_alg]
  simp

theorem f_eval (y : RestAxis → ℝ) :
    MvPolynomial.aeval y polyF = algF false (cutChart y 0) := by
  rw [polyF,algF_map,restVars,chart_map_alg]
  simp

theorem full_evaluate (x : Point ℝ) :
    (fun i => MvPolynomial.aeval (fun i => i.elim (c x) (cutRead x)) (fullVars i)) = x := by
  unfold fullVars
  rw [chart_map_alg]
  simpa using chart_read x

theorem d_eval (x : Point ℝ) :
    MvPolynomial.aeval (fun i => i.elim (c x) (cutRead x)) polyD = cubicD false x := by
  rw [polyD,algD_map,full_evaluate,algD_real]

theorem g_eval (g : Point ℝ ≃ₗ[ℝ] Point ℝ) (x : Point ℝ) :
    MvPolynomial.aeval (fun i => i.elim (c x) (cutRead x)) (polyG g) = cubicD true (g x) := by
  rw [polyG,algD_map,algAct_map,full_evaluate,algAct_real,algD_real]

open MvPolynomial.IsHomogeneous in
theorem algD_homogeneous {ι : Type} (m : Bool) (x : Point (MvPolynomial ι ℝ))
    (hx : ∀ i, (x i).IsHomogeneous 1) : (algD m x).IsHomogeneous 3 := by
  have hSq {j : Type} [Fintype j] {y : j → MvPolynomial ι ℝ}
      (h : ∀ i, (y i).IsHomogeneous 1) : (sq y).IsHomogeneous 2 := by
    unfold sq dot
    exact MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => (h i).mul (h i))
  have ha : (a x).IsHomogeneous 1 := hx _
  have hb : (b x).IsHomogeneous 1 := hx _
  have hc : (c x).IsHomogeneous 1 := hx _
  have hq := hSq (y := q x) (fun i => hx _)
  have hv := hSq (y := v x) (fun i => hx _)
  have hw := hSq (y := w x) (fun i => hx _)
  have ht : (algTri m (q x) (v x) (w x)).IsHomogeneous 3 := by
    unfold algTri algEntry
    refine MvPolynomial.IsHomogeneous.sum _ _ _ (fun k _ => ?_)
    refine (show (w x k).IsHomogeneous 1 from hx _).mul
      (m := 1) (n := 2) ?_
    refine MvPolynomial.IsHomogeneous.sum _ _ _ (fun j _ => ?_)
    refine mul (m := 1) (n := 1) ?_ (show (v x j).IsHomogeneous 1 from hx _)
    refine MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => ?_)
    rw [MvPolynomial.algebraMap_eq]
    exact (show (q x i).IsHomogeneous 1 from hx _).mul (isHomogeneous_C _ _)
  have htwo : (2 * algTri m (q x) (v x) (w x)).IsHomogeneous 3 := by
    simpa only [map_ofNat] using ht.C_mul (2:ℝ)
  exact ((((ha.mul hb).sub hq).mul hc).sub (((hb.mul hv).add (ha.mul hw)).sub htwo))

theorem fullVars_homogeneous (i : Axis) : (fullVars i).IsHomogeneous 1 := by
  rcases i with i|i
  · fin_cases i <;> exact isHomogeneous_X _ _
  · rcases i with i|i
    · exact isHomogeneous_X _ _
    · cases i <;> exact isHomogeneous_X _ _

theorem polyD_homogeneous : polyD.IsHomogeneous 3 :=
  algD_homogeneous _ _ fullVars_homogeneous

theorem polyG_homogeneous (g : Point ℝ ≃ₗ[ℝ] Point ℝ) : (polyG g).IsHomogeneous 3 := by
  unfold polyG
  apply algD_homogeneous
  intro i
  unfold algAct
  refine MvPolynomial.IsHomogeneous.sum _ _ _ (fun j _ => ?_)
  rw [mul_comm, MvPolynomial.algebraMap_eq]
  exact (fullVars_homogeneous j).C_mul _

theorem D_o (m : Bool) : cubicD m (o : Point ℝ) = 1 := by
  simp [cubicD,o,sq]

theorem polyD_ne_zero : polyD ≠ 0 := by
  intro h
  have h' := d_eval (o : Point ℝ)
  rw [h,map_zero,D_o] at h'
  exact zero_ne_one h'

theorem polyG_ne_zero (g : Point ℝ ≃ₗ[ℝ] Point ℝ) (hg : g o = o) : polyG g ≠ 0 := by
  intro h
  have h' := g_eval g (o : Point ℝ)
  rw [h,map_zero,hg,D_o] at h'
  exact zero_ne_one h'

private def xa : RestAxis := Sum.inl 0
private def xb : RestAxis := Sum.inl 1
private def xq (i : Fin 4) : RestAxis := Sum.inr (Sum.inl i)
private def sumQ : RestPoly := ∑ i : Fin 4, (X (xq i) : RestPoly) * X (xq i)

theorem polyH_irreducible : Irreducible polyH := by
  classical
  have he : polyH = X xa * X xb + -sumQ := by
    simp [polyH,restVars,cutChart,algH,sq,dot,xa,xb,xq,sumQ,sub_eq_add_neg]
  rw [he]
  apply MvPolynomial.irreducible_mul_X_add
  · exact X_ne_zero _
  · simp [vars_X,xa,xb]
  · rw [MvPolynomial.vars_neg]
    intro h0
    have h1 := MvPolynomial.vars_sum_subset Finset.univ
      (fun i : Fin 4 => (X (xq i) : RestPoly) * X (xq i)) h0
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h1
    have hi' := MvPolynomial.vars_mul _ _ hi
    simp [vars_X, xb,xq] at hi'
  · apply (MvPolynomial.prime_X (R := ℝ) (i := xa)).irreducible.isRelPrime_iff_not_dvd.mpr
    intro hd
    let y : RestAxis → ℝ := fun i => if i = xq 0 then 1 else 0
    have hy := map_dvd (MvPolynomial.aeval y : RestPoly →ₐ[ℝ] ℝ) hd
    have ha : y xa = 0 := by simp [y,xa,xq]
    have hb : (MvPolynomial.aeval y) sumQ = 1 := by
      simp [sumQ, map_sum, y, xq, Fin.sum_univ_four]
    change MvPolynomial.aeval y (X xa) ∣ MvPolynomial.aeval y (-sumQ) at hy
    rw [MvPolynomial.aeval_X,ha,map_neg,hb] at hy
    simp at hy

theorem polyH_ne_zero : polyH ≠ 0 := polyH_irreducible.ne_zero

theorem polyH_not_dvd_F : ¬ polyH ∣ polyF := by
  intro hd
  let y : Point ℝ := mkPoint 1 1 0 (hu 0) (Pi.single 0 1) 0
  have hy := map_dvd (MvPolynomial.aeval (cutRead y) : RestPoly →ₐ[ℝ] ℝ) hd
  rw [h_eval,f_eval, ← show c y = 0 from rfl,chart_read] at hy
  have hq : sq (q y) = 1 := by
    simp [y, hu, sq, dot, Fin.sum_univ_four]
  have hv : sq (v y) = 1 := by simp [y, sq,dot, Pi.single_apply, Finset.sum_ite_eq']
  have he : algH y = 0 := by
    unfold algH
    rw [hq]
    simp [y]
  have hf : algF false y = 1 := by
    simp only [algF,algTri_real,hv]
    change (1:ℝ)*1 + 1*sq (0:Spin ℝ) - 2*triAction false (q y) (v y) 0 = 1
    simp [sq]
  rw [he,hf] at hy
  simp at hy

def separateC : FullPoly ≃ₐ[ℝ] Polynomial RestPoly := MvPolynomial.optionEquivLeft ℝ RestAxis

theorem separate_eval_X (j : RestAxis) :
    separateC (X (some j)) = Polynomial.C (X j) := optionEquivLeft_X_some ℝ RestAxis j

theorem separate_eval_none : separateC (X none) = Polynomial.X :=
  optionEquivLeft_X_none _ _

theorem separateC_on_D :
    separateC polyD = Polynomial.C polyH * Polynomial.X - Polynomial.C polyF := by
  change separateC.toAlgHom (algD false fullVars) = _
  rw [algD_map,fullVars,chart_map_alg]
  simp only [AlgEquiv.coe_toAlgHom,separate_eval_X,separate_eval_none]
  have h0 (z : Polynomial RestPoly) :
      algH (cutChart (fun j => Polynomial.C (X j : RestPoly)) z) =
        algH (cutChart (fun j => Polynomial.C (X j : RestPoly)) 0) := rfl
  have f0 (z : Polynomial RestPoly) :
      algF false (cutChart (fun j => Polynomial.C (X j : RestPoly)) z) =
        algF false (cutChart (fun j => Polynomial.C (X j : RestPoly)) 0) := rfl
  rw [algD,h0,f0]
  simp only [cutChart, c_mk]
  let C' : RestPoly →ₐ[ℝ] Polynomial RestPoly := Polynomial.CAlgHom
  have hc : (fun i => Polynomial.C (restVars i)) =
      cutChart (fun j => Polynomial.C (X j : RestPoly)) 0 := by
    have ht := chart_map_alg C' (X : RestAxis → RestPoly) (0:RestPoly)
    rw [map_zero] at ht
    exact ht
  have hh := algH_map C' restVars
  have hf := algF_map C' false restVars
  change Polynomial.C polyH = algH (fun i => Polynomial.C (restVars i)) at hh
  change Polynomial.C polyF = algF false (fun i => Polynomial.C (restVars i)) at hf
  rw [hc] at hh hf
  exact congrArg₂ (fun h f => h * Polynomial.X - f) hh.symm hf.symm

theorem separated_cubic_primitive : (separateC polyD).IsPrimitive := by
  rw [separateC_on_D,Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  have hn := (Polynomial.C_dvd_iff_dvd_coeff _ _).1 hr
  have hA : r ∣ polyH := by simpa [Polynomial.coeff_sub,Polynomial.coeff_C_mul] using hn 1
  have hB : r ∣ polyF := by simpa [Polynomial.coeff_sub,Polynomial.coeff_C_mul] using hn 0
  exact (polyH_irreducible.isRelPrime_iff_not_dvd.2 polyH_not_dvd_F) hA hB

end
end HilbertQ2

