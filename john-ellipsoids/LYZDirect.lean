
import LYZSymmetry
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# A direct finite-facet Lp John certificate
For positive-dimensional Euclidean H, the normalized facet weights
are input as the usual invariant probability distribution. The proof
does not use uniqueness of the LYZ optimizer. The analytic bridge to
the optimizer is its standard polytope facet formula (1.14)-(1.15).
-/

namespace LYZDirect
open LYZSymmetry Module MeasureTheory MeasureTheory.Measure
open scoped BigOperators RealInnerProductSpace

abbrev H := EuclideanH

noncomputable def spectralSupport {F : Type*} [Fintype F] (p : JohnIndex)
    (w : F → ℝ) (n : F → H) (a : ℝ) (S : H ≃L[ℝ] H) : Prop :=
  match p with
  | .finite q _ => (∑ i, w i * (‖S.toContinuousLinearMap.adjoint (n i)‖ / a) ^ q) ^ q⁻¹ ≤ 1
  | .infinity => ∀ i, ‖S.toContinuousLinearMap.adjoint (n i)‖ / a ≤ 1

theorem weighted_mean_support {F : Type*} [Fintype F]
    (p : JohnIndex) (hp : ∀ q hq, p = JohnIndex.finite q hq → 1 ≤ q)
    (w : F → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (z : F → ℝ) (hz : ∀ i, 0 ≤ z i)
    (h : match p with
      | .finite q _ => (∑ i, w i * (z i) ^ q) ^ q⁻¹ ≤ 1
      | .infinity => ∀ i, z i ≤ 1) :
    ∑ i, w i * z i ≤ 1 := by
  cases p with
  | finite q hq =>
    have hh := Real.arith_mean_le_rpow_mean Finset.univ w z
      (fun i _ => hw0 i) hw (fun i _ => hz i) (hp q hq rfl)
    simp only [one_div] at hh
    exact hh.trans h
  | infinity =>
    calc
      (∑ i, w i * z i) ≤ ∑ i, w i * 1 :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hw0 i))
      _ = 1 := by simpa using hw

/-- Five-variable AM-GM in exactly the product form used by a determinant. -/
theorem prod_eigenvalues_le_mean (l : Fin 5 → ℝ) (hl : ∀ i, 0 ≤ l i) :
    (∏ i, l i) ≤ ((∑ i, l i) / 5) ^ (5 : ℕ) := by
  classical
  let w : Fin 5 → ℝ := fun _ => 1 / 5
  have hw : ∑ i, w i = 1 := by norm_num [w]
  have ham := Real.geom_mean_le_arith_mean_weighted Finset.univ w l
    (by intro i hi; norm_num [w]) hw (fun i _ => hl i)
  have hsum : (∑ i, w i * l i) = (∑ i, l i) / 5 := by
    unfold w
    rw [← Finset.mul_sum]
    ring
  rw [hsum] at ham
  have hprod : (∏ i, l i ^ w i) ^ (5 : ℕ) = ∏ i, l i := by
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    unfold w
    have hh := Real.rpow_inv_natCast_pow (hl i) (n := 5) (by decide)
    convert hh using 2
    norm_num [one_div]
  rw [← hprod]
  exact pow_le_pow_left₀ (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hl i) _)) ham _

/-- Uniform isotropy written on directions. The matrix argument shows that any
S₆-invariant covariance has this property up to the unique scalar. The
orthonormal-basis trace fixes the scalar at 1/5. -/
def IsIsotropic {F : Type*} [Fintype F] (w : F → ℝ) (n : F → H) : Prop :=
  ∀ x : H, (∑ i, w i * inner ℝ x (n i) ^ (2 : ℕ)) = ‖x‖ ^ (2 : ℕ) / 5

private theorem eigen_norm_sq (b : OrthonormalBasis (Fin 5) ℝ H) (x : H) :
    ∑ j, inner ℝ (b j) x ^ (2 : ℕ) = ‖x‖ ^ (2 : ℕ) := by
  rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner x x]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm x (b i), pow_two]

theorem isotropy_from_scalar {F : Type*} [Fintype F] (w : F → ℝ) (n : F → H)
    (hw : ∑ i, w i = 1) (hn : ∀ i, ‖n i‖ = 1)
    (d : ℝ) (scalar : ∀ x : H,
      (∑ i, w i * inner ℝ x (n i) ^ (2 : ℕ)) = d * ‖x‖ ^ (2 : ℕ)) :
    IsIsotropic w n := by
  let b := (stdOrthonormalBasis ℝ H).reindex (finCongr finrank_euclideanH)
  have htr : (∑ j : Fin 5, ∑ i : F, w i * inner ℝ (b j) (n i) ^ (2 : ℕ)) = 1 := by
    rw [Finset.sum_comm]
    calc
      (∑ i : F, ∑ j : Fin 5, w i * inner ℝ (b j) (n i) ^ (2 : ℕ)) =
          ∑ i : F, w i * ‖n i‖ ^ (2 : ℕ) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.mul_sum, eigen_norm_sq]
      _ = 1 := by simpa [hn] using hw
  have htr' : (∑ j : Fin 5, ∑ i : F, w i * inner ℝ (b j) (n i) ^ (2 : ℕ)) = 5 * d := by
    simp_rw [scalar]
    simp
  have hd : d = 1 / 5 := by linarith
  intro x
  rw [scalar, hd]
  ring

theorem isIsotropic_of_invariant {F : Type*} [Fintype F]
    (w : F → ℝ) (n : F → H) (hw : ∑ i, w i = 1) (hn : ∀ i, ‖n i‖ = 1)
    (act : Equiv.Perm (Fin 6) → Equiv.Perm F)
    (haction : ∀ σ i, n (act σ i) = isoPerm σ (n i))
    (hwperm : ∀ σ i, w (act σ i) = w i) :
    IsIsotropic w n := by
  let form : HCoord → HCoord → ℝ := fun x y =>
    ∑ i, w i * inner ℝ (euclidOfCoords x) (n i) *
      inner ℝ (euclidOfCoords y) (n i)
  have hI : ∀ σ x y, form (actH σ x) (actH σ y) = form x y := by
    intro σ x y
    unfold form
    rw [← Equiv.sum_comp (act σ) (fun i =>
      w i * inner ℝ (euclidOfCoords (actH σ x)) (n i) *
      inner ℝ (euclidOfCoords (actH σ y)) (n i))]
    apply Finset.sum_congr rfl
    intro i _
    simp only [hwperm, euclidOfCoords_act, haction, LinearIsometryEquiv.inner_map_map]
  let M := extendMatrix form
  have hM : invariantMatrix M := extended_form_invariant _ hI
  refine isotropy_from_scalar w n hw hn (M 0 0 - M 0 1) ?_
  intro x
  let xc : HCoord := ⟨fun i => x.val i, x.2⟩
  have hc : euclidOfCoords xc = x := by apply Subtype.ext; ext j; rfl
  have hnrm : coordNormSq xc.1 = ‖x‖ ^ (2 : ℕ) := (EuclideanSpace.real_norm_sq_eq x.val).symm
  rw [← hnrm, ← invariant_quad_on_H M hM xc.1 xc.2]
  have hd := euclidean_projection_basis_decomp xc
  have hv : ∀ i : F, inner ℝ x (n i) =
      ∑ j : Fin 6, xc.1 j * inner ℝ (euclidOfCoords (toH (coordBasis j))) (n i) := by
    intro i
    rw [← hc, hd, sum_inner]
    apply Finset.sum_congr rfl
    intro j _
    exact real_inner_smul_left (euclidOfCoords (toH (coordBasis j))) (n i) (xc.1 j)
  let α : Fin 6 → F → ℝ := fun j i => inner ℝ (euclidOfCoords (toH (coordBasis j))) (n i)
  let t : F → Fin 6 → Fin 6 → ℝ := fun i j k =>
    w i * (xc.1 j * α j i) * (xc.1 k * α k i)
  calc
    (∑ i, w i * inner ℝ x (n i) ^ (2 : ℕ)) = ∑ i, ∑ j, ∑ k, t i j k := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hv, pow_two, Finset.sum_mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      unfold t α
      ring
    _ = ∑ j, ∑ k, ∑ i, t i j k := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = quad M xc.1 := by
      unfold quad M extendMatrix form
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      unfold t α
      ring

/-- For any positive symmetric linear ellipsoid representative, the spectral
argument bounds its volume from the finite-facet variational constraint. -/
theorem positive_ellipsoid_volume_le {F : Type*} [Fintype F]
    (p : JohnIndex) (hp : ∀ q hq, p = JohnIndex.finite q hq → 1 ≤ q)
    (w : F → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (n : F → H) (hn : ∀ i, ‖n i‖ = 1)
    (hiso : IsIsotropic w n)
    (a : ℝ) (ha : 0 < a)
    (S : H ≃L[ℝ] H)
    (hself : S.toContinuousLinearMap.adjoint = S.toContinuousLinearMap)
    (hsymm : S.toLinearEquiv.toLinearMap.IsSymmetric)
    (hposit : ∀ x : H, 0 ≤ inner ℝ x (S x))
    (hfeas : spectralSupport p w n a S) :
    intrinsicVolume (S '' Metric.closedBall 0 1) ≤ κ5 * a ^ (5 : ℕ) := by
  let L : H →ₗ[ℝ] H := S.toLinearEquiv.toLinearMap
  let b := hsymm.eigenvectorBasis finrank_euclideanH
  let l := hsymm.eigenvalues finrank_euclideanH
  have hb (i : Fin 5) : S (b i) = l i • b i := by
    exact hsymm.apply_eigenvectorBasis finrank_euclideanH i
  have hl : ∀ i, 0 ≤ l i := by
    intro i
    have hx := hposit (b i)
    rw [hb] at hx
    let v : H := b i
    change 0 ≤ inner ℝ v (l i • v) at hx
    have he : inner ℝ v (l i • v) = l i * inner ℝ v v :=
      real_inner_smul_right v v (l i)
    have hh : inner ℝ v v = 1 := by
      have hn' : ‖v‖ = 1 := b.orthonormal.norm_eq_one i
      rw [real_inner_self_eq_norm_sq, hn']
      norm_num
    rw [he, hh, mul_one] at hx
    exact hx
  have hq (x : H) : inner ℝ x (S x) =
      ∑ j, l j * inner ℝ (b j) x ^ (2 : ℕ) := by
    rw [← b.sum_inner_mul_inner x (S x)]
    apply Finset.sum_congr rfl
    intro j _
    have hh : inner ℝ (b j) (S x) = inner ℝ (S (b j)) x :=
      (hsymm (b j) x).symm
    rw [hh, hb]
    have he := real_inner_smul_left (b j) x (l j)
    rw [he, real_inner_comm x (b j)]
    ring
  have hsum : (∑ i, w i * inner ℝ (n i) (S (n i))) = (∑ j, l j) / 5 := by
    simp_rw [hq, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hstep (j : Fin 5) : (∑ i : F, w i * (l j * inner ℝ (b j) (n i) ^ (2 : ℕ))) =
        l j / 5 := by
      have he : ∀ i : F, w i * (l j * inner ℝ (b j) (n i) ^ (2 : ℕ)) =
          l j * (w i * inner ℝ (b j) (n i) ^ (2 : ℕ)) := by
        intro i
        ring
      simp_rw [he]
      rw [← Finset.mul_sum, hiso (b j)]
      have hn' : ‖b j‖ = 1 := b.orthonormal.norm_eq_one j
      rw [hn']
      norm_num
      ring
    simp_rw [hstep, div_eq_mul_inv, ← Finset.sum_mul]
  have hf : ∑ i, w i * (‖S (n i)‖ / a) ≤ 1 := by
    apply weighted_mean_support p hp w hw0 hw (fun i => ‖S (n i)‖ / a)
      (fun _ => div_nonneg (norm_nonneg _) ha.le)
    cases p <;> simpa only [spectralSupport, hself, ContinuousLinearEquiv.coe_coe] using hfeas
  have havg : (∑ j, l j) / 5 ≤ a := by
    have hterm (i : F) : inner ℝ (n i) (S (n i)) ≤ ‖S (n i)‖ := by
      simpa [hn i] using real_inner_le_norm (n i) (S (n i))
    have hh : (∑ i, w i * inner ℝ (n i) (S (n i))) / a ≤ 1 := by
      rw [Finset.sum_div]
      exact (Finset.sum_le_sum (fun i _ => by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right ha).2 (hterm i)) (hw0 i))).trans hf
    rw [hsum, div_le_iff₀ ha, one_mul] at hh
    exact hh
  have hdL : L.det = ∏ j, l j := by
    simpa [L, l] using hsymm.det_eq_prod_eigenvalues finrank_euclideanH
  have hposD : 0 ≤ L.det := by rw [hdL]; exact Finset.prod_nonneg fun i _ => hl i
  have huv : intrinsicVolume (S '' Metric.closedBall 0 1) = κ5 * L.det := by
    unfold intrinsicVolume κ5
    rw [addHaar_image_continuousLinearEquiv, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _)]
    change |L.det| * _ = _ * L.det
    rw [abs_of_nonneg hposD, mul_comm]
  rw [huv]
  apply mul_le_mul_of_nonneg_left _ κ5_pos.le
  rw [hdL]
  exact (prod_eigenvalues_le_mean l hl).trans
    (pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun i _ => hl i) (by norm_num)) havg _)

/-- Two invertible image ellipsoids with the same actual support norms are
equal. The proof pulls a point back by the inverse and tests it against the
adjoint of that inverse. -/
theorem ellipsoid_image_eq_of_support_norm
    (T S : H ≃L[ℝ] H)
    (h : ∀ x, ‖T.toContinuousLinearMap.adjoint x‖ = ‖S.toContinuousLinearMap.adjoint x‖) :
    T '' Metric.closedBall 0 1 = S '' Metric.closedBall 0 1 := by
  have sub (U V : H ≃L[ℝ] H)
      (h' : ∀ x, ‖U.toContinuousLinearMap.adjoint x‖ = ‖V.toContinuousLinearMap.adjoint x‖) :
      U '' Metric.closedBall 0 1 ⊆ V '' Metric.closedBall 0 1 := by
    intro y hy
    let x := V.symm y
    let u := V.symm.toContinuousLinearMap.adjoint x
    have hc : V.symm.toContinuousLinearMap.comp V.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ H := by
      apply ContinuousLinearMap.ext
      exact fun z => V.symm_apply_apply z
    have hprod : V.toContinuousLinearMap.adjoint u = x := by
      change (V.toContinuousLinearMap.adjoint.comp V.symm.toContinuousLinearMap.adjoint) x = x
      rw [← ContinuousLinearMap.adjoint_comp, hc]
      simp
    have hh := (image_ellipsoid_support U u).1 y hy
    rw [h' u, hprod] at hh
    have he := ContinuousLinearMap.adjoint_inner_left V.toContinuousLinearMap x u
    rw [hprod] at he
    have hxy : V.toContinuousLinearMap x = y := V.apply_symm_apply y
    rw [hxy, real_inner_self_eq_norm_sq] at he
    have hle : ‖x‖ ≤ 1 := by
      rw [← he] at hh
      by_contra! hlt
      nlinarith [mul_lt_mul_of_pos_right hlt (lt_trans zero_lt_one hlt)]
    exact ⟨x, by simpa using hle, V.apply_symm_apply y⟩
  exact (sub T S h).antisymm (sub S T (fun x => (h x).symm))

private theorem adjoint_injective (T : H ≃L[ℝ] H) :
    Function.Injective T.toContinuousLinearMap.adjoint := by
  have hcomp : T.toContinuousLinearMap.comp T.symm.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ H := by
    apply ContinuousLinearMap.ext
    exact fun a => T.apply_symm_apply a
  have hcomp' : T.symm.toContinuousLinearMap.adjoint.comp T.toContinuousLinearMap.adjoint =
      ContinuousLinearMap.id ℝ H := by
    rw [← ContinuousLinearMap.adjoint_comp, hcomp]
    simp
  intro x y he
  have h1 := congrArg (fun f : H →L[ℝ] H => f x) hcomp'
  have h2 := congrArg (fun f : H →L[ℝ] H => f y) hcomp'
  change T.symm.toContinuousLinearMap.adjoint (T.toContinuousLinearMap.adjoint x) = x at h1
  change T.symm.toContinuousLinearMap.adjoint (T.toContinuousLinearMap.adjoint y) = y at h2
  rw [he, h2] at h1
  exact h1.symm

/-- Existence of a positive symmetric ellipsoid representation, with no
black-box polar-decomposition premise. Diagonalize TT* and take the positive
square roots of its positive eigenvalues. -/
theorem positive_ellipsoid_representation (T : H ≃L[ℝ] H) :
    ∃ S : H ≃L[ℝ] H,
      S.toContinuousLinearMap.adjoint = S.toContinuousLinearMap ∧
      S.toLinearEquiv.toLinearMap.IsSymmetric ∧
      (∀ x : H, 0 ≤ inner ℝ x (S x)) ∧
      (∀ x, ‖T.toContinuousLinearMap.adjoint x‖ = ‖S.toContinuousLinearMap.adjoint x‖) ∧
      T '' Metric.closedBall 0 1 = S '' Metric.closedBall 0 1 := by
  let A := T.toContinuousLinearMap
  let M := A.comp A.adjoint
  have hM : M.IsPositive := ContinuousLinearMap.isPositive_self_comp_adjoint A
  let b := hM.isSymmetric.eigenvectorBasis finrank_euclideanH
  let eig := hM.isSymmetric.eigenvalues finrank_euclideanH
  have heig0 (i : Fin 5) : 0 ≤ eig i := hM.toLinearMap.nonneg_eigenvalues _ i
  have hx (i : Fin 5) : M (b i) = eig i • b i :=
    hM.isSymmetric.apply_eigenvectorBasis _ _
  have heig (i : Fin 5) : 0 < eig i := by
    have hM_inj : Function.Injective M := T.injective.comp (adjoint_injective T)
    apply lt_of_le_of_ne (heig0 i)
    intro hi
    have he := hx i
    rw [← hi, zero_smul, ← map_zero M] at he
    have hbad : ‖b i‖ = 0 := by rw [hM_inj he, norm_zero]
    have hgood : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
    linarith
  let d (i : Fin 5) := Real.sqrt (eig i)
  have hd (i : Fin 5) : 0 < d i := Real.sqrt_pos.2 (heig i)
  let D : (Fin 5 → ℝ) ≃ₗ[ℝ] (Fin 5 → ℝ) :=
    { toFun := fun x i => d i * x i
      invFun := fun y i => (d i)⁻¹ * y i
      left_inv := by intro x; funext i; change (d i)⁻¹ * (d i * x i) = _; rw [← mul_assoc, inv_mul_cancel₀ (hd i).ne', one_mul]
      right_inv := by intro x; funext i; change d i * ((d i)⁻¹ * x i) = _; rw [← mul_assoc, mul_inv_cancel₀ (hd i).ne', one_mul]
      map_add' := by intro x y; funext i; change d i * (x i + y i) = d i * x i + d i * y i; ring
      map_smul' := by intro c x; funext i; change d i * (c * x i) = c * (d i * x i); ring }
  let c := b.toBasis.equivFun
  let S : H ≃L[ℝ] H := (((c.trans D).trans c.symm)).toContinuousLinearEquiv
  have hcoord (x : H) (i : Fin 5) : c x i = inner ℝ (b i) x := by
    have he : c x i = (b.repr x).ofLp i := rfl
    rw [he, OrthonormalBasis.repr_apply_apply]
  have hcoordS (x : H) (i : Fin 5) : inner ℝ (b i) (S x) = d i * inner ℝ (b i) x := by
    rw [← hcoord, ← hcoord]
    change c (c.symm (D (c x))) i = d i * c x i
    rw [c.apply_symm_apply]
    rfl
  have hSinner (x y : H) : inner ℝ x (S y) =
      ∑ i, d i * inner ℝ (b i) x * inner ℝ (b i) y := by
    rw [← b.sum_inner_mul_inner x (S y)]
    apply Finset.sum_congr rfl
    intro i _
    rw [hcoordS, real_inner_comm x (b i)]
    ring
  have hSymm : S.toLinearEquiv.toLinearMap.IsSymmetric := by
    intro x y
    change inner ℝ (S x) y = inner ℝ x (S y)
    calc
      inner ℝ (S x) y = inner ℝ y (S x) := real_inner_comm y (S x)
      _ = _ := by
        rw [hSinner, hSinner]
        apply Finset.sum_congr rfl
        intro i _
        ring
  have hSelf : S.toContinuousLinearMap.adjoint = S.toContinuousLinearMap := by
    have hs : IsSelfAdjoint S.toContinuousLinearMap :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hSymm
    exact hs
  have hPos : ∀ x : H, 0 ≤ inner ℝ x (S x) := by
    intro x
    rw [hSinner]
    exact Finset.sum_nonneg fun i _ => by nlinarith [mul_nonneg (hd i).le (sq_nonneg (inner ℝ (b i) x))]
  have hS2 (x : H) : S (S x) = M x := by
    apply c.injective
    funext i
    rw [hcoord, hcoord, hcoordS, hcoordS]
    have he := hM.isSymmetric.eigenvectorBasis_apply_self_apply finrank_euclideanH x i
    change (b.repr (M x)).ofLp i = eig i * (b.repr x).ofLp i at he
    rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply] at he
    rw [he]
    have hd2 : d i * d i = eig i := Real.mul_self_sqrt (heig0 i)
    rw [← mul_assoc, hd2]
  have hn (x : H) : ‖T.toContinuousLinearMap.adjoint x‖ = ‖S.toContinuousLinearMap.adjoint x‖ := by
    rw [hSelf]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have h1 := ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right A.adjoint x
    have h2 := ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right S.toContinuousLinearMap x
    rw [ContinuousLinearMap.adjoint_adjoint] at h1
    rw [hSelf] at h2
    change ‖A.adjoint x‖ ^ (2 : ℕ) = _ at h1
    change ‖S.toContinuousLinearMap x‖ ^ (2 : ℕ) = _ at h2
    rw [h1, h2]
    congr 2
    exact (hS2 x).symm
  exact ⟨S, hSelf, hSymm, hPos, hn, ellipsoid_image_eq_of_support_norm T S hn⟩

/-- Direct comparison for every invertible image ellipsoid. -/
theorem ellipsoid_volume_le {F : Type*} [Fintype F]
    (p : JohnIndex) (hp : ∀ q hq, p = JohnIndex.finite q hq → 1 ≤ q)
    (w : F → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (n : F → H) (hn : ∀ i, ‖n i‖ = 1) (hiso : IsIsotropic w n)
    (a : ℝ) (ha : 0 < a) (T : H ≃L[ℝ] H)
    (hfeas : spectralSupport p w n a T) :
    intrinsicVolume (T '' Metric.closedBall 0 1) ≤ κ5 * a ^ (5 : ℕ) := by
  obtain ⟨S,hs,hsy,hpos,hNorm,hSet⟩ := positive_ellipsoid_representation T
  rw [hSet]
  have hsFeas : spectralSupport p w n a S := by
    cases p <;> simpa only [spectralSupport, hNorm] using hfeas
  exact positive_ellipsoid_volume_le _ hp w hw0 hw n hn hiso a ha S hs hsy hpos hsFeas

end LYZDirect

#print axioms LYZDirect.weighted_mean_support
#print axioms LYZDirect.isIsotropic_of_invariant
#print axioms LYZDirect.positive_ellipsoid_volume_le

#print axioms LYZDirect.positive_ellipsoid_representation
#print axioms LYZDirect.ellipsoid_volume_le

