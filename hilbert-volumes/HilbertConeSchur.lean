import HilbertSchurWeight
import HilbertCubicTensor
import Mathlib.Algebra.Order.Star.Real

/-! Strict positivity of the two explicit pencils, by elementary Schur complements. -/
namespace HilbertQ2
open Matrix
open scoped Matrix BigOperators
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

noncomputable def schurH (x : Point ℝ) : ℝ := a x * b x - sq (q x)
noncomputable def schurF (m : Bool) (x : Point ℝ) : ℝ :=
  b x * sq (v x) + a x * sq (w x) - 2 * triAction m (q x) (v x) (w x)

theorem cubic_schur (m : Bool) (x : Point ℝ) :
    cubicD m x = schurH x * c x - schurF m x := by
  unfold cubicD schurH schurF; ring

private theorem pd_schur {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (D : Matrix κ κ ℝ) (hA : A.PosDef) :
    (fromBlocks A B Bᵀ D).PosDef ↔ (D - Bᵀ * A⁻¹ * B).PosDef := by
  letI := hA.isUnit.invertible
  have he : (fromBlocks A B Bᵀ D).det = A.det * (D - Bᵀ * A⁻¹ * B).det := by
    rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
  have hn : (fromBlocks A B Bᵀ D).PosSemidef ↔ (D - Bᵀ * A⁻¹ * B).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosDef.fromBlocks₁₁ B D hA)
  constructor
  · intro h
    have hdet := h.det_pos.ne'
    rw [he] at hdet
    exact ((hn.mp h.posSemidef).posDef_iff_det_ne_zero).2
      (fun hs => hdet (by rw [hs, mul_zero]))
  · intro h
    exact ((hn.mpr h.posSemidef).posDef_iff_det_ne_zero).2
      (he ▸ mul_ne_zero hA.det_pos.ne' h.det_pos.ne')

private theorem real_smul_one_pd {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (r : ℝ) : (r • (1 : Matrix ι ι ℝ)).PosDef ↔ 0 < r := by
  have he : r • (1 : Matrix ι ι ℝ) = Matrix.diagonal (fun _ : ι => r) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply,Matrix.diagonal_apply,h]
  rw [he]
  exact ⟨fun h => (Matrix.posDef_diagonal_iff.mp h) (Classical.choice inferInstance),
    fun hr => Matrix.PosDef.diagonal (fun _ => hr)⟩

private theorem real_smul_one_inv {ι : Type} [Fintype ι] [DecidableEq ι]
    (r : ℝ) (hr : r ≠ 0) :
    (r • (1 : Matrix ι ι ℝ))⁻¹ = r⁻¹ • (1 : Matrix ι ι ℝ) := by
  apply Matrix.inv_eq_right_inv
  simp [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hr]

private theorem top_left_diag (m : Bool) (x : Point ℝ) (i : Fin 8) :
    upperBlock m x (Sum.inl i) (Sum.inl i) = a x := by
  simp [upperBlock]

theorem upperBlock_posDef_iff (m : Bool) (x : Point ℝ) :
    (upperBlock m x).PosDef ↔ 0 < a x ∧ 0 < schurH x := by
  let A := action m (q x)
  have aux (ha : 0 < a x) : (upperBlock m x).PosDef ↔ 0 < schurH x := by
    have h0 : (a x • (1 : Matrix (Fin 8) (Fin 8) ℝ)).PosDef :=
      (real_smul_one_pd _).2 ha
    have he : b x • (1 : Matrix (Fin 8) (Fin 8) ℝ) -
        (Aᵀ)ᵀ * (a x • (1 : Matrix (Fin 8) (Fin 8) ℝ))⁻¹ * Aᵀ =
          (schurH x / a x) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
      rw [real_smul_one_inv _ ha.ne']
      simp only [Matrix.transpose_transpose, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      change b x • (1 : Matrix (Fin 8) (Fin 8) ℝ) -
        (a x)⁻¹ • (action m (q x) * (action m (q x))ᵀ) =
        (schurH x / a x) • (1 : Matrix (Fin 8) (Fin 8) ℝ)
      rw [action_gram', smul_smul, ← sub_smul]
      congr 1
      unfold schurH
      field_simp
    have hv := pd_schur ((a x) • (1 : Matrix (Fin 8) (Fin 8) ℝ)) Aᵀ
        ((b x) • (1 : Matrix (Fin 8) (Fin 8) ℝ)) h0
    rw [he, real_smul_one_pd, div_pos_iff_of_pos_right ha, Matrix.transpose_transpose] at hv
    exact hv
  constructor
  · intro ht
    have ha : 0 < a x := by simpa only [top_left_diag] using ht.diag_pos (i := Sum.inl 0)
    exact ⟨ha, (aux ha).1 ht⟩
  · rintro ⟨ha, h⟩
    exact (aux ha).2 h

noncomputable def upperAdj (m : Bool) (x : Point ℝ) : Matrix SIdx SIdx ℝ :=
  fromBlocks (b x • 1) (-(action m (q x))ᵀ) (-(action m (q x))) (a x • 1)

theorem upper_mul_adj (m : Bool) (x : Point ℝ) :
    upperBlock m x * upperAdj m x = schurH x • 1 := by
  rw [upperBlock, upperAdj, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  simp only [Matrix.fromBlocks_smul, smul_zero, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_neg, Matrix.mul_neg, Matrix.neg_mul, action_gram, action_gram',
    smul_smul, add_neg_cancel, neg_add_cancel, ← sub_eq_add_neg, ← sub_smul, schurH, mul_comm (b x)]
  congr 1
  rw [← sub_eq_neg_add, ← sub_smul]

theorem upper_inv (m : Bool) (x : Point ℝ) (h : schurH x ≠ 0) :
    (upperBlock m x)⁻¹ = (schurH x)⁻¹ • upperAdj m x := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_smul, upper_mul_adj, smul_smul, inv_mul_cancel₀ h, one_smul]

private theorem dot_neg_right_c (v w : Spin ℝ) : dot v (-w) = -dot v w := by
  rw [← neg_one_smul ℝ w, dot_smul_right_c, neg_one_mul]

theorem col_adj_col (m : Bool) (x : Point ℝ) :
    (colBlock x)ᵀ * upperAdj m x * colBlock x = fun _ _ => schurF m x := by
  ext i j
  cases i
  cases j
  have hx (z : Matrix SIdx Unit ℝ) :
      ((colBlock x)ᵀ * z) () () =
        dot (v x) (fun i => z (Sum.inl i) ()) + dot (w x) (fun i => z (Sum.inr i) ()) := by
    simp [Matrix.mul_apply, Matrix.transpose_apply, colBlock, Fintype.sum_sum_type, dot]
  have hg (A : Matrix SIdx SIdx ℝ) (i : SIdx) :
      (A * colBlock x) i () = (A *ᵥ Sum.elim (v x) (w x)) i := by rfl
  simp only [Matrix.mul_assoc, hx, hg, upperAdj, Matrix.fromBlocks_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec, Function.comp_def, Sum.elim_inl,
    Sum.elim_inr, dot_add_right_c, dot_smul_right_c, dot_neg_right_c]
  unfold schurF
  rw [triAction_v_transpose]
  have ht : dot (v x) ((action m (q x))ᵀ *ᵥ w x) =
      dot (w x) (action m (q x) *ᵥ v x) := by
    rw [dot_swap, ← triAction_v_transpose]
    rfl
  rw [← ht, dot_swap ((action m (q x))ᵀ *ᵥ w x)]
  unfold sq
  ring

theorem cone_iff_cubic (m : Bool) (x : Point ℝ) :
    x ∈ cone m ↔ 0 < a x ∧ 0 < schurH x ∧ 0 < cubicD m x := by
  have aux (ha : 0 < a x) (hh : 0 < schurH x) : x ∈ cone m ↔ 0 < cubicD m x := by
    have hU := (upperBlock_posDef_iff m x).2 ⟨ha,hh⟩
    let Z : Matrix Unit Unit ℝ := fun _ _ => c x
    have he : Z - (colBlock x)ᵀ * (upperBlock m x)⁻¹ * colBlock x =
        (cubicD m x / schurH x) • (1 : Matrix Unit Unit ℝ) := by
      rw [upper_inv _ _ hh.ne', Matrix.mul_smul, Matrix.smul_mul, col_adj_col]
      ext i j
      cases i; cases j
      trans c x - (schurH x)⁻¹ * schurF m x
      · rfl
      · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ite_true, mul_one]
        rw [cubic_schur]
        field_simp <;> ring
    have hpd := pd_schur _ (colBlock x) Z hU
    rw [he, real_smul_one_pd, div_pos_iff_of_pos_right hh] at hpd
    exact hpd
  constructor
  · intro h
    have hi : (upperBlock m x).PosDef := by
      have hm : (pencil m x).PosDef := h
      have := hm.submatrix (Sum.inl_injective : Function.Injective (Sum.inl : SIdx → PIdx))
      exact this
    obtain ⟨ha, hh⟩ := (upperBlock_posDef_iff m x).1 hi
    exact ⟨ha,hh,(aux ha hh).1 h⟩
  · rintro ⟨ha,hh,hD⟩
    exact (aux ha hh).2 hD

theorem sq_action_vec (m : Bool) (u : U ℝ) (v : Spin ℝ) :
    sq (action m u *ᵥ v) = sq u * sq v := by
  change (action m u *ᵥ v) ⬝ᵥ (action m u *ᵥ v) = _
  rw [← Matrix.dotProduct_transpose_mulVec,Matrix.mulVec_mulVec,action_gram,
      Matrix.smul_mulVec,Matrix.one_mulVec]
  exact dot_smul_right_c _ _ _

theorem sq_sub_smul (x y : Spin ℝ) (r : ℝ) :
    sq (x-r • y) = sq x - 2*r*dot x y + r^2*sq y := by
  simp only [sq, sub_eq_add_neg, ← neg_smul, dot_add_left_c, dot_add_right_c,
    dot_smul_left_c, dot_smul_right_c, dot_swap y x]
  ring

theorem schurH_eq (x : Point ℝ) (ha : a x ≠ 0) : secondSchur x = schurH x / a x := by
  unfold secondSchur schurH
  field_simp

theorem cubicD_thirdSchur (m : Bool) (x : Point ℝ) (ha : a x ≠ 0) (hh : schurH x ≠ 0) :
    cubicD m x = schurH x * thirdSchur m x := by
  rw [cubic_schur]
  unfold schurF thirdSchur shearResidual
  rw [schurH_eq x ha, sq_sub_smul, sq_action_vec]
  unfold triAction
  field_simp
  unfold schurH
  ring

theorem cone_iff_schur (m : Bool) (x : Point ℝ) :
    x ∈ cone m ↔ 0 < a x ∧ 0 < secondSchur x ∧ 0 < thirdSchur m x := by
  rw [cone_iff_cubic]
  constructor
  · rintro ⟨ha,hh,hD⟩
    rw [schurH_eq x ha.ne']
    have hz : 0 < thirdSchur m x := by
      rw [cubicD_thirdSchur m x ha.ne' hh.ne'] at hD
      exact pos_of_mul_pos_right hD hh.le
    exact ⟨ha,div_pos hh ha,hz⟩
  · rintro ⟨ha,hq,hz⟩
    rw [schurH_eq x ha.ne', div_pos_iff_of_pos_right ha] at hq
    rw [cubicD_thirdSchur m x ha.ne' hq.ne']
    exact ⟨ha,hq,mul_pos hq hz⟩

/-- Completion of the last square at the degenerate upper boundary. -/
theorem schurF_square (m : Bool) (x : Point ℝ) :
    sq (w x - (a x)⁻¹ • (action m (q x) *ᵥ v x)) * (a x)^2 =
      a x * schurF m x - schurH x * sq (v x) ∨ a x = 0 := by
  by_cases ha : a x = 0
  · exact Or.inr ha
  · apply Or.inl
    rw [sq_sub_smul, sq_action_vec]
    unfold schurH schurF triAction
    field_simp
    ring

end HilbertQ2
#print axioms HilbertQ2.cone_iff_cubic
#print axioms HilbertQ2.cone_iff_schur

