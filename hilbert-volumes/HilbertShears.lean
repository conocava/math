import HilbertJacobian

/-! The rank-three cone coordinate automorphisms and their determinants.
The determinant-one proof uses conjugation of each shear to its own inverse
by changing the signs of an ambient coordinate block. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
namespace HilbertQ2
open Matrix
open scoped BigOperators Matrix
noncomputable section

def aL : X →ₗ[ℝ] ℝ where
  toFun := a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def bL : X →ₗ[ℝ] ℝ where
  toFun := b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def cL : X →ₗ[ℝ] ℝ where
  toFun := c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def qL : X →ₗ[ℝ] U ℝ where
  toFun := q
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def vL : X →ₗ[ℝ] Spin ℝ where
  toFun := v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def wL : X →ₗ[ℝ] Spin ℝ where
  toFun := w
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pointLin (la lb lc : X →ₗ[ℝ] ℝ) (lu : X →ₗ[ℝ] U ℝ)
    (lv lw : X →ₗ[ℝ] Spin ℝ) : X →ₗ[ℝ] X where
  toFun x := mkPoint (la x) (lb x) (lc x) (lu x) (lv x) (lw x)
  map_add' x y := point_ext (la.map_add _ _) (lb.map_add _ _) (lc.map_add _ _)
    (lu.map_add _ _) (lv.map_add _ _) (lw.map_add _ _)
  map_smul' r x := point_ext (la.map_smul _ _) (lb.map_smul _ _) (lc.map_smul _ _)
    (lu.map_smul _ _) (lv.map_smul _ _) (lw.map_smul _ _)

def dotL {ι : Type*} [Fintype ι] (z : ι→ℝ) : (ι→ℝ) →ₗ[ℝ] ℝ where
  toFun x := dot x z
  map_add' x y := add_dotProduct x y z
  map_smul' t x := smul_dotProduct t x z

def actionRightL (m : Bool) (z : Spin ℝ) : U ℝ →ₗ[ℝ] Spin ℝ where
  toFun x := action m x *ᵥ z
  map_add' x y := by rw [action_add, add_mulVec]
  map_smul' t x := by rw [action_smul, smul_mulVec]; rfl

def actionTransposeRightL (m : Bool) (z : Spin ℝ) : U ℝ →ₗ[ℝ] Spin ℝ where
  toFun x := (action m x)ᵀ *ᵥ z
  map_add' x y := by rw [action_add, transpose_add, add_mulVec]
  map_smul' t x := by rw [action_smul, transpose_smul, smul_mulVec]; rfl

def shearU (m : Bool) (α : U ℝ) : X →ₗ[ℝ] X :=
  pointLin aL (bL + (2:ℝ) • (dotL α).comp qL + sq α • aL) cL
    (qL + aL.smulRight α) vL (wL + (action m α).mulVecLin.comp vL)

def shearV (m : Bool) (β : Spin ℝ) : X →ₗ[ℝ] X :=
  pointLin aL bL (cL + (2:ℝ) • (dotL β).comp vL + sq β • aL)
    qL (vL + aL.smulRight β) (wL + (actionRightL m β).comp qL)

def shearW (m : Bool) (γ : Spin ℝ) : X →ₗ[ℝ] X :=
  pointLin aL bL (cL + (2:ℝ) • (dotL γ).comp wL + sq γ • bL)
    qL (vL + (actionTransposeRightL m γ).comp qL) (wL + bL.smulRight γ)

def reflectSecond : X →ₗ[ℝ] X := pointLin aL bL cL (-qL) vL (-wL)
def reflectLast : X →ₗ[ℝ] X := pointLin aL bL cL qL (-vL) (-wL)

theorem shearU_apply (m : Bool) (α : U ℝ) (x : X) :
    shearU m α x = mkPoint (a x) (b x + 2*dot (q x) α + sq α * a x) (c x)
      (q x + a x • α) (v x) (w x + action m α *ᵥ v x) := rfl

theorem shearV_apply (m : Bool) (β : Spin ℝ) (x : X) :
    shearV m β x = mkPoint (a x) (b x) (c x + 2*dot (v x) β + sq β * a x)
      (q x) (v x + a x • β) (w x + action m (q x) *ᵥ β) := rfl

theorem shearW_apply (m : Bool) (γ : Spin ℝ) (x : X) :
    shearW m γ x = mkPoint (a x) (b x) (c x + 2*dot (w x) γ + sq γ * b x)
      (q x) (v x + (action m (q x))ᵀ *ᵥ γ) (w x + b x • γ) := rfl

theorem reflectSecond_apply (x : X) :
    reflectSecond x = mkPoint (a x) (b x) (c x) (-q x) (v x) (-w x) := rfl
theorem reflectLast_apply (x : X) :
    reflectLast x = mkPoint (a x) (b x) (c x) (q x) (-v x) (-w x) := rfl

theorem sq_neg_real {ι : Type*} [Fintype ι] (z : ι→ℝ) : sq (-z) = sq z := by
  simp [sq, dot]

theorem action_neg_real (m : Bool) (u : U ℝ) : action m (-u) = -action m u := by
  simpa only [neg_one_smul] using action_smul m (-1:ℝ) u

theorem dot_symm {ι : Type*} [Fintype ι] (x y : ι → ℝ) : dot x y = dot y x := dotProduct_comm _ _
theorem dot_add_left {ι : Type*} [Fintype ι] (x y z : ι→ℝ) :
    dot (x+y) z = dot x z + dot y z := add_dotProduct ..
theorem dot_add_right {ι : Type*} [Fintype ι] (x y z : ι→ℝ) :
    dot x (y+z) = dot x y + dot x z := dotProduct_add ..
theorem dot_neg_left {ι : Type*} [Fintype ι] (x y : ι→ℝ) :
    dot (-x) y = -dot x y := neg_dotProduct ..
theorem dot_neg_right {ι : Type*} [Fintype ι] (x y : ι→ℝ) :
    dot x (-y) = -dot x y := dotProduct_neg ..
theorem dot_smul_left {ι : Type*} [Fintype ι] (t : ℝ) (x y : ι→ℝ) :
    dot (t • x) y = t * dot x y := smul_dotProduct ..
theorem dot_smul_right {ι : Type*} [Fintype ι] (t : ℝ) (x y : ι→ℝ) :
    dot x (t • y) = t * dot x y := dotProduct_smul ..

theorem shearU_inv (m : Bool) (α : U ℝ) :
    (shearU m (-α)).comp (shearU m α) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.id_apply, shearU_apply, a_mk, b_mk, c_mk, q_mk, v_mk, w_mk]
  apply point_ext <;>
    simp [dot_add_left,dot_neg_right,dot_neg_left,dot_smul_left,sq_neg_real,action_neg_real,neg_mulVec,smul_neg,sq] <;> ring

theorem shearV_inv (m : Bool) (β : Spin ℝ) :
    (shearV m (-β)).comp (shearV m β) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.id_apply, shearV_apply, a_mk, b_mk, c_mk, q_mk, v_mk, w_mk]
  apply point_ext <;>
    simp [dot_add_left,dot_neg_right,dot_neg_left,dot_smul_left,sq_neg_real,mulVec_neg,smul_neg,sq] <;> ring

theorem shearW_inv (m : Bool) (γ : Spin ℝ) :
    (shearW m (-γ)).comp (shearW m γ) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.id_apply, shearW_apply, a_mk, b_mk, c_mk, q_mk, v_mk, w_mk]
  apply point_ext <;>
    simp [dot_add_left,dot_neg_right,dot_neg_left,dot_smul_left,sq_neg_real,mulVec_neg,smul_neg,sq] <;> ring

theorem reflectSecond_sq : reflectSecond.comp reflectSecond = LinearMap.id := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.id_apply, reflectSecond_apply,
    a_mk,b_mk,c_mk,q_mk,v_mk,w_mk,neg_neg,point_eta]
theorem reflectLast_sq : reflectLast.comp reflectLast = LinearMap.id := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.id_apply, reflectLast_apply,
    a_mk,b_mk,c_mk,q_mk,v_mk,w_mk,neg_neg,point_eta]

theorem shearU_reflect (m : Bool) (α : U ℝ) :
    shearU m (-α) = reflectSecond.comp ((shearU m α).comp reflectSecond) := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, shearU_apply, reflectSecond_apply, a_mk,b_mk,c_mk,q_mk,v_mk,w_mk]
  apply point_ext <;>
    simp [dot_neg_left,dot_neg_right,sq_neg_real,action_neg_real,neg_mulVec,smul_neg,neg_add,add_comm]

theorem shearV_reflect (m : Bool) (β : Spin ℝ) :
    shearV m (-β) = reflectLast.comp ((shearV m β).comp reflectLast) := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, shearV_apply, reflectLast_apply, a_mk,b_mk,c_mk,q_mk,v_mk,w_mk]
  apply point_ext <;> simp [dot_neg_left,dot_neg_right,sq_neg_real,mulVec_neg,smul_neg,neg_add,add_comm]

theorem shearW_reflect (m : Bool) (γ : Spin ℝ) :
    shearW m (-γ) = reflectLast.comp ((shearW m γ).comp reflectLast) := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, shearW_apply, reflectLast_apply, a_mk,b_mk,c_mk,q_mk,v_mk,w_mk]
  apply point_ext <;> simp [dot_neg_left,dot_neg_right,sq_neg_real,mulVec_neg,smul_neg,neg_add,add_comm]

theorem abs_det_reflected_inverse (G G' R : X→ₗ[ℝ] X)
    (hi : G'.comp G = LinearMap.id) (hr : R.comp R = LinearMap.id)
    (href : G' = R.comp (G.comp R)) : |LinearMap.det G| = 1 := by
  have hr' : LinearMap.det R * LinearMap.det R = 1 := by
    rw [← LinearMap.det_comp,hr,LinearMap.det_id]
  have hdd : LinearMap.det G' = LinearMap.det G := by
    rw [href, LinearMap.det_comp, LinearMap.det_comp,
      mul_comm (LinearMap.det G) (LinearMap.det R), ← mul_assoc, hr', one_mul]
  have hg' : LinearMap.det G' * LinearMap.det G = 1 := by
    rw [← LinearMap.det_comp,hi,LinearMap.det_id]
  refine (sq_eq_sq₀ (abs_nonneg _) (by norm_num)).mp ?_
  rw [hdd] at hg'
  rw [sq_abs, pow_two, hg']
  norm_num

theorem abs_det_shearU (m : Bool) (α : U ℝ) : |LinearMap.det (shearU m α)| = 1 :=
  abs_det_reflected_inverse _ _ _ (shearU_inv m α) reflectSecond_sq (shearU_reflect m α)
theorem abs_det_shearV (m : Bool) (β : Spin ℝ) : |LinearMap.det (shearV m β)| = 1 :=
  abs_det_reflected_inverse _ _ _ (shearV_inv m β) reflectLast_sq (shearV_reflect m β)
theorem abs_det_shearW (m : Bool) (γ : Spin ℝ) : |LinearMap.det (shearW m γ)| = 1 :=
  abs_det_reflected_inverse _ _ _ (shearW_inv m γ) reflectLast_sq (shearW_reflect m γ)

def shearUE (m : Bool) (α : U ℝ) : X ≃ₗ[ℝ] X :=
  LinearEquiv.ofLinearMap (shearU m α) (shearU m (-α))
    (by simpa only [neg_neg] using shearU_inv m (-α)) (shearU_inv m α)
def shearVE (m : Bool) (β : Spin ℝ) : X ≃ₗ[ℝ] X :=
  LinearEquiv.ofLinearMap (shearV m β) (shearV m (-β))
    (by simpa only [neg_neg] using shearV_inv m (-β)) (shearV_inv m β)
def shearWE (m : Bool) (γ : Spin ℝ) : X ≃ₗ[ℝ] X :=
  LinearEquiv.ofLinearMap (shearW m γ) (shearW m (-γ))
    (by simpa only [neg_neg] using shearW_inv m (-γ)) (shearW_inv m γ)


theorem sq_add_real {ι : Type*} [Fintype ι] (x y : ι→ℝ) :
    sq (x+y) = sq x + 2 * dot x y + sq y := by
  unfold sq
  rw [dot_add_left, dot_add_right, dot_add_right, dot_symm y x]
  ring

theorem sq_action_transpose (m : Bool) (u : U ℝ) (z : Spin ℝ) :
    sq ((action m u)ᵀ *ᵥ z) = sq u * sq z := by
  change ((action m u)ᵀ *ᵥ z) ⬝ᵥ ((action m u)ᵀ *ᵥ z) =
    sq u * (z ⬝ᵥ z)
  rw [← Matrix.dotProduct_transpose_mulVec, Matrix.transpose_transpose,
    Matrix.mulVec_mulVec, action_gram' m u, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul]
  rfl

theorem dot_action_transpose (m : Bool) (u : U ℝ) (v w : Spin ℝ) :
    dot v ((action m u)ᵀ *ᵥ w) = dot (action m u *ᵥ v) w := by
  exact (Matrix.dotProduct_transpose_mulVec _ _ _).trans (dotProduct_comm _ _)

theorem second_shearU (m : Bool) (α : U ℝ) (x : X) (ha : a x ≠ 0) :
    secondSchur (shearU m α x) = secondSchur x := by
  simp only [secondSchur, shearU_apply, a_mk,b_mk,q_mk,sq_add_real,sq_smul_real,dot_smul_right]
  field_simp
  <;> ring

theorem second_shearV (m : Bool) (β : Spin ℝ) (x : X) :
    secondSchur (shearV m β x) = secondSchur x := rfl
theorem second_shearW (m : Bool) (γ : Spin ℝ) (x : X) :
    secondSchur (shearW m γ x) = secondSchur x := rfl

theorem residual_shearU (m : Bool) (α : U ℝ) (x : X) (ha : a x ≠ 0) :
    shearResidual m (shearU m α x) = shearResidual m x := by
  simp only [shearResidual, shearU_apply,a_mk,q_mk,v_mk,w_mk,action_add,action_smul,
    add_mulVec,Matrix.smul_mulVec,smul_add,smul_smul,inv_mul_cancel₀ ha,one_smul]
  abel

theorem residual_shearV (m : Bool) (β : Spin ℝ) (x : X) (ha : a x ≠ 0) :
    shearResidual m (shearV m β x) = shearResidual m x := by
  simp only [shearResidual, shearV_apply,a_mk,q_mk,v_mk,w_mk,
    mulVec_add,mulVec_smul,smul_add,smul_smul,inv_mul_cancel₀ ha,one_smul]
  abel

theorem residual_shearW (m : Bool) (γ : Spin ℝ) (x : X) :
    shearResidual m (shearW m γ x) =
      shearResidual m x + secondSchur x • γ := by
  simp only [shearResidual, shearW_apply,a_mk,q_mk,v_mk,w_mk, mulVec_add,
    mulVec_mulVec, action_gram',smul_mulVec,one_mulVec,smul_add,smul_smul,
    secondSchur,sub_smul]
  rw [show (a x)⁻¹ * sq (q x) = sq (q x) / a x by ring]
  abel

theorem third_shearU (m : Bool) (α : U ℝ) (x : X) (ha : a x ≠ 0) :
    thirdSchur m (shearU m α x) = thirdSchur m x := by
  unfold thirdSchur
  rw [second_shearU m α x ha, residual_shearU m α x ha]
  rfl

theorem third_shearV (m : Bool) (β : Spin ℝ) (x : X) (ha : a x ≠ 0) :
    thirdSchur m (shearV m β x) = thirdSchur m x := by
  unfold thirdSchur
  rw [second_shearV, residual_shearV m β x ha]
  simp only [shearV_apply,a_mk,c_mk,v_mk,sq_add_real,sq_smul_real,dot_smul_right]
  field_simp
  <;> ring

theorem third_shearW (m : Bool) (γ : Spin ℝ) (x : X) (ha : a x ≠ 0)
    (hq : secondSchur x ≠ 0) :
    thirdSchur m (shearW m γ x) = thirdSchur m x := by
  have H1 :
      sq (shearResidual m (shearW m γ x))/(secondSchur (shearW m γ x)) =
      sq (shearResidual m x)/(secondSchur x) + 2*dot (shearResidual m x) γ +
        secondSchur x * sq γ := by
    rw [second_shearW, residual_shearW, sq_add_real, sq_smul_real, dot_smul_right]
    field_simp <;> ring
  have H2 :
      c (shearW m γ x) - sq (v (shearW m γ x))/(a (shearW m γ x)) =
      c x - sq (v x)/(a x) + 2*dot (shearResidual m x) γ + secondSchur x * sq γ := by
    simp only [shearW_apply,c_mk,a_mk,v_mk,sq_add_real,sq_action_transpose,dot_action_transpose,
      shearResidual,sub_eq_add_neg,dot_add_left,dot_neg_left,dot_smul_left,secondSchur]
    field_simp <;> ring
  unfold thirdSchur
  rw [H1, H2]
  ring

def scaleDiagonal (r s t : ℝ) : X →ₗ[ℝ] X :=
  pointLin ((r*r) • aL) ((s*s) • bL) ((t*t) • cL)
    ((r*s) • qL) ((r*t) • vL) ((s*t) • wL)

theorem scaleDiagonal_apply (r s t : ℝ) (x : X) :
    scaleDiagonal r s t x = mkPoint ((r*r)*a x) ((s*s)*b x) ((t*t)*c x)
      ((r*s) • q x) ((r*t) • v x) ((s*t) • w x) := rfl

theorem scaleDiagonal_comp (r s t u v w : ℝ) :
    (scaleDiagonal r s t).comp (scaleDiagonal u v w) =
      scaleDiagonal (r*u) (s*v) (t*w) := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply,scaleDiagonal_apply,a_mk,b_mk,c_mk,q_mk,v_mk,w_mk]
  apply point_ext <;> simp only [a_mk,b_mk,c_mk,q_mk,v_mk,w_mk,smul_smul]
  · ring
  · ring
  · ring
  · congr 1; ring
  · congr 1; ring
  · congr 1; ring

theorem scaleDiagonal_one : scaleDiagonal 1 1 1 = LinearMap.id := by
  apply LinearMap.ext
  intro x
  simp [scaleDiagonal_apply,point_eta]

def scaleDiagonalE (r s t : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) : X ≃ₗ[ℝ] X :=
  LinearEquiv.ofLinearMap (scaleDiagonal r s t) (scaleDiagonal r⁻¹ s⁻¹ t⁻¹)
    (by rw [scaleDiagonal_comp, mul_inv_cancel₀ hr, mul_inv_cancel₀ hs, mul_inv_cancel₀ ht,
            scaleDiagonal_one])
    (by rw [scaleDiagonal_comp, inv_mul_cancel₀ hr, inv_mul_cancel₀ hs, inv_mul_cancel₀ ht,
            scaleDiagonal_one])

theorem second_diagonal (r s t : ℝ) (hr : r ≠ 0) (x : X) :
    secondSchur (scaleDiagonal r s t x) = (s*s)*secondSchur x := by
  simp only [secondSchur,scaleDiagonal_apply,a_mk,b_mk,q_mk,sq_smul_real]
  by_cases ha : a x = 0
  · simp [ha]
  field_simp
  <;> ring

theorem residual_diagonal (m : Bool) (r s t : ℝ) (hr : r ≠ 0) (x : X) :
    shearResidual m (scaleDiagonal r s t x) = (s*t) • shearResidual m x := by
  simp only [shearResidual,scaleDiagonal_apply,a_mk,q_mk,v_mk,w_mk,action_smul,
    smul_mulVec,mulVec_smul,smul_smul,smul_sub]
  congr 1
  · congr 1
    by_cases ha : a x = 0
    · simp [ha]
    · field_simp
      <;> ring

theorem third_diagonal (m : Bool) (r s t : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) (x : X) :
    thirdSchur m (scaleDiagonal r s t x) = (t*t)*thirdSchur m x := by
  unfold thirdSchur
  rw [second_diagonal _ _ _ hr, residual_diagonal m _ _ _ hr]
  simp only [scaleDiagonal_apply,a_mk,v_mk,c_mk,sq_smul_real]
  have help (p z d : ℝ) (hp : p ≠ 0) :
      (p*t*(p*t)*z)/(p*p*d) = (t*t)*(z/d) := by
    by_cases hd : d = 0
    · simp [hd]
    · field_simp
      <;> ring
  rw [help r _ _ hr, help s _ _ hs]
  ring

abbrev SchurCriterion : Prop :=
  ∀ (m : Bool) (x : X), x∈cone m ↔ 0 < a x ∧ 0 < secondSchur x ∧ 0 < thirdSchur m x

theorem shearU_mem (hc : SchurCriterion) (m : Bool) (α : U ℝ) (x : X) :
    shearU m α x ∈ cone m ↔ x ∈ cone m := by
  rw [hc, hc]
  have ha : a (shearU m α x) = a x := rfl
  rw [ha]
  by_cases h : 0 < a x
  · rw [second_shearU _ _ _ h.ne', third_shearU _ _ _ h.ne']
  · simp [h]

theorem shearV_mem (hc : SchurCriterion) (m : Bool) (β : Spin ℝ) (x : X) :
    shearV m β x ∈ cone m ↔ x ∈ cone m := by
  rw [hc, hc]
  have ha : a (shearV m β x) = a x := rfl
  rw [ha,second_shearV]
  by_cases h : 0 < a x
  · rw [third_shearV _ _ _ h.ne']
  · simp [h]

theorem shearW_mem (hc : SchurCriterion) (m : Bool) (γ : Spin ℝ) (x : X) :
    shearW m γ x ∈ cone m ↔ x ∈ cone m := by
  rw [hc, hc]
  have ha : a (shearW m γ x) = a x := rfl
  rw [ha,second_shearW]
  by_cases h : 0 < a x
  · by_cases hq : 0 < secondSchur x
    · rw [third_shearW _ _ _ h.ne' hq.ne']
    · simp [hq]
  · simp [h]

theorem diagonal_mem (hc : SchurCriterion) (m : Bool) (r s t : ℝ)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (x : X) :
    scaleDiagonal r s t x ∈ cone m ↔ x ∈ cone m := by
  rw [hc, hc, second_diagonal _ _ _ hr.ne', third_diagonal _ _ _ _ hr.ne' hs.ne']
  have H : a (scaleDiagonal r s t x) = (r*r)*a x := rfl
  rw [H, mul_pos_iff_of_pos_left (mul_pos hr hr), mul_pos_iff_of_pos_left (mul_pos hs hs),
    mul_pos_iff_of_pos_left (mul_pos ht ht)]

def eliminate (m : Bool) (x : X) : X ≃ₗ[ℝ] X :=
  (shearUE m (-(a x)⁻¹ • q x)).trans
    ((shearVE m (-(a x)⁻¹ • v x)).trans
      (shearWE m (-(secondSchur x)⁻¹ • shearResidual m x)))

theorem eliminate_apply (m : Bool) (x y : X) :
    eliminate m x y =
      shearW m (-(secondSchur x)⁻¹ • shearResidual m x)
        (shearV m (-(a x)⁻¹ • v x) (shearU m (-(a x)⁻¹ • q x) y)) := rfl

theorem scalar_cancel {P : Type*} [AddCommGroup P] [Module ℝ P]
    (r : ℝ) (hr : r ≠ 0) (u : P) : u + r • (-r⁻¹ • u) = 0 := by
  rw [smul_smul,mul_neg,mul_inv_cancel₀ hr,neg_one_smul,add_neg_cancel]

theorem eliminate_diagonal (m : Bool) (x : X) (ha : a x ≠ 0) (hq : secondSchur x ≠ 0) :
    eliminate m x x = mkPoint (a x) (secondSchur x) (thirdSchur m x) 0 0 0 := by
  let α : U ℝ := -(a x)⁻¹ • q x
  let β : Spin ℝ := -(a x)⁻¹ • v x
  let γ : Spin ℝ := -(secondSchur x)⁻¹ • shearResidual m x
  let y := shearU m α x
  let z := shearV m β y
  let p := shearW m γ z
  have ya : a y = a x := by simp only [y,shearU_apply,a_mk]
  have za : a z = a x := by simpa only [z,shearV_apply,a_mk] using ya
  have pa : a p = a x := by simpa only [p,shearW_apply,a_mk] using za
  have yu : q y = 0 := by
    simpa only [y,shearU_apply,q_mk,α] using scalar_cancel _ ha (q x)
  have zu : q z = 0 := by simpa only [z,shearV_apply,q_mk] using yu
  have pu : q p = 0 := by simpa only [p,shearW_apply,q_mk] using zu
  have zv : v z = 0 := by
    simp only [z,shearV_apply,v_mk,ya,β]
    have hv : v y = v x := by simp only [y,shearU_apply,v_mk]
    rw [hv]
    exact scalar_cancel _ ha (v x)
  have pv : v p = 0 := by
    change v z + (action m (q z))ᵀ *ᵥ γ = 0
    rw [zv, zu, action_zero, transpose_zero, zero_mulVec,add_zero]
  have yq : secondSchur y = secondSchur x := second_shearU m α x ha
  have zq : secondSchur z = secondSchur x := (second_shearV m β y).trans yq
  have pq : secondSchur p = secondSchur x := (second_shearW m γ z).trans zq
  have pb : b p = secondSchur x := by
    simpa [secondSchur, pu, sq, dot] using pq
  have zb : b z = secondSchur x := by simpa only [p,shearW_apply,b_mk] using pb
  have rwz : shearResidual m z = shearResidual m x :=
    (residual_shearV m β y (by rwa [ya])).trans (residual_shearU m α x ha)
  have hzw : w z = shearResidual m x := by
    simpa [shearResidual,zv] using rwz
  have pw : w p = 0 := by
    change w z + b z • γ = 0
    rw [hzw,zb]
    exact scalar_cancel _ hq _
  have yz : thirdSchur m y = thirdSchur m x := third_shearU m α x ha
  have zz : thirdSchur m z = thirdSchur m x := (third_shearV m β y (by rwa [ya])).trans yz
  have pz : thirdSchur m p = thirdSchur m x := (third_shearW m γ z (by rwa [za]) (by rwa [zq])).trans zz
  have pc : c p = thirdSchur m x := by
    simpa [thirdSchur, shearResidual, pv, pw, sq, dot] using pz
  change p = _
  exact point_ext pa pb pc pu pv pw

theorem eliminate_preserves (hc : SchurCriterion) (m : Bool) (x y : X) :
    eliminate m x y ∈ cone m ↔ y ∈ cone m := by
  rw [eliminate_apply, shearW_mem hc, shearV_mem hc, shearU_mem hc]

theorem eliminate_abs_det (m : Bool) (x : X) :
    |LinearMap.det (eliminate m x).toLinearMap| = 1 := by
  change |LinearMap.det
    ((shearW m (-(secondSchur x)⁻¹ • shearResidual m x)).comp
      ((shearV m (-(a x)⁻¹ • v x)).comp (shearU m (-(a x)⁻¹ • q x))))| = 1
  simp [LinearMap.det_comp, abs_mul, abs_det_shearU, abs_det_shearV, abs_det_shearW]

theorem eliminate_inv_abs_det (m : Bool) (x : X) :
    |LinearMap.det (eliminate m x).symm.toLinearMap| = 1 := by
  let e := eliminate m x
  have hh : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro y
    exact e.symm_apply_apply y
  have h := congrArg (fun f : X →ₗ[ℝ] X => |LinearMap.det f|) hh
  change |LinearMap.det (e.symm.toLinearMap.comp e.toLinearMap)| = |LinearMap.det LinearMap.id| at h
  rw [LinearMap.det_comp, abs_mul, LinearMap.det_id, abs_one] at h
  have he : |LinearMap.det e.toLinearMap| = 1 := eliminate_abs_det m x
  rw [he, mul_one] at h
  exact h

def fromCenter (m : Bool) (x : X) (ha : 0 < a x)
    (hq : 0 < secondSchur x) (hz : 0 < thirdSchur m x) : X ≃ₗ[ℝ] X :=
  (scaleDiagonalE (Real.sqrt (a x)) (Real.sqrt (secondSchur x)) (Real.sqrt (thirdSchur m x))
    (Real.sqrt_pos.mpr ha).ne' (Real.sqrt_pos.mpr hq).ne' (Real.sqrt_pos.mpr hz).ne').trans
    (eliminate m x).symm

theorem fromCenter_o (m : Bool) (x : X) (ha : 0 < a x)
    (hq : 0 < secondSchur x) (hz : 0 < thirdSchur m x) : fromCenter m x ha hq hz o = x := by
  have he := eliminate_diagonal m x ha.ne' hq.ne'
  change (eliminate m x).symm (scaleDiagonal _ _ _ o) = x
  apply (eliminate m x).injective
  rw [LinearEquiv.apply_symm_apply,he,scaleDiagonal_apply]
  simp [o, Real.mul_self_sqrt, ha.le,hq.le,hz.le]

theorem fromCenter_preserves (hc : SchurCriterion) (m : Bool) (x : X) (ha : 0 < a x)
    (hq : 0 < secondSchur x) (hz : 0 < thirdSchur m x) (y : X) :
    fromCenter m x ha hq hz y ∈ cone m ↔ y ∈ cone m := by
  change (eliminate m x).symm (scaleDiagonal _ _ _ y) ∈ cone m ↔ _
  rw [← eliminate_preserves hc m x, LinearEquiv.apply_symm_apply]
  exact diagonal_mem hc m _ _ _ (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hq) (Real.sqrt_pos.mpr hz) y

theorem fromCenter_abs_det (m : Bool) (x : X) (ha : 0 < a x)
    (hq : 0 < secondSchur x) (hz : 0 < thirdSchur m x) :
    |LinearMap.det (fromCenter m x ha hq hz).toLinearMap| =
      |LinearMap.det (scaleDiagonal (Real.sqrt (a x)) (Real.sqrt (secondSchur x)) (Real.sqrt (thirdSchur m x)))| := by
  change |LinearMap.det ((eliminate m x).symm.toLinearMap.comp (scaleDiagonal _ _ _))| = _
  rw [LinearMap.det_comp, abs_mul, eliminate_inv_abs_det, one_mul]

theorem matchedAutomorphisms_of_schur (hc : SchurCriterion) : MatchedAutomorphisms := by
  intro x hx hτ
  obtain ⟨ha,hq,hz⟩ := (hc false x).mp hx
  have hx' := (in_cone_transport x).mpr hx
  obtain ⟨ha',hq',hz'⟩ := (hc true _).mp hx'
  refine ⟨fromCenter false x ha hq hz, fromCenter true (transport x) ha' hq' hz',
    fromCenter_o _ _ _ _ _, fromCenter_o _ _ _ _ _,
    fromCenter_preserves hc _ _ _ _ _, fromCenter_preserves hc _ _ _ _ _, ?_⟩
  rw [fromCenter_abs_det, fromCenter_abs_det, secondSchur_orbit, thirdSchur_orbit]
  rfl

#print axioms matchedAutomorphisms_of_schur

#print axioms abs_det_shearU
#print axioms abs_det_shearV
#print axioms abs_det_shearW
end
end HilbertQ2
