import HilbertRadial
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! The pointwise rotation acts only on the last eight coordinates of
the 22-dimensional chart. Fubini proves volume preservation despite the
discontinuity at u=0. The module also packages the measurable change of
variables for any orbit-matched density. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option warningAsError true
namespace HilbertQ2
open Set Matrix MeasureTheory
open scoped BigOperators Matrix ENNReal
noncomputable section

local instance {ι κ : Type*} : MeasurableSpace (Matrix ι κ ℝ) :=
  inferInstanceAs (MeasurableSpace (ι → κ → ℝ))

theorem det_abs_of_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (h : Aᵀ * A = 1) : |A.det| = 1 := by
  have H := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← pow_two] at H
  refine (sq_eq_sq₀ (abs_nonneg _) (by norm_num)).mp ?_
  rw [sq_abs, H]
  norm_num

theorem orthogonal_volume {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (h : Aᵀ*A=1) :
    Measure.map (A *ᵥ ·) volume = volume := by
  have ha := det_abs_of_gram A h
  have hn : A.det ≠ 0 := fun hz => by simp [hz] at ha
  change Measure.map A.mulVecLin volume = volume
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hn, abs_inv, ha, inv_one, ENNReal.ofReal_one, one_smul]

theorem continuous_action (m : Bool) : Continuous (action m : U ℝ → Matrix (Fin 8) (Fin 8) ℝ) := by
  let L : U ℝ →ₗ[ℝ] Matrix (Fin 8) (Fin 8) ℝ :=
    { toFun := action m, map_add' := action_add m, map_smul' := action_smul m }
  exact L.continuous_of_finiteDimensional

theorem continuous_sq_u : Continuous (sq : U ℝ → ℝ) := by
  unfold sq dot
  fun_prop

theorem measurable_rotation : Measurable rotation := by
  unfold rotation
  apply Measurable.ite
  · exact isClosed_singleton.measurableSet
  · exact measurable_const
  · apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    have he (m : Bool) (i j : Fin 8) : Continuous (fun u : U ℝ => action m u i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp (continuous_action m))
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
    apply Measurable.mul continuous_sq_u.measurable.inv
    apply Finset.measurable_sum
    intro k hk
    exact (he _ _ _).measurable.mul (he _ _ _).measurable

section Fiber
variable {Y ι : Type*} [MeasurableSpace Y] [Fintype ι] [DecidableEq ι]
def applyFiber (A : Y → Matrix ι ι ℝ) (x : Y × (ι → ℝ)) : Y × (ι → ℝ) :=
  (x.1, A x.1 *ᵥ x.2)

theorem measurable_applyFiber (A : Y → Matrix ι ι ℝ) (hA : Measurable A) :
    Measurable (applyFiber A) := by
  refine measurable_fst.prodMk (Measurable.of_eval (fun i => ?_))
  unfold mulVec dotProduct
  apply Finset.measurable_sum
  intro j hj
  have h1 : Measurable (fun p : Y × (ι→ℝ) => A p.1 i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hA.comp measurable_fst))
  exact h1.mul ((measurable_pi_apply j).comp measurable_snd)

def fiberEquiv (A : Y → Matrix ι ι ℝ) (hA : Measurable A)
    (h : ∀ y, (A y)ᵀ*A y=1) (h' : ∀ y, A y*(A y)ᵀ=1) :
    Y × (ι→ℝ) ≃ᵐ Y × (ι→ℝ) where
  toEquiv :=
  { toFun := applyFiber A
    invFun := applyFiber (fun y => (A y)ᵀ)
    left_inv := fun ⟨y,z⟩ => by simp [applyFiber, mulVec_mulVec, h, Matrix.one_mulVec]
    right_inv := fun ⟨y,z⟩ => by simp [applyFiber, mulVec_mulVec, h', Matrix.one_mulVec] }
  measurable_toFun := measurable_applyFiber A hA
  measurable_invFun := measurable_applyFiber _ (Measurable.of_eval fun i =>
    Measurable.of_eval fun j =>
      (measurable_pi_apply i).comp ((measurable_pi_apply j).comp hA))

/-- Fubini for a measurable family of orthogonal transformations of the fibers. -/
theorem fiber_preserving (μ : Measure Y) [SigmaFinite μ]
    (A : Y → Matrix ι ι ℝ) (hA : Measurable A) (h : ∀ y, (A y)ᵀ * A y = 1) :
    MeasurePreserving (applyFiber A) (μ.prod volume) (μ.prod volume) := by
  refine ⟨measurable_applyFiber A hA, Measure.ext (fun s hs => ?_)⟩
  rw [Measure.map_apply (measurable_applyFiber A hA) hs,
    Measure.prod_apply ((measurable_applyFiber A hA) hs), Measure.prod_apply hs]
  apply lintegral_congr
  intro y
  have hs' : MeasurableSet ((Prod.mk y) ⁻¹' s) :=
    hs.preimage ((measurable_const : Measurable (fun _ : ι → ℝ => y)).prodMk measurable_id)
  have hh := congrArg (fun m : Measure (ι→ℝ) => m ((Prod.mk y) ⁻¹' s)) (orthogonal_volume (A y) (h y))
  change Measure.map (A y).mulVecLin volume ((Prod.mk y) ⁻¹' s) =
    volume ((Prod.mk y) ⁻¹' s) at hh
  rw [Measure.map_apply (A y).mulVecLin.continuous_on_pi.measurable hs'] at hh
  exact hh

end Fiber

def readU (x : SliceBase → ℝ) : U ℝ := fun i => x (Sum.inr (Sum.inl i))
theorem measurable_readU : Measurable readU :=
  Measurable.of_eval (fun i => measurable_pi_apply (Sum.inr (Sum.inl i)))

def orbitEquiv : Slice ℝ ≃ᵐ Slice ℝ :=
  fiberEquiv (rotation ∘ readU) (measurable_rotation.comp measurable_readU)
    (fun y => rotation_gram (readU y)) (fun y => rotation_gram' (readU y))

theorem orbit_preserving : MeasurePreserving orbitEquiv volume volume := by
  rw [Measure.volume_eq_prod]
  exact fiber_preserving volume _ (measurable_rotation.comp measurable_readU)
    (fun y => rotation_gram (readU y))

def affineChart (z : Slice ℝ) : Point ℝ := o + makeTangential z

theorem chart_orbit (z : Slice ℝ) :
    affineChart (orbitEquiv z) = transport (affineChart z) := by
  apply point_ext
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change (0 : Spin ℝ) + rotation (readU z.1) *ᵥ z.2 =
      rotation ((0 : U ℝ) + readU z.1) *ᵥ ((0 : Spin ℝ) + z.2)
    simp

theorem tangent_orbit (z : Slice ℝ) :
    makeTangential (orbitEquiv z) = transport (makeTangential z) := by
  apply point_ext <;> rfl

def centeredBall (m : Bool) (r : ℝ) : Set (Slice ℝ) :=
  {z | affineChart z ∈ cone m ∧ hilbertDistance m o (affineChart z) < r}

def centerIndicatrix (m : Bool) : Set (Slice ℝ) :=
  {z | hilbertTangentNorm m o (makeTangential z) < 1}

theorem preimage_centeredBall (r : ℝ) :
    orbitEquiv ⁻¹' centeredBall true r = centeredBall false r := by
  ext z
  change (affineChart (orbitEquiv z) ∈ cone true ∧
    hilbertDistance true o (affineChart (orbitEquiv z)) < r) ↔ _
  rw [chart_orbit, in_cone_transport, ← hilbertDistance_center]
  rfl

theorem preimage_centerIndicatrix :
    orbitEquiv ⁻¹' centerIndicatrix true = centerIndicatrix false := by
  ext z
  change (hilbertTangentNorm true o (makeTangential (orbitEquiv z)) < 1) ↔ _
  rw [tangent_orbit, ← hilbertTangentNorm_center]
  rfl

/-- Equality for actual coordinate Lebesgue volume of all the centered
ray-Hilbert balls, without any density assumption. -/
theorem centeredBall_vol (r : ℝ) : volume (centeredBall true r) = volume (centeredBall false r) := by
  conv_lhs => rw [← orbit_preserving.map_eq, orbitEquiv.map_apply, preimage_centeredBall]

/-- The actual central tangent indicatrices have equal Haar measure. -/
theorem centerIndicatrix_vol : volume (centerIndicatrix true) = volume (centerIndicatrix false) := by
  conv_lhs => rw [← orbit_preserving.map_eq, orbitEquiv.map_apply, preimage_centerIndicatrix]

/-- General weighted transfer. Pointwise matching is explicit; this lemma does
not assert that its arbitrary density is the Hilbert Busemann density. -/
theorem centeredBall_weighted_of_match (r : ℝ) (f g : Slice ℝ → ℝ≥0∞)
    (h : f = g ∘ orbitEquiv) :
    (volume.withDensity g) (centeredBall true r) =
      (volume.withDensity f) (centeredBall false r) := by
  rw [h]
  have mapw : (volume.withDensity (g ∘ orbitEquiv)).map orbitEquiv =
      (volume : Measure (Slice ℝ)).withDensity g := by
    apply Measure.ext
    intro s hs
    rw [orbitEquiv.map_apply, withDensity_apply _ (orbitEquiv.measurable hs), withDensity_apply _ hs,
      ← lintegral_indicator (orbitEquiv.measurable hs), ← lintegral_indicator hs]
    have HH : (orbitEquiv ⁻¹' s).indicator (g ∘ orbitEquiv) = s.indicator g ∘ orbitEquiv := by
      ext z
      by_cases hz : orbitEquiv z ∈ s <;> simp [Function.comp_apply, hz]
    rw [HH]
    exact (orbit_preserving.lintegral_map_equiv _ orbitEquiv).symm
  rw [← mapw, orbitEquiv.map_apply, preimage_centeredBall]

#print axioms centeredBall_vol
#print axioms centerIndicatrix_vol
#print axioms centeredBall_weighted_of_match
end
end HilbertQ2
