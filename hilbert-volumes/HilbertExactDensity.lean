import HilbertCrossRatio

/-! The exact ambient and slice Jacobian character from the research note.
This gives the explicit Schur determinant factor for actual at-point
indicatrix measures, strengthening the equal-absolute-determinant argument. -/
set_option linter.unusedSimpArgs false
namespace HilbertQ2
open MeasureTheory Matrix
open scoped BigOperators Matrix ENNReal
noncomputable section

def diagonalCoefficients (r s t : ℝ) : Axis → ℝ :=
  Sum.elim ![r*r, s*s, t*t]
    (Sum.elim (fun _ => r*s) (Sum.elim (fun _ => r*t) (fun _ => s*t)))

theorem diagonal_linear_matrix (r s t : ℝ) :
    scaleDiagonal r s t = (Matrix.diagonal (diagonalCoefficients r s t)).mulVecLin := by
  apply LinearMap.ext
  intro x
  funext i
  rw [scaleDiagonal_apply, Matrix.mulVecLin_apply, Matrix.mulVec_diagonal]
  rcases i with i | (i | (i | i))
  · fin_cases i <;> rfl
  · rfl
  · rfl
  · rfl

theorem diagonal_det_exact (r s t : ℝ) :
    LinearMap.det (scaleDiagonal r s t) = r^14 * s^14 * t^18 := by
  rw [diagonal_linear_matrix, Matrix.det_mulVecLin, Matrix.det_diagonal]
  simp [diagonalCoefficients,Fintype.prod_sum_type,Fin.prod_univ_three]
  ring

theorem fromCenter_det_exact (m : Bool) (x : X) (ha : 0 < a x)
    (hq : 0 < secondSchur x) (hz : 0 < thirdSchur m x) :
    |LinearMap.det (fromCenter m x ha hq hz).toLinearMap| =
      (a x * secondSchur x)^7 * (thirdSchur m x)^9 := by
  rw [fromCenter_abs_det, diagonal_det_exact, abs_of_nonneg (by positivity)]
  have hs (z : ℝ) (h : 0 ≤ z) (n : ℕ) : (Real.sqrt z)^(2*n) = z^n := by
    rw [pow_mul, Real.sq_sqrt h]
  have h1 := hs (a x) ha.le 7
  have h2 := hs (secondSchur x) hq.le 7
  have h3 := hs (thirdSchur m x) hz.le 9
  change (Real.sqrt (a x))^14 = _ at h1
  change (Real.sqrt (secondSchur x))^14 = _ at h2
  change (Real.sqrt (thirdSchur m x))^18 = _ at h3
  rw [h1,h2,h3,mul_pow]

/-- Exact geometric tangent volume at every interior point in the
normalized section, equal to the central tangent volume times its slice
Jacobian. This is an actual Lebesgue formula, not a synthetic weight. -/
theorem indicatrix_volume_schur (m : Bool) (x : X) (hx : x∈cone m) (ht : tau x=1) :
    volume (indicatrixAt m x) = ENNReal.ofReal ((a x*secondSchur x)^7 * (thirdSchur m x)^9) *
      volume (centerIndicatrix m) := by
  obtain ⟨ha,hq,hz⟩ := (cone_iff_schur m x).mp hx
  rw [indicatrix_volume_of_aut m (fromCenter m x ha hq hz)
      (fromCenter_preserves cone_iff_schur m x ha hq hz) x ht
      (fromCenter_o m x ha hq hz) (proper_gauge_at_center cone_iff_schur m),
    fromCenter_det_exact]


theorem cone_add_real (m : Bool) (x y : X) (hx : x∈cone m) (hy : y∈cone m) :
    x+y ∈ cone m := by
  change (pencil m (x+y)).PosDef
  rw [pencil_add_real]
  exact Matrix.PosDef.add hx hy

theorem tGauge_nonneg (m : Bool) (z : V) :
    0 ≤ directionalGauge m o (tang z) ∧ 0 ≤ directionalGauge m o (-tang z) := by
  have h (y : X) (hτ : tau y=0) : 0 ≤ directionalGauge m o y :=
    le_csInf (proper_gauge_at_center cone_iff_schur m y).1
      fun t ht => (threshold_tangent_pos m o y tau_o hτ ht).le
  exact ⟨h _ (tau_tang z),h _ (by rw [map_neg,tau_tang,neg_zero])⟩

theorem centerIndicatrix_bounded (m : Bool) : Bornology.IsBounded (centerIndicatrix m) := by
  have nbd : centerIndicatrix m ⊆ (fun z : V => (2:ℝ) • z) '' chartDomain m := by
    intro z hz
    have h0 := (tGauge_nonneg m z).1
    have H : directionalGauge m o (-tang z) < 2 := by
      change (directionalGauge m o (tang z) + directionalGauge m o (-tang z))/2 < 1 at hz
      linarith
    have hP := proper_gauge_at_center cone_iff_schur m (-tang z)
    obtain ⟨t,ht,h2⟩ := (csInf_lt_iff hP.2 hP.1).mp H
    have hadd : (2:ℝ) • o + tang z ∈ cone m := by
      change t • o - (-tang z) ∈ cone m at ht
      have hp : (2-t) • (o:X) ∈ cone m :=
        (cone_smul_pos m _ (sub_pos.mpr h2) _).mpr (o_in_cone m)
      have hh := cone_add_real m _ _ ht hp
      rw [sub_neg_eq_add,add_right_comm,←add_smul,show t+(2-t)=2 by ring] at hh
      exact hh
    refine ⟨(1/2:ℝ) • z, ?_, ?_⟩
    · change o + tang ((1/2:ℝ) • z) ∈ cone m
      rw [map_smul]
      have h : (1/2:ℝ) • ((2:ℝ) • o + tang z) ∈ cone m :=
        (cone_smul_pos m _ (by norm_num) _).mpr hadd
      simpa [smul_add,smul_smul] using h
    · change (2:ℝ) • ((1/2:ℝ) • z) = z
      rw [smul_smul, show (2:ℝ)*(1/2)=1 by norm_num,one_smul]
  exact ((lipschitzWith_smul (2:ℝ)).isBounded_image (chartDomain_bounded m)).subset nbd

theorem centerIndicatrix_pos (m : Bool) : 0 < volume (centerIndicatrix m) := by
  let U : Set V := (fun z : V => (2:ℝ) • z) ⁻¹' chartDomain m ∩
    (fun z : V => (-2:ℝ) • z) ⁻¹' chartDomain m
  have hU : IsOpen U := (open_chartDomain m).preimage (by fun_prop) |>.inter
    ((open_chartDomain m).preimage (by fun_prop))
  have h0 : (0:V) ∈ U := by
    refine ⟨?_,?_⟩ <;> change (_:ℝ) • (0:V) ∈ chartDomain m <;>
      rw [smul_zero] <;> exact center_chartDomain m
  have sub : U ⊆ centerIndicatrix m := by
    intro z hz
    have h₁ : (1/2:ℝ) ∈ gaugeSet m o (tang z) := by
      have hu : o + tang ((-2:ℝ) • z)∈cone m := hz.2
      have h := (cone_smul_pos m (1/2:ℝ) (by norm_num) _).mpr hu
      change (1/2:ℝ) • o - tang z ∈ cone m
      simpa [map_smul,smul_add,smul_smul,sub_eq_add_neg,neg_one_smul] using h
    have h₂ : (1/2:ℝ) ∈ gaugeSet m o (-tang z) := by
      have hu : o + tang ((2:ℝ) • z)∈cone m := hz.1
      have h := (cone_smul_pos m (1/2:ℝ) (by norm_num) _).mpr hu
      change (1/2:ℝ) • o - (-tang z) ∈ cone m
      simpa [map_smul,smul_add,smul_smul,sub_neg_eq_add] using h
    have hL1 := csInf_le (proper_gauge_at_center cone_iff_schur m _).2 h₁
    have hL2 := csInf_le (proper_gauge_at_center cone_iff_schur m _).2 h₂
    change (sInf (gaugeSet m o (tang z)) + sInf (gaugeSet m o (-tang z)))/2 < 1
    linarith
  let : (volume : Measure V).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  exact (hU.measure_pos (volume : Measure V) ⟨0,h0⟩).trans_le (measure_mono sub)

theorem centerIndicatrix_finite (m : Bool) : volume (centerIndicatrix m) < ∞ := by
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall (0:V)).mp
    (centerIndicatrix_bounded m)
  let : (volume : Measure V).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  exact (measure_mono hr).trans_lt measure_closedBall_lt_top

theorem indicatrix_pos_finite (m : Bool) (x : X) (hx : x∈cone m) (ht : tau x=1) :
    0 < volume (indicatrixAt m x) ∧ volume (indicatrixAt m x) < ∞ := by
  obtain ⟨ha,hq,hz⟩ := (cone_iff_schur m x).mp hx
  rw [indicatrix_volume_schur m x hx ht]
  exact ⟨ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' (centerIndicatrix_pos m).ne',
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (centerIndicatrix_finite m)⟩

#print axioms indicatrix_pos_finite


/-- The formal geometric density equals the closed Schur expression at
every interior point. Outside the cone they are deliberately not compared. -/
theorem busemannDensity_schur (k : ℝ≥0∞) (m : Bool) (z : V) (hz : z∈chartDomain m) :
    busemannDensity k m z = schurDensity k m z := by
  let x := affineChart z
  have hx : x∈cone m := hz
  obtain ⟨ha,hq,hzz⟩ := (cone_iff_schur m x).mp hx
  let S := (a x*secondSchur x)^7 * (thirdSchur m x)^9
  have hS : 0 < S := by dsimp [S]; positivity
  have h0 : ENNReal.ofReal S ≠ 0 := (ENNReal.ofReal_pos.mpr hS).ne'
  have htop : ENNReal.ofReal S ≠ ∞ := ENNReal.ofReal_ne_top
  unfold busemannDensity
  rw [ite_eq_left hx, indicatrix_volume_schur m x hx (tau_affineChart z)]
  change k/(ENNReal.ofReal S * volume (centerIndicatrix m)) =
    (k / volume (centerIndicatrix m)) * ENNReal.ofReal S⁻¹
  rw [ENNReal.ofReal_inv_of_pos hS]
  simp only [ENNReal.div_eq_inv_mul]
  rw [ENNReal.mul_inv (Or.inl h0) (Or.inl htop)]
  ac_rfl

#print axioms busemannDensity_schur

#print axioms diagonal_det_exact
#print axioms indicatrix_volume_schur
end
end HilbertQ2
