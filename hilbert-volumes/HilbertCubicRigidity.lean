import HilbertCubicMatrix

namespace HilbertQ2
open Matrix
open scoped BigOperators Matrix
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

def freq0 (x : Point ℝ) : Prop := c x = 0 ∧ v x = 0 ∧ w x = 0
def freqHalf (x : Point ℝ) : Prop := a x = 0 ∧ b x = 0 ∧ c x = 0 ∧ q x = 0

theorem is_freq0 (m : Bool) (x : Point ℝ) :
    freq0 x ↔ L m split3 x = 0 := by
  rw [split3_action]
  constructor
  · rintro ⟨hc,hv,hw⟩
    apply point_ext <;> simp [hc,hv,hw]
  · intro h
    have hc := congrArg c h
    have hv := congrArg v h
    have hw := congrArg w h
    simp only [c_mk, v_mk, w_mk, c_zero_c, v_zero_c, w_zero_c] at hc hv hw
    exact ⟨hc, (smul_eq_zero.mp hv).resolve_left (by norm_num),
      (smul_eq_zero.mp hw).resolve_left (by norm_num)⟩

theorem is_freqHalf (m : Bool) (x : Point ℝ) :
    freqHalf x ↔ L m split3 x = (1/2:ℝ) • x := by
  rw [split3_action]
  constructor
  · rintro ⟨ha,hb,hc,hq⟩
    apply point_ext <;> simp [ha,hb,hc,hq]
  · intro h
    have ha := congrArg a h
    have hb := congrArg b h
    have hc := congrArg c h
    have hq := congrArg q h
    simp only [a_mk,b_mk,c_mk,q_mk,a_smul_c,b_smul_c,c_smul_c,q_smul_c] at ha hb hc hq
    exact ⟨by linarith, by linarith, by linarith,
      (smul_eq_zero.mp hq.symm).resolve_left (by norm_num)⟩

theorem PointedCubicEquiv.freq0_preserved (e : PointedCubicEquiv) (x : Point ℝ) :
    freq0 x ↔ freq0 (e.linear x) := by
  have hcov := e.L_preserved split3 x
  rw [e.split3_fixed] at hcov
  rw [is_freq0 false, is_freq0 true, hcov]
  constructor
  · intro h
    rw [h, e.linear.map_zero]
  · intro h
    have h' : e.linear (L false split3 x) = e.linear 0 := h.trans e.linear.map_zero.symm
    exact e.linear.injective h'

theorem PointedCubicEquiv.freqHalf_preserved (e : PointedCubicEquiv) (x : Point ℝ) :
    freqHalf x ↔ freqHalf (e.linear x) := by
  have hcov := e.L_preserved split3 x
  rw [e.split3_fixed] at hcov
  rw [is_freqHalf false, is_freqHalf true, hcov, ← map_smul]
  constructor
  · intro h
    exact congrArg (fun y : Point ℝ => e.linear y) h
  · intro h
    have hh := congrArg (fun y : Point ℝ => e.linear.symm y) h
    simpa only [LinearEquiv.symm_apply_apply] using hh

def spinEmbed : (SIdx → ℝ) →ₗ[ℝ] Point ℝ where
  toFun x := mkPoint 0 0 0 0 (x ∘ Sum.inl) (x ∘ Sum.inr)
  map_add' x y := by apply point_ext <;> simp <;> rfl
  map_smul' t x := by apply point_ext <;> simp <;> rfl

def spinRead : Point ℝ →ₗ[ℝ] (SIdx → ℝ) where
  toFun x := Sum.elim (v x) (w x)
  map_add' x y := by funext i; cases i <;> rfl
  map_smul' t x := by funext i; cases i <;> rfl

@[simp] theorem spinRead_embed (s : SIdx → ℝ) : spinRead (spinEmbed s) = s := by
  funext i
  cases i <;> rfl
theorem spinEmbed_inj : Function.Injective spinEmbed :=
  fun _ _ he => by simpa only [spinRead_embed] using congrArg spinRead he

theorem spinEmbed_freqHalf (s : SIdx → ℝ) : freqHalf (spinEmbed s) := ⟨rfl,rfl,rfl,rfl⟩

theorem spinEmbed_read (x : Point ℝ) (hx : freqHalf x) : spinEmbed (spinRead x) = x := by
  obtain ⟨ha,hb,hc,hq⟩ := hx
  exact point_ext ha.symm hb.symm hc.symm hq.symm rfl rfl

def zPoint (t : ℝ) (u : U ℝ) : Point ℝ := mkPoint t (-t) 0 u 0 0

theorem zPoint_freq0 (t : ℝ) (u : U ℝ) : freq0 (zPoint t u) := ⟨rfl,rfl,rfl⟩
theorem zPoint_trace (t : ℝ) (u : U ℝ) : traceSlice (zPoint t u) = 0 := by
  simp [zPoint, traceSlice]

theorem zPoint_recognize (x : Point ℝ) (hx : freq0 x) (ht : traceSlice x = 0) :
    zPoint (a x) (q x) = x := by
  rcases hx with ⟨hc,hv,hw⟩
  have hb : -a x = b x := by unfold traceSlice at ht; linarith
  exact point_ext rfl hb hc.symm rfl hv.symm hw.symm

private theorem spin_Clifford_action (m : Bool) (t : ℝ) (u : U ℝ) (s : SIdx → ℝ) :
    (2:ℝ) • L m (zPoint t u) (spinEmbed s) = spinEmbed (J m t u *ᵥ s) := by
  funext i
  change (2:ℝ) * (L m (zPoint t u) (spinEmbed s) i) = _
  rw [L_at]
  have hEmb : spinEmbed s = mkPoint 0 0 0 0 (s ∘ Sum.inl) (s ∘ Sum.inr) := rfl
  rw [hEmb]
  rcases i with i | i
  · fin_cases i <;>
      change _ = (0:ℝ) <;>
      simp [zPoint, tensor, delta_mk0, delta_mk1, delta_mk2]
  · rcases i with i|i
    · change _ = (0:ℝ)
      simp [zPoint, tensor, delta_mkq]
    · rcases i with i|i
      · simp only [wt_inr, zPoint, delta_mkv, tensor, a_mk,b_mk,c_mk,q_mk,v_mk,w_mk,
          zero_mul,mul_zero,zero_add,add_zero,dot_zero_left_c,dot_zero_right_c,
          dot_single_r_c,triAction_zero_u,triAction_zero_v,triAction_zero_w]
        rw [triAction_v_transpose, dot_single_r_c]
        change 2 * _ = (J m t u *ᵥ s) (Sum.inl i)
        simp [J, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
        ring
      · simp only [wt_inr, zPoint, delta_mkw, tensor, a_mk,b_mk,c_mk,q_mk,v_mk,w_mk,
          zero_mul,mul_zero,zero_add,add_zero,dot_zero_left_c,dot_zero_right_c,
          dot_single_r_c,triAction_zero_u,triAction_zero_v,triAction_zero_w]
        unfold triAction
        rw [dot_single_l_c]
        change 2 * _ = (J m t u *ᵥ s) (Sum.inr i)
        simp [J, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
        ring

noncomputable def spinFwd (e : PointedCubicEquiv) : (SIdx → ℝ) →ₗ[ℝ] (SIdx → ℝ) :=
  spinRead.comp (e.linear.toLinearMap.comp spinEmbed)
noncomputable def spinBwd (e : PointedCubicEquiv) : (SIdx → ℝ) →ₗ[ℝ] (SIdx → ℝ) :=
  spinRead.comp (e.linear.symm.toLinearMap.comp spinEmbed)

theorem spinFwd_spec (e : PointedCubicEquiv) (x : SIdx → ℝ) :
    spinEmbed (spinFwd e x) = e.linear (spinEmbed x) :=
  spinEmbed_read _ ((e.freqHalf_preserved _).1 (spinEmbed_freqHalf x))

theorem spinBwd_spec (e : PointedCubicEquiv) (x : SIdx → ℝ) :
    spinEmbed (spinBwd e x) = e.linear.symm (spinEmbed x) := by
  apply spinEmbed_read
  apply (e.freqHalf_preserved _).2
  simpa using spinEmbed_freqHalf x

theorem spin_maps_inv (e : PointedCubicEquiv) :
    (spinFwd e).comp (spinBwd e) = LinearMap.id ∧
      (spinBwd e).comp (spinFwd e) = LinearMap.id := by
  constructor
  · apply LinearMap.ext
    intro x
    apply spinEmbed_inj
    change spinEmbed (spinFwd e (spinBwd e x)) = spinEmbed x
    rw [spinFwd_spec, spinBwd_spec, e.linear.apply_symm_apply]
  · apply LinearMap.ext
    intro x
    apply spinEmbed_inj
    change spinEmbed (spinBwd e (spinFwd e x)) = spinEmbed x
    rw [spinBwd_spec, spinFwd_spec, e.linear.symm_apply_apply]

theorem spin_map_inter (e : PointedCubicEquiv) (t : ℝ) (u : U ℝ) :
    (J true (a (e.linear (zPoint t u))) (q (e.linear (zPoint t u)))).mulVecLin.comp (spinFwd e) =
      (spinFwd e).comp (J false t u).mulVecLin := by
  apply LinearMap.ext
  intro x
  apply spinEmbed_inj
  change spinEmbed (J true (a (e.linear (zPoint t u))) (q (e.linear (zPoint t u))) *ᵥ
    spinFwd e x) = spinEmbed (spinFwd e (J false t u *ᵥ x))
  let y := e.linear (zPoint t u)
  have h0 : freq0 y := (e.freq0_preserved _).1 (zPoint_freq0 t u)
  have hT : traceSlice y = 0 := (e.trace_preserved _).trans (zPoint_trace t u)
  change spinEmbed (J true (a y) (q y) *ᵥ spinFwd e x) =
    spinEmbed (spinFwd e (J false t u *ᵥ x))
  rw [← spin_Clifford_action, zPoint_recognize y h0 hT, spinFwd_spec,
    e.L_preserved, spinFwd_spec, ← spin_Clifford_action, map_smul]

/-- The two explicit normalized cubics cannot be equivalent by a linear
map fixing the identity. This theorem contains no geometric assumptions. -/
theorem no_pointed_cubic_equiv : IsEmpty PointedCubicEquiv := by
  constructor
  intro e
  let G := LinearMap.toMatrix' (spinFwd e)
  let H := LinearMap.toMatrix' (spinBwd e)
  have hGH : G*H=1 := by
    change (spinFwd e).toMatrix' * (spinBwd e).toMatrix' = 1
    rw [← LinearMap.toMatrix'_comp, (spin_maps_inv e).1]
    simp
  have hHG : H*G=1 := by
    change (spinBwd e).toMatrix' * (spinFwd e).toMatrix' = 1
    rw [← LinearMap.toMatrix'_comp, (spin_maps_inv e).2]
    simp
  let t : Fin 5 → ℝ := Fin.cases 1 fun _ => 0
  let u : Fin 5 → U ℝ := Fin.cases 0 fun j => hu j
  let et := fun i => a (e.linear (zPoint (t i) (u i)))
  let eu := fun i => q (e.linear (zPoint (t i) (u i)))
  apply no_clifford_intertwiner G H hGH hHG et eu
  intro i
  have he : J false (t i) (u i) = gam i := by
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  have hi := congrArg LinearMap.toMatrix' (spin_map_inter e (t i) (u i))
  simp only [LinearMap.toMatrix'_comp, Matrix.toMatrix'_mulVecLin] at hi
  change J true (et i) (eu i) * G = G * J false (t i) (u i) at hi
  rw [he] at hi
  calc
    J true (et i) (eu i) = J true (et i) (eu i) * G * H := by rw [mul_assoc,hGH,mul_one]
    _ = G * gam i * H := by rw [hi]

end HilbertQ2

#print axioms HilbertQ2.spin_map_inter
#print axioms HilbertQ2.no_pointed_cubic_equiv

