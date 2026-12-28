import LYZActual
import MahlerWitness
set_option warningAsError true
noncomputable section
open Set MeasureTheory WithLp
open scoped BigOperators ENNReal RealInnerProductSpace
namespace YangJohn.WitnessFacets
open LYZGeometry LYZSymmetry YangJohn.Actual

/-- Actual support function, not a free parameter. -/
def height (S : Set E) (u : E) : ℝ := sSup ((fun x => inner ℝ u x) '' S)

theorem height_of_reach {S:Set E} {u:E} {a:ℝ} (h:ReachSupport S u a) : height S u = a := by
  apply IsGreatest.csSup_eq
  obtain ⟨x,hx,ha⟩ := h.2
  refine ⟨⟨x,hx,ha⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact h.1 y hy

theorem sball_support {r:ℝ} (hr : 0 ≤ r) {u:E} (hu : ‖u‖ = 1) :
    height (Metric.closedBall 0 r) u = r := by
  apply height_of_reach
  refine ⟨fun y hy => ?_, r • u, ?_, ?_⟩
  · have h := real_inner_le_norm u y
    rw [hu,one_mul] at h
    exact h.trans (by simpa using hy)
  · simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,hu]
  · calc
      inner ℝ u (r • u) = r * inner ℝ u u := real_inner_smul_right u u r
      _ = r := by rw [real_inner_self_eq_norm_sq u, hu]; ring

theorem perm_height (σ : Equiv.Perm I) (S:Set E) (u:E) :
    height (isoPerm σ '' S) (isoPerm σ u) = height S u := by
  apply congrArg sSup
  ext t
  change (∃ x ∈ isoPerm σ '' S, inner ℝ (isoPerm σ u) x = t) ↔
    ∃ x∈S, inner ℝ u x = t
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,h⟩
    exact ⟨x,hx,(LinearIsometryEquiv.inner_map_map _ _ _).symm.trans h⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨_,⟨x,hx,rfl⟩,(LinearIsometryEquiv.inner_map_map _ _ _).trans h⟩

def PDir := (NormalSet : Set (Fin 6 → ℝ))
def DDir := (V : Set (Fin 6 → ℝ))
instance pFinite : Fintype PDir := normals_finite.fintype
instance dFinite : Fintype DDir := finite_V.fintype
instance pNE : Nonempty PDir := ⟨⟨u 0,0,Or.inl rfl⟩⟩
instance dNE : Nonempty DDir := nonempty_V.to_subtype

theorem normInH {v:LYZGeometry.A} (h:InH v) : InH (unitDirection v) := by
  change (∑ i, v i / Real.sqrt (sqNorm v)) = 0
  rw [← Finset.sum_div, h, zero_div]
theorem primal_rawH (v:PDir) : InH v.1 := by
  obtain ⟨i,h|h⟩ := v.2
  · rw [h]; exact u_mem_H i
  · rw [h]; simpa [InH,Finset.sum_neg_distrib] using u_mem_H i

def pd (v:PDir) : E := pack (unitDirection v.1) (normInH (primal_rawH v))
def dd (v:DDir) : E := pack (unitDirection v.1) (normInH v.2.1)

theorem normSq (u:E) : ‖u‖^2 = sqNorm (coords u) := by
  change ‖u.val‖^2 = _
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [sqNorm,dot,coords,pow_two]
theorem pd_unit (f:PDir) : ‖pd f‖ = 1 := by
  have h := (all_primal_unit_supports f.2).1
  have e := normSq (pd f)
  change ‖pd f‖^2 = sqNorm (unitDirection f.1) at e
  nlinarith [norm_nonneg (pd f)]
theorem dd_unit (f:DDir) : ‖dd f‖ = 1 := by
  have h := (all_polar_unit_supports f.2).1
  have e := normSq (dd f)
  change ‖dd f‖^2 = sqNorm (unitDirection f.1) at e
  nlinarith [norm_nonneg (dd f)]

theorem primal_height (f:PDir) : height body (pd f) = Real.sqrt (6/5) := by
  apply height_of_reach
  obtain ⟨h,t,ht,he⟩ := (all_primal_unit_supports f.2).2
  refine ⟨fun y hy => ?_,pack t ht.1,ht,?_⟩
  · rw [real_inner_comm,inner_dot]; exact h (coords y) hy
  · rw [real_inner_comm,inner_dot]; exact he

theorem polar_height (f:DDir) : height polar (dd f) = Real.sqrt (1/6) := by
  apply height_of_reach
  obtain ⟨h,t,ht,he⟩ := (all_polar_unit_supports f.2).2
  refine ⟨fun y hy => ?_,pack t ht.1,(polar_coords _).mpr ht,?_⟩
  · rw [real_inner_comm,inner_dot]; exact h (coords y) ((polar_coords y).mp hy)
  · rw [real_inner_comm,inner_dot]; exact he

theorem body_symmetric (σ : Equiv.Perm I) : isoPerm σ '' body = body := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩; exact (K_perm σ (coords x)).mpr hx
  · intro hy
    refine ⟨(isoPerm σ).symm y, ?_, (isoPerm σ).apply_symm_apply _⟩
    apply (K_perm σ _).mp
    change coords (isoPerm σ ((isoPerm σ).symm y)) ∈ K
    rwa [(isoPerm σ).apply_symm_apply]
theorem polar_symmetric (σ : Equiv.Perm I) : isoPerm σ '' polar = polar := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩; apply (polar_coords _).mpr
    exact (polar_perm σ (coords x)).mpr ((polar_coords _).mp hx)
  · intro hy
    refine ⟨(isoPerm σ).symm y, (polar_coords _).mpr ?_, (isoPerm σ).apply_symm_apply _⟩
    apply (polar_perm σ _).mp
    change coords (isoPerm σ ((isoPerm σ).symm y)) ∈ polarK
    rw [(isoPerm σ).apply_symm_apply]; exact (polar_coords _).mp hy

theorem pstable (σ : Equiv.Perm I) {v:LYZGeometry.A} (hv : v∈NormalSet) : (fun i => v (σ i))∈NormalSet := by
  obtain ⟨j,rfl|rfl⟩ := hv
  · refine ⟨σ.symm j,Or.inl (funext fun i => ?_)⟩
    simp only [u,← Equiv.eq_symm_apply]
  · refine ⟨σ.symm j,Or.inr (funext fun i => ?_)⟩
    simp only [Pi.neg_apply,u,← Equiv.eq_symm_apply]
theorem dstable (σ : Equiv.Perm I) {v:LYZGeometry.A} (hv:v∈V) : (fun i => v (σ i))∈V := by
  refine ⟨?_,fun i => hv.2 (σ i)⟩
  change (∑ i,v (σ i))=0; rw [Equiv.sum_comp σ]; exact hv.1

def reindex (S:Set LYZGeometry.A) (h:∀ σ : Equiv.Perm I, ∀ {v:LYZGeometry.A},v∈S → (fun i => v (σ i))∈S)
    (σ : Equiv.Perm I) : S ≃ S where
  toFun := fun f => ⟨_,h σ f.2⟩
  invFun := fun f => ⟨_,h σ.symm f.2⟩
  left_inv := by intro f; ext i; simp
  right_inv := by intro f; ext i; simp

def pe := reindex NormalSet (fun σ _ hv => pstable σ hv)
def de := reindex V (fun σ _ hv => dstable σ hv)
theorem normPerm (σ : Equiv.Perm I) (v:LYZGeometry.A) :
    unitDirection (fun i => v (σ i)) = fun i => (unitDirection v) (σ i) := by
  funext i; unfold unitDirection sqNorm; rw [dot_perm]

theorem pd_perm (σ : Equiv.Perm I) (f:PDir) : pd (pe σ f) = isoPerm σ (pd f) := by
  apply Subtype.ext
  ext i
  exact congrFun (normPerm σ f.1) i
theorem dd_perm (σ : Equiv.Perm I) (f:DDir) : dd (de σ f) = isoPerm σ (dd f) := by
  apply Subtype.ext
  ext i
  exact congrFun (normPerm σ f.1) i

theorem unit_pair (x v:LYZGeometry.A) :
    dot x (unitDirection v) = dot x v/Real.sqrt (sqNorm v) := by
  unfold dot unitDirection; simp [mul_div_assoc,Finset.sum_div]

theorem primal_presentation (y:E) :
    y∈body ↔ ∀ f:PDir, inner ℝ (pd f) y ≤ height body (pd f) := by
  rw [show (y∈body) = (coords y∈K) from rfl,K_is_normal_slabs]
  constructor
  · intro hs f; rw [primal_height,real_inner_comm,inner_dot]
    exact (all_primal_unit_supports f.2).2.1 _ ((K_is_normal_slabs _).mpr hs)
  · intro h; refine ⟨coords_inH y,fun v hv => ?_⟩
    let f:PDir := ⟨v,hv⟩
    have q := (normal_supports hv).2
    have h1 := h f
    rw [primal_height,real_inner_comm,inner_dot] at h1
    change dot (coords y) (unitDirection v) ≤ _ at h1
    rw [unit_pair, q, div_le_iff₀ (by positivity)] at h1
    have e : Real.sqrt (6/5) * Real.sqrt (5/6) = 1 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    linarith

theorem polar_presentation (y:E) :
    y∈polar ↔ ∀ f:DDir, inner ℝ (dd f) y ≤ height polar (dd f) := by
  constructor
  · intro hy f
    rw [polar_height,real_inner_comm,inner_dot]
    exact (all_polar_unit_supports f.2).2.1 _ ((polar_coords _).mp hy)
  · intro h; apply (polar_coords _).mpr
    apply (polar_is_vertex_slabs _).mpr
    refine ⟨coords_inH y,fun v hv => ?_⟩
    let f:DDir := ⟨v,hv⟩
    have h1 := h f
    rw [polar_height,real_inner_comm,inner_dot] at h1
    change dot (coords y) (unitDirection v) ≤ _ at h1
    rw [unit_pair, balanced_sq hv, div_le_iff₀ (by positivity)] at h1
    have e : Real.sqrt (1/6) * Real.sqrt 6 = 1 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    rw [dot_comm]; linarith

#print axioms primal_presentation
#print axioms polar_presentation
end YangJohn.WitnessFacets

