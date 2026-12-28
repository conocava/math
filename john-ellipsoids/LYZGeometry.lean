import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# The centered (3,6)-hypersimplex: exact relative Euclidean geometry

The inner product is explicitly the sum of coordinate products. This avoids
accidentally using the sup norm of Lean's ordinary function-space instance.
There are no local axioms, computational reflection extensions, or placeholders.
-/
open scoped BigOperators
noncomputable section
namespace LYZGeometry

abbrev I := Fin 6
abbrev A := I → ℝ

def dot (x y : A) : ℝ := ∑ i, x i * y i
def sqNorm (x : A) : ℝ := dot x x
def InH (x : A) : Prop := (∑ i, x i) = 0
def K : Set A := {x | InH x ∧ ∀ i, -1 ≤ x i ∧ x i ≤ 1}
def V : Set A := {x | InH x ∧ ∀ i, x i = -1 ∨ x i = 1}
/-- The projected coordinate axis e_i - (1/6)1, not a unit vector. -/
def u (i : I) : A := fun j => (if j = i then (1:ℝ) else 0) - 1/6
def facetCenter (i : I) : A := fun j => (6/5) * u i j
/-- The polar is taken intrinsically in the five-dimensional plane. -/
def polarK : Set A := {y | InH y ∧ ∀ x ∈ K, dot x y ≤ 1}
def Supports (P : Set A) (v : A) (t : ℝ) : Prop :=
  (∀ x ∈ P, dot x v ≤ t) ∧ ∃ x ∈ P, dot x v = t
def NormalSet : Set A := {v | ∃ i, v = u i ∨ v = -(u i)}

theorem dot_comm (x y : A) : dot x y = dot y x := by simp [dot, mul_comm]
theorem dot_neg_right (x y : A) : dot x (-y) = -dot x y := by
  simp [dot, Finset.sum_neg_distrib]

theorem u_mem_H (i : I) : InH (u i) := by
  unfold InH u
  simp [Finset.sum_sub_distrib]

theorem u_sq (i : I) : sqNorm (u i) = 5/6 := by
  calc
    sqNorm (u i) = ∑ j : I, ((if j = i then (2/3:ℝ) else 0) + 1/36) := by
      unfold sqNorm dot
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = i <;> norm_num [u,h]
    _ = 5/6 := by simp [Finset.sum_add_distrib]; norm_num

theorem dot_u {x : A} (hx : InH x) (i : I) : dot x (u i) = x i := by
  unfold InH at hx
  unfold dot u
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hx, zero_mul, sub_zero]
  simp [mul_ite]

theorem neg_K {x : A} (hx : x ∈ K) : -x ∈ K := by
  refine ⟨?_, fun i => ?_⟩
  · simpa [InH, Finset.sum_neg_distrib] using hx.1
  · change -1 ≤ -x i ∧ -x i ≤ 1
    constructor <;> linarith [(hx.2 i).1, (hx.2 i).2]

theorem u_mem_polar (i : I) : u i ∈ polarK :=
  ⟨u_mem_H i, fun _x hx => (dot_u hx.1 i).symm ▸ (hx.2 i).2⟩

theorem neg_u_mem_polar (i : I) : -(u i) ∈ polarK := by
  refine ⟨?_, fun x hx => ?_⟩
  · simpa [InH, Finset.sum_neg_distrib] using u_mem_H i
  · rw [dot_neg_right, dot_u hx.1]; linarith [(hx.2 i).1]

theorem facetCenter_mem (i : I) : facetCenter i ∈ K := by
  constructor
  · change (∑ j, (6/5:ℝ) * u i j) = 0
    rw [← Finset.mul_sum, show (∑ j, u i j) = 0 from u_mem_H i, mul_zero]
  · intro j; by_cases h : j = i <;> norm_num [facetCenter, u, h]

theorem facetCenter_relativeInterior (i j : I) (h : j ≠ i) :
    -1 < facetCenter i j ∧ facetCenter i j < 1 := by norm_num [facetCenter,u,h]

theorem K_supports_u (i : I) : Supports K (u i) 1 := by
  refine ⟨fun x hx => (dot_u hx.1 i).symm ▸ (hx.2 i).2, facetCenter i, facetCenter_mem i, ?_⟩
  rw [dot_u (facetCenter_mem i).1]
  norm_num [facetCenter,u]

theorem K_is_normal_slabs (x : A) :
    x ∈ K ↔ InH x ∧ ∀ v ∈ NormalSet, dot x v ≤ 1 := by
  constructor
  · rintro ⟨hh,hb⟩
    refine ⟨hh,?_⟩
    rintro v ⟨i,rfl|rfl⟩
    · rw [dot_u hh]; exact (hb i).2
    · rw [dot_neg_right, dot_u hh]; linarith [(hb i).1]
  · rintro ⟨hh,h⟩
    refine ⟨hh,fun i => ?_⟩
    have hp := h (u i) ⟨i,Or.inl rfl⟩
    have hn := h (-(u i)) ⟨i,Or.inr rfl⟩
    rw [dot_u hh] at hp
    rw [dot_neg_right, dot_u hh] at hn
    exact ⟨by linarith,hp⟩

theorem balanced_in_K {v : A} (hv : v ∈ V) : v ∈ K := by
  refine ⟨hv.1, fun i => ?_⟩
  rcases hv.2 i with h | h <;> norm_num [h]

theorem balanced_sq {v : A} (hv : v ∈ V) : sqNorm v = 6 := by
  calc
    sqNorm v = ∑ _i : I, (1:ℝ) := by
      unfold sqNorm dot
      apply Finset.sum_congr rfl
      intro i _
      rcases hv.2 i with h | h <;> norm_num [h]
    _ = 6 := by norm_num

theorem max_sq (x : A) (hx : x ∈ K) : sqNorm x ≤ 6 := by
  calc
    sqNorm x ≤ ∑ _i : I, (1:ℝ) := by
      unfold sqNorm dot
      apply Finset.sum_le_sum
      intro i _
      nlinarith [mul_nonneg (sub_nonneg.mpr (hx.2 i).2)
        (show 0 ≤ 1 + x i by linarith [(hx.2 i).1])]
    _ = 6 := by norm_num

theorem polar_supports_balanced {v : A} (hv : v ∈ V) : Supports polarK v 1 := by
  constructor
  · intro y hy; rw [dot_comm]; exact hy.2 v (balanced_in_K hv)
  · rcases hv.2 0 with h|h
    · refine ⟨-(u 0),neg_u_mem_polar 0,?_⟩
      rw [dot_comm,dot_neg_right,dot_u hv.1,h]; norm_num
    · refine ⟨u 0,u_mem_polar 0,?_⟩
      rw [dot_comm,dot_u hv.1,h]

theorem two_level (i : I) {v : A} (hv : v ∈ V) :
    dot v (u i) = -1 ∨ dot v (u i) = 1 := by
  rw [dot_u hv.1]; exact hv.2 i

theorem K_perm (e : Equiv.Perm I) (x : A) :
    (fun i => x (e i)) ∈ K ↔ x ∈ K := by
  change ((∑ i, x (e i)) = 0 ∧ _) ↔ ((∑ i, x i) = 0 ∧ _)
  rw [Equiv.sum_comp e x]
  constructor
  · rintro ⟨hs,hb⟩; exact ⟨hs, fun i => by simpa using hb (e.symm i)⟩
  · rintro ⟨hs,hb⟩; exact ⟨hs,fun i => hb (e i)⟩

/-- The two squared support-plane distances used by the all-p proof. -/
theorem supports_and_radii (i : I) {v : A} (hv : v ∈ V) :
    Supports K (u i) 1 ∧ Supports polarK v 1 ∧
    1 / sqNorm (u i) = 6/5 ∧ 1 / sqNorm v = 1/6 := by
  refine ⟨K_supports_u i, polar_supports_balanced hv, ?_, ?_⟩
  · rw [u_sq]; norm_num
  · rw [balanced_sq hv]


theorem K_convex : Convex ℝ K := by
  intro x hx y hy a b ha hb hab
  constructor
  · change ∑ i, (a * x i + b * y i) = 0
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hx.1,hy.1]
    ring
  · intro i
    change -1 ≤ a*x i + b*y i ∧ a*x i+b*y i ≤ 1
    constructor
    · nlinarith [mul_nonneg ha (show 0 ≤ x i + 1 by linarith [(hx.2 i).1]),
                  mul_nonneg hb (show 0 ≤ y i + 1 by linarith [(hy.2 i).1])]
    · nlinarith [mul_nonneg ha (show 0 ≤ 1 - x i by linarith [(hx.2 i).2]),
                  mul_nonneg hb (show 0 ≤ 1 - y i by linarith [(hy.2 i).2])]

theorem two_interior {x : A} (hx : x ∈ K) (i : I) (hi : -1<x i ∧ x i<1) :
    ∃ j, j≠i ∧ -1<x j ∧ x j<1 := by
  classical
  by_contra hn
  have rest : ∀ j, j≠i → x j = -1 ∨ x j=1 := by
    intro j hj
    by_contra h
    push Not at h
    exact hn ⟨j,hj,lt_of_le_of_ne (hx.2 j).1 h.1.symm,
      lt_of_le_of_ne (hx.2 j).2 h.2⟩
  let s := Finset.univ.filter (fun j : I => j=i ∨ x j=1)
  have form (j : I) :
      x j = (2*(if j ∈ s then (1:ℝ) else 0)-1)+(if j=i then x i-1 else 0) := by
    by_cases e : j=i
    · subst j; simp [s]; ring
    · rcases rest j e with h|h <;> norm_num [s,e,h]
  have hc : (∑ j : I, (if j∈s then (1:ℝ) else 0)) = (s.card:ℝ) := by simp
  have hh : (∑ j, x j) = 2 * (s.card:ℝ) - 6 + (x i-1) := by
    calc
      _ = ∑ j : I, ((2*(if j ∈ s then (1:ℝ) else 0)-1)+(if j=i then x i-1 else 0)) :=
        Finset.sum_congr rfl fun j _ => form j
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,hc]; simp
  rw [hx.1] at hh
  have h3 : (3:ℝ)<(s.card:ℝ) := by linarith [hi.2]
  have h4 : (s.card:ℝ)<4 := by linarith [hi.1]
  have h3n : 3<s.card := by exact_mod_cast h3
  have h4n : s.card<4 := by exact_mod_cast h4
  omega

theorem balanced_extreme {x : A} (hx : x∈V) : x ∈ K.extremePoints ℝ := by
  apply (K_convex.mem_extremePoints_iff_forall_add_sub).mpr
  refine ⟨balanced_in_K hx,?_⟩
  intro y hp hm
  funext i
  have h1 := hp.2 i
  have h2 := hm.2 i
  change -1 ≤ x i + y i ∧ x i + y i ≤ 1 at h1
  change -1 ≤ x i - y i ∧ x i - y i ≤ 1 at h2
  change y i=0
  rcases hx.2 i with h|h <;> linarith [h1.1,h1.2,h2.1,h2.2]

theorem isExtreme_balanced {x : A} (he : x ∈ K.extremePoints ℝ) : x∈V := by
  obtain ⟨hx,ht⟩ := K_convex.mem_extremePoints_iff_forall_add_sub.mp he
  refine ⟨hx.1, fun i => ?_⟩
  by_contra hn
  push Not at hn
  have hi : -1<x i ∧ x i<1 := ⟨lt_of_le_of_ne (hx.2 i).1 hn.1.symm,
    lt_of_le_of_ne (hx.2 i).2 hn.2⟩
  obtain ⟨j,hji,hj1,hj2⟩ := two_interior hx i hi
  let t := min (min (1-x i) (1+x i)) (min (1-x j) (1+x j))
  have ht0 : 0<t := by dsimp [t]; simp only [lt_min_iff]; constructor <;> constructor <;> linarith [hi.1,hi.2]
  have hti1 : t≤1-x i := le_trans (min_le_left _ _) (min_le_left _ _)
  have hti2 : t≤1+x i := le_trans (min_le_left _ _) (min_le_right _ _)
  have htj1 : t≤1-x j := le_trans (min_le_right _ _) (min_le_left _ _)
  have htj2 : t≤1+x j := le_trans (min_le_right _ _) (min_le_right _ _)
  let z : A := fun k => (if k=i then t else 0) - (if k=j then t else 0)
  have hzSum : (∑ k, z k) = 0 := by simp [z,Finset.sum_sub_distrib]
  have hzpm : x+z ∈ K ∧ x-z ∈ K := by
    constructor
    · refine ⟨?_,fun k => ?_⟩
      · change (∑ k, (x k + z k))=0; rw [Finset.sum_add_distrib,hx.1,hzSum]; ring
      · change -1 ≤ x k + z k ∧ x k + z k ≤ 1
        by_cases a : k=i
        · subst k; simp [z,hji.symm]; constructor <;> linarith
        · by_cases b : k=j
          · subst k; simp [z,hji]; constructor <;> linarith
          · simpa [z,a,b] using hx.2 k
    · refine ⟨?_,fun k => ?_⟩
      · change (∑ k, (x k - z k))=0; rw [Finset.sum_sub_distrib,hx.1,hzSum]; ring
      · change -1 ≤ x k - z k ∧ x k - z k ≤ 1
        by_cases a : k=i
        · subst k; simp [z,hji.symm]; constructor <;> linarith
        · by_cases b : k=j
          · subst k; simp [z,hji]; constructor <;> linarith
          · simpa [z,a,b] using hx.2 k
  have hi0 := congrFun (ht z hzpm.1 hzpm.2) i
  have : t=0 := by simpa [z,hji.symm] using hi0
  linarith

theorem extreme_set : K.extremePoints ℝ = V := by
  ext x; exact ⟨isExtreme_balanced, balanced_extreme⟩

theorem finite_V : V.Finite := by
  classical
  let f : (I → Bool) → A := fun v i => if v i then 1 else -1
  apply (Set.finite_range f).subset
  intro x hx
  refine ⟨fun i => decide (x i=1), ?_⟩
  funext i; rcases hx.2 i with h|h <;> norm_num [f,h]

theorem K_compact : IsCompact K := by
  have hc : IsCompact (Set.univ.pi fun _ : I => Set.Icc (-1:ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hh : IsClosed ({x : A | InH x} : Set A) := by
    exact isClosed_eq (by fun_prop : Continuous (fun x : A => ∑ i, x i)) continuous_const
  have eqs : K = (Set.univ.pi fun _ : I => Set.Icc (-1:ℝ) 1) ∩ {x : A | InH x} := by
    ext x
    constructor
    · rintro ⟨h,b⟩; exact ⟨fun i _ => b i,h⟩
    · rintro ⟨b,h⟩; exact ⟨h,fun i => b i (Set.mem_univ i)⟩
  rw [eqs]; exact hc.inter_right hh

theorem hull_balanced : convexHull ℝ V = K := by
  have h := closure_convexHull_extremePoints K_compact K_convex
  rw [extreme_set,(finite_V.isClosed_convexHull ℝ).closure_eq] at h
  exact h

theorem polar_is_vertex_slabs (y : A) :
    y∈polarK ↔ InH y ∧ ∀ v∈V, dot v y ≤ 1 := by
  constructor
  · rintro ⟨hh,h⟩; exact ⟨hh,fun v hv => h v (balanced_in_K hv)⟩
  · rintro ⟨hh,h⟩; refine ⟨hh,fun x hx => ?_⟩
    have hc : Convex ℝ ({z:A | dot z y ≤ 1} : Set A) := by
      intro a ha b hb r s hr hs hrs
      change dot a y ≤ 1 at ha; change dot b y ≤ 1 at hb
      change (∑ i, (r*a i+s*b i)*y i) ≤ 1
      simp only [add_mul,mul_assoc,Finset.sum_add_distrib,←Finset.mul_sum]
      change r*dot a y+s*dot b y ≤ 1
      nlinarith [mul_nonneg hr (sub_nonneg.mpr ha),mul_nonneg hs (sub_nonneg.mpr hb)]
    have sub : V ⊆ {z:A | dot z y ≤ 1} := fun v hv => h v hv
    exact (convexHull_min sub hc) (hull_balanced.symm ▸ hx)


theorem polar_convex : Convex ℝ polarK := by
  intro y hy z hz r s hr hs hrs
  constructor
  · change (∑ i, (r*y i+s*z i))=0
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hy.1,hz.1]; ring
  · intro x hx
    change (∑ i, x i * (r*y i+s*z i)) ≤ 1
    calc
      _ = r*dot x y+s*dot x z := by
        unfold dot; rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      _ ≤ 1 := by nlinarith [mul_nonneg hr (sub_nonneg.mpr (hy.2 x hx)),
                              mul_nonneg hs (sub_nonneg.mpr (hz.2 x hx))]

theorem normals_finite : NormalSet.Finite := by
  apply ((Set.finite_range u).union (Set.finite_range fun i : I => -(u i))).subset
  rintro x ⟨i,h|h⟩
  · exact Or.inl ⟨i,h.symm⟩
  · exact Or.inr ⟨i,h.symm⟩

theorem sum_u : (∑ i : I, u i) = (0:A) := by
  funext j
  simp [Finset.sum_apply, u, Finset.sum_sub_distrib]

theorem reconstruct {y : A} (hy : InH y) : (∑ i, y i • u i) = y := by
  funext j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,u,mul_sub,Finset.sum_sub_distrib,
    ←Finset.sum_mul,show (∑ i, y i)=0 from hy,zero_mul,sub_zero]
  simp [mul_ite]

/-- The true relative polar is precisely the convex hull of the twelve projected
signed axes, derived from separation; this is not supplied as an assumption. -/
theorem normal_hull : convexHull ℝ NormalSet = polarK := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ polar_convex
    rintro v ⟨i,rfl|rfl⟩
    · exact u_mem_polar i
    · exact neg_u_mem_polar i
  · intro y hy
    by_contra h
    obtain ⟨f,t,hf,hty⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ NormalSet) (normals_finite.isClosed_convexHull ℝ) h
    have hplus (i : I) : f (u i)<t := hf _ (subset_convexHull ℝ NormalSet ⟨i,Or.inl rfl⟩)
    have hminus (i : I) : -f (u i)<t := by
      simpa only [map_neg] using hf _ (subset_convexHull ℝ NormalSet ⟨i,Or.inr rfl⟩)
    have ht : 0<t := by linarith [hplus 0,hminus 0]
    let x : A := fun i => f (u i)/t
    have fx0 : (∑ i, f (u i))=0 := by rw [←map_sum,sum_u,map_zero]
    have hx : x ∈ K := by
      constructor
      · change (∑ i, f (u i)/t)=0
        rw [← Finset.sum_div,fx0,zero_div]
      · intro i
        change -1 ≤ f (u i)/t ∧ f (u i)/t ≤ 1
        constructor
        · apply (le_div_iff₀ ht).mpr; linarith [hminus i]
        · apply (div_le_iff₀ ht).mpr; linarith [hplus i]
    have frep : (∑ i, y i * f (u i))=f y := by
      calc
        _ = f (∑ i, y i • u i) := by simp
        _ = _ := congrArg f (reconstruct hy.1)
    have pair : dot x y = f y/t := by
      unfold dot
      calc
        _ = ∑ i, (y i * f (u i))/t := by
          apply Finset.sum_congr rfl
          intro i _; dsimp [x]; ring
        _ = _ := by rw [←Finset.sum_div,frep]
    have le := hy.2 x hx
    rw [pair,div_le_iff₀ ht] at le
    linarith


def axis (i : I) : A := fun j => if j=i then 1 else 0
def Axes : Set A := {x | ∃ i, x=axis i ∨ x=-(axis i)}
/-- Orthogonal projection for the real Euclidean coordinate pairing. -/
def proj : A →ₗ[ℝ] A where
  toFun := fun x j => x j - (∑ i, x i)/6
  map_add' x y := by
    funext j
    change (x j+y j)-(∑ i, (x i+y i))/6 = (x j-(∑i,x i)/6)+(y j-(∑i,y i)/6)
    rw [Finset.sum_add_distrib]; ring
  map_smul' a x := by
    funext j
    change a*x j-(∑ i,a*x i)/6 = a*(x j-(∑ i,x i)/6)
    rw [←Finset.mul_sum]; ring

theorem proj_apply (x : A) (j : I) : proj x j = x j-(∑ i,x i)/6 := rfl

theorem proj_mem_H (x : A) : InH (proj x) := by
  unfold InH
  simp only [proj_apply,Finset.sum_sub_distrib,Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem proj_fix {x:A} (hx : InH x) : proj x=x := by
  funext j; simp [proj_apply,show (∑ i,x i)=0 from hx]

theorem proj_orthogonal (x y : A) (hy : InH y) : dot (x-proj x) y = 0 := by
  change (∑ i, ((x i)-(proj x i))*y i)=0
  simp [proj_apply,← Finset.mul_sum,show (∑ i,y i)=0 from hy]

theorem proj_axis (i : I) : proj (axis i)=u i := by
  funext j; simp [proj_apply,axis,u]

theorem normals_image_axes : proj '' Axes = NormalSet := by
  ext y; constructor
  · rintro ⟨x,⟨i,h|h⟩,rfl⟩
    · exact ⟨i,Or.inl (h ▸ proj_axis i)⟩
    · exact ⟨i,Or.inr (by rw [h,map_neg,proj_axis])⟩
  · rintro ⟨i,rfl|rfl⟩
    · exact ⟨axis i,⟨i,Or.inl rfl⟩,proj_axis i⟩
    · exact ⟨-(axis i),⟨i,Or.inr rfl⟩,by rw [map_neg,proj_axis]⟩

theorem polar_is_crosspolytope_projection : proj '' convexHull ℝ Axes = polarK := by
  rw [proj.image_convexHull, normals_image_axes, normal_hull]

theorem normal_supports {w:A} (hw : w∈NormalSet) :
    Supports K w 1 ∧ sqNorm w=5/6 := by
  obtain ⟨i,rfl|rfl⟩ := hw
  · exact ⟨K_supports_u i,u_sq i⟩
  · refine ⟨⟨fun x hx => (neg_u_mem_polar i).2 x hx, -(facetCenter i),
      neg_K (facetCenter_mem i),?_⟩,?_⟩
    · calc
        dot (-(facetCenter i)) (-(u i)) = dot (facetCenter i) (u i) := by simp [dot]
        _ = (facetCenter i) i := dot_u (facetCenter_mem i).1 i
        _ = 1 := by norm_num [facetCenter,u]
    · simpa [sqNorm,dot] using u_sq i

theorem nonempty_V : V.Nonempty := by
  refine ⟨(fun i : I => if i.val<3 then 1 else -1),?_,?_⟩
  · norm_num [InH,Fin.sum_univ_succ]
  · intro i; dsimp; split_ifs <;> simp

theorem dot_perm (e : Equiv.Perm I) (x y:A) :
    dot (fun i => x (e i)) (fun i => y (e i)) = dot x y :=
  Equiv.sum_comp e (fun i => x i*y i)

theorem polar_perm_forward (e : Equiv.Perm I) (y:A) (hy:y∈polarK) :
    (fun i => y (e i))∈polarK := by
  refine ⟨?_, fun x hx => ?_⟩
  · change (∑ i, y (e i)) = 0; rw [Equiv.sum_comp e y]; exact hy.1
  · have hx1 := (K_perm e.symm x).mpr hx
    have hz := hy.2 _ hx1
    rw [←dot_perm e (fun i => x (e.symm i)) y] at hz
    simpa using hz

theorem polar_perm (e : Equiv.Perm I) (y:A) :
    (fun i => y (e i))∈polarK ↔ y∈polarK := by
  refine ⟨fun h => ?_, polar_perm_forward e y⟩
  simpa using polar_perm_forward e.symm (fun i => y (e i)) h

/-- A coordinate chart for intrinsic five-dimensional volumes and its inverse. -/
abbrev A5 := Fin 5 → ℝ
def chart (x : A) : A5 := fun i => x i.castSucc
def lift5 (z : A5) : A := Fin.snoc z (-∑ i,z i)

theorem chart_lift (z : A5) : chart (lift5 z)=z := by
  funext j; simp [chart,lift5]

theorem lift_H (z : A5) : InH (lift5 z) := by
  unfold InH; rw [Fin.sum_univ_castSucc]; simp only [lift5,Fin.snoc_castSucc,Fin.snoc_last,add_neg_cancel]

theorem lift_chart {x : A} (hx : InH x) : lift5 (chart x)=x := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · change Fin.snoc (α:=fun _ : Fin 6 => ℝ) (chart x) (-∑ i,chart x i) (Fin.last 5)=x (Fin.last 5)
    rw [Fin.snoc_last]
    unfold InH at hx; rw [Fin.sum_univ_castSucc] at hx
    change -(∑ i : Fin 5,x i.castSucc)=x (Fin.last 5)
    linarith
  · simp [chart,lift5]

def chartBody : Set A5 := {z | (∀ i,-1≤z i ∧ z i≤1) ∧ -1≤∑ i,z i ∧ ∑ i,z i≤1}
theorem chart_image : chart '' K = chartBody := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨fun i => hx.2 i.castSucc,?_⟩
    have hh := hx.1; unfold InH at hh; rw [Fin.sum_univ_castSucc] at hh
    change -1≤∑ i : Fin 5,x i.castSucc ∧ ∑ i : Fin 5,x i.castSucc≤1
    constructor <;> linarith [(hx.2 (Fin.last 5)).1,(hx.2 (Fin.last 5)).2]
  · intro hz; refine ⟨lift5 z,⟨lift_H z,?_⟩,chart_lift z⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [lift5,Fin.snoc_last]
      constructor <;> linarith [hz.2.1,hz.2.2]
    · simpa [lift5] using hz.1 j


/-- The unit direction in the intrinsic Euclidean metric. -/
def unitDirection (v : A) : A := fun i => v i/Real.sqrt (sqNorm v)

theorem unit_support {P : Set A} {v : A} (hs : Supports P v 1) (hv : 0<sqNorm v) :
    sqNorm (unitDirection v)=1 ∧
    Supports P (unitDirection v) (1/Real.sqrt (sqNorm v)) := by
  have hp := Real.sqrt_pos.2 hv
  have pair (x : A) : dot x (unitDirection v)=dot x v/Real.sqrt (sqNorm v) := by
    unfold dot unitDirection; simp [mul_div_assoc,Finset.sum_div]
  constructor
  · calc
      sqNorm (unitDirection v) = sqNorm v / (Real.sqrt (sqNorm v))^2 := by
        simp only [unitDirection,sqNorm,dot]; rw [Finset.sum_div]; apply Finset.sum_congr rfl
        intro i _; ring
      _ = 1 := by rw [Real.sq_sqrt hv.le,div_self hv.ne']
  · refine ⟨fun x hx => ?_,?_⟩
    · rw [pair]; exact div_le_div_of_nonneg_right (hs.1 x hx) hp.le
    · obtain ⟨x,hx,he⟩ := hs.2; exact ⟨x,hx,by rw [pair,he]⟩

theorem all_primal_unit_supports {w:A} (hw:w∈NormalSet) :
    sqNorm (unitDirection w)=1 ∧ Supports K (unitDirection w) (Real.sqrt (6/5)) := by
  obtain ⟨hs,hq⟩ := normal_supports hw
  have h := unit_support hs (by rw [hq]; norm_num)
  rw [hq] at h
  convert h using 2
  rw [one_div, ←Real.sqrt_inv]; norm_num

theorem all_polar_unit_supports {v:A} (hv:v∈V) :
    sqNorm (unitDirection v)=1 ∧ Supports polarK (unitDirection v) (Real.sqrt (1/6)) := by
  have h := unit_support (polar_supports_balanced hv) (by rw [balanced_sq hv]; norm_num)
  rw [balanced_sq hv] at h
  simpa [one_div,Real.sqrt_inv] using h

theorem dot_balanced_lt_of_ne {v w:A} (hv:v∈V) (hw:w∈V) (h:v≠w) : dot v w < 6 := by
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ w i := by
    by_contra hn; push Not at hn; exact h (funext hn)
  have hp (j:I) : v j*w j≤1 := by
    rcases hv.2 j with a|a <;> rcases hw.2 j with b|b <;> norm_num [a,b]
  have lt : v i*w i<1 := by
    rcases hv.2 i with a|a <;> rcases hw.2 i with b|b <;> first | exact (hi (a.trans b.symm)).elim | norm_num [a,b]
  calc
    dot v w < ∑ _i : I, (1:ℝ) := Finset.sum_lt_sum (fun j _ => hp j) ⟨i,Finset.mem_univ i,lt⟩
    _ = 6 := by norm_num

theorem polar_face_interior {v:A} (hv:v∈V) :
    ∃ y∈polarK, dot y v=1 ∧ ∀ w∈V, w≠v → dot y w<1 := by
  let y : A := fun i => v i/6
  have p (w:A) : dot y w = dot v w/6 := by
    unfold dot; rw [Finset.sum_div]; apply Finset.sum_congr rfl
    intro i _; dsimp [y]; ring
  have pin : y∈polarK := by
    apply (polar_is_vertex_slabs y).2
    refine ⟨?_,fun w hw => ?_⟩
    · change (∑ i,v i/6)=0; rw [←Finset.sum_div, hv.1,zero_div]
    · rw [dot_comm,p]
      by_cases h:v=w
      · subst w; rw [show dot v v=6 from balanced_sq hv]; norm_num
      · linarith [dot_balanced_lt_of_ne hv hw h]
  refine ⟨y,pin,?_,fun w hw hn => ?_⟩
  · rw [p,show dot v v=6 from balanced_sq hv]; norm_num
  · rw [p]; linarith [dot_balanced_lt_of_ne hv hw (Ne.symm hn)]

end LYZGeometry
#print axioms LYZGeometry.supports_and_radii
#print axioms LYZGeometry.K_is_normal_slabs
#print axioms LYZGeometry.max_sq

#print axioms LYZGeometry.hull_balanced
#print axioms LYZGeometry.polar_is_vertex_slabs

#print axioms LYZGeometry.normal_hull

#print axioms LYZGeometry.polar_is_crosspolytope_projection
#print axioms LYZGeometry.chart_image
#print axioms LYZGeometry.normal_supports

#print axioms LYZGeometry.all_primal_unit_supports
#print axioms LYZGeometry.all_polar_unit_supports
#print axioms LYZGeometry.polar_face_interior

