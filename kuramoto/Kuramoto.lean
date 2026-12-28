import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Exact Kuramoto equilibria on the unit circle (P0)

This file formalizes the rank-one Kuramoto equilibrium equations on the unit circle,
their quotient by simultaneous rotations, the bridge to the angle formulation, and
the construction showing the exact lower bound `2^n - 2` for every `n ≥ 2`
(in particular 14 classes for `n = 4`, exceeding the stated maximum 10).

No upper bound is formalized here.
-/

noncomputable section
open scoped BigOperators

namespace Kuramoto

/-! ## Basic definitions -/

/-- A configuration of `n` points on the unit circle. -/
structure CircleConfig (n : ℕ) where
  x : Fin n → ℝ
  y : Fin n → ℝ
  unit : ∀ i, x i ^ 2 + y i ^ 2 = 1

/-- The rank-one Kuramoto equilibrium condition. -/
def IsEquilibrium (n : ℕ) (k ω : Fin n → ℝ) (c : CircleConfig n) : Prop :=
  ∀ i : Fin n,
    (n : ℝ) * ω i =
      k i * ∑ j : Fin n, k j * (c.y i * c.x j - c.x i * c.y j)

/-- Admissible data: positive couplings, zero-sum frequencies, not identically zero. -/
def Admissible (n : ℕ) (k ω : Fin n → ℝ) : Prop :=
  (∀ i, 0 < k i) ∧ (∑ i, ω i = 0) ∧ (∃ i, ω i ≠ 0)

/-- Equivalence of configurations under a common SO(2) rotation. -/
def RotEq {n : ℕ} (c c' : CircleConfig n) : Prop :=
  ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
    ∀ i, c'.x i = a * c.x i - b * c.y i ∧
         c'.y i = b * c.x i + a * c.y i

lemma rotEq_refl {n : ℕ} (c : CircleConfig n) : RotEq c c := by
  refine ⟨1, 0, by norm_num, ?_⟩
  intro i
  simp

lemma rotEq_symm {n : ℕ} {c c' : CircleConfig n} (h : RotEq c c') : RotEq c' c := by
  rcases h with ⟨a, b, hab, hxy⟩
  refine ⟨a, -b, by
    have : (-b) ^ 2 = b ^ 2 := by ring
    linarith, ?_⟩
  intro i
  obtain ⟨hx, hy⟩ := hxy i
  constructor
  · rw [hx, hy]
    calc
      c.x i = (a ^ 2 + b ^ 2) * c.x i := by rw [hab]; ring
      _ = a * (a * c.x i - b * c.y i) - (-b) * (b * c.x i + a * c.y i) := by ring
  · rw [hx, hy]
    calc
      c.y i = (a ^ 2 + b ^ 2) * c.y i := by rw [hab]; ring
      _ = (-b) * (a * c.x i - b * c.y i) + a * (b * c.x i + a * c.y i) := by ring

lemma rotEq_trans {n : ℕ} {c c' c'' : CircleConfig n}
    (h1 : RotEq c c') (h2 : RotEq c' c'') : RotEq c c'' := by
  rcases h1 with ⟨a, b, hab, hxy1⟩
  rcases h2 with ⟨c0, d0, hcd, hxy2⟩
  refine ⟨c0 * a - d0 * b, c0 * b + d0 * a, ?_, ?_⟩
  · calc
      (c0 * a - d0 * b) ^ 2 + (c0 * b + d0 * a) ^ 2
          = (c0 ^ 2 + d0 ^ 2) * (a ^ 2 + b ^ 2) := by ring
      _ = 1 := by rw [hcd, hab]; ring
  · intro i
    obtain ⟨hx1, hy1⟩ := hxy1 i
    obtain ⟨hx2, hy2⟩ := hxy2 i
    constructor
    · rw [hx2, hx1, hy1]; ring
    · rw [hy2, hx1, hy1]; ring

def rotEqSetoid (n : ℕ) (k ω : Fin n → ℝ) :
    Setoid {c : CircleConfig n // IsEquilibrium n k ω c} where
  r a b := RotEq a.1 b.1
  iseqv := ⟨fun a => rotEq_refl a.1,
    fun h => rotEq_symm h,
    fun h1 h2 => rotEq_trans h1 h2⟩

/-- Equilibrium classes modulo common rotations. -/
abbrev EquilibriumClass (n : ℕ) (k ω : Fin n → ℝ) :=
  Quotient (rotEqSetoid n k ω)

def mkClass {n : ℕ} {k ω : Fin n → ℝ} {c : CircleConfig n}
    (h : IsEquilibrium n k ω c) : EquilibriumClass n k ω :=
  Quotient.mk (rotEqSetoid n k ω) ⟨c, h⟩

lemma mkClass_eq_iff {n : ℕ} {k ω : Fin n → ℝ} {c c' : CircleConfig n}
    (hc : IsEquilibrium n k ω c) (hc' : IsEquilibrium n k ω c') :
    mkClass hc = mkClass hc' ↔ RotEq c c' := by
  constructor
  · intro h
    exact Quotient.exact h
  · intro h
    exact Quotient.sound h

/-! ## Bridge to the angle formulation -/

/-- Circle configuration given by angles. -/
def angleConfig (n : ℕ) (θ : Fin n → ℝ) : CircleConfig n where
  x i := Real.cos (θ i)
  y i := Real.sin (θ i)
  unit i := by
    have h := Real.sin_sq_add_cos_sq (θ i)
    nlinarith

/-- The paper's angle equilibrium condition, with `sin(θ_i - θ_j)`. -/
def IsEquilibriumAngles (n : ℕ) (k ω : Fin n → ℝ) (θ : Fin n → ℝ) : Prop :=
  ∀ i : Fin n,
    (n : ℝ) * ω i =
      k i * ∑ j : Fin n, k j * Real.sin (θ i - θ j)

theorem equilibrium_angleConfig_iff (n : ℕ) (k ω : Fin n → ℝ) (θ : Fin n → ℝ) :
    IsEquilibrium n k ω (angleConfig n θ) ↔ IsEquilibriumAngles n k ω θ := by
  unfold IsEquilibrium IsEquilibriumAngles
  constructor <;> intro h i
  · rw [h i]
    refine congrArg (fun z => k i * z) ?_
    refine Finset.sum_congr rfl ?_
    intro j _
    simp only [angleConfig]
    rw [Real.sin_sub]
  · rw [h i]
    refine congrArg (fun z => k i * z) ?_
    refine Finset.sum_congr rfl ?_
    intro j _
    simp only [angleConfig]
    rw [Real.sin_sub]

/-- Every point on the unit circle is `(cos θ, sin θ)` for some angle. -/
lemma exists_angle_of_unit_circle {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ θ : ℝ, x = Real.cos θ ∧ y = Real.sin θ := by
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
  have hx_le : x ≤ 1 := by nlinarith [sq_nonneg (x - 1)]
  have hx_ge : -1 ≤ x := by nlinarith [sq_nonneg (x + 1)]
  have hxrange : x ∈ Set.range Real.cos := by
    rw [Real.range_cos]
    exact ⟨hx_ge, hx_le⟩
  rcases hxrange with ⟨θ, hθ⟩
  have hsin2 : y ^ 2 = Real.sin θ ^ 2 := by
    have hs := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hlin : y = Real.sin θ ∨ y = - Real.sin θ := by
    have hprod : (y - Real.sin θ) * (y + Real.sin θ) = 0 := by nlinarith
    rcases mul_eq_zero.mp hprod with h1 | h1
    · left; linarith
    · right; linarith
  rcases hlin with hy | hy
  · exact ⟨θ, hθ.symm, hy⟩
  · refine ⟨-θ, ?_, ?_⟩
    · rw [Real.cos_neg, ← hθ]
    · rw [Real.sin_neg, ← hy]

/-- Every unit-circle configuration admits angles, and equilibrium is equivalent
to the angle equilibrium condition. -/
theorem exists_angles_of_equilibrium {n : ℕ} {k ω : Fin n → ℝ}
    {c : CircleConfig n} (hc : IsEquilibrium n k ω c) :
    ∃ θ : Fin n → ℝ,
      (∀ i, c.x i = Real.cos (θ i) ∧ c.y i = Real.sin (θ i)) ∧
      IsEquilibriumAngles n k ω θ := by
  have hang : ∀ i, ∃ θ : ℝ, c.x i = Real.cos θ ∧ c.y i = Real.sin θ :=
    fun i => exists_angle_of_unit_circle (c.unit i)
  let θ : Fin n → ℝ := fun i => Classical.choose (hang i)
  have hθ : ∀ i, c.x i = Real.cos (θ i) ∧ c.y i = Real.sin (θ i) :=
    fun i => Classical.choose_spec (hang i)
  refine ⟨θ, hθ, ?_⟩
  have hce : IsEquilibrium n k ω (angleConfig n θ) := by
    intro i
    have hxi := hc i
    have hxfun : c.x = fun j => Real.cos (θ j) := funext fun j => (hθ j).1
    have hyfun : c.y = fun j => Real.sin (θ j) := funext fun j => (hθ j).2
    rw [hxfun, hyfun] at hxi
    simpa [angleConfig] using hxi
  exact (equilibrium_angleConfig_iff n k ω θ).mp hce

/-! ## The `n = 2` attainment -/

private lemma sqrt3_div_two_sq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

private lemma neg_sqrt3_div_two_sq : (-Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
  rw [show -Real.sqrt 3 / 2 = -(Real.sqrt 3 / 2) by ring, neg_sq, sqrt3_div_two_sq]

def cfg2a : CircleConfig 2 where
  x i := if i.val = 0 then 1 else Real.sqrt 3 / 2
  y i := if i.val = 0 then 0 else 1 / 2
  unit i := by
    fin_cases i
    · norm_num
    · simp [sqrt3_div_two_sq]; norm_num

def cfg2b : CircleConfig 2 where
  x i := if i.val = 0 then 1 else -Real.sqrt 3 / 2
  y i := if i.val = 0 then 0 else 1 / 2
  unit i := by
    fin_cases i
    · norm_num
    · simp [neg_sqrt3_div_two_sq]; norm_num

def k2 : Fin 2 → ℝ := fun _ => 1
def ω2 : Fin 2 → ℝ := fun i => if i.val = 0 then -1 / 4 else 1 / 4

lemma admissible2 : Admissible 2 k2 ω2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; simp [k2]
  · norm_num [ω2, Fin.sum_univ_two]
  · refine ⟨0, ?_⟩
    simp [ω2]

lemma isEquilibrium_cfg2a : IsEquilibrium 2 k2 ω2 cfg2a := by
  intro i
  fin_cases i <;>
    simp [cfg2a, k2, ω2, Fin.sum_univ_two] <;> ring_nf

lemma isEquilibrium_cfg2b : IsEquilibrium 2 k2 ω2 cfg2b := by
  intro i
  fin_cases i <;>
    simp [cfg2b, k2, ω2, Fin.sum_univ_two] <;> ring_nf

lemma rotEq_preserves_dot {n : ℕ} {c c' : CircleConfig n} (h : RotEq c c') (i j : Fin n) :
    c'.x i * c'.x j + c'.y i * c'.y j =
      c.x i * c.x j + c.y i * c.y j := by
  rcases h with ⟨a, b, hab, hxy⟩
  obtain ⟨hxi, hyi⟩ := hxy i
  obtain ⟨hxj, hyj⟩ := hxy j
  rw [hxi, hyi, hxj, hyj]
  have : (a * c.x i - b * c.y i) * (a * c.x j - b * c.y j) +
        (b * c.x i + a * c.y i) * (b * c.x j + a * c.y j)
      = (a ^ 2 + b ^ 2) * (c.x i * c.x j + c.y i * c.y j) := by ring
  rw [this, hab]
  ring

lemma cfg2a_ne_rot_cfg2b : ¬ RotEq cfg2a cfg2b := by
  intro h
  have hdot := rotEq_preserves_dot h 0 1
  simp [cfg2a, cfg2b] at hdot
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)
  linarith

theorem n2_attainment :
    ∃ k ω : Fin 2 → ℝ, Admissible 2 k ω ∧
      ∃ f : Fin (2 ^ 2 - 2) → EquilibriumClass 2 k ω, Function.Injective f := by
  refine ⟨k2, ω2, admissible2, ?_⟩
  have h01 : ¬ mkClass isEquilibrium_cfg2a = mkClass isEquilibrium_cfg2b := by
    intro h
    exact cfg2a_ne_rot_cfg2b ((mkClass_eq_iff isEquilibrium_cfg2a isEquilibrium_cfg2b).mp h)
  let e : Fin 2 ≃ Fin (2 ^ 2 - 2) :=
    Fintype.equivFinOfCardEq (by norm_num [Fintype.card_fin])
  let g : Fin 2 → EquilibriumClass 2 k2 ω2 := fun i =>
    if i.val = 0 then mkClass isEquilibrium_cfg2a else mkClass isEquilibrium_cfg2b
  have hg : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · simp [g] at hij; exact absurd hij h01
    · simp [g] at hij; exact absurd hij.symm h01
    · rfl
  refine ⟨fun i => g (e.symm i), hg.comp e.symm.injective⟩

/-! ## General construction for `n = m + 3` -/

def KG (m : ℕ) : ℝ := 2 * (m : ℝ) + 2
def WG (m : ℕ) : ℝ := 2 * (m : ℝ) + 3
def rG (m : ℕ) : ℝ := KG m / WG m
def epsG (m : ℕ) : ℝ := 1 / (10 * ((m : ℝ) + 3) ^ 2)
def levG (m : ℕ) : ℝ := 1 / (10 * ((m : ℝ) + 3))
def t0G (m : ℕ) : ℝ := 1 / (4 * ((m : ℝ) + 3))

def kG (m : ℕ) (i : Fin (m + 3)) : ℝ :=
  if i.val = m + 2 then KG m else if i.val = m + 1 then 1 else 2

def ωG (m : ℕ) (i : Fin (m + 3)) : ℝ :=
  if i.val = m + 2 then epsG m * KG m else -epsG m * rG m * kG m i

lemma KG_pos (m : ℕ) : 0 < KG m := by unfold KG; positivity
lemma WG_pos (m : ℕ) : 0 < WG m := by unfold WG; positivity
lemma epsG_pos (m : ℕ) : 0 < epsG m := by unfold epsG; positivity
lemma levG_pos (m : ℕ) : 0 < levG m := by unfold levG; positivity
lemma t0G_pos (m : ℕ) : 0 < t0G m := by unfold t0G; positivity

lemma rG_nonneg (m : ℕ) : 0 ≤ rG m :=
  div_nonneg (KG_pos m).le (WG_pos m).le

lemma rG_lt_one (m : ℕ) : rG m < 1 := by
  unfold rG
  rw [div_lt_iff₀ (WG_pos m)]
  unfold KG WG
  have hm : (0 : ℝ) ≤ m := by exact_mod_cast Nat.zero_le m
  linarith

lemma t0G_lt_one (m : ℕ) : t0G m < 1 := by
  unfold t0G
  rw [div_lt_iff₀ (by positivity)]
  have hm : (0 : ℝ) ≤ m := by exact_mod_cast Nat.zero_le m
  norm_num
  linarith

lemma kG_pos (m : ℕ) (i : Fin (m + 3)) : 0 < kG m i := by
  unfold kG
  split_ifs
  · exact KG_pos m
  · norm_num
  · norm_num

lemma sum_kG_first (m : ℕ) :
    ∑ i : Fin (m + 2), kG m i.castSucc = WG m := by
  rw [Fin.sum_univ_castSucc (f := fun i : Fin (m + 2) => kG m i.castSucc)]
  have h1 : (∑ i : Fin (m + 1), kG m i.castSucc.castSucc) = (2 : ℝ) * (m + 1) := by
    calc
      (∑ i : Fin (m + 1), kG m i.castSucc.castSucc)
          = ∑ i : Fin (m + 1), (2 : ℝ) := by
        apply Finset.sum_congr rfl
        intro i _
        have hi : i.val < m + 1 := i.isLt
        have hne1 : i.val ≠ m + 1 := by omega
        have hne2 : i.val ≠ m + 2 := by omega
        simp [kG, Fin.val_castSucc, hne1, hne2]
      _ = (2 : ℝ) * (m + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
  have hlast : kG m (Fin.last (m + 1)).castSucc = 1 := by
    simp [kG]
  rw [h1, hlast]
  unfold WG
  push_cast
  ring

lemma sum_ωG (m : ℕ) : ∑ i : Fin (m + 3), ωG m i = 0 := by
  rw [Fin.sum_univ_castSucc (f := ωG m)]
  have hfirst : (∑ i : Fin (m + 2), ωG m i.castSucc) =
      -epsG m * rG m * WG m := by
    calc
      (∑ i : Fin (m + 2), ωG m i.castSucc)
          = ∑ i : Fin (m + 2), (-epsG m * rG m * kG m i.castSucc) := by
        apply Finset.sum_congr rfl
        intro i _
        have hne : i.val ≠ m + 2 := by have := i.isLt; omega
        simp [ωG, Fin.val_castSucc, hne]
      _ = -epsG m * rG m * (∑ i : Fin (m + 2), kG m i.castSucc) := by
        rw [Finset.mul_sum]
      _ = -epsG m * rG m * WG m := by rw [sum_kG_first]
  have hlast : ωG m (Fin.last (m + 2)) = epsG m * KG m := by simp [ωG]
  rw [hfirst, hlast]
  unfold rG
  have hW : WG m ≠ 0 := (WG_pos m).ne'
  field_simp [hW]
  ring

lemma admissibleG (m : ℕ) : Admissible (m + 3) (kG m) (ωG m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; exact kG_pos m i
  · exact sum_ωG m
  · refine ⟨Fin.last (m + 2), ?_⟩
    have hpos : 0 < epsG m * KG m := mul_pos (epsG_pos m) (KG_pos m)
    simpa [ωG] using hpos.ne'

/-! ### Sign patterns, weighted resultant and the function `H` -/

def bsign (b : Bool) : ℝ := if b then 1 else -1

lemma bsign_sq (b : Bool) : bsign b ^ 2 = 1 := by cases b <;> norm_num [bsign]
lemma abs_bsign (b : Bool) : |bsign b| = 1 := by cases b <;> norm_num [bsign]
lemma bsign_injective : Function.Injective bsign := by
  intro b c h
  cases b <;> cases c <;> first | rfl | (exfalso; norm_num [bsign] at h)

abbrev U (m : ℕ) := Fin (m + 2) → Bool

def allNeg (m : ℕ) : U m := fun _ => false

def wZ (m : ℕ) (i : Fin (m + 2)) : ℤ :=
  if i.val = m + 1 then 1 else 2

lemma wZ_pos (m : ℕ) (i : Fin (m + 2)) : 0 < wZ m i := by
  unfold wZ
  split_ifs <;> norm_num

lemma sum_wZ (m : ℕ) : ∑ i : Fin (m + 2), wZ m i = 2 * (m : ℤ) + 3 := by
  rw [Fin.sum_univ_castSucc (f := wZ m)]
  have h1 : (∑ i : Fin (m + 1), wZ m i.castSucc) = (m + 1 : ℤ) * 2 := by
    calc
      (∑ i : Fin (m + 1), wZ m i.castSucc) = ∑ i : Fin (m + 1), (2 : ℤ) := by
        apply Finset.sum_congr rfl
        intro i _
        have hi : i.val < m + 1 := i.isLt
        have hne : i.val ≠ m + 1 := by omega
        simp [wZ, Fin.val_castSucc, hne]
      _ = (m + 1 : ℤ) * 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
  have hlast : wZ m (Fin.last (m + 1)) = 1 := by simp [wZ]
  rw [h1, hlast]
  push_cast
  ring

def TZ (m : ℕ) (u : U m) : ℤ :=
  ∑ i : Fin (m + 2), if u i then wZ m i else -wZ m i

def PZ (m : ℕ) (u : U m) : ℤ :=
  ∑ i : Fin (m + 2), if u i then wZ m i else 0

lemma TZ_eq (m : ℕ) (u : U m) :
    TZ m u = -(2 * (m : ℤ) + 3) + 2 * PZ m u := by
  unfold TZ PZ
  calc
    (∑ i : Fin (m + 2), if u i then wZ m i else -wZ m i)
        = ∑ i : Fin (m + 2), (-wZ m i + 2 * (if u i then wZ m i else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      cases hui : u i <;> simp [hui] <;> ring
    _ = (∑ i : Fin (m + 2), -wZ m i) +
          ∑ i : Fin (m + 2), 2 * (if u i then wZ m i else 0) := by
      rw [Finset.sum_add_distrib]
    _ = -(∑ i : Fin (m + 2), wZ m i) +
          2 * (∑ i : Fin (m + 2), if u i then wZ m i else 0) := by
      rw [Finset.sum_neg_distrib, Finset.mul_sum]
    _ = -(2 * (m : ℤ) + 3) + 2 * PZ m u := by
      rw [sum_wZ]
      simp [PZ]

lemma TZ_compl (m : ℕ) (u : U m) :
    TZ m (fun i => !(u i)) = -TZ m u := by
  unfold TZ
  calc
    (∑ i : Fin (m + 2), if !(u i) then wZ m i else -wZ m i)
        = ∑ i : Fin (m + 2), -(if u i then wZ m i else -wZ m i) := by
      apply Finset.sum_congr rfl
      intro i _
      cases u i <;> simp
    _ = -(∑ i : Fin (m + 2), if u i then wZ m i else -wZ m i) := by
      rw [Finset.sum_neg_distrib]

lemma TZ_ne_zero (m : ℕ) (u : U m) : TZ m u ≠ 0 := by
  intro h
  have h' : 2 * (m : ℤ) + 3 = 2 * PZ m u := by
    rw [TZ_eq] at h
    linarith
  omega

lemma PZ_nonneg (m : ℕ) (u : U m) : 0 ≤ PZ m u := by
  unfold PZ
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact (wZ_pos m i).le
  · norm_num

lemma PZ_le_total (m : ℕ) (u : U m) : PZ m u ≤ ∑ i : Fin (m + 2), wZ m i := by
  unfold PZ
  apply Finset.sum_le_sum
  intro i _
  split_ifs
  · exact le_rfl
  · exact (wZ_pos m i).le

lemma TZ_upper (m : ℕ) (u : U m) : TZ m u ≤ 2 * (m : ℤ) + 3 := by
  rw [TZ_eq]
  have hP : PZ m u ≤ ∑ i : Fin (m + 2), wZ m i := PZ_le_total m u
  rw [sum_wZ] at hP
  linarith

lemma TZ_lower (m : ℕ) (u : U m) : -(2 * (m : ℤ) + 3) ≤ TZ m u := by
  rw [TZ_eq]
  have hP : 0 ≤ PZ m u := PZ_nonneg m u
  linarith

lemma exists_true_of_ne_allNeg {m : ℕ} {u : U m} (hu : u ≠ allNeg m) :
    ∃ i : Fin (m + 2), u i = true := by
  by_contra h
  apply hu
  funext i
  cases hui : u i with
  | false => rfl
  | true => exact absurd hui (fun hh => h ⟨i, hh⟩)

lemma PZ_ge_one (m : ℕ) (u : U m) (hu : u ≠ allNeg m) : 1 ≤ PZ m u := by
  rcases exists_true_of_ne_allNeg hu with ⟨i0, hi0⟩
  unfold PZ
  have hnonneg : ∀ i ∈ Finset.univ,
      0 ≤ (if u i then wZ m i else (0 : ℤ)) := by
    intro i _
    split_ifs
    · exact (wZ_pos m i).le
    · norm_num
  have hsingle : (if u i0 then wZ m i0 else (0 : ℤ)) ≤
      ∑ i : Fin (m + 2), if u i then wZ m i else (0 : ℤ) :=
    Finset.single_le_sum (f := fun i : Fin (m + 2) =>
      if u i then wZ m i else (0 : ℤ)) hnonneg (Finset.mem_univ i0)
  have hterm : 1 ≤ (if u i0 then wZ m i0 else (0 : ℤ)) := by
    rw [if_pos hi0]
    unfold wZ
    split_ifs <;> norm_num
  exact le_trans hterm hsingle

lemma TZ_not_allNeg_lower (m : ℕ) (u : U m) (hu : u ≠ allNeg m) :
    -(2 * (m : ℤ) + 1) ≤ TZ m u := by
  rw [TZ_eq]
  have hP : 1 ≤ PZ m u := PZ_ge_one m u hu
  linarith

lemma TZ_allNeg (m : ℕ) : TZ m (allNeg m) = -(2 * (m : ℤ) + 3) := by
  rw [TZ_eq]
  have hP : PZ m (allNeg m) = 0 := by simp [PZ, allNeg]
  rw [hP]
  ring

abbrev BType (m : ℕ) := {u : U m // TZ m u < 0 ∧ u ≠ allNeg m}

def TR (m : ℕ) (u : U m) : ℝ :=
  ∑ i : Fin (m + 2), kG m i.castSucc * bsign (u i)

lemma kG_castSucc_eq_wZ (m : ℕ) (i : Fin (m + 2)) :
    kG m i.castSucc = (wZ m i : ℝ) := by
  have hi : i.val < m + 2 := i.isLt
  have hne2 : i.val ≠ m + 2 := by omega
  unfold kG wZ
  simp only [Fin.val_castSucc]
  by_cases h : i.val = m + 1
  · simp [h, hne2]
  · simp [h, hne2]

lemma TR_eq_TZ (m : ℕ) (u : U m) : TR m u = (TZ m u : ℝ) := by
  unfold TR TZ
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [kG_castSucc_eq_wZ]
  cases hui : u i <;> simp [bsign, hui]

def Tsign (m : ℕ) (s : Fin (m + 3) → Bool) : ℝ :=
  ∑ i : Fin (m + 2), kG m i.castSucc * bsign (s i.castSucc)

def Eta (m : ℕ) (s : Fin (m + 3) → Bool) : ℝ :=
  bsign (s (Fin.last (m + 2)))

def H (m : ℕ) (s : Fin (m + 3) → Bool) (t : ℝ) : ℝ :=
  t * (Tsign m s * Real.sqrt (1 - (rG m) ^ 2 * t ^ 2) +
        Eta m s * KG m * Real.sqrt (1 - t ^ 2))

lemma Tsign_abs_le (m : ℕ) (s : Fin (m + 3) → Bool) :
    |Tsign m s| ≤ WG m := by
  unfold Tsign
  have h := Finset.abs_sum_le_sum_abs
    (fun i : Fin (m + 2) => kG m i.castSucc * bsign (s i.castSucc)) Finset.univ
  have hterm : ∀ i : Fin (m + 2),
      |kG m i.castSucc * bsign (s i.castSucc)| = kG m i.castSucc := by
    intro i
    rw [abs_mul, abs_of_nonneg (kG_pos m i.castSucc).le, abs_bsign]
    ring
  calc
    |∑ i : Fin (m + 2), kG m i.castSucc * bsign (s i.castSucc)|
        ≤ ∑ i : Fin (m + 2), |kG m i.castSucc * bsign (s i.castSucc)| := by
      simpa using h
    _ = ∑ i : Fin (m + 2), kG m i.castSucc := by
      apply Finset.sum_congr rfl
      intro i _
      exact hterm i
    _ = WG m := sum_kG_first m

lemma H_neg (m : ℕ) (s : Fin (m + 3) → Bool) (t : ℝ) :
    H m (fun i => !(s i)) t = - H m s t := by
  unfold H Tsign Eta
  have hT : (∑ i : Fin (m + 2),
        kG m i.castSucc * bsign (!(s i.castSucc))) =
      -(∑ i : Fin (m + 2), kG m i.castSucc * bsign (s i.castSucc)) := by
    calc
      (∑ i : Fin (m + 2), kG m i.castSucc * bsign (!(s i.castSucc)))
          = ∑ i : Fin (m + 2), -(kG m i.castSucc * bsign (s i.castSucc)) := by
        apply Finset.sum_congr rfl
        intro i _
        cases s i.castSucc <;> simp [bsign] <;> ring
      _ = -(∑ i : Fin (m + 2), kG m i.castSucc * bsign (s i.castSucc)) := by
        rw [Finset.sum_neg_distrib]
  have hE : bsign (!(s (Fin.last (m + 2)))) = - bsign (s (Fin.last (m + 2))) := by
    cases s (Fin.last (m + 2)) <;> simp [bsign]
  rw [hT, hE]
  ring

lemma H_zero (m : ℕ) (s : Fin (m + 3) → Bool) : H m s 0 = 0 := by
  simp [H]

/-! ### Elementary end-point estimates -/

private lemma sqrt_one_sub_bounds {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Real.sqrt (1 - z) ≤ 1 ∧ 1 - Real.sqrt (1 - z) ≤ z := by
  constructor
  · have h := Real.sqrt_le_sqrt (show 1 - z ≤ 1 by linarith)
    rwa [Real.sqrt_one] at h
  · have hle : 1 - z ≤ Real.sqrt (1 - z) := by
      rw [Real.le_sqrt_self_iff]
      linarith
    linarith

private lemma sqrt_sq_le_one_of_nonneg_lt_one {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    x ^ 2 ≤ 1 := by
  have hprod : 0 ≤ x * (1 - x) := mul_nonneg h0 (sub_nonneg.mpr h1.le)
  nlinarith

lemma rG_sq_le_one (m : ℕ) : (rG m) ^ 2 ≤ 1 :=
  sqrt_sq_le_one_of_nonneg_lt_one (rG_nonneg m) (rG_lt_one m)

lemma t0G_sq_le_one (m : ℕ) : (t0G m) ^ 2 ≤ 1 :=
  sqrt_sq_le_one_of_nonneg_lt_one (t0G_pos m).le (t0G_lt_one m)

private lemma small_bound (m : ℕ) : (WG m + KG m) * (t0G m) ^ 2 < 1 / 2 := by
  unfold WG KG t0G
  have hm : (0 : ℝ) ≤ m := by exact_mod_cast Nat.zero_le m
  have hn : (m : ℝ) + 3 ≠ 0 := by positivity
  field_simp [hn]
  nlinarith [sq_nonneg (m : ℝ)]

private lemma t0G_half_gt_level (m : ℕ) : levG m < t0G m / 2 := by
  unfold levG t0G
  have hm : (0 : ℝ) ≤ m := by exact_mod_cast Nat.zero_le m
  have hn : (m : ℝ) + 3 ≠ 0 := by positivity
  field_simp [hn]
  linarith

lemma H_t0_gt_level (m : ℕ) (s : Fin (m + 3) → Bool)
    (hA : 1 ≤ Tsign m s + Eta m s * KG m)
    (hT : |Tsign m s| ≤ WG m) :
    levG m < H m s (t0G m) := by
  have hm0 : (0 : ℝ) ≤ m := by exact_mod_cast Nat.zero_le m
  have ht0p : 0 < t0G m := t0G_pos m
  have ht0sq_le : (t0G m) ^ 2 ≤ 1 := t0G_sq_le_one m
  have hrsq_le : (rG m) ^ 2 ≤ 1 := rG_sq_le_one m
  have ht0sq_nn : 0 ≤ (t0G m) ^ 2 := sq_nonneg _
  have hrsq_nn : 0 ≤ (rG m) ^ 2 := sq_nonneg _
  have hz1_nn : 0 ≤ (rG m) ^ 2 * (t0G m) ^ 2 := mul_nonneg hrsq_nn ht0sq_nn
  have hz1_le : (rG m) ^ 2 * (t0G m) ^ 2 ≤ 1 := by
    calc
      (rG m) ^ 2 * (t0G m) ^ 2 ≤ 1 * (t0G m) ^ 2 :=
        mul_le_mul_of_nonneg_right hrsq_le ht0sq_nn
      _ = (t0G m) ^ 2 := by ring
      _ ≤ 1 := ht0sq_le
  have hR := sqrt_one_sub_bounds hz1_nn hz1_le
  have hS := sqrt_one_sub_bounds ht0sq_nn ht0sq_le
  let R := Real.sqrt (1 - (rG m) ^ 2 * (t0G m) ^ 2)
  let S := Real.sqrt (1 - (t0G m) ^ 2)
  have hR_le : R ≤ 1 := hR.1
  have hR_gap : 1 - R ≤ (rG m) ^ 2 * (t0G m) ^ 2 := hR.2
  have hS_le : S ≤ 1 := hS.1
  have hS_gap : 1 - S ≤ (t0G m) ^ 2 := hS.2
  let T := Tsign m s
  let η := Eta m s
  let K := KG m
  let W := WG m
  let E := T * (R - 1) + (η * K) * (S - 1)
  have hE_abs : |E| ≤ (W + K) * (t0G m) ^ 2 := by
    have htri : |E| ≤ |T * (R - 1)| + |(η * K) * (S - 1)| := abs_add_le _ _
    have h1 : |T * (R - 1)| = |T| * (1 - R) := by
      rw [abs_mul]
      have hR1 : |R - 1| = 1 - R := by
        rw [abs_of_nonpos (by linarith [hR_le])]
        ring
      rw [hR1]
    have h2 : |(η * K) * (S - 1)| = K * (1 - S) := by
      rw [abs_mul]
      have hS1 : |S - 1| = 1 - S := by
        rw [abs_of_nonpos (by linarith [hS_le])]
        ring
      have hη : |η| = 1 := by
        dsimp [η, Eta]
        exact abs_bsign _
      have hK : |K| = K := by
        dsimp [K]
        exact abs_of_nonneg (KG_pos m).le
      rw [hS1, abs_mul, hη, hK]
      ring
    have hT0 : 0 ≤ |T| := abs_nonneg _
    have hW0 : 0 ≤ W := (WG_pos m).le
    have hK0 : 0 ≤ K := (KG_pos m).le
    have hRgap0 : 0 ≤ 1 - R := by linarith [hR_le]
    have hSgap0 : 0 ≤ 1 - S := by linarith [hS_le]
    have hb1 : |T| * (1 - R) ≤ W * ((t0G m) ^ 2) := by
      calc
        |T| * (1 - R) ≤ |T| * ((rG m) ^ 2 * (t0G m) ^ 2) :=
          mul_le_mul_of_nonneg_left hR_gap hT0
        _ ≤ W * ((rG m) ^ 2 * (t0G m) ^ 2) :=
          mul_le_mul_of_nonneg_right hT hz1_nn
        _ ≤ W * ((t0G m) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hW0
          calc
            (rG m) ^ 2 * (t0G m) ^ 2 ≤ 1 * (t0G m) ^ 2 :=
              mul_le_mul_of_nonneg_right hrsq_le ht0sq_nn
            _ = (t0G m) ^ 2 := by ring
    have hb2 : K * (1 - S) ≤ K * ((t0G m) ^ 2) :=
      mul_le_mul_of_nonneg_left hS_gap hK0
    calc
      |E| ≤ |T * (R - 1)| + |(η * K) * (S - 1)| := htri
      _ = |T| * (1 - R) + K * (1 - S) := by rw [h1, h2]
      _ ≤ W * ((t0G m) ^ 2) + K * ((t0G m) ^ 2) := add_le_add hb1 hb2
      _ = (W + K) * (t0G m) ^ 2 := by ring
  have hE_lt : |E| < 1 / 2 := lt_of_le_of_lt hE_abs (small_bound m)
  have hE_ge : -(1 / 2) < E := by
    have := neg_abs_le E
    linarith
  -- `H(t0)/t0 = T + η*K + E`
  have hquot : H m s (t0G m) / t0G m = (T + η * K) + E := by
    unfold H
    rw [mul_div_cancel_left₀ _ ht0p.ne']
    have hRdef : Real.sqrt (1 - (rG m) ^ 2 * (t0G m) ^ 2) = R := rfl
    have hSdef : Real.sqrt (1 - (t0G m) ^ 2) = S := rfl
    rw [hRdef, hSdef]
    dsimp [T, η, K, E, R, S]
    ring
  have hquot_ge : (1 : ℝ) / 2 ≤ H m s (t0G m) / t0G m := by
    rw [hquot]
    linarith
  have hH_ge : t0G m / 2 ≤ H m s (t0G m) := by
    have h := mul_le_mul_of_nonneg_left hquot_ge ht0p.le
    rw [mul_div_cancel₀ _ ht0p.ne'] at h
    have heq : t0G m / 2 = t0G m * (1 / 2) := by ring
    rw [heq]
    exact h
  exact lt_of_lt_of_le (t0G_half_gt_level m) hH_ge

private lemma one_sub_rG_sq_ge_inv_WG (m : ℕ) :
    1 - (rG m) ^ 2 ≥ 1 / WG m := by
  unfold rG KG WG
  have hm : (0 : ℝ) ≤ m := by exact_mod_cast Nat.zero_le m
  have hW : 2 * (m : ℝ) + 3 ≠ 0 := by positivity
  rw [ge_iff_le]
  field_simp [hW]
  nlinarith

private lemma sqrt_inv_WG_gt_level (m : ℕ) :
    levG m < Real.sqrt (1 / WG m) := by
  rw [Real.lt_sqrt (levG_pos m).le]
  unfold levG WG
  have hm : (0 : ℝ) ≤ m := by exact_mod_cast Nat.zero_le m
  have hW : 2 * (m : ℝ) + 3 ≠ 0 := by positivity
  have hn : 10 * ((m : ℝ) + 3) ≠ 0 := by positivity
  field_simp [hW, hn]
  nlinarith [sq_nonneg (m : ℝ)]

lemma sqrt_one_sub_rG_sq_gt_level (m : ℕ) :
    levG m < Real.sqrt (1 - (rG m) ^ 2) := by
  have hle : Real.sqrt (1 / WG m) ≤ Real.sqrt (1 - (rG m) ^ 2) :=
    Real.sqrt_le_sqrt (one_sub_rG_sq_ge_inv_WG m)
  exact lt_of_lt_of_le (sqrt_inv_WG_gt_level m) hle

lemma H_one_lt_neg (m : ℕ) (s : Fin (m + 3) → Bool)
    (hT : Tsign m s ≤ -1) (hEta : Eta m s = 1) :
    H m s 1 < - levG m := by
  have hR := sqrt_one_sub_rG_sq_gt_level m
  have hR0 : 0 ≤ Real.sqrt (1 - (rG m) ^ 2) := Real.sqrt_nonneg _
  have hH : H m s 1 = Tsign m s * Real.sqrt (1 - (rG m) ^ 2) := by
    unfold H
    simp [hEta]
  rw [hH]
  calc
    Tsign m s * Real.sqrt (1 - (rG m) ^ 2)
        ≤ (-1) * Real.sqrt (1 - (rG m) ^ 2) :=
      mul_le_mul_of_nonneg_right hT hR0
    _ = - Real.sqrt (1 - (rG m) ^ 2) := by ring
    _ < - levG m := by linarith

/-! ### Base and extra sign vectors -/

def sBase (m : ℕ) (u : U m) : Fin (m + 3) → Bool :=
  fun i =>
    if h : i.val < m + 2 then
      if u = allNeg m then true else u ⟨i.val, h⟩
    else
      if u = allNeg m then false else true

def sExtraPlus (m : ℕ) (u : U m) : Fin (m + 3) → Bool :=
  fun i =>
    if h : i.val < m + 2 then u ⟨i.val, h⟩ else true

def sExtraMinus (m : ℕ) (u : U m) : Fin (m + 3) → Bool :=
  fun i =>
    if h : i.val < m + 2 then !(u ⟨i.val, h⟩) else false

lemma sBase_castSucc_allNeg (m : ℕ) (i : Fin (m + 2)) :
    sBase m (allNeg m) i.castSucc = true := by
  unfold sBase
  have hlt : i.castSucc.val < m + 2 := by simpa [Fin.val_castSucc] using i.isLt
  simp [hlt]

lemma sBase_last_allNeg (m : ℕ) :
    sBase m (allNeg m) (Fin.last (m + 2)) = false := by
  unfold sBase
  have hnot : ¬ (Fin.last (m + 2)).val < m + 2 := by simp
  simp [hnot]

lemma sBase_castSucc_nonall (m : ℕ) (u : U m) (hu : u ≠ allNeg m)
    (i : Fin (m + 2)) :
    sBase m u i.castSucc = u i := by
  unfold sBase
  have hlt : i.castSucc.val < m + 2 := by simpa [Fin.val_castSucc] using i.isLt
  rw [dif_pos hlt]
  simp [hu]

lemma sBase_last_nonall (m : ℕ) (u : U m) (hu : u ≠ allNeg m) :
    sBase m u (Fin.last (m + 2)) = true := by
  unfold sBase
  have hnot : ¬ (Fin.last (m + 2)).val < m + 2 := by simp
  simp [hnot, hu]

lemma sBase_injective (m : ℕ) : Function.Injective (sBase m) := by
  intro u v h
  have hlast := congrFun h (Fin.last (m + 2))
  by_cases hu : u = allNeg m
  · subst hu
    have hv : v = allNeg m := by
      by_contra hv
      rw [sBase_last_allNeg] at hlast
      rw [sBase_last_nonall m v hv] at hlast
      contradiction
    exact hv.symm
  · by_cases hv : v = allNeg m
    · subst hv
      rw [sBase_last_nonall m u hu] at hlast
      rw [sBase_last_allNeg] at hlast
      contradiction
    · funext i
      have hi := congrFun h (Fin.castSucc i)
      rw [sBase_castSucc_nonall m u hu i, sBase_castSucc_nonall m v hv i] at hi
      exact hi

lemma Tsign_sBase_allNeg (m : ℕ) (u : U m) (hu : u = allNeg m) :
    Tsign m (sBase m u) = WG m := by
  subst hu
  unfold Tsign
  calc
    (∑ i : Fin (m + 2), kG m i.castSucc * bsign (sBase m (allNeg m) i.castSucc))
        = ∑ i : Fin (m + 2), kG m i.castSucc := by
      apply Finset.sum_congr rfl
      intro i _
      rw [sBase_castSucc_allNeg]
      simp [bsign]
    _ = WG m := sum_kG_first m

lemma Eta_sBase_allNeg (m : ℕ) (u : U m) (hu : u = allNeg m) :
    Eta m (sBase m u) = -1 := by
  subst hu
  unfold Eta
  rw [sBase_last_allNeg]
  simp [bsign]

lemma Tsign_sBase_nonall (m : ℕ) (u : U m) (hu : u ≠ allNeg m) :
    Tsign m (sBase m u) = TR m u := by
  unfold Tsign TR
  apply Finset.sum_congr rfl
  intro i _
  rw [sBase_castSucc_nonall m u hu i]

lemma Eta_sBase_nonall (m : ℕ) (u : U m) (hu : u ≠ allNeg m) :
    Eta m (sBase m u) = 1 := by
  unfold Eta
  rw [sBase_last_nonall m u hu]
  simp [bsign]

lemma A_sBase_ge_one (m : ℕ) (u : U m) :
    1 ≤ Tsign m (sBase m u) + Eta m (sBase m u) * KG m := by
  by_cases hu : u = allNeg m
  · rw [Tsign_sBase_allNeg m u hu, Eta_sBase_allNeg m u hu]
    unfold WG KG
    have hm : (0 : ℝ) ≤ m := by exact_mod_cast Nat.zero_le m
    linarith
  · rw [Tsign_sBase_nonall m u hu, Eta_sBase_nonall m u hu]
    have hT := TZ_not_allNeg_lower m u hu
    have htr : TR m u = (TZ m u : ℝ) := TR_eq_TZ m u
    have hTR : -(2 * (m : ℝ) + 1) ≤ TR m u := by
      rw [htr]
      exact_mod_cast hT
    unfold KG
    linarith

lemma sExtraPlus_castSucc (m : ℕ) (u : U m) (i : Fin (m + 2)) :
    sExtraPlus m u i.castSucc = u i := by
  unfold sExtraPlus
  have hlt : i.castSucc.val < m + 2 := by simpa [Fin.val_castSucc] using i.isLt
  rw [dif_pos hlt]
  exact congrArg u (Fin.ext rfl)

lemma sExtraPlus_last (m : ℕ) (u : U m) :
    sExtraPlus m u (Fin.last (m + 2)) = true := by
  unfold sExtraPlus
  have hnot : ¬ (Fin.last (m + 2)).val < m + 2 := by simp
  simp [hnot]

lemma sExtraMinus_eq_not (m : ℕ) (u : U m) :
    sExtraMinus m u = fun i => !(sExtraPlus m u i) := by
  funext i
  unfold sExtraMinus sExtraPlus
  by_cases h : i.val < m + 2
  · simp [h]
  · simp [h]

lemma Tsign_sExtraPlus (m : ℕ) (u : U m) :
    Tsign m (sExtraPlus m u) = TR m u := by
  unfold Tsign TR
  apply Finset.sum_congr rfl
  intro i _
  rw [sExtraPlus_castSucc]

lemma Eta_sExtraPlus (m : ℕ) (u : U m) :
    Eta m (sExtraPlus m u) = 1 := by
  unfold Eta
  rw [sExtraPlus_last]
  simp [bsign]

lemma A_sExtraPlus_ge_one (m : ℕ) (u : BType m) :
    1 ≤ Tsign m (sExtraPlus m u.1) + Eta m (sExtraPlus m u.1) * KG m := by
  rw [Tsign_sExtraPlus, Eta_sExtraPlus]
  have hu_ne : u.1 ≠ allNeg m := u.2.2
  have hT := TZ_not_allNeg_lower m u.1 hu_ne
  have htr : TR m u.1 = (TZ m u.1 : ℝ) := TR_eq_TZ m u.1
  have hTR : -(2 * (m : ℝ) + 1) ≤ TR m u.1 := by
    rw [htr]
    exact_mod_cast hT
  unfold KG
  linarith

lemma Tsign_sExtraPlus_le_neg_one (m : ℕ) (u : BType m) :
    Tsign m (sExtraPlus m u.1) ≤ -1 := by
  rw [Tsign_sExtraPlus]
  have hneg : TZ m u.1 < 0 := u.2.1
  have hTZ : TZ m u.1 ≤ -1 := by omega
  have htr : TR m u.1 = (TZ m u.1 : ℝ) := TR_eq_TZ m u.1
  rw [htr]
  exact_mod_cast hTZ

lemma H_sExtraMinus_eq_neg (m : ℕ) (u : U m) (t : ℝ) :
    H m (sExtraMinus m u) t = - H m (sExtraPlus m u) t := by
  rw [sExtraMinus_eq_not]
  exact H_neg m (sExtraPlus m u) t

/-! ### Continuity and IVT -/

lemma continuous_H (m : ℕ) (s : Fin (m + 3) → Bool) : Continuous (H m s) := by
  have hpoly1 : Continuous (fun t : ℝ => (rG m) ^ 2 * t ^ 2) := by
    exact continuous_const.mul (continuous_id.pow 2)
  have hpoly2 : Continuous (fun t : ℝ => t ^ 2) := continuous_id.pow 2
  have hrad1 : Continuous (fun t : ℝ => 1 - (rG m) ^ 2 * t ^ 2) :=
    continuous_const.sub hpoly1
  have hrad2 : Continuous (fun t : ℝ => 1 - t ^ 2) :=
    continuous_const.sub hpoly2
  have hsq1 : Continuous (fun t : ℝ => Real.sqrt (1 - (rG m) ^ 2 * t ^ 2)) :=
    Real.continuous_sqrt.comp hrad1
  have hsq2 : Continuous (fun t : ℝ => Real.sqrt (1 - t ^ 2)) :=
    Real.continuous_sqrt.comp hrad2
  unfold H
  exact continuous_id.mul
    ((continuous_const.mul hsq1).add (continuous_const.mul hsq2))

lemma exists_root_between {f : ℝ → ℝ} (hf : Continuous f) {a b target : ℝ}
    (hab : a ≤ b) (hfa_ne : f a ≠ target) (hfb_ne : f b ≠ target)
    (hcase : (f a < target ∧ target < f b) ∨ (f b < target ∧ target < f a)) :
    ∃ t : ℝ, a < t ∧ t < b ∧ f t = target := by
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hmem : target ∈ Set.Icc (f a) (f b) := ⟨h1.le, h2.le⟩
    have him := (intermediate_value_Icc hab hf.continuousOn) hmem
    rcases him with ⟨t, htI, hft⟩
    refine ⟨t, ?_, ?_, hft⟩
    · rcases lt_or_eq_of_le htI.1 with hlt | heq
      · exact hlt
      · exfalso; apply hfa_ne; rw [heq]; exact hft
    · rcases lt_or_eq_of_le htI.2 with hlt | heq
      · exact hlt
      · exfalso; apply hfb_ne; rw [heq] at hft; exact hft
  · have hmem : target ∈ Set.Icc (f b) (f a) := ⟨h1.le, h2.le⟩
    have him := (intermediate_value_Icc' hab hf.continuousOn) hmem
    rcases him with ⟨t, htI, hft⟩
    refine ⟨t, ?_, ?_, hft⟩
    · rcases lt_or_eq_of_le htI.1 with hlt | heq
      · exact hlt
      · exfalso; apply hfa_ne; rw [heq]; exact hft
    · rcases lt_or_eq_of_le htI.2 with hlt | heq
      · exact hlt
      · exfalso; apply hfb_ne; rw [heq] at hft; exact hft

/-! ### Existence of roots tagged by interval -/

lemma base_root_exists (m : ℕ) (u : U m) :
    ∃ t : ℝ, 0 < t ∧ t < t0G m ∧ H m (sBase m u) t = levG m := by
  have hzero : H m (sBase m u) 0 = 0 := H_zero m _
  have h0lt : H m (sBase m u) 0 < levG m := by
    rw [hzero]; exact levG_pos m
  have ht0gt : levG m < H m (sBase m u) (t0G m) :=
    H_t0_gt_level m (sBase m u) (A_sBase_ge_one m u) (Tsign_abs_le m _)
  have hne0 : H m (sBase m u) 0 ≠ levG m := by
    rw [hzero]; exact ne_of_lt (levG_pos m)
  have hnet0 : H m (sBase m u) (t0G m) ≠ levG m := ne_of_gt ht0gt
  have hcase : (H m (sBase m u) 0 < levG m ∧
        levG m < H m (sBase m u) (t0G m)) ∨
      (H m (sBase m u) (t0G m) < levG m ∧
        levG m < H m (sBase m u) 0) := Or.inl ⟨h0lt, ht0gt⟩
  rcases exists_root_between (continuous_H m (sBase m u)) (t0G_pos m).le
      hne0 hnet0 hcase with ⟨t, ht0, htt0, hH⟩
  exact ⟨t, ht0, htt0, hH⟩

lemma extra_plus_root_exists (m : ℕ) (u : BType m) :
    ∃ t : ℝ, t0G m < t ∧ t < 1 ∧ H m (sExtraPlus m u.1) t = levG m := by
  have ht0gt : levG m < H m (sExtraPlus m u.1) (t0G m) :=
    H_t0_gt_level m (sExtraPlus m u.1)
      (A_sExtraPlus_ge_one m u) (Tsign_abs_le m _)
  have h1lt : H m (sExtraPlus m u.1) 1 < - levG m :=
    H_one_lt_neg m (sExtraPlus m u.1)
      (Tsign_sExtraPlus_le_neg_one m u) (Eta_sExtraPlus m u.1)
  have h1lt' : H m (sExtraPlus m u.1) 1 < levG m := by
    linarith [levG_pos m]
  have hnet0 : H m (sExtraPlus m u.1) (t0G m) ≠ levG m := ne_of_gt ht0gt
  have hne1 : H m (sExtraPlus m u.1) 1 ≠ levG m := ne_of_lt h1lt'
  have hcase : (H m (sExtraPlus m u.1) (t0G m) < levG m ∧
        levG m < H m (sExtraPlus m u.1) 1) ∨
      (H m (sExtraPlus m u.1) 1 < levG m ∧
        levG m < H m (sExtraPlus m u.1) (t0G m)) := Or.inr ⟨h1lt', ht0gt⟩
  rcases exists_root_between (continuous_H m (sExtraPlus m u.1))
      (t0G_lt_one m).le hnet0 hne1 hcase with ⟨t, ht0, ht1, hH⟩
  exact ⟨t, ht0, ht1, hH⟩

lemma extra_minus_root_exists (m : ℕ) (u : BType m) :
    ∃ t : ℝ, t0G m < t ∧ t < 1 ∧ H m (sExtraMinus m u.1) t = levG m := by
  have ht0gt : levG m < H m (sExtraPlus m u.1) (t0G m) :=
    H_t0_gt_level m (sExtraPlus m u.1)
      (A_sExtraPlus_ge_one m u) (Tsign_abs_le m _)
  have h1lt : H m (sExtraPlus m u.1) 1 < - levG m :=
    H_one_lt_neg m (sExtraPlus m u.1)
      (Tsign_sExtraPlus_le_neg_one m u) (Eta_sExtraPlus m u.1)
  have ht0m : t0G m < 1 := t0G_lt_one m
  have hfa : H m (sExtraMinus m u.1) (t0G m) < levG m := by
    rw [H_sExtraMinus_eq_neg]
    linarith [levG_pos m]
  have hfb : levG m < H m (sExtraMinus m u.1) 1 := by
    rw [H_sExtraMinus_eq_neg]
    linarith
  have hne0 : H m (sExtraMinus m u.1) (t0G m) ≠ levG m := ne_of_lt hfa
  have hne1 : H m (sExtraMinus m u.1) 1 ≠ levG m := ne_of_gt hfb
  have hcase : (H m (sExtraMinus m u.1) (t0G m) < levG m ∧
        levG m < H m (sExtraMinus m u.1) 1) ∨
      (H m (sExtraMinus m u.1) 1 < levG m ∧
        levG m < H m (sExtraMinus m u.1) (t0G m)) := Or.inl ⟨hfa, hfb⟩
  rcases exists_root_between (continuous_H m (sExtraMinus m u.1))
      ht0m.le hne0 hne1 hcase with ⟨t, ht0, ht1, hH⟩
  exact ⟨t, ht0, ht1, hH⟩

noncomputable def baseRoot (m : ℕ) (u : U m) : ℝ :=
  Classical.choose (base_root_exists m u)

lemma baseRoot_spec (m : ℕ) (u : U m) :
    0 < baseRoot m u ∧ baseRoot m u < t0G m ∧
      H m (sBase m u) (baseRoot m u) = levG m :=
  Classical.choose_spec (base_root_exists m u)

noncomputable def extraPlusRoot (m : ℕ) (u : BType m) : ℝ :=
  Classical.choose (extra_plus_root_exists m u)

lemma extraPlusRoot_spec (m : ℕ) (u : BType m) :
    t0G m < extraPlusRoot m u ∧ extraPlusRoot m u < 1 ∧
      H m (sExtraPlus m u.1) (extraPlusRoot m u) = levG m :=
  Classical.choose_spec (extra_plus_root_exists m u)

noncomputable def extraMinusRoot (m : ℕ) (u : BType m) : ℝ :=
  Classical.choose (extra_minus_root_exists m u)

lemma extraMinusRoot_spec (m : ℕ) (u : BType m) :
    t0G m < extraMinusRoot m u ∧ extraMinusRoot m u < 1 ∧
      H m (sExtraMinus m u.1) (extraMinusRoot m u) = levG m :=
  Classical.choose_spec (extra_minus_root_exists m u)

/-! ### Configurations and the weighted resultant -/

def yOf (m : ℕ) (t : ℝ) (i : Fin (m + 3)) : ℝ :=
  if i.val = m + 2 then t else -rG m * t

def xOf (m : ℕ) (s : Fin (m + 3) → Bool) (t : ℝ) (i : Fin (m + 3)) : ℝ :=
  bsign (s i) * Real.sqrt (1 - (yOf m t i) ^ 2)

lemma yOf_last (m : ℕ) (t : ℝ) :
    yOf m t (Fin.last (m + 2)) = t := by
  simp [yOf]

lemma yOf_castSucc (m : ℕ) (t : ℝ) (i : Fin (m + 2)) :
    yOf m t i.castSucc = -rG m * t := by
  unfold yOf
  have h : i.castSucc.val ≠ m + 2 := by
    simp [Fin.val_castSucc]
    omega
  rw [if_neg h]

lemma yOf_sq_lt_one (m : ℕ) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (i : Fin (m + 3)) : (yOf m t i) ^ 2 < 1 := by
  unfold yOf
  by_cases h : i.val = m + 2
  · rw [if_pos h]
    have hprod : 0 < t * (1 - t) := mul_pos ht0 (sub_pos.mpr ht1)
    nlinarith
  · rw [if_neg h]
    have hr0 : 0 ≤ rG m := rG_nonneg m
    have hr1 : rG m < 1 := rG_lt_one m
    have hz0 : 0 ≤ rG m * t := mul_nonneg hr0 ht0.le
    have hzle : rG m * t ≤ rG m := mul_le_of_le_one_right hr0 ht1.le
    have hz1 : rG m * t < 1 := lt_of_le_of_lt hzle hr1
    have hprod : 0 ≤ (rG m * t) * (1 - rG m * t) :=
      mul_nonneg hz0 (sub_nonneg.mpr hz1.le)
    nlinarith

lemma xOf_last (m : ℕ) (s : Fin (m + 3) → Bool) (t : ℝ) :
    xOf m s t (Fin.last (m + 2)) =
      bsign (s (Fin.last (m + 2))) * Real.sqrt (1 - t ^ 2) := by
  unfold xOf
  rw [yOf_last]

lemma xOf_castSucc (m : ℕ) (s : Fin (m + 3) → Bool) (t : ℝ)
    (i : Fin (m + 2)) :
    xOf m s t i.castSucc =
      bsign (s i.castSucc) * Real.sqrt (1 - (rG m) ^ 2 * t ^ 2) := by
  unfold xOf
  rw [yOf_castSucc]
  have hsq : (-rG m * t) ^ 2 = (rG m) ^ 2 * t ^ 2 := by ring
  rw [hsq]

def cfgOf (m : ℕ) (s : Fin (m + 3) → Bool) (t : ℝ)
    (ht0 : 0 < t) (ht1 : t < 1) : CircleConfig (m + 3) where
  x i := xOf m s t i
  y i := yOf m t i
  unit i := by
    have hsq : (yOf m t i) ^ 2 < 1 := yOf_sq_lt_one m t ht0 ht1 i
    have hrad : 0 ≤ 1 - (yOf m t i) ^ 2 := by linarith
    have hsqrt : (Real.sqrt (1 - (yOf m t i) ^ 2)) ^ 2 =
        1 - (yOf m t i) ^ 2 := Real.sq_sqrt hrad
    show (bsign (s i) * Real.sqrt (1 - (yOf m t i) ^ 2)) ^ 2 +
        (yOf m t i) ^ 2 = 1
    calc
      (bsign (s i) * Real.sqrt (1 - (yOf m t i) ^ 2)) ^ 2 + (yOf m t i) ^ 2
          = (bsign (s i)) ^ 2 * (Real.sqrt (1 - (yOf m t i) ^ 2)) ^ 2 +
              (yOf m t i) ^ 2 := by ring
      _ = 1 * (1 - (yOf m t i) ^ 2) + (yOf m t i) ^ 2 := by
        rw [bsign_sq, hsqrt]
      _ = 1 := by ring

def Sy (m : ℕ) (t : ℝ) : ℝ :=
  ∑ j : Fin (m + 3), kG m j * yOf m t j

def Sx (m : ℕ) (s : Fin (m + 3) → Bool) (t : ℝ) : ℝ :=
  ∑ j : Fin (m + 3), kG m j * xOf m s t j

lemma Sy_eq_zero (m : ℕ) (t : ℝ) : Sy m t = 0 := by
  unfold Sy
  rw [Fin.sum_univ_castSucc (f := fun j : Fin (m + 3) => kG m j * yOf m t j)]
  have hfirst : (∑ i : Fin (m + 2), kG m i.castSucc * yOf m t i.castSucc) =
      (-rG m * t) * WG m := by
    calc
      (∑ i : Fin (m + 2), kG m i.castSucc * yOf m t i.castSucc)
          = ∑ i : Fin (m + 2), kG m i.castSucc * (-rG m * t) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [yOf_castSucc]
      _ = (∑ i : Fin (m + 2), kG m i.castSucc) * (-rG m * t) := by
        rw [Finset.sum_mul]
      _ = WG m * (-rG m * t) := by rw [sum_kG_first]
      _ = (-rG m * t) * WG m := by ring
  have hlast : kG m (Fin.last (m + 2)) * yOf m t (Fin.last (m + 2)) =
      KG m * t := by
    rw [yOf_last]
    simp [kG]
  rw [hfirst, hlast]
  unfold rG
  have hW : WG m ≠ 0 := (WG_pos m).ne'
  field_simp [hW]
  ring

lemma Sx_eq (m : ℕ) (s : Fin (m + 3) → Bool) (t : ℝ) :
    Sx m s t =
      Tsign m s * Real.sqrt (1 - (rG m) ^ 2 * t ^ 2) +
        Eta m s * KG m * Real.sqrt (1 - t ^ 2) := by
  unfold Sx
  rw [Fin.sum_univ_castSucc (f := fun j : Fin (m + 3) => kG m j * xOf m s t j)]
  have hfirst : (∑ i : Fin (m + 2), kG m i.castSucc * xOf m s t i.castSucc) =
      Tsign m s * Real.sqrt (1 - (rG m) ^ 2 * t ^ 2) := by
    calc
      (∑ i : Fin (m + 2), kG m i.castSucc * xOf m s t i.castSucc)
          = ∑ i : Fin (m + 2),
              (kG m i.castSucc * bsign (s i.castSucc)) *
                Real.sqrt (1 - (rG m) ^ 2 * t ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [xOf_castSucc]
        ring
      _ = (∑ i : Fin (m + 2), kG m i.castSucc * bsign (s i.castSucc)) *
            Real.sqrt (1 - (rG m) ^ 2 * t ^ 2) := by
        rw [Finset.sum_mul]
      _ = Tsign m s * Real.sqrt (1 - (rG m) ^ 2 * t ^ 2) := rfl
  have hlast : kG m (Fin.last (m + 2)) * xOf m s t (Fin.last (m + 2)) =
      Eta m s * KG m * Real.sqrt (1 - t ^ 2) := by
    rw [xOf_last]
    unfold Eta
    simp [kG]
    ring
  rw [hfirst, hlast]

lemma H_eq_mul_Sx (m : ℕ) (s : Fin (m + 3) → Bool) (t : ℝ) :
    H m s t = t * Sx m s t := by
  unfold H
  rw [Sx_eq]

lemma Sx_of_H (m : ℕ) (s : Fin (m + 3) → Bool) (t : ℝ) (ht : t ≠ 0)
    (hH : H m s t = levG m) : Sx m s t = levG m / t := by
  rw [eq_div_iff ht]
  have h := hH
  rw [H_eq_mul_Sx] at h
  rw [mul_comm]
  exact h

lemma weighted_sum_expand (m : ℕ) (s : Fin (m + 3) → Bool) (t : ℝ)
    (i : Fin (m + 3)) :
    (∑ j : Fin (m + 3),
        kG m j * (yOf m t i * xOf m s t j - xOf m s t i * yOf m t j)) =
      yOf m t i * Sx m s t - xOf m s t i * Sy m t := by
  unfold Sx Sy
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma n_mul_epsG (m : ℕ) : ((m + 3 : ℕ) : ℝ) * epsG m = levG m := by
  rw [show ((m + 3 : ℕ) : ℝ) = (m : ℝ) + 3 by push_cast; ring]
  unfold epsG levG
  have hn : (m : ℝ) + 3 ≠ 0 := by positivity
  field_simp [hn]

lemma n_mul_epsG_real (m : ℕ) : ((m : ℝ) + 3) * epsG m = levG m := by
  rw [← n_mul_epsG m]
  push_cast
  ring

lemma cfgOf_isEquilibrium (m : ℕ) (s : Fin (m + 3) → Bool) (t : ℝ)
    (ht0 : 0 < t) (ht1 : t < 1) (hH : H m s t = levG m) :
    IsEquilibrium (m + 3) (kG m) (ωG m) (cfgOf m s t ht0 ht1) := by
  intro i
  dsimp only [cfgOf]
  change ((m + 3 : ℕ) : ℝ) * ωG m i =
    kG m i * ∑ j : Fin (m + 3),
      kG m j * (yOf m t i * xOf m s t j - xOf m s t i * yOf m t j)
  have hSy : Sy m t = 0 := Sy_eq_zero m t
  have htne : t ≠ 0 := ht0.ne'
  have hSx : Sx m s t = levG m / t := Sx_of_H m s t htne hH
  rw [weighted_sum_expand m s t i, hSy, mul_zero, sub_zero, hSx]
  by_cases hi : i.val = m + 2
  · have hlast : i = Fin.last (m + 2) := by
      apply Fin.ext
      simpa using hi
    rw [hlast]
    simp [ωG, kG, yOf]
    rw [show ((m : ℝ) + 3) * (epsG m * KG m) =
          (((m : ℝ) + 3) * epsG m) * KG m by ring, n_mul_epsG_real]
    field_simp [htne]
  · have hil : i.val < m + 2 := by
      have := i.isLt
      omega
    have hy : yOf m t i = -rG m * t := by
      unfold yOf
      rw [if_neg hi]
    have hω : ωG m i = -epsG m * rG m * kG m i := by
      unfold ωG
      rw [if_neg hi]
    rw [hy, hω]
    rw [show ((m + 3 : ℕ) : ℝ) * (-epsG m * rG m * kG m i) =
          -(((m + 3 : ℕ) : ℝ) * epsG m) * rG m * kG m i by ring, n_mul_epsG]
    field_simp [htne]

/-! ### Distinctness modulo rotations -/

lemma rotEq_resultant_components (m : ℕ) (s s' : Fin (m + 3) → Bool)
    (t t' : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (ht0' : 0 < t') (ht1' : t' < 1)
    {a b : ℝ}
    (hxy : ∀ i, xOf m s' t' i = a * xOf m s t i - b * yOf m t i ∧
      yOf m t' i = b * xOf m s t i + a * yOf m t i) :
    Sx m s' t' = a * Sx m s t - b * Sy m t ∧
      Sy m t' = b * Sx m s t + a * Sy m t := by
  constructor
  · unfold Sx Sy
    calc
      (∑ j : Fin (m + 3), kG m j * xOf m s' t' j)
          = ∑ j : Fin (m + 3),
              kG m j * (a * xOf m s t j - b * yOf m t j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [(hxy j).1]
      _ = ∑ j : Fin (m + 3),
            (a * (kG m j * xOf m s t j) -
              b * (kG m j * yOf m t j)) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = (∑ j : Fin (m + 3), a * (kG m j * xOf m s t j)) -
            ∑ j : Fin (m + 3), b * (kG m j * yOf m t j) := by
        rw [Finset.sum_sub_distrib]
      _ = a * (∑ j : Fin (m + 3), kG m j * xOf m s t j) -
            b * (∑ j : Fin (m + 3), kG m j * yOf m t j) := by
        rw [Finset.mul_sum, Finset.mul_sum]
  · unfold Sy Sx
    calc
      (∑ j : Fin (m + 3), kG m j * yOf m t' j)
          = ∑ j : Fin (m + 3),
              kG m j * (b * xOf m s t j + a * yOf m t j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [(hxy j).2]
      _ = ∑ j : Fin (m + 3),
            (b * (kG m j * xOf m s t j) +
              a * (kG m j * yOf m t j)) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = (∑ j : Fin (m + 3), b * (kG m j * xOf m s t j)) +
            ∑ j : Fin (m + 3), a * (kG m j * yOf m t j) := by
        rw [Finset.sum_add_distrib]
      _ = b * (∑ j : Fin (m + 3), kG m j * xOf m s t j) +
            a * (∑ j : Fin (m + 3), kG m j * yOf m t j) := by
        rw [Finset.mul_sum, Finset.mul_sum]

lemma cfgOf_unique_of_rotEq (m : ℕ) (s s' : Fin (m + 3) → Bool)
    (t t' : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (ht0' : 0 < t') (ht1' : t' < 1)
    (hH : H m s t = levG m) (hH' : H m s' t' = levG m)
    (hrot : RotEq (cfgOf m s t ht0 ht1) (cfgOf m s' t' ht0' ht1')) :
    s = s' ∧ t = t' := by
  rcases hrot with ⟨a, b, hab, hxyc⟩
  have hxy : ∀ i, xOf m s' t' i = a * xOf m s t i - b * yOf m t i ∧
      yOf m t' i = b * xOf m s t i + a * yOf m t i :=
    fun i => hxyc i
  have hcomp := rotEq_resultant_components m s s' t t' ht0 ht1 ht0' ht1' hxy
  have hSx_t : Sx m s t = levG m / t := Sx_of_H m s t ht0.ne' hH
  have hSx_t' : Sx m s' t' = levG m / t' := Sx_of_H m s' t' ht0'.ne' hH'
  have hSy_t : Sy m t = 0 := Sy_eq_zero m t
  have hSy_t' : Sy m t' = 0 := Sy_eq_zero m t'
  have hSx_pos : 0 < Sx m s t := by
    rw [hSx_t]
    exact div_pos (levG_pos m) ht0
  have hSx'_pos : 0 < Sx m s' t' := by
    rw [hSx_t']
    exact div_pos (levG_pos m) ht0'
  have ha_mul : Sx m s' t' = a * Sx m s t := by
    rw [hcomp.1, hSy_t, mul_zero, sub_zero]
  have hb_zero : b = 0 := by
    have hSyrel : Sy m t' = b * Sx m s t + a * Sy m t := hcomp.2
    rw [hSy_t', hSy_t, mul_zero, add_zero] at hSyrel
    have hprod : b * Sx m s t = 0 := hSyrel.symm
    rcases mul_eq_zero.mp hprod with hb | hSx
    · exact hb
    · exact absurd hSx hSx_pos.ne'
  have ha_pos : 0 < a := by
    by_contra h
    push_neg at h
    have hnonpos : a * Sx m s t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h hSx_pos.le
    rw [← ha_mul] at hnonpos
    exact (not_lt_of_ge hnonpos) hSx'_pos
  have ha_one : a = 1 := by
    have hab' : a ^ 2 = 1 := by
      rw [hb_zero] at hab
      nlinarith
    rcases sq_eq_one_iff.mp hab' with h | h
    · exact h
    · linarith
  have hxyid : ∀ i, xOf m s' t' i = xOf m s t i ∧
      yOf m t' i = yOf m t i := by
    intro i
    have h := hxy i
    rw [ha_one, hb_zero] at h
    simpa using h
  have ht_eq : t' = t := by
    have h := (hxyid (Fin.last (m + 2))).2
    rw [yOf_last, yOf_last] at h
    exact h
  have hs_eq : s = s' := by
    funext i
    have hxyi := hxyid i
    have hrad_pos : 0 < 1 - (yOf m t i) ^ 2 := by
      linarith [yOf_sq_lt_one m t ht0 ht1 i]
    have hsqrt_pos : 0 < Real.sqrt (1 - (yOf m t i) ^ 2) :=
      Real.sqrt_pos.mpr hrad_pos
    have hx := hxyi.1
    unfold xOf at hx
    rw [hxyi.2] at hx
    have hsign : bsign (s' i) = bsign (s i) :=
      mul_right_cancel₀ hsqrt_pos.ne' hx
    exact (bsign_injective hsign).symm
  exact ⟨hs_eq, ht_eq.symm⟩

/-! ### The finite index type and its injection into equilibrium classes -/

def extraSign (m : ℕ) (u : BType m) : Bool → Fin (m + 3) → Bool
  | true => sExtraPlus m u.1
  | false => sExtraMinus m u.1

def extraRoot (m : ℕ) (u : BType m) : Bool → ℝ
  | true => extraPlusRoot m u
  | false => extraMinusRoot m u

abbrev Index (m : ℕ) := U m ⊕ (BType m × Bool)

def sOfIndex (m : ℕ) : Index m → Fin (m + 3) → Bool
  | Sum.inl u => sBase m u
  | Sum.inr p => extraSign m p.1 p.2

def tOfIndex (m : ℕ) : Index m → ℝ
  | Sum.inl u => baseRoot m u
  | Sum.inr p => extraRoot m p.1 p.2

lemma sExtraMinus_castSucc (m : ℕ) (u : U m) (i : Fin (m + 2)) :
    sExtraMinus m u i.castSucc = !(u i) := by
  unfold sExtraMinus
  have hlt : i.castSucc.val < m + 2 := by simpa [Fin.val_castSucc] using i.isLt
  rw [dif_pos hlt]
  have hidx : (⟨i.castSucc.val, hlt⟩ : Fin (m + 2)) = i := Fin.ext rfl
  rw [hidx]

lemma sExtraMinus_last (m : ℕ) (u : U m) :
    sExtraMinus m u (Fin.last (m + 2)) = false := by
  unfold sExtraMinus
  have hnot : ¬ (Fin.last (m + 2)).val < m + 2 := by simp
  rw [dif_neg hnot]

lemma extraSign_injective (m : ℕ) (u v : BType m) (b c : Bool)
    (h : extraSign m u b = extraSign m v c) : u = v ∧ b = c := by
  cases b <;> cases c
  · simp only [extraSign] at h
    have hu : u = v := by
      apply Subtype.ext
      funext i
      have hui := congrFun h (Fin.castSucc i)
      rw [sExtraMinus_castSucc, sExtraMinus_castSucc] at hui
      cases h1 : u.1 i <;> cases h2 : v.1 i <;> simp [h1, h2] at hui ⊢
    exact ⟨hu, rfl⟩
  · simp only [extraSign] at h
    have hlast := congrFun h (Fin.last (m + 2))
    rw [sExtraMinus_last, sExtraPlus_last] at hlast
    simp at hlast
  · simp only [extraSign] at h
    have hlast := congrFun h (Fin.last (m + 2))
    rw [sExtraMinus_last, sExtraPlus_last] at hlast
    simp at hlast
  · simp only [extraSign] at h
    have hu : u = v := by
      apply Subtype.ext
      funext i
      have hui := congrFun h (Fin.castSucc i)
      rw [sExtraPlus_castSucc, sExtraPlus_castSucc] at hui
      exact hui
    exact ⟨hu, rfl⟩

lemma tOfIndex_base_lt (m : ℕ) (u : U m) :
    tOfIndex m (Sum.inl u) < t0G m := by
  simpa [tOfIndex] using (baseRoot_spec m u).2.1

lemma tOfIndex_extra_gt (m : ℕ) (u : BType m) (b : Bool) :
    t0G m < tOfIndex m (Sum.inr (u, b)) := by
  cases b
  · simpa [tOfIndex, extraRoot] using (extraMinusRoot_spec m u).1
  · simpa [tOfIndex, extraRoot] using (extraPlusRoot_spec m u).1

lemma tOfIndex_bounds (m : ℕ) (idx : Index m) :
    0 < tOfIndex m idx ∧ tOfIndex m idx < 1 := by
  cases idx with
  | inl u =>
    have h := baseRoot_spec m u
    exact ⟨h.1, lt_trans h.2.1 (t0G_lt_one m)⟩
  | inr p =>
    rcases p with ⟨u, b⟩
    cases b
    · have h := extraMinusRoot_spec m u
      exact ⟨lt_trans (t0G_pos m) h.1, h.2.1⟩
    · have h := extraPlusRoot_spec m u
      exact ⟨lt_trans (t0G_pos m) h.1, h.2.1⟩

lemma H_tOfIndex (m : ℕ) (idx : Index m) :
    H m (sOfIndex m idx) (tOfIndex m idx) = levG m := by
  cases idx with
  | inl u =>
    exact (baseRoot_spec m u).2.2
  | inr p =>
    rcases p with ⟨u, b⟩
    cases b
    · simpa [sOfIndex, tOfIndex, extraSign, extraRoot] using
        (extraMinusRoot_spec m u).2.2
    · simpa [sOfIndex, tOfIndex, extraSign, extraRoot] using
        (extraPlusRoot_spec m u).2.2

def configAtIndex (m : ℕ) (idx : Index m) : CircleConfig (m + 3) :=
  cfgOf m (sOfIndex m idx) (tOfIndex m idx)
    (tOfIndex_bounds m idx).1 (tOfIndex_bounds m idx).2

lemma isEquilibriumAtIndex (m : ℕ) (idx : Index m) :
    IsEquilibrium (m + 3) (kG m) (ωG m) (configAtIndex m idx) :=
  cfgOf_isEquilibrium m (sOfIndex m idx) (tOfIndex m idx)
    (tOfIndex_bounds m idx).1 (tOfIndex_bounds m idx).2 (H_tOfIndex m idx)

def classMap (m : ℕ) : Index m → EquilibriumClass (m + 3) (kG m) (ωG m) :=
  fun idx => mkClass (isEquilibriumAtIndex m idx)

lemma classMap_injective (m : ℕ) : Function.Injective (classMap m) := by
  intro idx1 idx2 h
  have hrot : RotEq (configAtIndex m idx1) (configAtIndex m idx2) := by
    unfold classMap at h
    exact (mkClass_eq_iff (isEquilibriumAtIndex m idx1)
      (isEquilibriumAtIndex m idx2)).mp h
  have huniq := cfgOf_unique_of_rotEq m
    (sOfIndex m idx1) (sOfIndex m idx2) (tOfIndex m idx1) (tOfIndex m idx2)
    (tOfIndex_bounds m idx1).1 (tOfIndex_bounds m idx1).2
    (tOfIndex_bounds m idx2).1 (tOfIndex_bounds m idx2).2
    (H_tOfIndex m idx1) (H_tOfIndex m idx2) hrot
  rcases idx1 with u1 | ⟨u1, b1⟩ <;> rcases idx2 with u2 | ⟨u2, b2⟩
  · have hsign := huniq.1
    change sBase m u1 = sBase m u2 at hsign
    have hu := sBase_injective m hsign
    rw [hu]
  · have hlt := tOfIndex_base_lt m u1
    have hgt := tOfIndex_extra_gt m u2 b2
    have heq := huniq.2
    change tOfIndex m (Sum.inl u1) = tOfIndex m (Sum.inr (u2, b2)) at heq
    linarith
  · have hlt := tOfIndex_base_lt m u2
    have hgt := tOfIndex_extra_gt m u1 b1
    have heq := huniq.2
    change tOfIndex m (Sum.inr (u1, b1)) = tOfIndex m (Sum.inl u2) at heq
    linarith
  · have hsign := huniq.1
    change extraSign m u1 b1 = extraSign m u2 b2 at hsign
    have hp := extraSign_injective m u1 u2 b1 b2 hsign
    rw [hp.1, hp.2]

/-! ### Cardinality of the index type -/

noncomputable instance BTypeFintype (m : ℕ) : Fintype (BType m) := by
  classical
  exact Fintype.ofFinite (BType m)

lemma card_BType (m : ℕ) : Fintype.card (BType m) = 2 ^ (m + 1) - 1 := by
  classical
  let negSet : Finset (U m) :=
    Finset.univ.filter (fun u : U m => TZ m u < 0)
  let posSet : Finset (U m) :=
    Finset.univ.filter (fun u : U m => 0 < TZ m u)
  have hneg_eq_pos : negSet.card = posSet.card := by
    refine Finset.card_nbij (s := negSet) (t := posSet)
      (fun u : U m => fun i => !(u i)) ?_ ?_ ?_
    · intro u hu
      change u ∈ Finset.univ.filter (fun u : U m => TZ m u < 0) at hu
      have hu' : TZ m u < 0 := (Finset.mem_filter.mp hu).2
      change (fun i => !(u i)) ∈
        Finset.univ.filter (fun u : U m => 0 < TZ m u)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [TZ_compl m u]; linarith⟩
    · intro u hu v hv huv
      funext i
      have hi := congrFun huv i
      cases hui : u i <;> cases hvi : v i <;> simp [hui, hvi] at hi ⊢
    · intro v hv
      change v ∈ Finset.univ.filter (fun u : U m => 0 < TZ m u) at hv
      have hv' : 0 < TZ m v := (Finset.mem_filter.mp hv).2
      refine ⟨fun i => !(v i), ?_, ?_⟩
      · change (fun i => !(v i)) ∈
          Finset.univ.filter (fun u : U m => TZ m u < 0)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [TZ_compl m v]; linarith⟩
      · funext i
        simp
  have hcover : negSet ∪ posSet = Finset.univ := by
    ext u
    simp only [negSet, posSet, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro _
      trivial
    · intro _
      exact lt_or_gt_of_ne (TZ_ne_zero m u)
  have hdisj : Disjoint negSet posSet := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    simp only [negSet, posSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    linarith
  have hsum : negSet.card + posSet.card = 2 ^ (m + 2) := by
    have h := Finset.card_union_of_disjoint hdisj
    rw [hcover, Finset.card_univ] at h
    change Fintype.card (Fin (m + 2) → Bool) = _ at h
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at h
    exact h.symm
  have hnegcard : negSet.card = 2 ^ (m + 1) := by
    have hsum2 : 2 * negSet.card = 2 ^ (m + 2) := by
      calc
        2 * negSet.card = negSet.card + negSet.card := by ring
        _ = negSet.card + posSet.card :=
          congrArg (fun x => negSet.card + x) hneg_eq_pos
        _ = 2 ^ (m + 2) := by simpa using hsum
    have hpow : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by
      rw [pow_succ]
      ring
    omega
  have hBcard : Fintype.card (BType m) =
      (Finset.univ.filter (fun u : U m => TZ m u < 0 ∧ u ≠ allNeg m)).card := by
    refine Fintype.card_of_subtype _ ?_
    intro u
    simp
  have hfilter : (Finset.univ.filter (fun u : U m => TZ m u < 0 ∧ u ≠ allNeg m)) =
      negSet.erase (allNeg m) := by
    ext u
    simp only [negSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase]
    tauto
  have hall : allNeg m ∈ negSet := by
    simp only [negSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [TZ_allNeg]
    have hm : (0 : ℤ) ≤ m := by exact_mod_cast Nat.zero_le m
    linarith
  rw [hBcard, hfilter, Finset.card_erase_of_mem hall, hnegcard]

lemma card_Index (m : ℕ) : Fintype.card (Index m) = 2 ^ (m + 3) - 2 := by
  classical
  have hB := card_BType m
  have hU : Fintype.card (U m) = 2 ^ (m + 2) := by
    unfold U
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  change Fintype.card (U m ⊕ (BType m × Bool)) = 2 ^ (m + 3) - 2
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, hU, hB]
  have hcalc : 2 ^ (m + 2) + (2 ^ (m + 1) - 1) * 2 = 2 ^ (m + 3) - 2 := by
    have hP : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    have h2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by
      rw [pow_succ]
      ring
    have h3 : 2 ^ (m + 3) = 4 * 2 ^ (m + 1) := by
      have hh : 2 ^ (m + 3) = 2 * 2 ^ (m + 2) := by
        rw [pow_succ]
        ring
      rw [hh, h2]
      ring
    rw [h2, h3]
    rw [Nat.sub_mul]
    norm_num
    omega
  exact hcalc

noncomputable def indexEquiv (m : ℕ) :
    Index m ≃ Fin (2 ^ (m + 3) - 2) := by
  classical
  exact Fintype.equivFinOfCardEq (card_Index m)

noncomputable def attainmentMap (m : ℕ) :
    Fin (2 ^ (m + 3) - 2) → EquilibriumClass (m + 3) (kG m) (ωG m) :=
  fun i => classMap m ((indexEquiv m).symm i)

lemma attainmentMap_injective (m : ℕ) : Function.Injective (attainmentMap m) := by
  intro i j hij
  have h1 : (indexEquiv m).symm i = (indexEquiv m).symm j :=
    classMap_injective m hij
  exact (indexEquiv m).symm.injective h1

theorem attainment_ge3 (m : ℕ) :
    Admissible (m + 3) (kG m) (ωG m) ∧
      ∃ f : Fin (2 ^ (m + 3) - 2) →
        EquilibriumClass (m + 3) (kG m) (ωG m), Function.Injective f :=
  ⟨admissibleG m, attainmentMap m, attainmentMap_injective m⟩

/-! ## Headline theorems -/

theorem all_n_attainment :
    ∀ n : ℕ, 2 ≤ n →
      ∃ k ω : Fin n → ℝ, Admissible n k ω ∧
        ∃ f : Fin (2 ^ n - 2) → EquilibriumClass n k ω, Function.Injective f := by
  intro n hn
  rcases Nat.lt_or_ge n 3 with hlt | hge
  · have hn2 : n = 2 := by omega
    rw [hn2]
    exact n2_attainment
  · obtain ⟨m, hm⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [hm]
    exact ⟨kG m, ωG m, admissibleG m, attainmentMap m, attainmentMap_injective m⟩

def k14 : Fin 4 → ℝ := fun i =>
  if i.val = 0 then 2 else if i.val = 1 then 2 else if i.val = 2 then 1 else 4

def ω14 : Fin 4 → ℝ := fun i =>
  if i.val = 0 then -1 / 100
  else if i.val = 1 then -1 / 100
  else if i.val = 2 then -1 / 200
  else 1 / 40

lemma kG_one_eq_k14 : kG 1 = k14 := by
  funext i
  fin_cases i <;> norm_num [kG, k14, KG]

lemma ωG_one_eq_ω14 : ωG 1 = ω14 := by
  funext i
  fin_cases i <;> norm_num [ωG, ω14, kG, KG, WG, rG, epsG]

theorem example14_values :
    k14 0 = 2 ∧ k14 1 = 2 ∧ k14 2 = 1 ∧ k14 3 = 4 ∧
    ω14 0 = -1 / 100 ∧ ω14 1 = -1 / 100 ∧
    ω14 2 = -1 / 200 ∧ ω14 3 = 1 / 40 := by
  norm_num [k14, ω14]

theorem example14 :
    Admissible 4 k14 ω14 ∧
      ∃ f : Fin 14 → EquilibriumClass 4 k14 ω14, Function.Injective f ∧
        ¬ ∃ g : EquilibriumClass 4 k14 ω14 → Fin 10, Function.Injective g := by
  have hk : k14 = kG 1 := kG_one_eq_k14.symm
  have hω : ω14 = ωG 1 := ωG_one_eq_ω14.symm
  rw [hk, hω]
  refine ⟨?_, ?_⟩
  · simpa using admissibleG 1
  · let f : Fin 14 → EquilibriumClass 4 (kG 1) (ωG 1) :=
      fun i => attainmentMap 1 i
    have hf : Function.Injective f := by
      intro i j hij
      exact attainmentMap_injective 1 hij
    refine ⟨f, ?_⟩
    refine ⟨hf, ?_⟩
    intro hg
    rcases hg with ⟨g, hginj⟩
    have hcomp : Function.Injective (g ∘ f) := hginj.comp hf
    have hcard := Fintype.card_le_of_injective (g ∘ f) hcomp
    have hle : (14 : ℕ) ≤ 10 := by
      simpa [Fintype.card_fin] using hcard
    omega

#print axioms all_n_attainment
#print axioms example14
#print axioms n2_attainment
#print axioms exists_angles_of_equilibrium

end Kuramoto
