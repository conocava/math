import SimplexMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

set_option warningAsError true
open scoped BigOperators ENNReal
open Set MeasureTheory
namespace YangJohn.CubeSlab
open YangJohn.SimplexMeasure

abbrev X := Fin 5 → ℝ
def cube : Set X := Icc 0 1
def cap (i : Fin 5) : Set X := stdSimplexLE 5 2 ∩ {x | 1 < x i}

theorem measurable_cap (i : Fin 5) : MeasurableSet (cap i) :=
  (measurable_stdSimplexLE 5 2).inter (measurableSet_lt measurable_const (measurable_pi_apply i))

theorem volume_cap_disjoint (i j : Fin 5) (hij : i ≠ j) : Disjoint (cap i) (cap j) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have h := hx.1
  change (∀ a, 0 ≤ x a) ∧ ∑ a, x a ≤ 2 at h
  have hi : 1 < x i := hx.2
  have hj : 1 < x j := hy.2
  have hle : x i + x j ≤ ∑ a, x a := by
    simpa [Finset.sum_pair hij] using
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i,j})
        (fun a _ _ => h.1 a))
  linarith [h.2]

theorem volume_cap (i : Fin 5) : volume (cap i) = ENNReal.ofReal (1/120 : ℝ) := by
  classical
  let e : X := fun j => if j = i then 1 else 0
  have he : ∑ j, e j = 1 := by simp [e]
  have hpre : (fun x : X => x + e) ⁻¹' cap i =
      stdSimplexLE 5 1 \ {x | x i = 0} := by
    ext x
    change (((∀ j, 0 ≤ x j + e j) ∧ ∑ j, (x j + e j) ≤ 2) ∧ 1 < x i + e i) ↔
      (((∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1) ∧ x i ≠ 0)
    rw [Finset.sum_add_distrib, he]
    have ei : e i = 1 := by simp [e]
    rw [ei]
    constructor
    · rintro ⟨⟨hx, hs⟩, hi⟩
      refine ⟨⟨?_, by linarith⟩, by linarith⟩
      intro j
      by_cases h : j = i
      · subst j
        linarith
      · simpa [e, h] using hx j
    · rintro ⟨⟨hx, hs⟩, hi⟩
      refine ⟨⟨?_, by linarith⟩, by have := hx i; exact (lt_add_iff_pos_left _).mpr (lt_of_le_of_ne this (Ne.symm hi))⟩
      intro j
      apply add_nonneg (hx j)
      simp [e, apply_ite]
  have hnull : volume {x : X | x i = 0} = 0 :=
    Measure.pi_hyperplane (fun _ : Fin 5 => (volume : Measure ℝ)) i 0
  rw [← measure_preimage_add_right volume e (cap i), hpre, measure_sdiff_null hnull,
    volume_stdSimplexLE _ _ (by norm_num)]
  norm_num [Nat.factorial]

def lowerClosed : Set X := cube ∩ {x | ∑ i, x i ≤ 2}

theorem volume_lowerClosed : volume lowerClosed = ENNReal.ofReal (27/120 : ℝ) := by
  have hset : lowerClosed = stdSimplexLE 5 2 \ ⋃ i, cap i := by
    ext x
    simp only [lowerClosed, cube, Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq,
      Set.mem_sdiff, Set.mem_iUnion, Pi.le_def, Pi.zero_apply, Pi.one_apply, cap, stdSimplexLE, not_exists]
    constructor
    · rintro ⟨⟨hn, h1⟩, hs⟩
      exact ⟨⟨hn, hs⟩, fun i hh => (not_lt_of_ge (h1 i)) hh.2⟩
    · rintro ⟨⟨hn, hs⟩, hi⟩
      exact ⟨⟨hn, fun i => le_of_not_gt fun hh => hi i ⟨⟨hn, hs⟩, hh⟩⟩, hs⟩
  have hu : volume (⋃ i, cap i) = ENNReal.ofReal (5/120 : ℝ) := by
    rw [measure_iUnion (fun _ _ hij => volume_cap_disjoint _ _ hij) measurable_cap, tsum_fintype]
    simp_rw [volume_cap]
    rw [← ENNReal.ofReal_sum_of_nonneg]
    · congr 1
      norm_num
    · intro i hi
      positivity
  rw [hset, measure_sdiff ?_ (MeasurableSet.iUnion measurable_cap).nullMeasurableSet ?_,
    volume_stdSimplexLE _ _ (by norm_num), hu, ← ENNReal.ofReal_sub _ (by norm_num)]
  · norm_num [Nat.factorial]
  · exact Set.iUnion_subset fun i => Set.inter_subset_left
  · rw [hu]
    exact ENNReal.ofReal_ne_top

def lowerOpen : Set X := cube ∩ {x | ∑ i, x i < 2}
def upperOpen : Set X := cube ∩ {x | 3 < ∑ i, x i}
def central : Set X := cube ∩ {x | ∑ i, x i ∈ Icc 2 3}

theorem measurable_lowerOpen : MeasurableSet lowerOpen := by
  apply measurableSet_Icc.inter
  exact measurableSet_lt (by fun_prop) measurable_const

theorem measurable_upperOpen : MeasurableSet upperOpen := by
  apply measurableSet_Icc.inter
  exact measurableSet_lt measurable_const (by fun_prop)

theorem volume_lowerOpen : volume lowerOpen = ENNReal.ofReal (27/120 : ℝ) := by
  have hset : lowerOpen = lowerClosed \ {x | ∑ i, x i = 2} := by
    ext x
    simp [lowerOpen, lowerClosed, lt_iff_le_and_ne, and_assoc]
  rw [hset, measure_sdiff_null (volume_sumLevel 4 2), volume_lowerClosed]

theorem volume_upperOpen : volume upperOpen = ENNReal.ofReal (27/120 : ℝ) := by
  have hpre : ((1 : X) - ·) ⁻¹' upperOpen = lowerOpen := by
    ext x
    change (((0 : X) ≤ 1 - x ∧ 1 - x ≤ 1) ∧ 3 < ∑ i, (1 - x) i) ↔
      (((0 : X) ≤ x ∧ x ≤ 1) ∧ ∑ i, x i < 2)
    simp only [Pi.le_def, Pi.zero_apply, Pi.one_apply, Pi.sub_apply, Finset.sum_sub_distrib,
       Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
    constructor
    · rintro ⟨⟨h1,h0⟩,hs⟩
      exact ⟨⟨fun i => by linarith [h0 i], fun i => by linarith [h1 i]⟩, by linarith⟩
    · rintro ⟨⟨h0,h1⟩,hs⟩
      exact ⟨⟨fun i => by linarith [h1 i], fun i => by linarith [h0 i]⟩, by linarith⟩
  calc
    volume upperOpen = volume ((fun x : X => (1 : X) - x) ⁻¹' upperOpen) :=
      by
        have hp : ((fun x : X => (1 : X) - x) ⁻¹' upperOpen) =
            (fun x : X => (-1 : ℝ) • x) ⁻¹' ((fun y : X => y + 1) ⁻¹' upperOpen) := by
          ext x
          simp [sub_eq_add_neg, add_comm]
        rw [hp, Measure.addHaar_preimage_smul volume (by norm_num : (-1 : ℝ) ≠ 0),
          measure_preimage_add_right]
        simp
    _ = _ := by rw [hpre, volume_lowerOpen]

theorem volume_central : volume central = ENNReal.ofReal (66/120 : ℝ) := by
  have hc : volume cube = 1 := by
    change volume (Icc (0 : X) 1) = 1
    simp [Real.volume_Icc_pi]
  have hd : Disjoint lowerOpen upperOpen := by
    apply Set.disjoint_left.mpr
    intro x h1 h2
    have hlt : ∑ i, x i < 2 := h1.2
    have hgt : 3 < ∑ i, x i := h2.2
    linarith
  have hset : central = cube \ (lowerOpen ∪ upperOpen) := by
    ext x
    simp only [central, lowerOpen, upperOpen, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc,
      Set.mem_sdiff, Set.mem_union, not_or]
    constructor
    · rintro ⟨hc, h1, h2⟩
      exact ⟨hc, fun h => (not_lt_of_ge h1) h.2, fun h => (not_lt_of_ge h2) h.2⟩
    · rintro ⟨hc, h1, h2⟩
      exact ⟨hc, le_of_not_gt (fun hh => h1 ⟨hc,hh⟩), le_of_not_gt (fun hh => h2 ⟨hc,hh⟩)⟩
  have hv : volume (lowerOpen ∪ upperOpen) = ENNReal.ofReal (54/120 : ℝ) := by
    rw [measure_union hd measurable_upperOpen, volume_lowerOpen, volume_upperOpen,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hsc : lowerOpen ∪ upperOpen ⊆ cube := by
    intro x hx
    rcases hx with hx | hx
    · exact hx.1
    · exact hx.1
  have hfin : volume (lowerOpen ∪ upperOpen) ≠ ∞ := by rw [hv]; exact ENNReal.ofReal_ne_top
  rw [hset, measure_sdiff hsc ((measurable_lowerOpen.union measurable_upperOpen).nullMeasurableSet) hfin,
    hc, hv, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
  norm_num

#print axioms volume_central

/-- Five free coordinates of the centered cube slice in six variables; the
sixth coordinate is minus the sum of these coordinates. -/
def projectedBody : Set X := Icc (-1) 1 ∩ {x | ∑ i, x i ∈ Icc (-1) 1}

theorem volume_projectedBody : volume projectedBody = ENNReal.ofReal (88/5 : ℝ) := by
  have hpre : ((fun x : X => (1/2 : ℝ) • x + (1/2 : ℝ) • (1 : X)) ⁻¹' central) =
      projectedBody := by
    ext x
    change (((0 : X) ≤ (1/2 : ℝ) • x + (1/2 : ℝ) • 1 ∧
        (1/2 : ℝ) • x + (1/2 : ℝ) • 1 ≤ 1) ∧
        ∑ i, ((1/2 : ℝ) • x + (1/2 : ℝ) • (1 : X)) i ∈ Icc 2 3) ↔
      ((-1 : X) ≤ x ∧ x ≤ 1) ∧ ∑ i, x i ∈ Icc (-1) 1
    simp only [Set.mem_Icc, Pi.le_def, Pi.add_apply, Pi.smul_apply,
      Pi.one_apply, Pi.zero_apply, Pi.neg_apply, smul_eq_mul, mul_one,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    constructor
    · rintro ⟨⟨ha,hb⟩,hc,hd⟩
      exact ⟨⟨fun i => by linarith [ha i], fun i => by linarith [hb i]⟩, by linarith, by linarith⟩
    · rintro ⟨⟨ha,hb⟩,hc,hd⟩
      exact ⟨⟨fun i => by linarith [ha i], fun i => by linarith [hb i]⟩, by linarith, by linarith⟩
  have hp : ((fun x : X => (1/2 : ℝ) • x + (1/2 : ℝ) • (1 : X)) ⁻¹' central) =
      (fun x : X => (1/2 : ℝ) • x) ⁻¹'
        ((fun x : X => x + (1/2 : ℝ) • (1 : X)) ⁻¹' central) := rfl
  rw [← hpre, hp, Measure.addHaar_preimage_smul volume (by norm_num : (1/2 : ℝ) ≠ 0),
    measure_preimage_add_right, volume_central]
  norm_num [Module.finrank_fintype_fun_eq_card]
  rw [show (32 : ℝ≥0∞) = ENNReal.ofReal (32 : ℝ) by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (32 : ℝ))]
  norm_num

#print axioms volume_projectedBody

end YangJohn.CubeSlab
