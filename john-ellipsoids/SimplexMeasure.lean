import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option warningAsError true

open scoped BigOperators ENNReal Interval
open Set MeasureTheory

namespace YangJohn.SimplexMeasure

def stdSimplexLE (n : ℕ) (a : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ a}

theorem measurable_stdSimplexLE (n : ℕ) (a : ℝ) : MeasurableSet (stdSimplexLE n a) := by
  have h1 : IsClosed {x : Fin n → ℝ | ∀ i, 0 ≤ x i} := by
    rw [show {x : Fin n → ℝ | ∀ i, 0 ≤ x i} = ⋂ i, {x | 0 ≤ x i} by ext x; simp]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {x : Fin n → ℝ | ∑ i, x i ≤ a} :=
    isClosed_le (by fun_prop) continuous_const
  exact (h1.inter h2).measurableSet

theorem volume_stdSimplexLE (n : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    volume (stdSimplexLE n a) = ENNReal.ofReal (a^n / (n.factorial : ℝ)) := by
  induction n generalizing a with
  | zero =>
      have hh : stdSimplexLE 0 a = Set.univ := by
        ext x
        simp [stdSimplexLE, ha]
      rw [hh, ← Set.pi_univ univ, volume_pi_pi]
      simp
  | succ n ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
      let s : Set (ℝ × (Fin n → ℝ)) :=
        {p | 0 ≤ p.1 ∧ p.2 ∈ stdSimplexLE n (a - p.1)}
      have hpre : e ⁻¹' s = stdSimplexLE (n+1) a := by
        ext x
        simp only [e, s, stdSimplexLE, Set.mem_preimage, Set.mem_ofPred_eq,
          MeasurableEquiv.piFinSuccAbove_apply, Fin.sum_univ_succ]
        change (0 ≤ x 0 ∧ (∀ i : Fin n, 0 ≤ x i.succ) ∧ ∑ i : Fin n, x i.succ ≤ a - x 0) ↔ _
        rw [Fin.forall_fin_succ]
        constructor
        · rintro ⟨h0, hi, hs⟩
          exact ⟨⟨h0, hi⟩, by linarith⟩
        · rintro ⟨⟨h0, hi⟩, hs⟩
          exact ⟨h0, hi, by linarith⟩
      have hs : MeasurableSet s := by
        have : s = e.symm ⁻¹' (stdSimplexLE (n+1) a) := by
          rw [← hpre, Set.preimage_preimage]
          simp
        rw [this]
        exact e.symm.measurable (measurable_stdSimplexLE _ _)
      have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (0 : Fin (n+1))
      rw [← hpre, hmp.measure_preimage hs.nullMeasurableSet, Measure.volume_eq_prod,
        Measure.prod_apply hs]
      have hsections : (fun x : ℝ => volume (Prod.mk x ⁻¹' s)) =
          (Icc 0 a).indicator (fun x => ENNReal.ofReal ((a - x)^n / (n.factorial : ℝ))) := by
        funext x
        by_cases hx : x ∈ Icc 0 a
        · rw [indicator_of_mem hx]
          have H : Prod.mk x ⁻¹' s = stdSimplexLE n (a - x) := by
            ext z
            simp [s, hx.1]
          rw [H, ih (a - x) (sub_nonneg.mpr hx.2)]
        · rw [indicator_of_notMem hx]
          have H : Prod.mk x ⁻¹' s = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            intro z hz
            have hp : 0 ≤ x ∧ ((∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ a - x) := hz
            have hp' : 0 ≤ ∑ i, z i := Finset.sum_nonneg fun i _ => hp.2.1 i
            exact hx ⟨hp.1, by linarith [hp.2.2]⟩
          rw [H, measure_empty]
      rw [hsections, lintegral_indicator measurableSet_Icc]
      have hcont : Continuous (fun x : ℝ => (a - x)^n / (n.factorial : ℝ)) := by
        fun_prop
      have hnonneg : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) a)]
          (fun x => (a - x)^n / (n.factorial : ℝ)) := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        exact div_nonneg (pow_nonneg (sub_nonneg.mpr hx.2) _) (by positivity)
      rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc) hnonneg]
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha]
      congr 1
      rw [intervalIntegral.integral_div,
        intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^n),
        sub_self, sub_zero, integral_pow, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      simp only [zero_pow (Nat.succ_ne_zero n), sub_zero, ← div_mul_eq_div_div_swap]
      rw [mul_comm (n.factorial : ℝ) (↑n + 1)]

#print axioms volume_stdSimplexLE

theorem volume_sumLevel (n : ℕ) (a : ℝ) :
    volume {x : Fin (n+1) → ℝ | ∑ i, x i = a} = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  let s : Set (ℝ × (Fin n → ℝ)) := {p | p.1 + ∑ i, p.2 i = a}
  have hpre : e ⁻¹' s = {x | ∑ i, x i = a} := by
    ext x
    simp only [s, Set.mem_preimage, Set.mem_ofPred_eq, Fin.sum_univ_succ]
    rfl
  have hs : MeasurableSet s := (isClosed_eq (by fun_prop) continuous_const).measurableSet
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (0 : Fin (n+1))
  rw [← hpre, hmp.measure_preimage hs.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply_symm hs]
  have hsections : (fun z : Fin n → ℝ => volume ((fun t : ℝ => (t,z)) ⁻¹' s)) = 0 := by
    funext z
    have H : (fun t : ℝ => (t,z)) ⁻¹' s = {a - ∑ i, z i} := by
      ext x
      simp [s, eq_sub_iff_add_eq]
    rw [H, measure_singleton]
    rfl
  rw [hsections]
  exact lintegral_zero

theorem volume_stdSimplexLT (n : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    volume {x : Fin (n+1) → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i < a} =
      ENNReal.ofReal (a^(n+1) / ((n+1).factorial : ℝ)) := by
  have h : {x : Fin (n+1) → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i < a} =
      stdSimplexLE (n+1) a \ {x | ∑ i, x i = a} := by
    ext x
    simp [stdSimplexLE, lt_iff_le_and_ne, and_assoc]
  rw [h, measure_sdiff_null (volume_sumLevel n a), volume_stdSimplexLE _ _ ha]

#print axioms volume_sumLevel
#print axioms volume_stdSimplexLT

end YangJohn.SimplexMeasure
