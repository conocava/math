import EnvelopeNumeric
import Mathlib.Analysis.Convex.Mul

/-!
# The bound used in the induction, and the split inequality

`bb m M` is the lower bound for `∑ f_i(D)`, `|D| = M`, `D ⊆ ℙ^{m+1}(F)` (`n = m + 2` coordinates), that is
carried through the induction.  With `n = m+2` and `r = n-1`:
`bb = n - 1` for `M = 1`, `bb = (n-2)M + 2` for `2 ≤ M ≤ 6`, `bb = 7(n-2) + 1` for `M = 7` (and `2` if `n = 2`)
and `bb = n M^{(n-2)/(n-1)}` for `M ≥ 8`.
-/

namespace Envelope
open Real

noncomputable def bb (m z : ℕ) : ℝ :=
  if z ≤ 1 then (m : ℝ) + 1
  else if z ≤ 6 then (m : ℝ) * z + 2
  else if z = 7 then (if m = 0 then 2 else 7 * (m : ℝ) + 1)
  else ((m : ℝ) + 2) * (z : ℝ) ^ (1 - 1 / ((m : ℝ) + 1))

lemma bb_one (m : ℕ) : bb m 1 = (m : ℝ) + 1 := by simp [bb]

lemma bb_small {m z : ℕ} (h2 : 2 ≤ z) (h6 : z ≤ 6) : bb m z = (m : ℝ) * z + 2 := by
  rw [bb, ite_eq_right (by omega), ite_eq_left h6]

lemma bb_seven_zero : bb 0 7 = 2 := by simp [bb]

lemma bb_seven {m : ℕ} (hm : 1 ≤ m) : bb m 7 = 7 * (m : ℝ) + 1 := by
  rw [bb, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega)]

lemma bb_big {m z : ℕ} (h : 8 ≤ z) :
    bb m z = ((m : ℝ) + 2) * (z : ℝ) ^ (1 - 1 / ((m : ℝ) + 1)) := by
  rw [bb, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

lemma bb_zero {z : ℕ} (h : 2 ≤ z) : bb 0 z = 2 := by
  rcases le_or_gt z 6 with h6 | h6
  · rw [bb_small h h6]; simp
  · rcases eq_or_lt_of_le (show 7 ≤ z from h6) with rfl | h8
    · exact bb_seven_zero
    · rw [bb_big h8]; simp

/-- Zero-free case: the Loomis–Whitney bound implies the bound `bb`, using integrality. -/
lemma bb_le_of_A_le {m M S : ℕ} (hM : 1 ≤ M)
    (h : ((m : ℝ) + 2) * (M : ℝ) ^ (1 - 1 / ((m : ℝ) + 1)) ≤ S) : bb m M ≤ S := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hr : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith
  have key : ((m : ℝ) * M + 1 < S) → (m : ℝ) * M + 2 ≤ S := by
    intro h1
    have h2 : m * M + 1 < S := by exact_mod_cast h1
    have h3 : m * M + 2 ≤ S := h2
    exact_mod_cast h3
  have e : (m : ℝ) + 1 + 1 = m + 2 := by ring
  have hsmall : 2 ≤ M → M ≤ 6 → (m : ℝ) * M + 1 < S := by
    intro h2 h6
    refine lt_of_lt_of_le ?_ h
    interval_cases M
    · have := A_two_gt hr
      rw [e] at this; push_cast; linarith
    · have := A_three_gt hr
      rw [e] at this; push_cast; linarith
    · have := A_four_gt hr
      rw [e] at this; push_cast; linarith
    · have := A_five_gt hr
      rw [e] at this; push_cast; linarith
    · have hc : (m : ℝ) + 1 = 1 ∨ (m : ℝ) + 1 = 2 ∨ (m : ℝ) + 1 = 3 ∨ 4 ≤ (m : ℝ) + 1 := by
        have : m = 0 ∨ m = 1 ∨ m = 2 ∨ 3 ≤ m := by omega
        rcases this with rfl | rfl | rfl | h3
        · left; norm_num
        · right; left; norm_num
        · right; right; left; norm_num
        · right; right; right
          have : (3 : ℝ) ≤ m := by exact_mod_cast h3
          linarith
      have := A_six_gt hc
      rw [e] at this; push_cast; linarith
  rcases eq_or_lt_of_le hM with rfl | h2
  · rw [bb_one]
    simp at h
    linarith
  rcases le_or_gt M 6 with h6 | h6
  · rw [bb_small h2 h6]
    exact key (hsmall h2 h6)
  rcases eq_or_lt_of_le (show 7 ≤ M from h6) with rfl | h8
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [bb_seven_zero]
      simpa using h
    · rw [bb_seven hm]
      have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have := A_seven_gt (r := (m : ℝ) + 1) (by linarith)
      rw [e] at this
      have h1 : (7 : ℝ) * m < S := by
        refine lt_of_lt_of_le ?_ h
        push_cast; linarith
      have h2 : 7 * m < S := by exact_mod_cast h1
      have h3 : 7 * m + 1 ≤ S := h2
      exact_mod_cast h3
  · rw [bb_big h8]; exact h

/-- Hyperplane step. -/
lemma bb_succ_le {m M : ℕ} (hM : 1 ≤ M) : bb (m + 1) M ≤ bb m M + M := by
  rcases eq_or_lt_of_le hM with rfl | h2
  · rw [bb_one, bb_one]; push_cast; linarith
  rcases le_or_gt M 6 with h6 | h6
  · rw [bb_small h2 h6, bb_small h2 h6]; push_cast; linarith
  rcases eq_or_lt_of_le (show 7 ≤ M from h6) with rfl | h8
  · rw [bb_seven (by omega)]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [bb_seven_zero]; norm_num
    · rw [bb_seven hm]; push_cast; linarith
  · rw [bb_big h8, bb_big h8]
    have hM' : (8 : ℝ) ≤ M := by exact_mod_cast h8
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have := hyper_big (r := (m : ℝ) + 2) hM' (by linarith)
    rw [show (m : ℝ) + 2 - 1 = m + 1 by ring] at this
    push_cast
    rw [show (m : ℝ) + 1 + 2 = m + 2 + 1 by ring, show (m : ℝ) + 1 + 1 = m + 2 by ring]
    exact this

/-- The split inequality for a hyperplane part of size `x` with a good bound `X`:
either the second entry suffices, or `y > x` and the first entry suffices. -/
lemma big_split {r x y X : ℝ} (hr : 2 ≤ r) (hx : 1 ≤ x) (hy : 0 < y)
    (P1 : (r + 1) * x ^ (1 - 1 / r) ≤ X + x)
    (P2 : r * x ^ (1 - 1 / (r - 1)) ≤ X) :
    (r + 1) * (x + y) ^ (1 - 1 / r) ≤ X + x + r * y ^ (1 - 1 / r) ∨
    (x ^ (r / (r - 1)) ≤ y ∧
      (r + 1) * (x + y) ^ (1 - 1 / r) ≤ X + (r + 1) * y ^ (1 - 1 / r)) := by
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hx0 : 0 < x := by linarith
  have hc : (r + 1) * (1 - 1 / r) = r - 1 / r := by field_simp; ring
  have hir : 0 < 1 / r := by positivity
  have hir1 : 1 / r ≤ 1 := by rw [div_le_one hr0]; linarith
  rcases le_or_gt y x with hyx | hyx
  · left
    have ht := tangent hx0 hy.le (show 1 ≤ r by linarith)
    have h1 : x ^ (-(1 / r)) ≤ y ^ (-(1 / r)) :=
      rpow_le_rpow_of_nonpos hy hyx (by linarith)
    have h2 : y * x ^ (-(1 / r)) ≤ y ^ (1 - 1 / r) := by
      rw [rpow_eq_mul_neg hy]; gcongr
    have hp : 0 < y ^ (1 - 1 / r) := rpow_pos_of_pos hy _
    calc (r + 1) * (x + y) ^ (1 - 1 / r)
        ≤ (r + 1) * (x ^ (1 - 1 / r) + (1 - 1 / r) * y * x ^ (-(1 / r))) := by gcongr
      _ = (r + 1) * x ^ (1 - 1 / r) + (r - 1 / r) * (y * x ^ (-(1 / r))) := by rw [← hc]; ring
      _ ≤ (X + x) + (r - 1 / r) * y ^ (1 - 1 / r) := by
        have : 0 ≤ r - 1 / r := by linarith
        gcongr
      _ ≤ _ := by nlinarith
  · have ht := tangent hy hx0.le (show 1 ≤ r by linarith)
    rw [add_comm y x] at ht
    set s := y ^ (1 / r) with hs
    set w := x ^ (1 / (r - 1)) with hw
    have hs0 : 0 < s := rpow_pos_of_pos hy _
    have hw0 : 0 < w := rpow_pos_of_pos hx0 _
    have hsinv : y ^ (-(1 / r)) = s⁻¹ := by rw [rpow_neg hy.le]
    have hspow : y ^ (1 - 1 / r) = s ^ (r - 1) := by
      rw [hs, ← rpow_mul hy.le]; congr 1; field_simp
    have ht' : (r + 1) * (x + y) ^ (1 - 1 / r) ≤ (r + 1) * s ^ (r - 1) + (r - 1 / r) * (x * s⁻¹) := by
      calc (r + 1) * (x + y) ^ (1 - 1 / r)
          ≤ (r + 1) * (y ^ (1 - 1 / r) + (1 - 1 / r) * x * y ^ (-(1 / r))) := by gcongr
        _ = _ := by rw [hsinv, hspow, ← hc]; ring
    have hcoef : 0 ≤ r - 1 / r := by linarith
    have hwval : x * w⁻¹ = x ^ (1 - 1 / (r - 1)) := by
      rw [rpow_eq_mul_neg hx0, rpow_neg hx0.le]
    have hP2 : (r - 1 / r) * (x * w⁻¹) ≤ X := by
      refine le_trans ?_ P2
      rw [hwval]
      have : 0 < x ^ (1 - 1 / (r - 1)) := rpow_pos_of_pos hx0 _
      gcongr; linarith
    rw [hspow]
    rcases le_or_gt w s with hws | hws
    · right
      constructor
      · have h1 : w ^ r ≤ s ^ r := rpow_le_rpow hw0.le hws hr0.le
        rw [hw, hs, ← rpow_mul hx0.le, ← rpow_mul hy.le, one_div_mul_cancel hr0.ne', rpow_one] at h1
        rwa [show r / (r - 1) = 1 / (r - 1) * r by ring]
      · have : (r - 1 / r) * (x * s⁻¹) ≤ (r - 1 / r) * (x * w⁻¹) := by gcongr
        linarith
    · left
      set s0 := x ^ (1 / r) with hs0'
      have hs00 : 0 < s0 := rpow_pos_of_pos hx0 _
      have hs0s : s0 ≤ s := rpow_le_rpow hx0.le hyx.le hir.le
      -- convexity of `σ ↦ σ^(r-1) + C/σ`
      have hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ))
          (fun σ : ℝ => σ ^ (r - 1) + ((r - 1 / r) * x) * σ⁻¹) := by
        have h1 : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun σ : ℝ => σ ^ (r - 1)) :=
          (convexOn_rpow (by linarith)).subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
        have h2 : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun σ : ℝ => σ⁻¹) := by
          have := convexOn_zpow (𝕜 := ℝ) (-1)
          simpa using this
        exact h1.add (h2.smul (c := (r - 1 / r) * x) (by positivity))
      have hmax := hconv.le_max_of_mem_Icc (x := s0) (y := w) (z := s) hs00 hw0 ⟨hs0s, hws.le⟩
      have hv0 : s0 ^ (r - 1) + ((r - 1 / r) * x) * s0⁻¹ ≤ X + x := by
        have e1 : s0 ^ (r - 1) = x ^ (1 - 1 / r) := by
          rw [hs0', ← rpow_mul hx0.le]; congr 1; field_simp
        have e2 : x * s0⁻¹ = x ^ (1 - 1 / r) := by
          rw [rpow_eq_mul_neg hx0, rpow_neg hx0.le]
        rw [mul_assoc, e1, e2]
        have : 0 < x ^ (1 - 1 / r) := rpow_pos_of_pos hx0 _
        nlinarith
      have hvw : w ^ (r - 1) + ((r - 1 / r) * x) * w⁻¹ ≤ X + x := by
        have e1 : w ^ (r - 1) = x := by
          rw [hw, ← rpow_mul hx0.le, one_div_mul_cancel hr1.ne', rpow_one]
        rw [mul_assoc, e1]; linarith
      have hfin : s ^ (r - 1) + ((r - 1 / r) * x) * s⁻¹ ≤ X + x := hmax.trans (max_le hv0 hvw)
      rw [mul_assoc] at hfin
      linarith

end Envelope
