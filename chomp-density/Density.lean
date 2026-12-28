import DensityBox
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# P-positions of Chomp have density zero

Formal proof of Theorem 1.1 of `chomp-density.tex`: among the nonempty Ferrers diagrams with
at most `M` rows and `N` columns, the proportion of P-positions is `O(1 / log (max M N))`,
uniformly in `M` and `N`.  The constant `A = 9` (natural logarithm) works.

The proof is different from the paper's.  It does not count winning bites, and it uses neither
the predecessor formula (Proposition 2.2), nor the antichain lemma (Lemma 2.1), nor
Hoeffding's inequality.  Assume `M ≤ N` (transposition).  Fix the rows of even number
`λ₂, λ₄, …`; then the rows `λ₁, λ₃, …` range independently over the intervals
`[λ₂, N], [λ₄, λ₂], …`.  Changing one row only gives a set of positions any two of which are
joined by a bite, so it contains at most one P-position.  With `G = ⌊log₉ N⌋`, some interval
has more than `G` elements unless the diagram lies in a rare set (or `M` is much smaller
than `N`, where the first row alone suffices).
-/

namespace Chomp

lemma two_mul_sq_le (G : ℕ) : 2 * (G * G) ≤ 3 ^ G := by
  induction G with
  | zero => simp
  | succ G ih =>
      rcases Nat.lt_or_ge G 2 with h | h
      · interval_cases G <;> norm_num
      · rw [pow_succ]; nlinarith

lemma mul_succ_le (G : ℕ) : G * (G + 1) ≤ 3 ^ G := by
  rcases Nat.eq_zero_or_pos G with rfl | h
  · simp
  · have := two_mul_sq_le G; nlinarith

/-- Bernoulli's inequality for the exceptional set. -/
lemma theta_pow_le (G : ℕ) :
    (1 - 1 / 3 ^ G : ℝ) ^ (G * 3 ^ G) ≤ 1 / (G + 1) := by
  set d : ℝ := 1 / 3 ^ G with hd
  have h3 : (0 : ℝ) < 3 ^ G := by positivity
  have hd0 : 0 ≤ d := by positivity
  have hd1 : d ≤ 1 := by
    rw [hd, div_le_one h3]; exact one_le_pow₀ (by norm_num)
  have h1 : (G : ℝ) + 1 ≤ (1 + d) ^ (G * 3 ^ G) := by
    have h := one_add_mul_le_pow (a := d) (by linarith) (G * 3 ^ G)
    have h2 : ((G * 3 ^ G : ℕ) : ℝ) * d = G := by
      rw [hd]; push_cast; field_simp
    linarith
  have h2 : (1 - d) ^ (G * 3 ^ G) * (1 + d) ^ (G * 3 ^ G) ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have h4 : (0 : ℝ) ≤ (1 - d) ^ (G * 3 ^ G) := pow_nonneg (by linarith) _
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left h1 h4).trans h2

/-- Words with the line property in a box with `1 ≤ M ≤ N` and `9 ^ G ≤ N`. -/
lemma cnt_le_of_pow_le {Q : List ℕ → Prop} (hQ : LineProp Q) {G M N : ℕ} (hM : 1 ≤ M)
    (hMN : M ≤ N) (hG : 9 ^ G ≤ N) :
    (cnt Q M N : ℝ) ≤ 2 / (G + 1) * ((N + M).choose M : ℕ) := by
  have h9 : 3 ^ G * 3 ^ G ≤ N := by
    rw [← mul_pow]; exact hG
  by_cases hj : 2 * (G * 3 ^ G) ≤ M
  · have h1 : 2 * (G * 3 ^ G * G) ≤ N := by
      calc 2 * (G * 3 ^ G * G) = 2 * (G * G) * 3 ^ G := by ring
        _ ≤ 3 ^ G * 3 ^ G := Nat.mul_le_mul_right _ (two_mul_sq_le G)
        _ ≤ N := h9
    refine (cnt_bound G (G * 3 ^ G) M N Q hQ hj (by omega) (by omega)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := theta_pow_le G
    calc _ ≤ 1 / ((G : ℝ) + 1) + 1 / (G + 1) := by linarith
      _ = _ := by ring
  · obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    have h1 : (G + 1) * (m + 1) ≤ 2 * N := by
      calc (G + 1) * (m + 1) ≤ (G + 1) * (2 * (G * 3 ^ G)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (G * (G + 1) * 3 ^ G) := by ring
        _ ≤ 2 * (3 ^ G * 3 ^ G) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (mul_succ_le G))
        _ ≤ 2 * N := Nat.mul_le_mul_left _ h9
    have h2 : (N + m + 1) * (N + m).choose m = (N + m + 1).choose (m + 1) * (m + 1) :=
      Nat.add_one_mul_choose_eq (N + m) m
    have h3 : (G + 1) * (N + m).choose m ≤ 2 * (N + m + 1).choose (m + 1) := by
      refine Nat.le_of_mul_le_mul_right (c := m + 1) ?_ (Nat.succ_pos m)
      calc (G + 1) * (N + m).choose m * (m + 1)
          = (G + 1) * (m + 1) * (N + m).choose m := by ring
        _ ≤ 2 * N * (N + m).choose m := Nat.mul_le_mul_right _ h1
        _ ≤ 2 * (N + m + 1) * (N + m).choose m := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * ((N + m + 1) * (N + m).choose m) := by ring
        _ = 2 * (N + m + 1).choose (m + 1) * (m + 1) := by rw [h2]; ring
    have h4 : (cnt Q (m + 1) N : ℝ) ≤ ((N + m).choose m : ℕ) := by
      exact_mod_cast cnt_succ_le hQ m N
    refine h4.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
    exact_mod_cast h3

lemma two_le_choose {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) : 2 ≤ (M + N).choose M := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  have h : (m + 1 + N).choose (m + 1) = (m + N).choose m + (m + N).choose (m + 1) := by
    rw [show m + 1 + N = (m + N) + 1 by ring, Nat.choose_succ_succ]
  have h1 : 0 < (m + N).choose m := Nat.choose_pos (by omega)
  have h2 : 0 < (m + N).choose (m + 1) := Nat.choose_pos (by omega)
  omega

lemma box_ncard_pos {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) : 0 < (box M N).ncard := by
  have := two_le_choose hM hN
  rw [box_card]; omega

/-- **Explicit form.**  The proportion of P-positions in the `M × N` box is at most
`4 / (⌊log₉ (max M N)⌋ + 1)`. -/
theorem density_bound_explicit {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    ({b | b ∈ box M N ∧ IsP b}.ncard : ℝ) ≤
      4 / (Nat.log 9 (max M N) + 1) * (box M N).ncard := by
  have key : ∀ {M N : ℕ}, 1 ≤ M → M ≤ N →
      ({b | b ∈ box M N ∧ IsP b}.ncard : ℝ) ≤ 4 / (Nat.log 9 N + 1) * (box M N).ncard := by
    intro M N hM hMN
    have h1 := cnt_le_of_pow_le lineProp_PWord hM hMN
      (Nat.pow_log_le_self 9 (by omega : N ≠ 0))
    rw [ncard_isP]
    refine h1.trans ?_
    have h2 := two_le_choose hM (hM.trans hMN)
    have h3 : (((N + M).choose M : ℕ) : ℝ) ≤ 2 * ((box M N).ncard : ℝ) := by
      rw [box_card, Nat.add_comm N M]
      have : (M + N).choose M ≤ 2 * ((M + N).choose M - 1) := by omega
      exact_mod_cast this
    calc _ ≤ 2 / ((Nat.log 9 N : ℝ) + 1) * (2 * ((box M N).ncard : ℝ)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  rcases le_total M N with h | h
  · rw [max_eq_right h]; exact key hM h
  · rw [max_eq_left h, ncard_isP_comm]
    have hc : (box M N).ncard = (box N M).ncard := by
      rw [box_card, box_card, Nat.add_comm N M, ← Nat.choose_symm_add]
    rw [hc]; exact key hN h

lemma four_mul_log_nine_le : 4 * Real.log 9 ≤ 9 := by
  have h1 : 5 * Real.log 9 ≤ 16 * Real.log 2 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 9 ^ 5)
      (by norm_num : (9 : ℝ) ^ 5 ≤ 2 ^ 16)
    rw [Real.log_pow, Real.log_pow] at h
    exact_mod_cast h
  have h2 := Real.log_two_lt_d9
  linarith

lemma four_div_le (K : ℕ) (hK : 1 ≤ K) :
    (4 : ℝ) / (Nat.log 9 K + 1) ≤ 9 / Real.log (K + 1) := by
  have h1 : 0 < Real.log ((K : ℝ) + 1) := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have h2 : Real.log ((K : ℝ) + 1) ≤ (Nat.log 9 K + 1) * Real.log 9 := by
    have h : K + 1 ≤ 9 ^ (Nat.log 9 K + 1) := Nat.lt_pow_succ_log_self (by norm_num) K
    have h' : (K : ℝ) + 1 ≤ 9 ^ (Nat.log 9 K + 1) := by exact_mod_cast h
    have h3 := Real.log_le_log (by positivity) h'
    rw [Real.log_pow] at h3
    exact_mod_cast h3
  rw [div_le_div_iff₀ (by positivity) h1]
  have h3 := four_mul_log_nine_le
  have h4 : (0 : ℝ) < (Nat.log 9 K : ℝ) + 1 := by positivity
  nlinarith

/-- Theorem 1.1 with the constant `A = 9` (natural logarithm). -/
theorem density_bound_nine (M N : ℕ) (hM : 1 ≤ M) (hN : 1 ≤ N) :
    ({b | b ∈ box M N ∧ IsP b}.ncard : ℝ) ≤
      9 / Real.log (max M N + 1) * (box M N).ncard := by
  refine (density_bound_explicit hM hN).trans ?_
  have h := four_div_le (max M N) (hM.trans (le_max_left M N))
  exact mul_le_mul_of_nonneg_right h (by positivity)

/-- **Theorem 1.1.**  There is an absolute constant `A` such that for all `M, N ≥ 1` the
proportion of P-positions among the nonempty Ferrers diagrams in the `M × N` box is at most
`A / log (max M N + 1)`. -/
theorem density_bound : ∃ A : ℝ, 0 < A ∧ ∀ M N : ℕ, 1 ≤ M → 1 ≤ N →
    (({b | b ∈ box M N ∧ IsP b}.ncard : ℝ)) ≤
      A / Real.log (max M N + 1) * (box M N).ncard :=
  ⟨9, by norm_num, density_bound_nine⟩

/-- Theorem 1.1 as printed, with the quotient on the left. -/
theorem density_ratio_bound : ∃ A : ℝ, 0 < A ∧ ∀ M N : ℕ, 1 ≤ M → 1 ≤ N →
    ({b | b ∈ box M N ∧ IsP b}.ncard : ℝ) / (box M N).ncard ≤
      A / Real.log (max M N + 1) := by
  refine ⟨9, by norm_num, fun M N hM hN => ?_⟩
  have h : (0 : ℝ) < (box M N).ncard := by exact_mod_cast box_ncard_pos hM hN
  rw [div_le_iff₀ h]
  exact density_bound_nine M N hM hN

/-- The density of P-positions tends to `0` as `max M N → ∞`, uniformly in the shape of the
box. -/
theorem density_tendsto_zero : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ M N : ℕ, 1 ≤ M → 1 ≤ N →
    K ≤ max M N →
    ({b | b ∈ box M N ∧ IsP b}.ncard : ℝ) / (box M N).ncard < ε := by
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (Real.exp (9 / ε))
  refine ⟨K, fun M N hM hN h => ?_⟩
  have hb : (0 : ℝ) < (box M N).ncard := by exact_mod_cast box_ncard_pos hM hN
  have h1 : (K : ℝ) ≤ ((max M N : ℕ) : ℝ) := by exact_mod_cast h
  have h2 : 9 / ε < Real.log (((max M N : ℕ) : ℝ) + 1) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]; linarith
  have h3 : 0 < Real.log (((max M N : ℕ) : ℝ) + 1) := lt_trans (by positivity) h2
  have h4 : ({b | b ∈ box M N ∧ IsP b}.ncard : ℝ) / (box M N).ncard ≤
      9 / Real.log (((max M N : ℕ) : ℝ) + 1) := by
    rw [div_le_iff₀ hb]; exact density_bound_nine M N hM hN
  refine h4.trans_lt ?_
  rw [div_lt_iff₀ h3, mul_comm]
  rwa [div_lt_iff₀ hε] at h2

end Chomp

#print axioms Chomp.box_card
#print axioms Chomp.density_bound_explicit
#print axioms Chomp.density_bound
#print axioms Chomp.density_ratio_bound
#print axioms Chomp.density_tendsto_zero
