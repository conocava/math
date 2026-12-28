import EnvelopeSplit

/-!
# The split inequality for the bound `bb`

`bb_split` is the combination of Lemmas `lem:split` and `lem:smallM` of the paper, in the form in which the
induction uses it: if a natural number `S` is at least both entries of the maximum, then `S ≥ bb (m+1) (x+y)`.
-/

namespace Envelope
open Real

private lemma pow_two_ge (m : ℕ) :
    ((m : ℝ) + 2) * 2 - 14 / 10 ≤ ((m : ℝ) + 2) * (2 : ℝ) ^ (1 - 1 / ((m : ℝ) + 2)) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have := r_mul_pow_ge (y := 2) (r := (m : ℝ) + 2) (by norm_num) (by linarith)
  have := log_two_le
  linarith

private lemma pow_three_gt (m : ℕ) :
    ((m : ℝ) + 2) * 3 - 4 < ((m : ℝ) + 2) * (3 : ℝ) ^ (1 - 1 / ((m : ℝ) + 2)) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have := r_mul_pow_ge (y := 3) (r := (m : ℝ) + 2) (by norm_num) (by linarith)
  have := log_three_lt
  linarith

private lemma pow_four_ge (m : ℕ) :
    ((m : ℝ) + 2) * 4 - 56 / 10 ≤ ((m : ℝ) + 2) * (4 : ℝ) ^ (1 - 1 / ((m : ℝ) + 2)) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have := r_mul_pow_ge (y := 4) (r := (m : ℝ) + 2) (by norm_num) (by linarith)
  have := log_four_le
  linarith

/-- Total size at most `7` (replaces Lemma `lem:smallM` and part of Step D of Lemma `lem:split`). -/
lemma bb_split_small {m x y S : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : x + y ≤ 7)
    (h1 : bb m x + bb (m + 1) y ≤ S)
    (h2 : bb m x + x + ((m : ℝ) + 2) * (y : ℝ) ^ (1 - 1 / ((m : ℝ) + 2)) ≤ S) :
    bb (m + 1) (x + y) ≤ S := by
  have p2 := pow_two_ge m
  have p3 := pow_three_gt m
  have hy6 : y ≤ 6 := by omega
  have hx6 : x ≤ 6 := by omega
  have ht : bb (m + 1) (x + y) ≤ ((m : ℝ) + 1) * (x + y) + 2 := by
    rcases le_or_gt (x + y) 6 with h | h
    · rw [bb_small (by omega) h]; push_cast; linarith
    · have : x + y = 7 := by omega
      rw [this, bb_seven (by omega)]
      have : (x : ℝ) + y = 7 := by exact_mod_cast this
      rw [this]; push_cast; linarith
  rcases eq_or_lt_of_le hx with rfl | hx2
  · rw [bb_one] at h1 h2
    rcases eq_or_lt_of_le hy with rfl | hy2
    · simp only [Nat.cast_one, one_rpow] at h2 ht
      linarith
    · rw [bb_small hy2 hy6] at h1
      push_cast at h1 ht
      linarith
  rw [bb_small hx2 hx6] at h1 h2
  rcases eq_or_lt_of_le hy with rfl | hy2
  · simp only [Nat.cast_one, one_rpow] at h2 ht
    linarith
  rw [bb_small hy2 hy6] at h1
  have hy' : y = 2 ∨ y = 3 ∨ (x = 2 ∧ 4 ≤ y) ∨ (x = 3 ∧ y = 4) := by omega
  rcases hy' with rfl | rfl | ⟨rfl, _⟩ | ⟨rfl, rfl⟩
  · push_cast at h2 ht; linarith
  · -- integrality is used here
    push_cast at h2 ht
    have h3 : ((m + 1) * (x + 3) + 1 : ℕ) < (S : ℝ) := by push_cast; linarith
    have h4 : (m + 1) * (x + 3) + 1 < S := by exact_mod_cast h3
    have h5 : (((m + 1) * (x + 3) + 1 + 1 : ℕ) : ℝ) ≤ S := by exact_mod_cast h4
    push_cast at h5; linarith
  · push_cast at h1 ht; linarith
  · rw [bb_seven (by omega)]
    push_cast at h1 ⊢; linarith

/-- `x ≤ 6`, `5 ≤ y ≤ 7` or `4 ≤ x`, `y ≤ 4`, `x + y ≥ 8`, for `n ≥ 4` coordinates. -/
lemma bb_split_mid {m x y S : ℕ} (hm : 1 ≤ m) (hx : 1 ≤ x) (hx6 : x ≤ 6) (hy7 : y ≤ 7)
    (hxy : 8 ≤ x + y)
    (h1 : bb m x + bb (m + 1) y ≤ S)
    (h2 : bb m x + x + ((m : ℝ) + 2) * (y : ℝ) ^ (1 - 1 / ((m : ℝ) + 2)) ≤ S) :
    bb (m + 1) (x + y) ≤ S := by
  have p2 := pow_two_ge m
  have p3 := pow_three_gt m
  have p4 := pow_four_ge m
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hM : (8 : ℝ) ≤ (x : ℝ) + y := by exact_mod_cast hxy
  have hA := A_le_of_eight (r := (m : ℝ) + 2) hM (by linarith)
  have hinv : 1 / ((m : ℝ) + 2) ≤ 1 / 3 := by
    apply one_div_le_one_div_of_le <;> linarith
  have hA' : bb (m + 1) (x + y) ≤ ((m : ℝ) + 1) * (x + y) - 2 / 3 * (x + y - 8) := by
    rw [bb_big hxy]
    push_cast
    rw [show (m : ℝ) + 1 + 2 = m + 2 + 1 by ring, show (m : ℝ) + 1 + 1 = m + 2 by ring]
    refine hA.trans ?_
    have : 2 / 3 * ((x : ℝ) + y - 8) ≤ (1 - 1 / ((m : ℝ) + 2)) * ((x : ℝ) + y - 8) := by
      apply mul_le_mul_of_nonneg_right <;> linarith
    linarith
  refine hA'.trans ?_
  rcases eq_or_lt_of_le hx with rfl | hx2
  · have hy : y = 7 := by omega
    subst hy
    rw [bb_one, bb_seven (by omega)] at h1
    push_cast at h1 ⊢; linarith
  rw [bb_small hx2 hx6] at h1 h2
  have hxr : (x : ℝ) ≤ 6 := by exact_mod_cast hx6
  have hy' : y = 2 ∨ y = 3 ∨ y = 4 ∨ (5 ≤ y ∧ y ≤ 6) ∨ y = 7 := by omega
  rcases hy' with rfl | rfl | rfl | ⟨h5, h6⟩ | rfl
  · push_cast at h2 hM ⊢; linarith
  · push_cast at h2 hM ⊢; linarith
  · push_cast at h2 hM ⊢; linarith
  · rw [bb_small (by omega) h6] at h1
    have : (5 : ℝ) ≤ y := by exact_mod_cast h5
    push_cast at h1
    linarith
  · rw [bb_seven (by omega)] at h1
    push_cast at h1 ⊢; linarith

/-- `x ≤ 6`, `y ≥ 8`, for `n ≥ 4`, or `n = 3` and `x ≤ 3`: the first entry suffices. -/
lemma bb_split_y {m x y S : ℕ} (hx : 1 ≤ x) (hx6 : x ≤ 6) (hmx : 1 ≤ m ∨ x ≤ 3) (hy : 8 ≤ y)
    (h1 : bb m x + bb (m + 1) y ≤ S) : bb (m + 1) (x + y) ≤ S := by
  refine le_trans ?_ h1
  rw [bb_big (by omega), bb_big hy]
  push_cast
  rw [show (m : ℝ) + 1 + 2 = m + 2 + 1 by ring, show (m : ℝ) + 1 + 1 = m + 2 by ring]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set r : ℝ := (m : ℝ) + 2 with hr
  have hr0 : 0 < r := by linarith
  have hy8 : (8 : ℝ) ≤ y := by exact_mod_cast hy
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have ht := tangent (z := y) (h := x) (r := r) (by linarith) (by linarith) (by linarith)
  have hw : (y : ℝ) ^ (-(1 / r)) ≤ (8 : ℝ) ^ (-(1 / r)) :=
    rpow_le_rpow_of_nonpos (by norm_num) hy8 (by have : 0 < 1 / r := by positivity
                                                 linarith)
  have hc : (r + 1) * (1 - 1 / r) = r - 1 / r := by field_simp; ring
  have hir1 : 1 / r ≤ 1 := by rw [div_le_one hr0]; linarith
  have hcoef : 0 ≤ r - 1 / r := by linarith
  have hmain : (r - 1 / r) * x * (8 : ℝ) ^ (-(1 / r)) ≤ bb m x := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hr2 : r = 2 := by rw [hr]; norm_num
      have hx3 : x ≤ 3 := by omega
      rw [hr2]
      have hs : (8 : ℝ) ^ (-(1 / (2 : ℝ))) ≤ 4 / 10 := by
        rw [rpow_neg (by norm_num), ← sqrt_eq_rpow]
        have : (10 / 4 : ℝ) ≤ √8 := by rw [le_sqrt' (by norm_num)]; norm_num
        calc (√8)⁻¹ ≤ (10 / 4 : ℝ)⁻¹ := by gcongr
          _ = _ := by norm_num
      have hp : (0 : ℝ) < (8 : ℝ) ^ (-(1 / (2 : ℝ))) := by positivity
      rcases eq_or_lt_of_le hx with rfl | hx2
      · rw [bb_one]; push_cast; linarith
      · rw [bb_zero hx2]
        have : (x : ℝ) ≤ 3 := by exact_mod_cast hx3
        nlinarith
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have h8 := eight_bound (r := r) (by linarith)
      have hxr : (x : ℝ) ≤ 6 := by exact_mod_cast hx6
      have h9 : (r - 1 / r) * (8 : ℝ) ^ (-(1 / r)) ≤ (r - 1) ^ 2 / r := by
        have : (r - 1 / r) * (8 : ℝ) ^ (-(1 / r))
            = (r - 1) / r * ((r + 1) * (8 : ℝ) ^ (-(1 / r))) := by field_simp; ring
        rw [this]
        have h10 : 0 ≤ (r - 1) / r := div_nonneg (by linarith) hr0.le
        calc _ ≤ (r - 1) / r * (r - 1) := by gcongr
          _ = _ := by ring
      have h11 : (r - 1) ^ 2 / r * x ≤ bb m x := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hr0]
        rcases eq_or_lt_of_le hx with rfl | hx2
        · rw [bb_one]
          have : (m : ℝ) + 1 = r - 1 := by rw [hr]; ring
          rw [this]; push_cast; nlinarith
        · rw [bb_small hx2 hx6]
          have : (m : ℝ) = r - 2 := by rw [hr]; ring
          rw [this] at hm1 ⊢
          nlinarith
      calc _ = ((r - 1 / r) * (8 : ℝ) ^ (-(1 / r))) * x := by ring
        _ ≤ (r - 1) ^ 2 / r * x := by gcongr
        _ ≤ _ := h11
  rw [add_comm (x : ℝ) y]
  calc (r + 1) * ((y : ℝ) + x) ^ (1 - 1 / r)
      ≤ (r + 1) * ((y : ℝ) ^ (1 - 1 / r) + (1 - 1 / r) * x * (y : ℝ) ^ (-(1 / r))) := by gcongr
    _ = (r - 1 / r) * x * (y : ℝ) ^ (-(1 / r)) + (r + 1) * (y : ℝ) ^ (1 - 1 / r) := by
      rw [← hc]; ring
    _ ≤ (r - 1 / r) * x * (8 : ℝ) ^ (-(1 / r)) + (r + 1) * (y : ℝ) ^ (1 - 1 / r) := by gcongr
    _ ≤ _ := by linarith

/-- `x ≥ 7`, or `n = 3` and `x ≥ 4`. -/
lemma bb_split_x {m x y S : ℕ} (hmx : 7 ≤ x ∨ (m = 0 ∧ 4 ≤ x)) (hy : 1 ≤ y) (hxy : 8 ≤ x + y)
    (h1 : bb m x + bb (m + 1) y ≤ S)
    (h2 : bb m x + x + ((m : ℝ) + 2) * (y : ℝ) ^ (1 - 1 / ((m : ℝ) + 2)) ≤ S) :
    bb (m + 1) (x + y) ≤ S := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set r : ℝ := (m : ℝ) + 2 with hr
  have hr0 : 0 < r := by linarith
  have hr1 : r - 1 = (m : ℝ) + 1 := by rw [hr]; ring
  have hx4 : 4 ≤ x := by omega
  have hx4' : (4 : ℝ) ≤ x := by exact_mod_cast hx4
  have hy' : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have P : (r + 1) * (x : ℝ) ^ (1 - 1 / r) ≤ bb m x + x ∧
      r * (x : ℝ) ^ (1 - 1 / (r - 1)) ≤ bb m x := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hr2 : r = 2 := by rw [hr]; norm_num
      rw [bb_zero (by omega), hr2]
      constructor
      · have h3 : (x : ℝ) ^ (1 - 1 / (2 : ℝ)) = √x := by rw [sqrt_eq_rpow]; norm_num
        rw [h3]
        have h4 : (2 : ℝ) ≤ √x := by rw [le_sqrt' (by norm_num)]; linarith
        have h5 : √(x : ℝ) * √x = x := mul_self_sqrt (by linarith)
        nlinarith
      · norm_num
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hx7 : 7 ≤ x := by omega
      rcases eq_or_lt_of_le hx7 with rfl | hx8
      · rw [bb_seven hm]
        constructor
        · have := seven_bound (r := r) (Or.inr (by linarith))
          push_cast; linarith
        · have h3 : (m : ℝ) + 1 = 2 ∨ 3 ≤ (m : ℝ) + 1 := by
            rcases eq_or_lt_of_le (show 1 ≤ m from hm) with rfl | h
            · left; norm_num
            · right
              have : (2 : ℝ) ≤ m := by exact_mod_cast h
              linarith
          have := seven_bound h3
          rw [hr1]
          push_cast
          rw [show (m : ℝ) + 1 + 1 = r by rw [hr]; ring] at this
          linarith
      · have hx8' : (8 : ℝ) ≤ x := by exact_mod_cast hx8
        have h3 := hyper_big (r := r) hx8' (by linarith)
        have h4 : bb m x = r * (x : ℝ) ^ (1 - 1 / (r - 1)) := by rw [bb_big hx8, hr1]
        rw [h4]
        exact ⟨h3, le_rfl⟩
  have hgoal : bb (m + 1) (x + y) = (r + 1) * ((x : ℝ) + y) ^ (1 - 1 / r) := by
    rw [bb_big hxy]; push_cast
    rw [show (m : ℝ) + 1 + 2 = r + 1 by rw [hr]; ring, show (m : ℝ) + 1 + 1 = r by rw [hr]; ring]
  rw [hgoal]
  rcases big_split (r := r) (x := x) (y := y) (X := bb m x) (by linarith) (by linarith)
    (by linarith) P.1 P.2 with h | ⟨h3, h⟩
  · exact h.trans h2
  · refine h.trans ?_
    have hy8 : 8 ≤ y := by
      have h7 : (7 : ℝ) < y := by
        refine lt_of_lt_of_le ?_ h3
        rcases hmx with h7 | ⟨rfl, h4⟩
        · have h7' : (7 : ℝ) ≤ x := by exact_mod_cast h7
          have h8 : (1 : ℝ) < r / (r - 1) := by
            rw [lt_div_iff₀ (by linarith)]; linarith
          calc (7 : ℝ) ≤ x := h7'
            _ = (x : ℝ) ^ (1 : ℝ) := (rpow_one _).symm
            _ < _ := rpow_lt_rpow_of_exponent_lt (by linarith) h8
        · have hr2 : r / (r - 1) = ((2 : ℕ) : ℝ) := by rw [hr]; norm_num
          rw [hr2, rpow_natCast]; nlinarith
      exact_mod_cast h7
    have h9 : bb (m + 1) y = (r + 1) * (y : ℝ) ^ (1 - 1 / r) := by
      rw [bb_big hy8]; push_cast
      rw [show (m : ℝ) + 1 + 2 = r + 1 by rw [hr]; ring,
        show (m : ℝ) + 1 + 1 = r by rw [hr]; ring]
    rw [← h9]; exact h1

/-- The split inequality in the form used by the induction. -/
theorem bb_split {m x y S : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h1 : bb m x + bb (m + 1) y ≤ S)
    (h2 : bb m x + x + ((m : ℝ) + 2) * (y : ℝ) ^ (1 - 1 / ((m : ℝ) + 2)) ≤ S) :
    bb (m + 1) (x + y) ≤ S := by
  rcases le_or_gt (x + y) 7 with h7 | h7
  · exact bb_split_small hx hy h7 h1 h2
  have h8 : 8 ≤ x + y := h7
  by_cases hA : 7 ≤ x ∨ (m = 0 ∧ 4 ≤ x)
  · exact bb_split_x hA hy h8 h1 h2
  have hx6 : x ≤ 6 := by omega
  have hmx : 1 ≤ m ∨ x ≤ 3 := by omega
  rcases le_or_gt 8 y with hy8 | hy7
  · exact bb_split_y hx hx6 hmx hy8 h1
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- three coordinates, `x ≤ 3`, `5 ≤ y ≤ 7`
    have hx3 : x ≤ 3 := by omega
    have hM10 : x + y ≤ 10 := by omega
    refine le_trans ?_ h1
    have e : bb (0 + 1) (x + y) = 3 * √((x : ℝ) + y) := by
      rw [bb_big h8, sqrt_eq_rpow]; push_cast; norm_num
    rw [e]
    have hsq : ∀ c : ℝ, 0 ≤ c → (x : ℝ) + y ≤ c ^ 2 → √((x : ℝ) + y) ≤ c := by
      intro c hc h; rw [sqrt_le_left hc]; exact h
    rcases eq_or_lt_of_le hx with rfl | hx2
    · have : y = 7 := by omega
      subst this
      rw [bb_one, bb_seven (by norm_num)]
      have := hsq 3 (by norm_num) (by norm_num)
      push_cast at this ⊢; linarith
    · rw [bb_zero hx2]
      have hy5 : y = 5 ∨ y = 6 ∨ y = 7 := by omega
      have hxr : (x : ℝ) ≤ 3 := by exact_mod_cast hx3
      rcases hy5 with rfl | rfl | rfl
      · rw [bb_small (by norm_num) (by norm_num)]
        have := hsq 3 (by norm_num) (by push_cast; linarith)
        push_cast at this ⊢; linarith
      · rw [bb_small (by norm_num) (by norm_num)]
        have := hsq 3 (by norm_num) (by push_cast; linarith)
        push_cast at this ⊢; linarith
      · rw [bb_seven (by norm_num)]
        have := hsq (10 / 3) (by norm_num) (by push_cast; linarith)
        push_cast at this ⊢; linarith
  · exact bb_split_mid hm hx hx6 (by omega) h8 h1 h2

/-! ### From `bb` to the bounds of the theorem -/

/-- `bb ≥ A` for `M ≥ 5`. -/
lemma A_le_bb {m M : ℕ} (hM : 5 ≤ M) :
    ((m : ℝ) + 2) * (M : ℝ) ^ (1 - 1 / ((m : ℝ) + 1)) ≤ bb m M := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [bb_zero (by omega)]; norm_num
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have e : (m : ℝ) + 2 = m + 1 + 1 := by ring
  have hc : M = 5 ∨ M = 6 ∨ M = 7 ∨ 8 ≤ M := by omega
  rcases hc with rfl | rfl | rfl | h8
  · have := five_bound (r := (m : ℝ) + 1) (by linarith)
    rw [bb_small (by norm_num) (by norm_num), e]; push_cast; linarith
  · have := six_bound (r := (m : ℝ) + 1) (by linarith)
    rw [bb_small (by norm_num) (by norm_num), e]; push_cast; linarith
  · have h3 : (m : ℝ) + 1 = 2 ∨ 3 ≤ (m : ℝ) + 1 := by
      rcases eq_or_lt_of_le (show 1 ≤ m from hm) with rfl | h
      · left; norm_num
      · right
        have : (2 : ℝ) ≤ m := by exact_mod_cast h
        linarith
    have := seven_bound h3
    rw [bb_seven hm, e]; push_cast; linarith
  · rw [bb_big h8]

/-- `bb` is the bound of the envelope theorem. -/
lemma min_le_bb {m M : ℕ} (hM : 2 ≤ M) :
    min (((m : ℝ) + 2) * (M : ℝ) ^ (1 - 1 / ((m : ℝ) + 1))) ((m : ℝ) * M + 2) ≤ bb m M := by
  rcases le_or_gt M 6 with h | h
  · rw [bb_small hM h]; exact min_le_right _ _
  · exact (min_le_left _ _).trans (A_le_bb (by omega))

/-- `bb > (n/3) M` for `M < 3^{n-1}`. -/
lemma third_lt_bb {m M : ℕ} (h1 : 1 ≤ M) (hM : M < 3 ^ (m + 1)) :
    ((m : ℝ) + 2) / 3 * M < bb m M := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm : m = 0 ∨ 1 ≤ m := by omega
  rcases eq_or_lt_of_le h1 with rfl | h2
  · rw [bb_one]; push_cast; linarith
  rcases hm with rfl | hm
  · have hM2 : M = 2 := by norm_num at hM; omega
    subst hM2
    rw [bb_zero le_rfl]; norm_num
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rcases le_or_gt M 6 with h6 | h6
  · rw [bb_small h2 h6]
    have : (2 : ℝ) ≤ M := by exact_mod_cast h2
    nlinarith
  rcases eq_or_lt_of_le (show 7 ≤ M from h6) with rfl | h8
  · rw [bb_seven hm]; push_cast; linarith
  · rw [bb_big h8]
    have hM0 : (0 : ℝ) < M := by exact_mod_cast h1
    have hlt : (M : ℝ) < 3 ^ (m + 1) := by exact_mod_cast hM
    have hroot : (M : ℝ) ^ (1 / ((m : ℝ) + 1)) < 3 := by
      have h3 : (M : ℝ) ^ (1 / ((m : ℝ) + 1)) < ((3 : ℝ) ^ (m + 1)) ^ (1 / ((m : ℝ) + 1)) :=
        rpow_lt_rpow hM0.le hlt (by positivity)
      have h4 : ((3 : ℝ) ^ (m + 1)) ^ (1 / ((m : ℝ) + 1)) = 3 := by
        rw [← rpow_natCast, ← rpow_mul (by norm_num)]
        push_cast
        rw [mul_one_div_cancel (by positivity), rpow_one]
      rwa [h4] at h3
    have hp : (0 : ℝ) < (M : ℝ) ^ (1 / ((m : ℝ) + 1)) := rpow_pos_of_pos hM0 _
    have h5 : (M : ℝ) / 3 < (M : ℝ) ^ (1 - 1 / ((m : ℝ) + 1)) := by
      rw [rpow_sub hM0, rpow_one]
      exact div_lt_div_of_pos_left hM0 hp hroot
    calc ((m : ℝ) + 2) / 3 * M = ((m : ℝ) + 2) * (M / 3) := by ring
      _ < _ := by gcongr

end Envelope
