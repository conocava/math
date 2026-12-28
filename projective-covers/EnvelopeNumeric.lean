import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# One-variable inequalities for the envelope theorem

Throughout `r` is a real number (later `r = n - 1`), and powers `M ^ (1 - 1/r)` are real powers.
These lemmas replace Lemmas `lem:branch`, `lem:hyperplane`, `lem:Q` of the paper.
-/

namespace Envelope
open Real

lemma rpow_eq_exp {M : ℝ} (hM : 0 < M) (r : ℝ) :
    M ^ (1 - 1 / r) = M * exp (-(log M / r)) := by
  rw [rpow_sub hM, rpow_one, rpow_def_of_pos hM, div_eq_mul_inv, ← exp_neg]
  congr 2
  ring

lemma rpow_eq_mul_neg {M : ℝ} (hM : 0 < M) (r : ℝ) :
    M ^ (1 - 1 / r) = M * M ^ (-(1 / r)) := by
  rw [sub_eq_add_neg, rpow_add hM, rpow_one]

/-- Tangent line bound for the concave function `z ↦ z ^ (1 - 1/r)`. -/
lemma tangent {z h r : ℝ} (hz : 0 < z) (hh : 0 ≤ h) (hr : 1 ≤ r) :
    (z + h) ^ (1 - 1 / r) ≤ z ^ (1 - 1 / r) + (1 - 1 / r) * h * z ^ (-(1 / r)) := by
  have hr0 : 0 < r := by linarith
  have h1 : 1 / r ≤ 1 := by rw [div_le_one hr0]; exact hr
  have h2 : 0 ≤ 1 / r := by positivity
  have hb := rpow_one_add_le_one_add_mul_self (s := h / z) (p := 1 - 1 / r)
    (by have : 0 ≤ h / z := by positivity
        linarith) (by linarith) (by linarith)
  have hfac : z + h = z * (1 + h / z) := by field_simp
  rw [hfac, mul_rpow hz.le (by positivity)]
  have hp : 0 < z ^ (1 - 1 / r) := rpow_pos_of_pos hz _
  calc z ^ (1 - 1 / r) * (1 + h / z) ^ (1 - 1 / r)
      ≤ z ^ (1 - 1 / r) * (1 + (1 - 1 / r) * (h / z)) := by gcongr
    _ = _ := by
      rw [rpow_eq_mul_neg hz]
      field_simp

/-- Monotonicity of `s ↦ s - (s+1) e^{-L/s}` for `L ≥ 2`. -/
lemma psi_mono {L s u : ℝ} (hL : 2 ≤ L) (hs : 0 < s) (hsu : s ≤ u) :
    s - (s + 1) * exp (-(L / s)) ≤ u - (u + 1) * exp (-(L / u)) := by
  have hder : ∀ x : ℝ, 0 < x → HasDerivAt (fun s : ℝ => s - (s + 1) * exp (-(L / s)))
      (1 - (1 * exp (-(L / x)) + (x + 1) * (exp (-(L / x)) * (L / x ^ 2)))) x := by
    intro x hx
    have h1 : HasDerivAt (fun s : ℝ => -(L / s)) (L / x ^ 2) x := by
      have := ((hasDerivAt_inv hx.ne').const_mul L).neg
      simp only [div_eq_mul_inv]
      convert this using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ => s + 1) 1 x := (hasDerivAt_id x).add_const 1
    exact (hasDerivAt_id x).sub (h2.mul h1.exp)
  have hmono : MonotoneOn (fun s : ℝ => s - (s + 1) * exp (-(L / s))) (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · intro x hx
      exact (hder x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      exact (hder x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      have hx : 0 < x := hx
      rw [(hder x hx).deriv]
      have hz : 0 ≤ L / x := by positivity
      have hq := quadratic_le_exp_of_nonneg hz
      have hle : 1 + (x + 1) * (L / x ^ 2) ≤ 1 + L / x + (L / x) ^ 2 / 2 := by
        have e1 : (x + 1) * (L / x ^ 2) = L / x + L / x ^ 2 := by field_simp
        have e2 : (L / x) ^ 2 / 2 = (L / x ^ 2) * (L / 2) := by field_simp
        have hp : 0 ≤ L / x ^ 2 := by positivity
        rw [e1, e2]
        nlinarith
      have hE : exp (-(L / x)) * exp (L / x) = 1 := by rw [← exp_add]; simp
      have hpos := exp_pos (-(L / x))
      nlinarith [mul_le_mul_of_nonneg_left (hle.trans hq) hpos.le]
  exact hmono hs (lt_of_lt_of_le hs hsu) hsu

lemma le_log_of_exp {c M : ℝ} (hM : 0 < M) (h : exp c ≤ M) : c ≤ log M :=
  (le_log_iff_exp_le hM).2 h

lemma two_le_log {M : ℝ} (hM : 8 ≤ M) : 2 ≤ log M := by
  apply le_log_of_exp (by linarith)
  have h := exp_one_lt_d9
  have h0 := exp_pos 1
  have : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
  rw [this]; nlinarith

/-- The hyperplane step for sizes at least `8` (the inequality `Q ≤ 0` in the paper's notation). -/
lemma hyper_big {M r : ℝ} (hM : 8 ≤ M) (hr : 2 ≤ r) :
    (r + 1) * M ^ (1 - 1 / r) ≤ r * M ^ (1 - 1 / (r - 1)) + M := by
  have hM0 : 0 < M := by linarith
  have h := psi_mono (two_le_log hM) (s := r - 1) (u := r) (by linarith) (by linarith)
  rw [rpow_eq_exp hM0, rpow_eq_exp hM0]
  have h' : (r + 1) * exp (-(log M / r)) ≤ r * exp (-(log M / (r - 1))) + 1 := by
    have : r - 1 + 1 = r := by ring
    rw [this] at h
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h' hM0.le]

/-- `(r+1) 8^{-1/r} ≤ r - 1` for `r ≥ 3`. -/
lemma eight_bound {r : ℝ} (hr : 3 ≤ r) : (r + 1) * (8 : ℝ) ^ (-(1 / r)) ≤ r - 1 := by
  have h := psi_mono (two_le_log le_rfl) (s := 3) (u := r) (by norm_num) hr
  have h3 : exp (-(log 8 / 3)) = 1 / 2 := by
    have : log 8 = 3 * log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num
    rw [this, exp_neg, show 3 * log 2 / 3 = log 2 by ring, exp_log (by norm_num)]
    norm_num
  have he : (8 : ℝ) ^ (-(1 / r)) = exp (-(log 8 / r)) := by
    rw [rpow_def_of_pos (by norm_num)]; congr 1; ring
  rw [he]
  rw [h3] at h
  linarith

/-- For `r ≥ 3` and `M ≥ 8`: `(r+1) M^{1-1/r} ≤ (r-1) M - (1-1/r)(M-8)`. -/
lemma A_le_of_eight {M r : ℝ} (hM : 8 ≤ M) (hr : 3 ≤ r) :
    (r + 1) * M ^ (1 - 1 / r) ≤ (r - 1) * M - (1 - 1 / r) * (M - 8) := by
  have h8 := eight_bound hr
  have ht := tangent (z := 8) (h := M - 8) (r := r) (by norm_num) (by linarith) (by linarith)
  rw [show (8 : ℝ) + (M - 8) = M by ring, rpow_eq_mul_neg (M := 8) (by norm_num)] at ht
  have hr0 : 0 < r := by linarith
  set w := (8 : ℝ) ^ (-(1 / r)) with hw
  have hc : 0 ≤ 8 + (1 - 1 / r) * (M - 8) := by
    have : 1 / r ≤ 1 := by rw [div_le_one hr0]; linarith
    have : 0 ≤ (1 - 1 / r) * (M - 8) := mul_nonneg (by linarith) (by linarith)
    linarith
  calc (r + 1) * M ^ (1 - 1 / r)
      ≤ (r + 1) * (8 * w + (1 - 1 / r) * (M - 8) * w) := by gcongr
    _ = ((r + 1) * w) * (8 + (1 - 1 / r) * (M - 8)) := by ring
    _ ≤ (r - 1) * (8 + (1 - 1 / r) * (M - 8)) := by gcongr
    _ = _ := by field_simp; ring

/-- `(r+1) c^{1-1/r} ≤ (r-1)c + d` from a polynomial inequality with an exponential lower bound. -/
lemma pow_le_aux {c l r K : ℝ} (hc : 0 < c) (hl0 : 0 ≤ l) (hl : exp l ≤ c) (hr : 0 < r)
    (hK : r + 1 ≤ K * (1 + l / r + (l / r) ^ 2 / 2 + (l / r) ^ 3 / 6)) (hK0 : 0 ≤ K) :
    (r + 1) * c ^ (1 - 1 / r) ≤ K * c := by
  rw [rpow_eq_exp hc]
  have h1 : l ≤ log c := le_log_of_exp hc hl
  have h2 : l / r ≤ log c / r := by gcongr
  have h3 : 1 + l / r + (l / r) ^ 2 / 2 + (l / r) ^ 3 / 6 ≤ exp (l / r) := by
    have := sum_le_exp_of_nonneg (show 0 ≤ l / r by positivity) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at this
    norm_num at this
    linarith
  have h4 : exp (l / r) ≤ exp (log c / r) := exp_le_exp.2 h2
  have hE : exp (-(log c / r)) * exp (log c / r) = 1 := by rw [← exp_add]; simp
  have hpos := exp_pos (-(log c / r))
  have h5 : r + 1 ≤ K * exp (log c / r) := hK.trans (by gcongr; linarith)
  have h6 : (r + 1) * exp (-(log c / r)) ≤ K := by
    calc _ ≤ (K * exp (log c / r)) * exp (-(log c / r)) := by gcongr
      _ = K * (exp (-(log c / r)) * exp (log c / r)) := by ring
      _ = K := by rw [hE, mul_one]
  nlinarith [mul_le_mul_of_nonneg_left h6 hc.le]

lemma exp_le_of_pow {a b : ℕ} (hb : b ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (h : (2.7182818286 : ℝ) ^ a ≤ c ^ b) : exp ((a : ℝ) / b) ≤ c := by
  have h1 : exp ((a : ℝ) / b) ^ b ≤ c ^ b := by
    rw [← exp_natCast_mul, show (b : ℝ) * (a / b) = a * 1 by field_simp, exp_natCast_mul]
    exact (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le a).trans h
  exact le_of_pow_le_pow_left₀ hb hc h1

/-- `7^{1-1/r}(r+1) ≤ 7(r-1)+1`, for `r = 2` and for real `r ≥ 3`. -/
lemma seven_bound {r : ℝ} (hr : r = 2 ∨ 3 ≤ r) :
    (r + 1) * (7 : ℝ) ^ (1 - 1 / r) ≤ 7 * (r - 1) + 1 := by
  rcases hr with rfl | hr
  · have h1 : (7 : ℝ) ^ (1 - 1 / (2 : ℝ)) = √7 := by rw [sqrt_eq_rpow]; norm_num
    rw [h1]
    have h2 : √7 ≤ 8 / 3 := by rw [sqrt_le_left (by norm_num)]; norm_num
    linarith
  · have hr0 : 0 < r := by linarith
    have he : exp ((19 : ℕ) / (10 : ℕ) : ℝ) ≤ 7 := exp_le_of_pow (by norm_num) (by norm_num)
      (by norm_num)
    have := pow_le_aux (c := 7) (l := ((19 : ℕ) / (10 : ℕ) : ℝ)) (r := r) (K := r - 6 / 7)
      (by norm_num) (by positivity) he hr0 ?_ (by linarith)
    · linarith
    · have h : (r - 6 / 7) * (1 + ((19 : ℕ) / (10 : ℕ) : ℝ) / r + (((19 : ℕ) / (10 : ℕ) : ℝ) / r) ^ 2 / 2
          + (((19 : ℕ) / (10 : ℕ) : ℝ) / r) ^ 3 / 6) - (r + 1)
          = (18000 * r ^ 3 + 74100 * r ^ 2 - 169670 * r - 411540) / (420000 * r ^ 3) := by
        push_cast; field_simp; ring
      have h' : 0 ≤ (18000 * r ^ 3 + 74100 * r ^ 2 - 169670 * r - 411540) / (420000 * r ^ 3) := by
        apply div_nonneg _ (by positivity)
        nlinarith [mul_nonneg (sub_nonneg.2 hr) (sub_nonneg.2 hr),
          mul_nonneg (mul_nonneg (sub_nonneg.2 hr) (sub_nonneg.2 hr)) (sub_nonneg.2 hr)]
      linarith

/-- `B ≥ A` at size `5`, for `r ≥ 2`. -/
lemma five_bound {r : ℝ} (hr : 2 ≤ r) :
    (r + 1) * (5 : ℝ) ^ (1 - 1 / r) ≤ 5 * (r - 1) + 2 := by
  have hr0 : 0 < r := by linarith
  have he : exp ((8 : ℕ) / (5 : ℕ) : ℝ) ≤ 5 := exp_le_of_pow (by norm_num) (by norm_num)
    (by norm_num)
  have := pow_le_aux (c := 5) (l := ((8 : ℕ) / (5 : ℕ) : ℝ)) (r := r) (K := r - 3 / 5)
    (by norm_num) (by positivity) he hr0 ?_ (by linarith)
  · linarith
  · have h : (r - 3 / 5) * (1 + ((8 : ℕ) / (5 : ℕ) : ℝ) / r + (((8 : ℕ) / (5 : ℕ) : ℝ) / r) ^ 2 / 2
        + (((8 : ℕ) / (5 : ℕ) : ℝ) / r) ^ 3 / 6) - (r + 1)
        = (600 * r ^ 2 - 160 * r - 768) / (1875 * r ^ 3) := by
      push_cast; field_simp; ring
    have h' : 0 ≤ (600 * r ^ 2 - 160 * r - 768) / (1875 * r ^ 3) := by
      apply div_nonneg _ (by positivity)
      nlinarith
    linarith

/-- `B ≥ A` at size `6`, for `r ≥ 2`. -/
lemma six_bound {r : ℝ} (hr : 2 ≤ r) :
    (r + 1) * (6 : ℝ) ^ (1 - 1 / r) ≤ 6 * (r - 1) + 2 := by
  have hr0 : 0 < r := by linarith
  have he : exp ((5 : ℕ) / (3 : ℕ) : ℝ) ≤ 6 := exp_le_of_pow (by norm_num) (by norm_num)
    (by norm_num)
  have := pow_le_aux (c := 6) (l := ((5 : ℕ) / (3 : ℕ) : ℝ)) (r := r) (K := r - 2 / 3)
    (by norm_num) (by positivity) he hr0 ?_ (by linarith)
  · linarith
  · have h : (r - 2 / 3) * (1 + ((5 : ℕ) / (3 : ℕ) : ℝ) / r + (((5 : ℕ) / (3 : ℕ) : ℝ) / r) ^ 2 / 2
        + (((5 : ℕ) / (3 : ℕ) : ℝ) / r) ^ 3 / 6) - (r + 1)
        = (135 * r ^ 2 - 75 * r - 250) / (486 * r ^ 3) := by
      push_cast; field_simp; ring
    have h' : 0 ≤ (135 * r ^ 2 - 75 * r - 250) / (486 * r ^ 3) := by
      apply div_nonneg _ (by positivity)
      nlinarith
    linarith

/-! ### Lower bounds for `A` at small sizes -/

lemma two_mul_le_log {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : 2 * x ≤ log ((1 + x) / (1 - x)) := by
  have hs := hasSum_log_sub_log_of_abs_lt_one (x := x) (by rwa [abs_of_nonneg h0])
  have h := le_hasSum hs 0 (fun k _ => by positivity)
  rw [log_div (by linarith) (by linarith)]
  simpa using h

lemma log_le_of_pow {a b : ℕ} (hb : b ≠ 0) {c : ℝ} (hc : 0 < c)
    (h : c ^ b ≤ (2.7182818283 : ℝ) ^ a) : log c ≤ (a : ℝ) / b := by
  rw [log_le_iff_le_exp hc]
  have h1 : c ^ b ≤ exp ((a : ℝ) / b) ^ b := by
    rw [← exp_natCast_mul, show (b : ℝ) * (a / b) = a * 1 by field_simp, exp_natCast_mul]
    exact h.trans (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le a)
  exact le_of_pow_le_pow_left₀ hb (exp_pos _).le h1

/-- `K c < (r+1) c^{1-1/r}` whenever `log c · (r+1+K) < 2 r (r+1-K)`. -/
lemma lt_pow_aux {c l r K : ℝ} (hc : 0 < c) (hl : log c ≤ l) (hr : 0 < r) (hK : 0 < K)
    (hK1 : K < r + 1) (h : l * (r + 1 + K) < 2 * r * (r + 1 - K)) :
    K * c < (r + 1) * c ^ (1 - 1 / r) := by
  rw [rpow_eq_exp hc]
  set x := (r + 1 - K) / (r + 1 + K) with hx
  have hs : 0 < r + 1 + K := by linarith
  have hx0 : 0 ≤ x := div_nonneg (by linarith) hs.le
  have hx1 : x < 1 := by rw [hx, div_lt_one hs]; linarith
  have h1 := two_mul_le_log hx0 hx1
  have h2 : (1 + x) / (1 - x) = (r + 1) / K := by
    have e1 : 1 + x = 2 * (r + 1) / (r + 1 + K) := by rw [hx]; field_simp; ring
    have e2 : 1 - x = 2 * K / (r + 1 + K) := by rw [hx]; field_simp; ring
    rw [e1, e2, div_div_div_cancel_right₀ hs.ne', mul_div_mul_left _ _ two_ne_zero]
  have h3 : log c / r < 2 * x := by
    have : l / r < 2 * x := by
      rw [hx, div_lt_iff₀ hr]
      have : 2 * ((r + 1 - K) / (r + 1 + K)) * r = 2 * r * (r + 1 - K) / (r + 1 + K) := by ring
      rw [this, lt_div_iff₀ hs]; exact h
    exact lt_of_le_of_lt (by gcongr) this
  have h4 : exp (log c / r) < (r + 1) / K := by
    rw [← lt_log_iff_exp_lt (by positivity), ← h2]; linarith
  rw [lt_div_iff₀ hK] at h4
  have hE : exp (-(log c / r)) * exp (log c / r) = 1 := by rw [← exp_add]; simp
  have hpos := exp_pos (-(log c / r))
  have h5 : K < (r + 1) * exp (-(log c / r)) := by nlinarith
  nlinarith

lemma A_two_gt {r : ℝ} (hr : 1 ≤ r) : (r - 1) * 2 + 1 < (r + 1) * (2 : ℝ) ^ (1 - 1 / r) := by
  have := lt_pow_aux (c := 2) (l := (1 : ℕ) / (1 : ℕ)) (r := r) (K := r - 1 / 2) (by norm_num)
    (log_le_of_pow (by norm_num) (by norm_num) (by norm_num)) (by linarith) (by linarith)
    (by linarith) (by push_cast; nlinarith)
  linarith

lemma A_three_gt {r : ℝ} (hr : 1 ≤ r) : (r - 1) * 3 + 1 < (r + 1) * (3 : ℝ) ^ (1 - 1 / r) := by
  have := lt_pow_aux (c := 3) (l := (5 : ℕ) / (4 : ℕ)) (r := r) (K := r - 2 / 3) (by norm_num)
    (log_le_of_pow (by norm_num) (by norm_num) (by norm_num)) (by linarith) (by linarith)
    (by linarith) (by push_cast; nlinarith)
  linarith

lemma A_four_gt {r : ℝ} (hr : 1 ≤ r) : (r - 1) * 4 + 1 < (r + 1) * (4 : ℝ) ^ (1 - 1 / r) := by
  have := lt_pow_aux (c := 4) (l := (3 : ℕ) / (2 : ℕ)) (r := r) (K := r - 3 / 4) (by norm_num)
    (log_le_of_pow (by norm_num) (by norm_num) (by norm_num)) (by linarith) (by linarith)
    (by linarith) (by push_cast; nlinarith)
  linarith

lemma A_five_gt {r : ℝ} (hr : 1 ≤ r) : (r - 1) * 5 + 1 < (r + 1) * (5 : ℝ) ^ (1 - 1 / r) := by
  have := lt_pow_aux (c := 5) (l := (13 : ℕ) / (8 : ℕ)) (r := r) (K := r - 4 / 5) (by norm_num)
    (log_le_of_pow (by norm_num) (by norm_num) (by norm_num)) (by linarith) (by linarith)
    (by linarith) (by push_cast; nlinarith)
  linarith

lemma A_six_gt {r : ℝ} (hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ 4 ≤ r) :
    (r - 1) * 6 + 1 < (r + 1) * (6 : ℝ) ^ (1 - 1 / r) := by
  rcases hr with rfl | rfl | rfl | hr
  · norm_num
  · have h1 : (6 : ℝ) ^ (1 - 1 / (2 : ℝ)) = √6 := by rw [sqrt_eq_rpow]; norm_num
    rw [h1]
    have : (7 / 3 : ℝ) < √6 := by rw [lt_sqrt (by norm_num)]; norm_num
    linarith
  · have h1 : ((6 : ℝ) ^ (1 - 1 / (3 : ℝ))) ^ 3 = 36 := by
      rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
    have : (33 / 10 : ℝ) ≤ (6 : ℝ) ^ (1 - 1 / (3 : ℝ)) := by
      apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity)
      rw [h1]; norm_num
    linarith
  · have := lt_pow_aux (c := 6) (l := (52 : ℕ) / (29 : ℕ)) (r := r) (K := r - 5 / 6) (by norm_num)
      (log_le_of_pow (by norm_num) (by norm_num) (by norm_num)) (by linarith) (by linarith)
      (by linarith) (by push_cast; nlinarith)
    linarith

lemma A_seven_gt {r : ℝ} (hr : 2 ≤ r) : (r - 1) * 7 < (r + 1) * (7 : ℝ) ^ (1 - 1 / r) := by
  have := lt_pow_aux (c := 7) (l := (39 : ℕ) / (20 : ℕ)) (r := r) (K := r - 1) (by norm_num)
    (log_le_of_pow (by norm_num) (by norm_num) (by norm_num)) (by linarith) (by linarith)
    (by linarith) (by push_cast; nlinarith)
  linarith

/-- `r y^{1-1/r} ≥ r y - y log y`. -/
lemma r_mul_pow_ge {y r : ℝ} (hy : 0 < y) (hr : 0 < r) :
    r * y - y * log y ≤ r * y ^ (1 - 1 / r) := by
  rw [rpow_eq_exp hy]
  have h := add_one_le_exp (-(log y / r))
  have : r * y - y * log y = r * (y * (-(log y / r) + 1)) := by field_simp; ring
  rw [this]
  gcongr

lemma log_two_le : log 2 ≤ 7 / 10 := by
  have := log_two_lt_d9; linarith
lemma log_three_lt : log 3 < 4 / 3 := by
  have := log_le_of_pow (a := 5) (b := 4) (c := 3) (by norm_num) (by norm_num) (by norm_num)
  push_cast at this; linarith
lemma log_four_le : log 4 ≤ 14 / 10 := by
  have : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  have := log_two_le; linarith

end Envelope
