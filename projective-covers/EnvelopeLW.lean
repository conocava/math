import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Finite Loomis–Whitney inequality, additive form

For a finite nonempty `B ⊆ α^m`, `m = r + 1 ≥ 1`, the sum of the sizes of the `m` coordinate projections is at least
`m |B|^{(m-1)/m}`.  This is the second statement of Lemma `lem:LW`; it is proved directly by induction on `m`
(slicing by the first coordinate, and the weighted AM–GM inequality for two numbers).
-/

namespace Envelope
open Real Finset
open scoped Classical

/-- Ordinary coordinate projection: delete coordinate `i`. -/
def rho {α : Type*} {r : ℕ} (i : Fin (r + 1)) (b : Fin (r + 1) → α) : Fin r → α :=
  fun k => b (i.succAbove k)

variable {α : Type*}

lemma card_rho_succ {r : ℕ} (B : Finset (Fin (r + 2) → α)) (i : Fin (r + 1)) :
    ∑ a ∈ B.image (fun b => b 0),
        (((B.filter (fun b => b 0 = a)).image Fin.tail).image (rho i)).card
      ≤ (B.image (rho i.succ)).card := by
  have hmaps : Set.MapsTo (fun c : Fin (r + 1) → α => c 0) (B.image (rho i.succ))
      (B.image (fun b => b 0)) := by
    intro c hc
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hc)
    apply Finset.mem_coe.2
    refine Finset.mem_image.2 ⟨b, hb, ?_⟩
    simp [rho]
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_le_sum
  intro a _
  rw [← Finset.card_image_of_injective _ (Fin.cons_right_injective (α := fun _ => α) a)]
  apply Finset.card_le_card
  intro c hc
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hd
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ht
  obtain ⟨hbB, hba⟩ := Finset.mem_filter.1 hb
  refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨b, hbB, ?_⟩, by simp⟩
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [rho, hba]
  · simp [rho, Fin.tail]

theorem loomis_whitney_sum (r : ℕ) (B : Finset (Fin (r + 1) → α)) (hB : B.Nonempty) :
    ((r : ℝ) + 1) * (B.card : ℝ) ^ (1 - 1 / ((r : ℝ) + 1))
      ≤ ∑ i, ((B.image (rho i)).card : ℝ) := by
  induction r with
  | zero =>
    have : 0 < (B.image (rho 0)).card := Finset.card_pos.2 (hB.image _)
    have h1 : (1 : ℝ) ≤ (B.image (rho 0)).card := by exact_mod_cast this
    simpa using h1
  | succ r ih =>
    set A := B.image (fun b => b 0) with hA
    set Ba : α → Finset (Fin (r + 1) → α) :=
      fun a => (B.filter (fun b => b 0 = a)).image Fin.tail with hBa
    set N : ℕ := (B.image (rho 0)).card with hN
    have hN0 : 0 < N := Finset.card_pos.2 (hB.image _)
    have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
    have hB0 : 0 < B.card := Finset.card_pos.2 hB
    have hB0' : (0 : ℝ) < B.card := by exact_mod_cast hB0
    have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    -- slices
    have hcard : (B.card : ℝ) = ∑ a ∈ A, ((Ba a).card : ℝ) := by
      have h := Finset.card_eq_sum_card_fiberwise (f := fun b : Fin (r + 2) → α => b 0) (s := B)
        (t := A) (fun b hb => Finset.mem_coe.2 (Finset.mem_image_of_mem _ hb))
      rw [h]; push_cast
      apply Finset.sum_congr rfl
      intro a _
      have : (Ba a).card = (B.filter (fun b => b 0 = a)).card := by
        apply Finset.card_image_of_injOn
        intro b hb c hc hbc
        have hb := (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2
        have hc := (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).2
        rw [← Fin.cons_self_tail b, ← Fin.cons_self_tail c, hbc, hb, hc]
      rw [this]
    have hBaN : ∀ a, (Ba a).card ≤ N := by
      intro a
      apply Finset.card_le_card
      intro t ht
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ht
      refine Finset.mem_image.2 ⟨b, (Finset.mem_filter.1 hb).1, ?_⟩
      funext k; simp [rho, Fin.tail]
    have hBane : ∀ a ∈ A, (Ba a).Nonempty := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      exact ⟨Fin.tail b, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hb, rfl⟩)⟩
    set q : ℝ := 1 / ((r : ℝ) + 1) with hq
    have hq0 : 0 < q := by positivity
    -- each slice
    have hslice : ∀ a ∈ A, ((r : ℝ) + 1) * ((Ba a).card * (N : ℝ) ^ (-q))
        ≤ ∑ i, (((Ba a).image (rho i)).card : ℝ) := by
      intro a ha
      refine le_trans ?_ (ih (Ba a) (hBane a ha))
      have h0 : 0 < (Ba a).card := Finset.card_pos.2 (hBane a ha)
      have h0' : (0 : ℝ) < (Ba a).card := by exact_mod_cast h0
      have h1 : ((Ba a).card : ℝ) ≤ N := by exact_mod_cast hBaN a
      rw [sub_eq_add_neg, rpow_add h0', rpow_one]
      have h2 : (N : ℝ) ^ (-q) ≤ ((Ba a).card : ℝ) ^ (-q) :=
        rpow_le_rpow_of_nonpos h0' h1 (by linarith)
      gcongr
    have hsum : (N : ℝ) + ((r : ℝ) + 1) * (B.card * (N : ℝ) ^ (-q))
        ≤ ∑ i, ((B.image (rho i)).card : ℝ) := by
      rw [Fin.sum_univ_succ]
      gcongr
      calc ((r : ℝ) + 1) * (B.card * (N : ℝ) ^ (-q))
          = ∑ a ∈ A, ((r : ℝ) + 1) * ((Ba a).card * (N : ℝ) ^ (-q)) := by
            rw [hcard, Finset.sum_mul, Finset.mul_sum]
        _ ≤ ∑ a ∈ A, ∑ i, (((Ba a).image (rho i)).card : ℝ) := Finset.sum_le_sum hslice
        _ = ∑ i, ∑ a ∈ A, (((Ba a).image (rho i)).card : ℝ) := Finset.sum_comm
        _ ≤ ∑ i : Fin (r + 1), ((B.image (rho i.succ)).card : ℝ) := by
            apply Finset.sum_le_sum
            intro i _
            exact_mod_cast card_rho_succ B i
    refine le_trans ?_ hsum
    -- weighted AM–GM
    set R : ℝ := (r : ℝ) + 1 + 1 with hR
    have hR0 : 0 < R := by positivity
    have hw : 1 / R + ((r : ℝ) + 1) / R = 1 := by rw [hR]; field_simp; ring
    have hZ : 0 < (B.card : ℝ) * (N : ℝ) ^ (-q) := by positivity
    have hag := geom_mean_le_arith_mean2_weighted (w₁ := 1 / R) (w₂ := ((r : ℝ) + 1) / R)
      (p₁ := N) (p₂ := (B.card : ℝ) * (N : ℝ) ^ (-q)) (by positivity) (by positivity)
      hN0'.le hZ.le hw
    have hlhs : (N : ℝ) ^ (1 / R) * ((B.card : ℝ) * (N : ℝ) ^ (-q)) ^ (((r : ℝ) + 1) / R)
        = (B.card : ℝ) ^ (1 - 1 / R) := by
      rw [mul_rpow hB0'.le (by positivity), ← rpow_mul hN0'.le]
      have e1 : -q * (((r : ℝ) + 1) / R) = -(1 / R) := by rw [hq]; field_simp
      have e2 : ((r : ℝ) + 1) / R = 1 - 1 / R := by linarith
      rw [e1, e2, mul_left_comm, ← rpow_add hN0']
      simp
    rw [hlhs] at hag
    have : ((r + 1 : ℕ) : ℝ) + 1 = R := by rw [hR]; push_cast; ring
    rw [this]
    calc R * (B.card : ℝ) ^ (1 - 1 / R)
        ≤ R * (1 / R * N + ((r : ℝ) + 1) / R * ((B.card : ℝ) * (N : ℝ) ^ (-q))) := by gcongr
      _ = _ := by field_simp

end Envelope
