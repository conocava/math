import JohnRadial
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Products and `ℓ₁`-sums of symmetric convex bodies: gauges and gradients
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology Module WithLp
open scoped ENNReal NNReal RealInnerProductSpace Gradient ProbabilityTheory Pointwise

namespace JohnLp

variable {E₁ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂]
  {K₁ : Set E₁} {K₂ : Set E₂}

/-- The product body `K₁ × K₂` in the Euclidean product space. -/
def prodBody (K₁ : Set E₁) (K₂ : Set E₂) : Set (WithLp 2 (E₁ × E₂)) :=
  {z | z.fst ∈ K₁ ∧ z.snd ∈ K₂}

/-- The `ℓ₁`-sum `conv ((K₁ × 0) ∪ (0 × K₂))`. -/
def sumBody (K₁ : Set E₁) (K₂ : Set E₂) : Set (WithLp 2 (E₁ × E₂)) :=
  convexHull ℝ ((fun x : E₁ => toLp 2 (x, (0 : E₂))) '' K₁ ∪ (fun y : E₂ => toLp 2 ((0 : E₁), y)) '' K₂)

lemma inner_prod (x y : WithLp 2 (E₁ × E₂)) :
    ⟪x, y⟫ = ⟪x.fst, y.fst⟫ + ⟪x.snd, y.snd⟫ := rfl

lemma continuous_wfst : Continuous fun z : WithLp 2 (E₁ × E₂) => z.fst :=
  continuous_fst.comp (prod_continuous_ofLp 2 E₁ E₂)

lemma continuous_wsnd : Continuous fun z : WithLp 2 (E₁ × E₂) => z.snd :=
  continuous_snd.comp (prod_continuous_ofLp 2 E₁ E₂)

lemma continuous_mk : Continuous fun z : E₁ × E₂ => toLp 2 z :=
  prod_continuous_toLp 2 E₁ E₂

lemma isSymmBody_prod (h₁ : IsSymmBody K₁) (h₂ : IsSymmBody K₂) :
    IsSymmBody (prodBody K₁ K₂) where
  convex := by
    intro x hx y hy a b ha hb hab
    exact ⟨h₁.convex hx.1 hy.1 ha hb hab, h₂.convex hx.2 hy.2 ha hb hab⟩
  isCompact := by
    have : prodBody K₁ K₂ = (fun z : E₁ × E₂ => toLp 2 z) '' (K₁ ×ˢ K₂) := by
      ext z
      constructor
      · exact fun h => ⟨(z.fst, z.snd), h, rfl⟩
      · rintro ⟨w, hw, rfl⟩; exact hw
    rw [this]
    exact (h₁.isCompact.prod h₂.isCompact).image continuous_mk
  nonempty_interior := by
    obtain ⟨x, hx⟩ := h₁.nonempty_interior
    obtain ⟨y, hy⟩ := h₂.nonempty_interior
    refine ⟨toLp 2 (x, y), mem_interior.2 ⟨{z | z.fst ∈ interior K₁} ∩ {z | z.snd ∈ interior K₂},
      ?_, ?_, ⟨hx, hy⟩⟩⟩
    · exact fun z hz => ⟨interior_subset hz.1, interior_subset hz.2⟩
    · exact (isOpen_interior.preimage continuous_wfst).inter
        (isOpen_interior.preimage continuous_wsnd)
  neg_mem := fun z hz => ⟨h₁.neg_mem _ hz.1, h₂.neg_mem _ hz.2⟩

/-- Symmetric bodies: `g(x) ≤ t` if and only if `x ∈ tK`. -/
lemma IsSymmBody.gauge_le_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsSymmBody K) {x : E} {t : ℝ} (ht : 0 < t) :
    gauge K x ≤ t ↔ t⁻¹ • x ∈ K := by
  rw [← hK.gauge_le_one_iff, IsSymmBody.gauge_smul (inv_nonneg.2 ht.le), inv_mul_le_iff₀ ht,
    mul_one]

lemma gauge_prodBody (h₁ : IsSymmBody K₁) (h₂ : IsSymmBody K₂) (z : WithLp 2 (E₁ × E₂)) :
    gauge (prodBody K₁ K₂) z = max (gauge K₁ z.fst) (gauge K₂ z.snd) := by
  have key : ∀ t : ℝ, 0 < t →
      (gauge (prodBody K₁ K₂) z ≤ t ↔ max (gauge K₁ z.fst) (gauge K₂ z.snd) ≤ t) := by
    intro t ht
    rw [(isSymmBody_prod h₁ h₂).gauge_le_iff ht, max_le_iff, h₁.gauge_le_iff ht,
      h₂.gauge_le_iff ht]
    rfl
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have : 0 ≤ max (gauge K₁ z.fst) (gauge K₂ z.snd) := le_max_of_le_left (gauge_nonneg _)
    exact (key _ (by linarith)).2 (by linarith)
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have : 0 ≤ gauge (prodBody K₁ K₂) z := gauge_nonneg _
    exact (key _ (by linarith)).1 (by linarith)

/-- The gauge of `(K₁ × K₂)*` is the sum of the gauges of the polars. -/
lemma gauge_polar_prodBody (h₁ : IsSymmBody K₁) (h₂ : IsSymmBody K₂) (y : WithLp 2 (E₁ × E₂)) :
    gauge (polarBody (prodBody K₁ K₂)) y =
      gauge (polarBody K₁) y.fst + gauge (polarBody K₂) y.snd := by
  rw [← (isSymmBody_prod h₁ h₂).suppFn_eq_gauge, ← h₁.suppFn_eq_gauge, ← h₂.suppFn_eq_gauge]
  obtain ⟨x₁, hx₁, e₁⟩ := h₁.exists_suppFn y.fst
  obtain ⟨x₂, hx₂, e₂⟩ := h₂.exists_suppFn y.snd
  apply le_antisymm
  · obtain ⟨x, hx, e⟩ := (isSymmBody_prod h₁ h₂).exists_suppFn y
    rw [e, inner_prod]
    exact add_le_add (h₁.le_suppFn hx.1 _) (h₂.le_suppFn hx.2 _)
  · rw [e₁, e₂]
    exact (isSymmBody_prod h₁ h₂).le_suppFn (x := toLp 2 (x₁, x₂)) ⟨hx₁, hx₂⟩ y

/-- The polar of the `ℓ₁`-sum is the product of the polars. -/
lemma polar_sumBody (K₁ : Set E₁) (K₂ : Set E₂) :
    polarBody (sumBody K₁ K₂) = prodBody (polarBody K₁) (polarBody K₂) := by
  ext y
  constructor
  · intro hy
    constructor
    · intro x hx
      have := hy (toLp 2 (x, 0)) (subset_convexHull ℝ _ (Or.inl ⟨x, hx, rfl⟩))
      simpa [inner_prod] using this
    · intro x hx
      have := hy (toLp 2 (0, x)) (subset_convexHull ℝ _ (Or.inr ⟨x, hx, rfl⟩))
      simpa [inner_prod] using this
  · intro hy x hx
    have hconv : Convex ℝ {x : WithLp 2 (E₁ × E₂) | ⟪x, y⟫ ≤ 1} := by
      intro u hu v hv a b ha hb hab
      simp only [mem_ofPred_eq, inner_add_left, real_inner_smul_left] at hu hv ⊢
      calc a * ⟪u, y⟫ + b * ⟪v, y⟫ ≤ a * 1 + b * 1 := by gcongr
        _ = 1 := by rw [mul_one, mul_one, hab]
    refine convexHull_min ?_ hconv hx
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · simpa [inner_prod] using hy.1 x hx
    · simpa [inner_prod] using hy.2 x hx

/-- The `ℓ₁`-sum is the polar of the product of the polars. -/
lemma sumBody_eq (h₁ : IsSymmBody K₁) (h₂ : IsSymmBody K₂) :
    sumBody K₁ K₂ = polarBody (prodBody (polarBody K₁) (polarBody K₂)) := by
  apply Subset.antisymm
  · rw [← polar_sumBody]
    intro x hx y hy
    rw [real_inner_comm]; exact hy x hx
  · intro y hy
    have h12 := isSymmBody_prod h₁.polar h₂.polar
    have hg := h12.polar.gauge_le_one_iff.2 hy
    rw [gauge_polar_prodBody h₁.polar h₂.polar, h₁.polar_polar, h₂.polar_polar] at hg
    set s := gauge K₁ y.fst with hs
    set t := gauge K₂ y.snd with ht
    have hs0 : 0 ≤ s := gauge_nonneg _
    have ht0 : 0 ≤ t := gauge_nonneg _
    have m₁ : s⁻¹ • y.fst ∈ K₁ := by
      rcases eq_or_ne y.fst 0 with h | h
      · rw [h, smul_zero]; exact h₁.zero_mem
      · exact h₁.inv_gauge_smul_mem h
    have m₂ : t⁻¹ • y.snd ∈ K₂ := by
      rcases eq_or_ne y.snd 0 with h | h
      · rw [h, smul_zero]; exact h₂.zero_mem
      · exact h₂.inv_gauge_smul_mem h
    have e₁ : s • s⁻¹ • y.fst = y.fst := by
      rcases eq_or_ne y.fst 0 with h | h
      · rw [h]; simp
      · exact smul_inv_smul₀ (h₁.gauge_pos h).ne' _
    have e₂ : t • t⁻¹ • y.snd = y.snd := by
      rcases eq_or_ne y.snd 0 with h | h
      · rw [h]; simp
      · exact smul_inv_smul₀ (h₂.gauge_pos h).ne' _
    have c := convex_convexHull ℝ ((fun x : E₁ => toLp 2 (x, (0 : E₂))) '' K₁ ∪
      (fun y : E₂ => toLp 2 ((0 : E₁), y)) '' K₂)
    have p₁ : toLp 2 (s⁻¹ • y.fst, (0 : E₂)) ∈ sumBody K₁ K₂ :=
      subset_convexHull ℝ _ (Or.inl ⟨_, m₁, rfl⟩)
    have p₂ : toLp 2 ((0 : E₁), t⁻¹ • y.snd) ∈ sumBody K₁ K₂ :=
      subset_convexHull ℝ _ (Or.inr ⟨_, m₂, rfl⟩)
    have p₀ : (0 : WithLp 2 (E₁ × E₂)) ∈ sumBody K₁ K₂ :=
      subset_convexHull ℝ _ (Or.inl ⟨0, h₁.zero_mem, rfl⟩)
    have hsum := c.sum_mem (t := Finset.univ) (w := ![s, t, 1 - s - t])
      (z := ![toLp 2 (s⁻¹ • y.fst, (0 : E₂)), toLp 2 ((0 : E₁), t⁻¹ • y.snd), 0])
      (by intro i _; fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_three])
      (by intro i _; fin_cases i <;> simp <;> assumption)
    have : y = ∑ i, (![s, t, 1 - s - t] : Fin 3 → ℝ) i •
        (![toLp 2 (s⁻¹ • y.fst, (0 : E₂)), toLp 2 ((0 : E₁), t⁻¹ • y.snd), 0] :
          Fin 3 → WithLp 2 (E₁ × E₂)) i := by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_zero, add_zero]
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
      · change y.fst = s • s⁻¹ • y.fst + t • (0 : E₁)
        rw [e₁]; simp
      · change y.snd = s • (0 : E₂) + t • t⁻¹ • y.snd
        rw [e₂]; simp
    rw [this]
    exact hsum

lemma isSymmBody_sum (h₁ : IsSymmBody K₁) (h₂ : IsSymmBody K₂) :
    IsSymmBody (sumBody K₁ K₂) := by
  rw [sumBody_eq h₁ h₂]
  exact (isSymmBody_prod h₁.polar h₂.polar).polar

/-- Where the first gauge dominates, the gradient of the gauge of the product is `(∇g₁, 0)`. -/
lemma gradient_prodBody_left (h₁ : IsSymmBody K₁) (h₂ : IsSymmBody K₂) {z : WithLp 2 (E₁ × E₂)}
    (hz : DifferentiableAt ℝ (gauge (prodBody K₁ K₂)) z) (hz₁ : DifferentiableAt ℝ (gauge K₁) z.fst)
    (hle : gauge K₂ z.snd ≤ gauge K₁ z.fst) :
    ∇ (gauge (prodBody K₁ K₂)) z = toLp 2 (∇ (gauge K₁) z.fst, (0 : E₂)) := by
  refine (isSymmBody_prod h₁ h₂).gradient_eq_of_active hz ?_ ?_
  · intro x hx
    rw [inner_prod]
    simpa using h₁.gradient_mem_polar z.fst x.fst hx.1
  · rw [inner_prod, gauge_prodBody h₁ h₂, max_eq_left hle, ← IsSymmBody.inner_gradient_self hz₁]
    simp

lemma gradient_prodBody_right (h₁ : IsSymmBody K₁) (h₂ : IsSymmBody K₂) {z : WithLp 2 (E₁ × E₂)}
    (hz : DifferentiableAt ℝ (gauge (prodBody K₁ K₂)) z) (hz₂ : DifferentiableAt ℝ (gauge K₂) z.snd)
    (hle : gauge K₁ z.fst ≤ gauge K₂ z.snd) :
    ∇ (gauge (prodBody K₁ K₂)) z = toLp 2 ((0 : E₁), ∇ (gauge K₂) z.snd) := by
  refine (isSymmBody_prod h₁ h₂).gradient_eq_of_active hz ?_ ?_
  · intro x hx
    rw [inner_prod]
    simpa using h₂.gradient_mem_polar z.snd x.snd hx.2
  · rw [inner_prod, gauge_prodBody h₁ h₂, max_eq_right hle, ← IsSymmBody.inner_gradient_self hz₂]
    simp

/-- The gradient of the gauge of `(K₁ × K₂)*` is the pair of the gradients. -/
lemma gradient_polar_prodBody (h₁ : IsSymmBody K₁) (h₂ : IsSymmBody K₂) {z : WithLp 2 (E₁ × E₂)}
    (hz : DifferentiableAt ℝ (gauge (polarBody (prodBody K₁ K₂))) z)
    (hz₁ : DifferentiableAt ℝ (gauge (polarBody K₁)) z.fst)
    (hz₂ : DifferentiableAt ℝ (gauge (polarBody K₂)) z.snd) :
    ∇ (gauge (polarBody (prodBody K₁ K₂))) z =
      toLp 2 (∇ (gauge (polarBody K₁)) z.fst, ∇ (gauge (polarBody K₂)) z.snd) := by
  refine (isSymmBody_prod h₁ h₂).polar.gradient_eq_of_active hz ?_ ?_
  · rw [(isSymmBody_prod h₁ h₂).polar_polar]
    have m₁ := h₁.polar.gradient_mem_polar z.fst
    have m₂ := h₂.polar.gradient_mem_polar z.snd
    rw [h₁.polar_polar] at m₁
    rw [h₂.polar_polar] at m₂
    exact ⟨m₁, m₂⟩
  · rw [inner_prod, gauge_polar_prodBody h₁ h₂, ← IsSymmBody.inner_gradient_self hz₁,
      ← IsSymmBody.inner_gradient_self hz₂]
    rfl

end JohnLp
