import LYZFacets
set_option warningAsError true
noncomputable section
open scoped RealInnerProductSpace
namespace YangJohn.FacetDistinct
open LYZGeometry LYZSymmetry YangJohn.Actual YangJohn.WitnessFacets

theorem unitDir_eq_coord {v w : LYZGeometry.A} (hv : 0 < sqNorm v)
    (hvw : sqNorm v = sqNorm w) (h : unitDirection v = unitDirection w) : v=w := by
  funext i
  have hi := congrFun h i
  change v i / Real.sqrt (sqNorm v) = w i / Real.sqrt (sqNorm w) at hi
  rw [← hvw] at hi
  exact (div_left_inj₀ (Real.sqrt_pos.mpr hv).ne').mp hi

theorem pd_injective : Function.Injective pd := by
  intro f g h
  apply Subtype.ext
  apply unitDir_eq_coord (by rw [(normal_supports f.2).2]; norm_num)
    ((normal_supports f.2).2.trans (normal_supports g.2).2.symm)
  exact congrArg coords h

theorem dd_injective : Function.Injective dd := by
  intro f g h
  apply Subtype.ext
  apply unitDir_eq_coord (by rw [balanced_sq f.2]; norm_num)
    ((balanced_sq f.2).trans (balanced_sq g.2).symm)
  exact congrArg coords h

theorem true_normal_extreme {v : LYZGeometry.A} (hv : v∈NormalSet) :
    ∃ x∈K, dot x v=1 ∧ ∀ w∈NormalSet, w≠v → dot x w<1 := by
  have posf (i:I) : ∀ w∈NormalSet, w≠u i → dot (facetCenter i) w<1 := by
    rintro w ⟨j,rfl|rfl⟩ hn
    · have hji : j≠i := by intro h; subst j; exact hn rfl
      rw [dot_u (facetCenter_mem i).1]
      exact (facetCenter_relativeInterior i j hji).2
    · rw [dot_neg_right,dot_u (facetCenter_mem i).1]
      by_cases h:j=i
      · subst j; norm_num [facetCenter,u]
      · linarith [(facetCenter_relativeInterior i j h).1]
  obtain ⟨i,rfl|rfl⟩ := hv
  · refine ⟨facetCenter i,facetCenter_mem i,?_,posf i⟩
    rw [dot_u (facetCenter_mem i).1]; norm_num [facetCenter,u]
  · refine ⟨-(facetCenter i),neg_K (facetCenter_mem i),?_,?_⟩
    · rw [show dot (-(facetCenter i)) (-(u i))=dot (facetCenter i) (u i) by simp [dot]]
      rw [dot_u (facetCenter_mem i).1]; norm_num [facetCenter,u]
    · intro w hw hn
      have hw' : -w∈NormalSet := by
        obtain ⟨j,rfl|rfl⟩ := hw
        · exact ⟨j,Or.inr rfl⟩
        · exact ⟨j,Or.inl (neg_neg _)⟩
      have hne : -w≠u i := by intro hh; apply hn; rw [←hh,neg_neg]
      have hh := posf i (-w) hw' hne
      simpa [dot] using hh

#print axioms pd_injective
#print axioms dd_injective
#print axioms true_normal_extreme
end YangJohn.FacetDistinct

