/- Reading edition
Combines nonroot estimates and root multiplicity cases to obtain local sparsity or an
exceptional polynomial form near each positive irrational direction.
-/

module
public import P.Arithmetic.S.SectorPackingReductionFramework

@[expose] public section

namespace ArithmeticCore.Deduction2.sourceSectorPacking
open MvPolynomial ArithmeticCore.Deduction2.BinaryValues2

private lemma top_degree_is_max_weight (f : BinaryPolynomial2) (hf : f ≠ 0) : IsMaxWeight f 1 f.totalDegree := by
  have hw : ∀ m : Fin 2 →₀ ℕ, wt 1 m = ((m.sum fun _ e => e : ℕ) : ℚ) := by
    intro m
    simp [wt, Finsupp.sum_fintype, Fin.sum_univ_two]
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [hw]
    exact_mod_cast le_totalDegree hm
  · obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup f.support (support_nonempty.mpr hf)
      fun s => s.sum fun _ e => e
    exact ⟨m, hm, by rw [hw, totalDegree, he]⟩

theorem irrational_direction_dichotomy : IrrationalDirectionReduction := by
  intro hInitialAssumption hRoot hRepr hOdd hFormAlternative hEven f a hFCondition ha hirr
  have hf : f ≠ 0 := by
    rintro rfl
    simp at hFCondition
  have htop := top_degree_is_max_weight f hf
  rcases Nat.eq_zero_or_pos (edgeRootMultiplicity f 1 f.totalDegree a) with h0 | hpos
  · exact Or.inl (hInitialAssumption f a hFCondition ha h0)
  have hnr : ¬ ((1 : ℚ).num = 1 ∧ ∃ r : ℚ, a ^ (1 : ℚ).den = r) := by
    rintro ⟨-, r, hr⟩
    exact hirr ⟨r, by simpa using hr.symm⟩
  rcases hRoot f 1 f.totalDegree a htop one_pos le_rfl ha hpos hnr with
    h | ⟨h, -⟩ | ⟨-, hμ, hCond25⟩ | ⟨-, hμ, hk, hCond25⟩ | ⟨hμ, -⟩
  · exact Or.inl (hRepr f 1 f.totalDegree a htop one_pos le_rfl ha hpos h)
  · norm_num at h
  · set k := edgeRootMultiplicity f 1 f.totalDegree a with hkDef2
    rw [hμ] at htop hkDef2
    exact Or.inl (hOdd f k a htop ha hirr hCond25 hpos hkDef2.symm)
  · set k := edgeRootMultiplicity f 1 f.totalDegree a with hkDef2
    rw [hμ] at htop hkDef2
    rcases hFormAlternative f k a htop hCond25 hk hkDef2.symm with hFirstAlternative | ⟨b, hb⟩
    · exact Or.inr hFirstAlternative
    · exact Or.inl (hEven f k a b hirr hCond25 hk hb)
  · have : (f.totalDegree : ℚ) = 2 := hμ
    have : f.totalDegree = 2 := by exact_mod_cast this
    omega

end ArithmeticCore.Deduction2.sourceSectorPacking
