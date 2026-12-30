module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.AuxiliaryPolynomial
public import AbcConjecture.Foundations.WittJets.WittPolynomials.Elimination

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials
open MvPolynomial

theorem exists_form_bar_mem_polyClassMulDegLe : ∃ s₀ : ℕ, ∀ l : ℕ, ∃ m κ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K]
    [CharP K p] (r : ℕ), r < p → κ < p → ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      bar p _ K h ∈ PolyClassMulDegLe p K m r l (8 * (m + 1) ^ 2 : ℕ) s₀ δ := by
  obtain ⟨s₀, hs⟩ := exists_aux
  refine ⟨s₀ + 1, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hs l
  obtain ⟨κ, hκ⟩ := exists_elim (2 * m) (2 * (8 * (m + 1) ^ 2 * (l + s₀)))
  refine ⟨m, κ, fun p _ K _ _ _ r hr hp => ?_⟩
  obtain ⟨P, hP0, hP⟩ := hm p K r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := exists_isobaric_mem_polynomialClass hP hP0
  have hγN : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s₀)) : ℕ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := mem_dLe.1 (polynomialClass_le_weightedDegreeLE h1) a ha
    rw [mem_dEq.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  obtain ⟨h, δ, hh0, hh, hδ, hI⟩ := hκ p hp K (Fin 2) (constDepth 2 (m + 1)) P₁ γ (fun _ => Nat.succ_pos m)
    (by simp) h0 hγ hγN
  refine ⟨h, δ, hh0, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (mem_span_cofactor_degree_le_of_mem_DI hγ (bar_mem_dEq (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hI, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have := D_mem_polynomialClass_succ h1 (I := I) (by
    push_cast at hI ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)
  simpa using this

end AbcFoundations.WittJets.WittPolynomials
