import AbcConjecture.NumberFields.Elimination.Statement

open MvPolynomial Finsupp AbcFoundations.WittJets.WittPolynomials
noncomputable section
namespace AbcNumberFields.Elimination

theorem certOfClassOf : ClassCertificateOfElimination := by
  intro hE s m l hs hC p _ K _ _ _ r hr hp
  obtain ⟨P, hP0, hP⟩ := hC p K r hr
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := exists_isobaric_mem_polynomialClass hP hP0
  have hγN : γ ≤ ((2 * ((8 * (m + 1) ^ 2 : ℕ) * (l + s)) : ℕ) : ℝ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := mem_dLe.1 (polynomialClass_le_weightedDegreeLE h1) a ha
    rw [mem_dEq.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  have hN : 1 ≤ 2 * ((8 * (m + 1) ^ 2 : ℕ) * (l + s)) := by
    have : 0 < 8 * (m + 1) ^ 2 := by positivity
    have : 1 ≤ l + s := by omega
    nlinarith
  obtain ⟨h, δ, hh0, hh, hδ, hI⟩ := hE p K 2 m _ P₁ γ hN hp h0 hγ hγN
  refine ⟨h, δ, hh0, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (mem_span_cofactor_degree_le_of_mem_DI hγ (bar_mem_dEq (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hI, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have := D_mem_polynomialClass_succ h1 (I := I) (by
    push_cast at hI ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)
  simpa using this

end AbcNumberFields.Elimination
