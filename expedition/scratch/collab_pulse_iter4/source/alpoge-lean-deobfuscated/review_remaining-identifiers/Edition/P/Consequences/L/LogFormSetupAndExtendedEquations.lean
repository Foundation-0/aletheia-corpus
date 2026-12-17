/- Reading edition
Packages homogeneous equations, logarithmic forms and the group law over a number field together with a choice
of algebraic closure. Applying the coset or height bound to an enlarged system yields a uniform coset bound.
-/

module
public import P.Consequences.E.ExplicitLogCotangentHeightStatements
public import P.Consequences.P.ProjectivePointsAndInvariantFormEvaluation

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Height Module MvPolynomial ArithmeticCore.V.Vojta

namespace ExtendedEquationsStatement

def setupOfLogForms {F : Type} [Field F] [NumberField F] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) F}
    (hρ : Homogeneous2 ρ) (ω : importedLogForms ρ) (G : ω.importedGroupLaw) (hs : ω.Spanning2) (hc : ω.Closed2) (E : Type) [Field E]
    [Algebra F E] [IsAlgClosure F E] : ProductCompatibility where
  k := F
  r := r
  ι := ι
  ρ := ρ
  homogeneous := hρ
  ω := ω
  G := G
  spanning := hs
  closed := hc
  E := E

theorem extended_equations_condition {F : Type} [Field F] [NumberField F] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) F}
    (hρ : Homogeneous2 ρ) (ω : importedLogForms ρ) (G : ω.importedGroupLaw) (hs : ω.Spanning2) (hc : ω.Closed2) (E : Type) [Field E]
    [Algebra F E] [IsAlgClosure F E] (σ : ι' → MvPolynomial (Fin (r + 1)) F) :
    (setupOfLogForms hρ ω G hs hc E).CompatibleChartEquations (Sum.elim ρ σ) ω.c := by
  let S := setupOfLogForms hρ ω G hs hc E
  refine ⟨fun (a i : Fin S.ω.g) => if a = i then (1 : S.E) else 0, fun L _ _ _ _ o x ho hx hCond => ?_⟩
  have hOmegaProp : S.ω.InChart2 o x := ⟨ho, hx, fun i => hCond (Sum.inl i)⟩
  refine ⟨hOmegaProp, fun D => ⟨fun a => ?_, fun i b hb => ?_⟩⟩
  · symm
    refine (Fintype.sum_eq_single a fun b hb => ?_).trans ?_
    · have h : ¬ a = b := fun h => hb h.symm
      simp only [h, if_false, zero_smul]
    · simp only [if_true, one_smul]
      rfl
  · exact importedLogForms.value_eq_sum_chart_derivatives S.homogeneous hOmegaProp hb i (D.restrictScalars S.k)

end ExtendedEquationsStatement

open ExtendedEquationsStatement in
theorem extended_equations_result : ExtendedEquationsStatement := by
  intro G hG g F _ _ r ι ι' _ _ ρ hρ ω groundRelation hs hc σ hσ hcard hRhoDeg hSigmaDeg E _ _ _ z P hP hPOnSigma
  have hσ' : Homogeneous2 (Sum.elim ρ σ) := by
    rintro (i | i)
    exacts [hρ i, hσ i]
  have hCardLe : Fintype.card (ι ⊕ ι') + r + ω.g ≤ g := by
    rw [Fintype.card_sum]; omega
  have hd : ∀ i, (Sum.elim ρ σ i).totalDegree ≤ g := by
    rintro (i | i)
    exacts [hRhoDeg i, hSigmaDeg i]
  have hcd : ∀ a b l, (ω.c a b l).totalDegree ≤ g := fun a b l =>
    ((ω.homogeneous a b l).totalDegree_le).trans (by omega)
  have hon : P.On2 (Sum.elim ρ σ) := by
    rintro (i | i)
    exacts [P.2.1 i, hPOnSigma i]
  rcases hG (setupOfLogForms hρ ω groundRelation hs hc E) g ω.g (ι ⊕ ι') (Sum.elim ρ σ) ω.c hσ' (extended_equations_condition hρ ω groundRelation hs hc E σ) hCardLe
    hd hcd z P hP hon with ⟨H, hH, hVanish68⟩ | h
  · exact Or.inl ⟨H, hH, fun b hb i => hVanish68 b hb (Sum.inr i)⟩
  · refine Or.inr (h.trans (le_of_eq ?_))
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, growthValue, add_assoc]
    rfl

end ArithmeticResults.LogCotangent2
