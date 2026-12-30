import AbcConjecture.NumberFields.AllDegrees.Words.Correspondence.Statement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Words.WittPointDictionary
open AbcFoundations AbcFoundations.WittJets AbcFoundations.WittJets.AutomorphicFormDictionary AbcFoundations.WittJets.WittPolynomials AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb)

theorem headOfCharacters : HeadOfCharacters := by
  intro ι _ _ dep p _ Ω κ X P D m hch ok hcut
  obtain ⟨π, e, χ, hd, hfat, hl⟩ := hch p dep
  obtain ⟨ϱ, ν, hν, htr⟩ := hl _ D m.a.T m.a.rep fun I β => m.cut hcut I β
  have hΔ : 0 < P.Δ := pos_of_mul_pos_right (by linarith [ok.big]) ok.ε_pos.le
  have hN0 : 0 < P.N := pos_of_mul_pos_right (by linarith [ok.Δ_eq]) ok.ε_pos.le
  have hN : P.N ≤ p := by linarith [ok.R_ge]
  obtain ⟨μ, hμ⟩ := ShiftOperators.exists_aeval (K := Kb p) ν fun β β' =>
    ShiftOperators.commute_of_mem m.a.rep (hν.nu_mem β) (hν.nu_mem β')
  obtain ⟨b, hb⟩ := ShiftOperators.exists_basis (π P.N) {a | generatorDegree₂ p 1 a < P.N} (hd.surj P.N hN)
    ((hd.ker P.N hN).trans (congrArg (MvPolynomial.restrictSupport _) (Set.ext fun a => (not_lt (b := P.N)).symm)))
  exact ⟨⟨π, e, ϱ, μ, hd, (funext hμ).symm ▸ hν, b, hb⟩, χ, hfat, htr⟩

end AbcNumberFields.DegreeFree.Words.WittPointDictionary
