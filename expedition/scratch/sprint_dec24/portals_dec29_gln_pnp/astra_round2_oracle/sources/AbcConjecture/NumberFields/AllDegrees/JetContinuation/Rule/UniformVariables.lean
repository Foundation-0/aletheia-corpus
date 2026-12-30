import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcNumberFields.DegreeFree AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets
open AbcFoundations.JetTheory (AA FinitaryGLZModPow eA)

theorem carrierSpec : CarrierSpec := by
  intro p _ _ m A _ _ Z hZ
  have names : JetTheory.Unif fun ω k =>
      fm (Function.Embedding.refl ℕ) (eA (nameOf A k) : AA p m) ω :=
    JetTheory.FrameCones.unif_frm (Function.Embedding.refl ℕ) (1 : FinitaryGLZModPow p m) (nameOf A)
  obtain ⟨g, hg⟩ := JetTheory.conj' names.1 hZ.1 (JetTheory.FiniteVariables.sameLaw_of_unif names hZ)
  have ex : ∃ g : GG, ∀ k, variableMap₂ g (fm (Function.Embedding.refl ℕ) (eA (nameOf A k) : AA p m)) = Z k :=
    ⟨g, fun k => funext fun ω => congrFun (congrFun hg ω) k⟩
  intro k
  unfold carrier
  simp only [ex, ↓reduceDIte]
  exact ex.choose_spec k

end AbcNumberFields.DegreeFree.Continued
