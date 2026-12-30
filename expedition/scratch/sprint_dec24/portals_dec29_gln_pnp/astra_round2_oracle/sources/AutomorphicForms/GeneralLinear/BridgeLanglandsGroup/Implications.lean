import AutomorphicForms.GeneralLinear.BridgeTransfers.WeakTransfers
import AutomorphicForms.GeneralLinear.BridgeLanglandsGroup.Equivalence

namespace GeneralLinearForms.CompletedLFunctionComparison
open GeneralLinearForms.RamanujanBridge GeneralLinearForms.QuarticTwistFamilies

theorem claim_of_langlands_group (h : LocalLanglandsTheory.LanglandsGroup) : Claim := h.elim (toClaim AdelicTransferComparison.cusps)
theorem langlands_group_of_claim (h : Claim) : LocalLanglandsTheory.LanglandsGroup := ofClaim AdelicTransferComparison.cusps h
theorem match_and_isLanglands_iff (D : LocalLanglandsTheory.Datum) : Match (.refl _) dictionary_refl.toDic D (words D) ∧ ((words D).IsLanglands ↔ D.IsLanglands) := ⟨toWords_match _ _ D, words_iff AdelicTransferComparison.cusps D⟩
theorem of_claim_at {C Ω Z : Type} [CommRing C] [CommRing Ω] [TopologicalSpace C] [Fn C] [Sp C] [Group Z] [TopologicalSpace Z] {y : Fin 2 → C}
    (hC : IsComplexWithPiAndGamma y) (hΩ : IsQbar Ω) (N : Datum C Ω Z) : ∃ (Ψ : C ≃+* ℂ) (Θ : Ω ≃+* LocalLanglandsTheory.Qb) (k : Dic' Ψ),
      Match Θ k.toDic (ofWords Θ k.toDic N) N ∧ (N.IsLanglands ↔ (ofWords Θ k.toDic N).IsLanglands) := ofWords_iff AdelicTransferComparison.cusps hC hΩ N

end GeneralLinearForms.CompletedLFunctionComparison
