/- Reading edition
Combines frame selection, tangent translation, extraction and transfer of vanishing
relations, and parameter estimates to establish the per-degree transfer statement.
-/

module
public import P.Vojta.T.TangentFrameRelationTransferStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open Fintype (card)

theorem assemble_transfer_per_degree (frame : GermDerivationEvaluation) (types : FiniteTypeTangentTranslationBound) (hProjective3 : ImplicitSystemReduction)
    (hEtale3 : ResidueRelationStatement) (push : SpecializedRelationTransfer2) (hParamBounds : RelationTransferParameterBounds) : TransferPerDegreeGate := by
  intro projective_input hInput11 hBase16 base_supplement_chain_rule dependent 𝒢 a X L J ι κ β _ _ _ _ f v u ha hU
    hBetaSpec13 hbasis hVanish2 hind hTrace4
  obtain ⟨hs, hLimitEq, hLBound, hX, m, hPhiAux, hNotSmall⟩ := hU
  obtain ⟨h1, h2, h3, h4, h5⟩ := hParamBounds a L m X J ha hLimitEq hX hPhiAux
  have hJNonneg : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _)
    (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X)))) hPhiAux
  have ready : 𝒢.Admissible4 a X L 2 :=
    ((((hBase16 ℚ 𝒢 a X L).2.2.2.2.2.2 (endpointCutWeight a 9 * L) J ⟨hs, hLimitEq, hLBound, hX, m, hPhiAux, hNotSmall⟩).2
      a L (endpointCutWeight a 9 * L) hs hLimitEq hLBound).2.1 2) (by omega)
  obtain ⟨I, P, hI, hPSpec, hPAux, hP⟩ :=
    frame hBase16 base_supplement_chain_rule dependent 𝒢 a X L ι κ β f v u ready hBetaSpec13.1 hbasis hVanish2 hind
  have hβ : card β ≤ a := le_trans (Fintype.card_le_of_injective I hI) hBetaSpec13.1.1
  obtain ⟨H, hHSpec, hHAux, hHBound⟩ := hProjective3 projective_input hInput11 types a X (L + endpointCutWeight a 2)
    (2 * (m + 1) * size (One.towerExponent (2 * a + 1) a (L + endpointCutWeight a 2) + endpointCutWeight a 1)) J ι β
    (𝒢.z.val ∘ f) (𝒢.derivationEvalMatrix u f) I P ha h3 hBetaSpec13.1.1 hX hJNonneg (fun l => (hBetaSpec13.1.2 l).2)
    hBetaSpec13.2 hI hPSpec hP h4 hTrace4
  obtain ⟨p, hp0, hpDeg, hpPush⟩ := push hBase16 hEtale3 𝒢 a X L
    (One.towerExponent (2 * a + 1) a (L + endpointCutWeight a 2)) (endpointCutWeight a 9 * L) m J β (f ∘ I) H hs hβ hLimitEq
    (by omega) h1 hX (fun b => (hBetaSpec13.1.2 (I b)).1) hPAux hHSpec hHAux hHBound h5
  exact hNotSmall p hp0 hpDeg hpPush

end ArithmeticCore.V.AtlasAssembly
