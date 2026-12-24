/- Reading edition
Reduces existence of a derivation basis dual to algebraically independent functions to the
rank of differentials and auxiliary derivation statements.
-/

module
public import P.Arithmetic.P.PairToAtlasTransferStatements
public import P.Arithmetic.D.DualDerivationBasisFromIndependence
public import P.Arithmetic.F.FiniteRelationSizeOverTranscendenceBasis

@[expose] public section
namespace ArithmeticCore.Complete2

theorem dual_derivation_basis_reduction : DualDerivationBasisReduction := by
  intro hK hBasisExists hDual k _ _ V τ hτ
  obtain ⟨b⟩ := hBasisExists k V.K V.dim (hK k V)
  obtain ⟨hT, dualDeriv, hShiftSpec⟩ := DualDerivationBasisReduction.transcendenceBasis_and_exists_dual_basis b hDual τ hτ
  exact ⟨fun f => DualDerivationBasisReduction.exists_algOfSize_of_transcendenceBasis hT f, dualDeriv, hShiftSpec⟩

end ArithmeticCore.Complete2
