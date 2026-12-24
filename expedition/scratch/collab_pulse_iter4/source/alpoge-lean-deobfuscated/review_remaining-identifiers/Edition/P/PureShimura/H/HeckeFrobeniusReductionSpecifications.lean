/- Reading edition
Defines propositional specifications linking Hecke coset bounds, Frobenius congruences,
orbit relations at level three and frame transfer, and records how these hypotheses
combine into the main reduction statements.
-/

import P.PureShimura.F.FrobeniusLiftCorrespondenceSpecs

set_option autoImplicit false
noncomputable section
namespace PureShimura2.hwLe
open Matrix PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius PureShimura2.Lattice3
open SquareMatrix3 (IsAdmissibleData2 IsoData AgreesOnAlgebraic coprimeIntertwinedIsogenySet HeckeCosetCountBound ExistsComplexFrobLift ActionPreservesClass ModThreeReduction)
open normProduct (Place2 IsBoundedIsogeny Eqv IsAdaptedSelfCentralizingSubspace queryKey translateWitt)

def hNPos4 : Prop := ForAllGaloisExtensions fun T m V p => ∀ 𝓗 δ s Φ x I τ (Δ : Subgroup T.G), IsoData m.Γ 𝓗 (2 * p ^ T.n) → δ ∈ 𝓗 → encodedChartWitness s δ Φ → s • δ • x = x →
  IsGoodPoint4 m V x I τ → m.CoordinatesIn AlgNumbers x → Lower2 m V Δ x → (∀ η ∈ Δ, ∃ η', PrimeFieldClosure2 m V (.zpowers η) ∧ PrimeFieldClosure2 m V (.zpowers η') ∧ η' * δ * η⁻¹ ∈ 𝓗 ∧
    IsAdmissibleData2 m V p (η • x) (η' • x)) → hBound6 m V p s δ Φ x I τ ∧ ∀ w, LaurentPoly m V τ w → ∃ j, ∃ h ∈ m.A V ⊤, T.extendedDegree j h ∧ V.valuation (T.ev x h) = 1 ∧
      ∀ y, V.valuation (T.ev y h) = 1 → On2 m V w (m.Γ ⊓ powAct δ m.Γ) y → m.CoordinateFamily V (s • δ • y) ∧ EtaleCoordinates3 m V Φ (m.Γ ⊓ powAct δ m.Γ) y
def UniformBounds2 : Prop := ForAllGaloisExtensions fun T m V p => ∀ 𝓗 δ s Φ x I τ, IsoData m.Γ 𝓗 (2 * p ^ T.n) → δ ∈ 𝓗 → hBound6 m V p s δ Φ x I τ →
  ∃ (j : ℕ) (h : m.A V ⊤), T.extendedDegree j h.1 ∧ h ∉ m.toFamily2 V ⊤ ∧ ∀ y, m.CoordinateFamily V y → V.valuation (T.ev y h.1) = 1 →
    ∃ γ ∈ m.Γ, IsAdmissibleData2 m V p y ((δ * γ) • y) ∧ ∀ β ∈ 𝓗, IsAdmissibleData2 m V p y (β • y) → β * (δ * γ)⁻¹ ∈ m.Γ
section
variable {T : AuxiliaryBounds} (m : T.termModel) (V : ValuationSubring ℂ) (p : ℕ)
def IsFrobeniusRelated (δ : T.G) (x y : T.X) : Prop := ∀ σ Ψ A, BoundedGraphInput V p σ → IsCompatibleTwist m σ Ψ A x → logT m A → m.EtaleIdentityChart V A → ∃ γ ∈ m.Γ ⊓ powAct δ m.Γ, ∀ y',
  T.SingleStepContraction σ Ψ A (γ • y) y' → (∀ f ∈ m.B V A, V.valuation (σ (T.ev (γ • y) f) - T.ev (γ • y) f ^ p) < 1) →
    ∃ t : ℂˣ, m.sameValueAt V A (t • δ • γ • y) y'
end
def FrobeniusCongruenceOrbitLift : Prop := ForAllGaloisExtensions fun T m V p => ∀ 𝓗 δ s Φ x I τ s' Φ' y I' τ', IsoData m.Γ 𝓗 (2 * p ^ T.n) → δ ∈ 𝓗 → hBound6 m V p s δ Φ x I τ →
  encodedChartWitness s' δ Φ' → IsGoodPoint4 m V y I' τ' → (∃ u : productCoeff T ℂ, ∃ t : ℂˣ, IsUnit u ∧ m.CoordinateFamily V (t • δ • y) ∧
    ∀ i, Condition V (u * τ' (Φ' (m.z i)) - τ' (m.z i) ^ p)) → IsFrobeniusRelated m V p δ x y

def HeckeCosetBoundAssembly : Prop := N.BoundedFrobeniusPrime → ConditionalRationalTorsionBound → BoundedWeightEigenbasis → DiagonalTorsionMultiplicative → HeckeCosetCountBound
def ModelHeckeCosetBound : Prop := ForAllEmbeddedDomainCoordinates fun D _ M T o m => ∀ c 𝔱, IsAdaptedSelfCentralizingSubspace D c 𝔱 → FunctionalTranscendence fun p v => ∀ δ, IsPrimrecBoundedIndex v c 𝔱 (o.mat δ) →
  o.mat δ ∈ coprimeIntertwinedIsogenySet D p M (o.mat δ) ∧ IsoData m.Γ (o.mat ⁻¹' coprimeIntertwinedIsogenySet D p M (o.mat δ)) (2 * p ^ T.n)
def CanonicalHeightsToModelHecke : Prop := F.CanonicalHeights2 → HeckeCosetCountBound → ModelHeckeCosetBound
def AdaptedValuationEstimates : Prop := ForAllEmbeddedDomainCoordinates fun D C M _ o m => ∀ c 𝔱, IsAdaptedSelfCentralizingSubspace D c 𝔱 → SourceCodeIndex C c 𝔱 → FunctionalTranscendence fun p v => ∀ δ η x (d : ℕ), IsPrimrecBoundedIndex v c 𝔱 (o.mat δ) →
  o.pr x = c → m.CoordinatesIn AlgNumbers x → d.Coprime p → IsBoundedIsogeny D D d (o.mat η) → m.CoordinateFamily v.V (η • x) → ∃ η', IsBoundedIsogeny D D d (o.mat η') ∧
    o.mat (η' * δ * η⁻¹) ∈ coprimeIntertwinedIsogenySet D p M (o.mat δ) ∧ IsAdmissibleData2 m v.V p (η • x) (η' • x)
def ChartAnalyticityImplication : Prop := LinearGroup.FrobeniusNorm → GaloisTransportOfHomomorphisms → HeckeCosetCountBound → ExistsComplexFrobLift → UnramifiedAndSplitPrimeBound → SpecialPointGaloisTriviality → BoundedWeightEigenbasis → AdaptedValuationEstimates
def BoundedProjectorRealization : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) c 𝔱, IsAdaptedSelfCentralizingSubspace D c 𝔱 → FunctionalTranscendence fun _ v => ∀ δ, IsPrimrecBoundedIndex v c 𝔱 δ →
  normProduct.Stab v C 1 {β | ∃ γ ∈ D.level2 3, ∃ γ' ∈ D.level2 3, β = queryKey γ'.1 * (δ * queryKey γ.1)}
def ProjectorRealizationFromExt : Prop := F.CanonicalHeights2 → LinearGroup.FrobeniusNorm → GaloisTransportOfHomomorphisms → StabilizerFixesCentralizerModLevel → HeckeCosetCountBound → UnramifiedAndSplitPrimeBound → SpecialPointGaloisTriviality → BoundedWeightEigenbasis → DiagonalTorsionMultiplicative → BoundedProjectorRealization
def Level3OrbitRelationCriterion : Prop := ForAllEmbeddedDomainCoordinates fun _ C M _ o m => M = 3 → ∀ p (v : Place2 p) x x', p.Prime → m.CoordinateFamily v.V x →
  (IsAdmissibleData2 m v.V p x x' ↔ SquareMatrix3.IsThetaFrobCongruent v C (o.pr x) (o.pr x'))
def Level3FrobFrameTransfer : Prop := ForAllPeriodSetups fun _ C c 𝔱 M T o m => M = 3 → FunctionalTranscendence fun p v => ∀ δ x y i, IsPrimrecBoundedIndex v c 𝔱 (o.mat δ) → o.pr x = c →
  T.ev x (m.z i) = 1 → m.CoordinateFamily v.V y → IsFrobeniusRelated m v.V p δ x y → normProduct.Frame2 v C (o.mat δ) (o.pr y)
def Level3FrobFrameAssembly : Prop := F.CanonicalHeights2 → LinearGroup.FrobeniusNorm → LinearGroup.CorrespondenceCommutesWithCentralizer → ModelChartReductionBridge → UnramifiedAndSplitPrimeBound → SpecialPointGaloisTriviality → BoundedWeightEigenbasis → CongruenceSubgroupLevelData → GaloisActionLevelCongruence → GeneralFrobAndReductionSpec → LevelSubgroupEtaleReduction → Level3FrobFrameTransfer
def DeriveLocalFrobLiftFromOrbit : Prop := hNPos4 → ModelHeckeCosetBound → AdaptedValuationEstimates → ActionPreservesClass → ModelChartReductionBridge → CongruenceSubgroupLevelData → CoprimeSimilitudeZpowersSpec → LocalFrobLiftFromOrbit
def DeriveLevelThreeFrobCorresp : Prop := isBoundedMeasurable2.ModelTransitionBounds → GoodPointStatement → UniformBounds2 → FrobeniusCongruenceOrbitLift → ModelHeckeCosetBound → BoundedProjectorRealization → Level3OrbitRelationCriterion → Level3FrobFrameTransfer → LocalFrobLiftFromOrbit → ModelChartReductionBridge → UnramifiedAndSplitPrimeBound → BoundedWeightEigenbasis → CongruenceSubgroupLevelData → CoprimeSimilitudeZpowersSpec → GeneralFrobAndReductionSpec → GeneralPrimePowerOrbit → LevelSubgroupEtaleReduction → ModThreeReduction

end PureShimura2.hwLe
