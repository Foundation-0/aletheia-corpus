/- Reading edition
Defines pointwise, formal-series, valuation, and theta-coordinate Frobenius congruences
alongside bi-invariant coset bounds and p-adic approximation predicates, then states the
implication steps assembling local Frobenius lifts and level-three Frobenius
correspondences.
-/

import P.PureShimura.E.EtaleChartUpwardAndMainAssemblies
import P.PureShimura.G.GradedPowerSeriesFamilyData

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SquareMatrix3
open Matrix PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius PureShimura2.Lattice3
open normProduct (Place2 IsBoundedIsogeny Eqv IsAdaptedSelfCentralizingSubspace queryKey translateWitt LocalAlgebraicChart UniformResiduesBelowDepth inSomeLocalChart)

section
variable {T : AuxiliaryBounds} (m : T.termModel) (V : ValuationSubring ℂ) (q : ℕ)
def PrimeFiltrationFamily (β : T.G) (w : ValuationSubring T.Ω) : Prop :=
  m.IsAdaptedValuation2 V w ∧ ∃ u, ∀ i, w.valuation (u * T.ι (T.ρ β⁻¹ (m.z i)) - T.ι (m.z i) ^ q) < 1
def IsAdmissibleData2 (y y' : T.X) : Prop := m.CoordinateFamily V y ∧ ∃ u, ∀ i, V.valuation (u * T.ev y' (m.z i) - T.ev y (m.z i) ^ q) < 1
def IsTrivialOn (Φ : IsIntegralAutomorph T) (τ : ExponentVector T) : Prop := ∀ i, rescaleRange V (τ (Φ (m.z i))) ∧ ∀ j, Condition V (τ (Φ (m.z i) * m.z j ^ q - Φ (m.z j) * m.z i ^ q))
def IsoData {G : Type} [Group G] (Γ : Subgroup G) (𝓗 : Set G) (N : ℕ) : Prop := (∀ β ∈ 𝓗, ∀ γ ∈ Γ, γ * β ∈ 𝓗 ∧ β * γ ∈ 𝓗) ∧
  ∃ S : Finset G, S.card < N ∧ ∀ β ∈ 𝓗, ∃ t ∈ S, t⁻¹ * β ∈ Γ
def IsReduced2 (Y : Set T.X) : Prop := ∀ j, ∀ a : m.A V ⊤, T.extendedDegree j a.1 → (∀ y ∈ Y, V.valuation (T.ev y a.1) < 1) → a ∈ m.toFamily2 V ⊤
def AgreesOnAlgebraic (A : Subgroup T.G) (γ : T.G) (w w' : ValuationSubring T.Ω) : Prop :=
  ∀ f ∈ T.fixedPoints A, (T.ι f ∈ w ↔ T.ι (T.ρ γ f) ∈ w') ∧ (w.valuation (T.ι f) < 1 ↔ w'.valuation (T.ι (T.ρ γ f)) < 1)
def isNondegenerate (p : ℕ) (A : Subgroup T.G) (w : ValuationSubring T.Ω) : Prop :=
  ∀ f ∈ T.fixedPoints A, ∀ N : ℕ, ∃ a ∈ HasCompatibleGaloisLift T ⊤ (.range m.z), w.valuation (T.ι f - a) ≤ w.valuation p ^ N
end
def ValuationFrobLiftFromPoints : Prop := ForAllGaloisExtensions fun T m V p => ∀ (E : Finset T.G) Y, IsReduced2 m V Y → (∀ y ∈ Y, m.CoordinateFamily V y ∧ ∀ β ∈ E, IsAdmissibleData2 m V p y (β • y)) →
  ∃ w, m.IsAdaptedValuation2 V w ∧ (∀ β ∈ E, PrimeFiltrationFamily m V p β w) ∧ ∀ f ∈ m.B V ⊥, (∀ y ∈ Y, V.valuation (T.ev y f) = 1) → w.valuation (T.ι f) = 1
def UnramifiedOfDegreeLtTwoResDeg : Prop := ∀ (Ω : Type) [Field Ω] (K L : Subfield Ω) w π N (f : ℕ) (x : Fin f → Ω), HasSpanningSetOfCard K L N → isUniformizerFor K w π → IsNondegenerate2 K L w x →
  N < 2 * f → ∀ y ∈ L, (w.valuation y < 1 → w.valuation y ≤ w.valuation π)
def boundedFullFrameExists : Prop := ForAllGaloisExtensions fun T m V p => ∀ w, m.IsAdaptedValuation2 V w → ∃ (j : ℕ) (x : Fin (p ^ T.n) → m.A V ⊤), (∀ i, T.extendedDegree j (x i).1) ∧
  ∀ c : _ → MvPolynomial m.κ (T.constantLift V ⊤), ∀ d, (∀ i, (c i).IsHomogeneous d) →
    w.valuation (T.ι (∑ i, MvPolynomial.aeval (fun l => m.z l ^ p) (c i) * (x i).1)) < 1 →
      ∀ i, w.valuation (T.ι (MvPolynomial.aeval (fun l => m.z l ^ p) (c i))) < 1
def UniformizationStatement2 : Prop := ForAllGaloisExtensions fun T m V p => ∀ 𝓗, IsoData m.Γ 𝓗 (2 * p ^ T.n) → ∀ β ∈ 𝓗, ∀ w, PrimeFiltrationFamily m V p β w → isNondegenerate m p (m.Γ ⊓ powAct β m.Γ) w ∧
  ∀ β' ∈ 𝓗, (PrimeFiltrationFamily m V p β' w → β' * β⁻¹ ∈ m.Γ) ∧ ∀ w', PrimeFiltrationFamily m V p β' w' →
    ∃ γ ∈ m.Γ, β' * γ * β⁻¹ ∈ m.Γ ∧ AgreesOnAlgebraic (m.Γ ⊓ powAct β m.Γ) γ w w'
def UniformizationReduction2 : Prop := GoodReductionBound2 → totalVGram → PrimeToPTorsionGeneration → uniformGeneralTypeBound → ResidueDegreeBound2 → UnramifiedOfDegreeLtTwoResDeg → boundedFullFrameExists → LinearLeafMapIntoTarget → stabilizer_fixed_algebraic_over_generators → UniformizationStatement2
def FrobLiftFormalOperatorExists : Prop := ForAllGaloisExtensions fun T m V p => ∀ β w, PrimeFiltrationFamily m V p β w → isNondegenerate m p (m.Γ ⊓ powAct β m.Γ) w → ∃ s Φ j, ∃ e ∈ m.B V (m.Γ ⊓ powAct β m.Γ),
  s.1 ∈ AlgNumbers ∧ encodedChartWitness s β Φ ∧ T.extendedDegree j e ∧ w.valuation (T.ι e) = 1 ∧ (∀ i, e * Φ (m.z i) ∈ m.B V ⊥) ∧
    ∀ y I τ, IsGoodPoint4 m V y I τ → V.valuation (T.ev y e) = 1 → On2 m V w (m.Γ ⊓ powAct β m.Γ) y ∧ m.CoordinateFamily V (s • β • y) ∧ IsTrivialOn m V p Φ τ
def DeriveFrobLiftFormalOperator : Prop := GoodReductionBound2 → totalVGram → LocalLogApproximationAndSeparation → GoodPointStatement → LinearLeafMapIntoTarget → integral_closure_graded_description → FrobLiftFormalOperatorExists
def OpenLocusUniquePointFrobLift : Prop := ForAllGaloisExtensions fun T m V p => ∀ 𝓗, IsoData m.Γ 𝓗 (2 * p ^ T.n) → ∀ β ∈ 𝓗, ∀ w j, ∀ e ∈ m.B V (m.Γ ⊓ powAct β m.Γ), PrimeFiltrationFamily m V p β w →
  T.extendedDegree j e → w.valuation (T.ι e) = 1 → ∃ j', ∃ h : m.A V ⊤, T.extendedDegree j' h.1 ∧ h ∉ m.toFamily2 V ⊤ ∧ ∀ y, m.CoordinateFamily V y →
    V.valuation (T.ev y h.1) = 1 → ∃ γ ∈ m.Γ, V.valuation (T.ev (γ • y) e) = 1 ∧ IsAdmissibleData2 m V p y ((β * γ) • y) ∧
      ∀ β' ∈ 𝓗, IsAdmissibleData2 m V p y (β' • y) → β' * (β * γ)⁻¹ ∈ m.Γ
def DeriveOpenLocusUniquePointFrob : Prop := integral_closure_graded_description → boundedRationalInteriorBall → ValuationFrobLiftFromPoints → UniformizationStatement2 → FrobLiftFormalOperatorExists → OpenLocusUniquePointFrobLift
def FrobLiftDescentAlongIsogeny : Prop := ForAllGaloisExtensions fun T m V p => ∀ η η' β δ s Φ s' Φ' x I τ I' τ' σ Ψ A, β * η = η' * δ → PrimeFieldClosure2 m V (.zpowers η) →
  PrimeFieldClosure2 m V (.zpowers η') → encodedChartWitness s δ Φ → s • δ • x = x → IsGoodPoint4 m V x I τ → m.CoordinatesIn AlgNumbers x → BoundedGraphInput V p σ → IsCompatibleTwist m σ Ψ A x → A ∈ T.Op →
  A ≤ m.Γ ⊓ powAct η m.Γ → (∀ i, Ψ (T.ρ η⁻¹ (m.z i)) = T.ρ η'⁻¹ (m.z i)) → IsAdmissibleData2 m V p (η • x) (η' • x) ∧ (encodedChartWitness s' β Φ' →
    IsGoodPoint4 m V (η • x) I' τ' → m.CoordinateFamily V (s' • β • η • x) → IsTrivialOn m V p Φ' τ' → EtaleCoordinates3 m V Φ' ⊥ (η • x) → IsTrivialOn m V p Φ τ ∧ EtaleCoordinates3 m V Φ ⊥ x)
def DeriveFrobLiftDescent : Prop := GoodReductionBound2 → DensePeriodSubspaceIsTop → GoodPointStatement → expansion_coeff_algebraic_and_equivariant → integral_closure_graded_description → FrobLiftDescentAlongIsogeny
def SpreadFormalFrobLiftFromPoint : Prop := ForAllGaloisExtensions fun T m V p => ∀ s g Φ x I τ w, encodedChartWitness s g Φ → IsGoodPoint4 m V x I τ → m.CoordinateFamily V (s • g • x) → IsTrivialOn m V p Φ τ → LaurentPoly m V τ w →
  PrimeFiltrationFamily m V p g w ∧ (hBound6 m V p s g Φ x I τ → EtaleCoordinates3 m V Φ ⊥ x → isNondegenerate m p (m.Γ ⊓ powAct g m.Γ) w → ∃ j, ∃ h ∈ m.A V ⊤, T.extendedDegree j h ∧
    V.valuation (T.ev x h) = 1 ∧ ∀ y, V.valuation (T.ev y h) = 1 → On2 m V w (m.Γ ⊓ powAct g m.Γ) y →
      m.CoordinateFamily V (s • g • y) ∧ EtaleCoordinates3 m V Φ (m.Γ ⊓ powAct g m.Γ) y)
def DeriveSpreadFormalFrobLift : Prop := GoodReductionBound2 → totalVGram → GoodPointStatement → stabilizer_fixed_algebraic_over_generators → expansion_coeff_algebraic_and_equivariant → integral_of_bounded_denominator_powers → integral_closure_graded_description → SpreadFormalFrobLiftFromPoint

def coprimeIntertwinedIsogenySet (D : Datum2) (p M : ℕ) (δ : SquareMatrix D.n ℚ) : Set (SquareMatrix D.n ℚ) :=
  {β | IsBoundedIsogeny D D p β ∧ Eqv p M β 1 ∧ ∃ d η η', d.Coprime p ∧ IsBoundedIsogeny D D d η ∧ IsBoundedIsogeny D D d η' ∧ β * η = η' * δ}
def HeckeCosetCountBound : Prop := ∀ D c 𝔱 M, IsAdaptedSelfCentralizingSubspace D c 𝔱 → 0 < M → 3 ∣ M → FunctionalTranscendence fun p v => ∀ δ, IsPrimrecBoundedIndex v c 𝔱 δ → δ ∈ coprimeIntertwinedIsogenySet D p M δ ∧
  ∃ S : Finset (SquareMatrix D.n ℚ), S.card < 2 * p ^ complexDimension2 D.L D.y₀ ∧ ∀ β ∈ coprimeIntertwinedIsogenySet D p M δ, ∃ t ∈ S, t ∈ coprimeIntertwinedIsogenySet D p M δ ∧ ∃ γ ∈ D.level2 M, β = t * queryKey γ.1
def ExistsComplexFrobLift : Prop := ∀ (p : ℕ) (V : ValuationSubring ℂ), p.Prime → V.valuation p < 1 → ∃ σ, BoundedGraphInput V p σ
def ActionPreservesClass : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData), HasBoundedProjectiveCoords fun _ v => ∀ d α y, IsBoundedIsogeny D D d α → inSomeLocalChart v C y → inSomeLocalChart v C (translateWitt α y)
variable {p : ℕ} (v : Place2 p) {D : Datum2} (C : D.ThetaFamilyData) {T : AuxiliaryBounds} (o : TorsionExponents T D) (m : T.termModel)
def IsThetaFrobCongruent (y y' : Vec2 D.n ℝ) : Prop := ∃ i, LocalAlgebraicChart v C i y ∧ LocalAlgebraicChart v C i y' ∧
  ∀ j, v.V.valuation (C.θ 3 y' j / C.θ 3 y' i - (C.θ 3 y j / C.θ 3 y i) ^ p) < 1
structure FrobeniusCompatibility3 (δ : T.G) : Prop where
  one : ∃ (k : ℕ) (h : MvPolynomial (Fin (C.r 3)) v.V), h.IsHomogeneous k ∧ (∃ y, UniformResiduesBelowDepth v C h y) ∧ ∀ y, UniformResiduesBelowDepth v C h y → ∃ γ ∈ D.level2 3,
    IsThetaFrobCongruent v C y (translateWitt (o.mat δ * queryKey γ.1) y) ∧ ∀ β ∈ coprimeIntertwinedIsogenySet D p 3 (o.mat δ), IsThetaFrobCongruent v C y (translateWitt β y) → ∃ γ' ∈ D.level2 3, β = queryKey γ'.1 * (o.mat δ * queryKey γ.1)
  diagonal_equalizer_stable : normProduct.Stab v C 1 {β | ∃ γ ∈ D.level2 3, ∃ γ' ∈ D.level2 3, β = queryKey γ'.1 * (o.mat δ * queryKey γ.1)}
  frobenius_orbit_lift_of_inputs : ∀ s Φ y I τ, encodedChartWitness s δ Φ → IsGoodPoint4 m v.V y I τ → (∃ u : productCoeff T ℂ, ∃ t : ℂˣ, IsUnit u ∧ m.CoordinateFamily v.V (t • δ • y) ∧
    ∀ i, Condition v.V (u * τ (Φ (m.z i)) - τ (m.z i) ^ p)) → normProduct.Frame2 v C (o.mat δ) (o.pr y)
def ModThreeReduction : Prop := ForAllPeriodSetups fun _ C c 𝔱 M _ o m => M = 3 → FunctionalTranscendence fun _ v => ∀ δ, IsPrimrecBoundedIndex v c 𝔱 (o.mat δ) → FrobeniusCompatibility3 v C o m δ
def DeriveLocalFrobLiftFromOrbit : Prop := LinearGroup.FrobeniusNorm → GaloisTransportOfHomomorphisms → GoodReductionBound2 → GoodPointStatement → exists_adapted_valuation_of_chart → integral_closure_graded_description → ValuationFrobLiftFromPoints → UniformizationStatement2 → FrobLiftFormalOperatorExists → OpenLocusUniquePointFrobLift → FrobLiftDescentAlongIsogeny → SpreadFormalFrobLiftFromPoint → HeckeCosetCountBound → ExistsComplexFrobLift → ActionPreservesClass → FrobLiftConjugatesGenerators → ModelChartReductionBridge → UnramifiedAndSplitPrimeBound →
  SpecialPointGaloisTriviality → BoundedWeightEigenbasis → CongruenceSubgroupLevelData → GaloisActionLevelCongruence → CoprimeSimilitudeZpowersSpec → LocalFrobLiftFromOrbit
def DeriveLevelThreeFrobCorresp : Prop := LinearGroup.FrobeniusNorm → LinearGroup.CorrespondenceCommutesWithCentralizer → GaloisTransportOfHomomorphisms → StabilizerFixesCentralizerModLevel → GoodReductionBound2 → totalVGram → DensePeriodSubspaceIsTop → GoodPointStatement → existsUnitJacobianMinor → exists_adapted_valuation_of_chart → integral_expansion_and_rigid_ring_maps → integral_closure_graded_description → LinearLeafMapIntoTarget → lift_preserves_integral_frob_congruence → UniformizationStatement2 → OpenLocusUniquePointFrobLift → SpreadFormalFrobLiftFromPoint → HeckeCosetCountBound →
  LocalFrobLiftFromOrbit → ModelChartReductionBridge → UnramifiedAndSplitPrimeBound → SpecialPointGaloisTriviality → BoundedWeightEigenbasis → CongruenceSubgroupLevelData → GaloisActionLevelCongruence → GeneralFrobAndReductionSpec → GeneralPrimePowerOrbit → LevelSubgroupEtaleReduction → ModThreeReduction

end PureShimura2.SquareMatrix3
