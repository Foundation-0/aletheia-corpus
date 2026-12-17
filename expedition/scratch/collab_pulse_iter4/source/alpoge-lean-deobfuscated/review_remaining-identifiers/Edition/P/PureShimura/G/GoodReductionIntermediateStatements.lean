/- Reading edition
States the intermediate propositions of a good reduction argument, covering Frobenius
lifts, transfer of reduction under group translation, model projections, uniform residues
at special points, and the implications assembling them.
-/

import P.PureShimura.V.ValuedFieldChartsAndDerivationBounds
import P.PureShimura.T.TorusCoactionAndInvariantCoordinateRings
import P.Siegel.G.GaloisReductionDefinitions

set_option autoImplicit false
noncomputable section
namespace PureShimura2.isBoundedMeasurable2
open Matrix PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius PureShimura2.normProduct
open Siegel2.uniformHeightOrSubspace (IsInertiaOnAlgebraic)

def BoundedQuotientIntegralOver : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) a b (R : Set κ), P.IsPrime → b ∉ P →
  (∀ B : ℝ, ∃ C : ℝ, ∀ y ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval y b ≠ 0 → (∀ j ∈ R, ‖y j‖ ≤ B) →
    ‖MvPolynomial.eval y a / MvPolynomial.eval y b‖ ≤ C) →
  ∃ Q : Polynomial (MvPolynomial R ℂ), Q.Monic ∧ ∀ y ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval y b ≠ 0 →
    Q.eval₂ (MvPolynomial.eval fun j : R => y j) (MvPolynomial.eval y a / MvPolynomial.eval y b) = 0
def stabilizes : Prop := ∀ (D : Datum2) q, 0 < q → ∃ (a M₀ : ℕ) (𝒜 : Fin (a + 1) → SquareMatrix D.n ℚ), 0 < M₀ ∧ 𝒜 0 = 1 ∧
  (∀ M, 0 < M → M₀ ∣ M → 0 < M ∧ (∃ q, 3 * q ^ 2 ∣ M ∧ ∀ i, H.HasBoundedDenominator D q (𝒜 i) ∧ H.HasBoundedDenominator D q (𝒜 i)⁻¹) ∧
    ∀ i, ∀ γ ∈ D.level2 M, ∃ δ ∈ D.level2 3, 𝒜 i * castMap2 γ = castMap2 δ * 𝒜 i) ∧ ∀ α, H.HasBoundedDenominator D q α → ∃ i, ∃ δ ∈ D.level2 3, α = castMap2 δ * 𝒜 i
def explicitStabilizerConstants : Prop := ForAllGaloisExtensions fun T m V _ => ∀ A, (A ∈ T.Op → A ≤ m.Γ → m.EtaleIdentityChart V A → ∀ g ∈ m.Γ, ∀ x, m.sameValueAt V A (g • x) x → g ∈ A) ∧
  (m.logT A → ∀ x x', m.sameValueAt V m.Γ x x' → ∃ g ∈ m.Γ, m.sameValueAt V A (g • x) x')
def KummerInertiaRootGeneration : Prop := ForAllGaloisExtensions fun _ m V p => ∀ A, m.logT A → ¬ p ∣ A.relIndex m.Γ → m.EtaleIdentityChart V A
def vanishingCriterion : Prop := ForAllGaloisExtensions fun T m V _ => ∀ A σ Φ c, m.logT A → m.EtaleIdentityChart V A → T.IsFrobeniusMatrix σ Φ → IsInertiaOnAlgebraic V σ → (∀ i, Φ (m.z i) = m.z i) →
  (∀ f ∈ T.fixedPoints A, ∀ g ∈ m.Γ, Φ (T.ρ g f) = T.ρ g (Φ f)) → m.CoordinateFamily V c → m.CoordinatesIn AlgNumbers c → T.SingleStepContraction σ Φ A c c → ∀ f ∈ m.B V A, Φ f ∈ m.B V A ∧
    (∀ w, m.IsAdaptedValuation2 V w → w.valuation (T.ι (Φ f - f)) < 1) ∧ ∀ x, m.CoordinateFamily V x → V.valuation (T.ev x (Φ f - f)) < 1
def ReductionTransferUnderTranslation : Prop := ∀ (T : AuxiliaryBounds) (m m' : T.termModel) V p (g : T.G), TaggedIndex m V p → (∀ x, m.CoordinatesIn AlgNumbers x → m.CoordinateFamily V x → ∃ s : ℂˣ, m'.CoordinateFamily V (s • g • x)) →
  (∀ x, m.CoordinateFamily V x → ∃ s : ℂˣ, m'.CoordinateFamily V (s • g • x)) ∧ ∀ w, m.IsAdaptedValuation2 V w → ∃ c ∈ m'.χ, ∀ i ∈ c.support, ∀ j,
    w.valuation (T.ι (T.ρ g⁻¹ (m'.z j))) ≤ w.valuation (T.ι (T.ρ g⁻¹ (m'.z i)))
def LevelTransport : Prop := ∀ (T : AuxiliaryBounds) (m m' : T.termModel) V p (g : T.G) A A', T.IsCanonicalAction → TaggedIndex m V p → TaggedIndex m' V p → A ≤ m.Γ → A' ≤ m'.Γ → m.EtaleIdentityChart V A →
  m'.EtaleIdentityChart V A' → (∀ a ∈ A, g * a * g⁻¹ ∈ m'.Γ) → (∀ a ∈ A', g⁻¹ * a * g ∈ m.Γ) →
  (∀ x, (∃ s : ℂˣ, m.CoordinateFamily V (s • x)) ↔ ∃ s : ℂˣ, m'.CoordinateFamily V (s • g • x)) → m.EquivariantBasisChanges V m' g
def ModelTransitionBounds : Prop := ∀ (T : AuxiliaryBounds) (m m' : T.termModel), (∀ g, ForAlmostAllPrimes fun _ V => m.EquivariantBasisChanges V m' g) ∧ ∀ x, m.CoordinatesIn AlgNumbers x → ForAlmostAllPrimes fun _ V => m.CoordinateFamily V x
def BoundedPolynomialForIntegrality : Prop := ∀ (T : AuxiliaryBounds) (_ : T.termModel) (ι : Type) [Fintype ι] [Nonempty ι] (j : ℕ) (f : T.R) (u : ι → T.R) (C : ℝ), 0 < j → T.extendedDegree j f →
  (∀ i, T.extendedDegree j (u i)) → (∀ x, ‖T.ev x f‖ ≤ C * ‖fun i => T.ev x (u i)‖) →
    ForAlmostAllPrimes fun _ V => ∀ x, ∃ i, V.valuation (T.ev x f) ≤ V.valuation (T.ev x (u i))

section
variable {T : AuxiliaryBounds} {D D' : Datum2} (o : TorsionExponents T D) (α : Matrix (Fin D'.n) (Fin D.n) ℚ)
def GradingRep (N : ℕ) (A : Subgroup T.G) : Prop := ∀ g, g ∈ A ↔ ∃ γ ∈ D'.level2 N, α * o.mat g = queryKey γ.1 * α
def point2 (x : T.X) : Vec2 D'.n ℝ := translateWitt α (o.pr x)
end
def ForAllIsogenousModels (P : ∀ (T : AuxiliaryBounds) (D D' : Datum2) (_ : TorsionExponents T D) (_ : Matrix (Fin D'.n) (Fin D.n) ℚ) (_ : D'.ThetaFamilyData), T.termModel → Prop) : Prop :=
  ∀ T D D' o α C m, (∃ d, IsBoundedIsogeny D D' d α) → Is o α C 3 m → P T D D' o α C m
def HasBoundedAnnihilatingPolynomial {D : Datum2} (C : D.ThetaFamilyData) (y : Vec2 D.n ℝ) : Prop := y ∈ D.X ∧ ∀ i j, IsAlgebraic ℚ (C.θ 3 y i / C.θ 3 y j)
def ModelProjectionProperties : Prop := ForAllIsogenousModels fun T _ D' o α C m => (∀ y ∈ D'.X, ∃ x, point2 o α x = y ∧ (HasBoundedAnnihilatingPolynomial C y → m.CoordinatesIn AlgNumbers x)) ∧ (∀ x, point2 o α x ∈ D'.X ∧
    (m.CoordinatesIn AlgNumbers x → HasBoundedAnnihilatingPolynomial C (point2 o α x)) ∧ (∀ x', point2 o α x = point2 o α x' ↔ ∃ s : ℂˣ, x' = s • x) ∧
    ∀ p (v : Place2 p), (∃ s : ℂˣ, m.CoordinateFamily v.V (s • x)) ↔ inSomeLocalChart v C (point2 o α x)) ∧
  (∀ d δ, IsBoundedIsogeny D' D' d δ → ∃ g, α * o.mat g = δ * α) ∧ (∀ g δ x, α * o.mat g = δ * α → point2 o α (g • x) = translateWitt δ (point2 o α x)) ∧
  ∀ N, 0 < N → 3 ∣ N → ∃ A, GradingRep o α N A ∧ m.logT A ∧ ∀ p, p.Prime → N ∈ coprimeLevelSet D'.n p → ¬ p ∣ A.relIndex m.Γ
def ReductionMatchesSubfamily : Prop := ForAllIsogenousModels fun _ _ _ o α C m => ∀ p (v : Place2 p) N A, TaggedIndex m v.V p → 0 < N → 3 ∣ N → GradingRep o α N A → m.EtaleIdentityChart v.V A →
  ∀ x x', SubFamily v C N 0 (point2 o α x) (point2 o α x') ↔ ∃ s s' : ℂˣ, m.sameValueAt v.V A (s • x) (s' • x')
def Level3GaloisActionLift : Prop := ForAllIsogenousModels fun T _ _ o α C m => ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ y y' u N A, σ ζ = ζ → C.GaloisCompatibleData σ y y' u → 0 < N → GradingRep o α N A →
  m.logT A → sameValueAt (3 * N) (u (3 * N)) 1 → ∃ Φ, T.IsFrobeniusMatrix σ Φ ∧ (∀ i, Φ (m.z i) = m.z i) ∧ (∀ f ∈ T.fixedPoints A, ∀ g ∈ m.Γ, Φ (T.ρ g f) = T.ρ g (Φ f)) ∧
    ∀ x x' v, C.GaloisCompatibleData σ (point2 o α x) (point2 o α x') v → sameValueAt (3 * N) (v (3 * N)) 1 → (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) → T.SingleStepContraction σ Φ A x x'
def boundedWeightRealization : Prop := ∀ (D D' : Datum2) (C : D.ThetaFamilyData) (C' : D'.ThetaFamilyData) σ d α y y' u, IsBoundedIsogeny D D' d α → σ (C'.ζ 3) = C'.ζ 3 → C.GaloisCompatibleData σ y y' u →
  sameValueAt (3 * d ^ 2) (u (3 * d ^ 2)) 1 → ∃ v, C'.GaloisCompatibleData σ (translateWitt α y) (translateWitt α y') v ∧ IsRationallyIntertwined u v α α ∧
    ∀ Q : ℕ, 0 < Q → (∀ j, sameValueAt (Q ^ j) (u (Q ^ j)) 1) → ∀ j, sameValueAt (Q ^ j) (v (Q ^ j)) 1
def TranscendenceStatement : Prop := ∀ (D : Datum2) y, D.IsSpecialPoint y → ∀ A B : SquareMatrix D.n ℚ, (∀ a, LinearGroup.IsKilledByAd D y a → A *ᵥ a = 0 ∧ B *ᵥ a = 0 ∧
  Commute A (ad D.L ℚ a) ∧ Commute B (ad D.L ℚ a)) → Commute A B
def UniformResiduesBelowDepth (V : ValuationSubring ℂ) {D : Datum2} (C : D.ThetaFamilyData) (Q : ℕ) (s : Finset ℂ) (y : Vec2 D.n ℝ) : Prop := HasBoundedAnnihilatingPolynomial C y ∧
  ∀ σ, IsInertiaOnAlgebraic V σ → (∀ a ∈ s, IsAlgebraic ℚ a → σ a = a) → ∃ u, C.GaloisCompatibleData σ y y u ∧ ∀ j, sameValueAt (Q ^ j) (u (Q ^ j)) 1
def SpecialPointsUniformResidues : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) y p (v : Place2 p), D.IsSpecialPoint y → p.Prime → ∃ s, ∀ Q ∈ coprimeLevelSet D.n p, UniformResiduesBelowDepth v.V C Q s y
def GoodReductionLevelWitness : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData), ForAlmostAllPrimes fun p V => ∀ h y, HasBoundedAnnihilatingPolynomial C y → inSomeLocalChart (p := p) ⟨V, h⟩ C y →
  ∃ s, ∀ Q ∈ coprimeLevelSet D.n p, UniformResiduesBelowDepth V C Q s y
def baseDim {p : ℕ} (v : Place2 p) {D : Datum2} (C : D.ThetaFamilyData) (y : Vec2 D.n ℝ) (a : ℂ) : Prop := ∃ i, C.θ 3 y i ≠ 0 ∧
  (∀ j, C.θ 3 y j / C.θ 3 y i ∈ v.V) ∧ ∃ A ∈ C.𝒯 3, a = ∏ j ∈ A, C.θ 3 y j / C.θ 3 y i
def SimilitudeValuationSquaring : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData), ∃ q, 0 < q ∧ ForAlmostAllPrimes fun p V => ∀ h, ∀ y ∈ D.X, ∀ a, baseDim (p := p) ⟨V, h⟩ C y a →
  ∃ α b, IsBoundedIsogeny D D q α ∧ baseDim ⟨V, h⟩ C (translateWitt α y) b ∧ V.valuation a ≤ V.valuation b ^ 2 ∧ (inSomeLocalChart ⟨V, h⟩ C (translateWitt α y) → inSomeLocalChart ⟨V, h⟩ C y)
def LevelWitnessToGoodReduction : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData), ∃ Q, 0 < Q ∧ ForAlmostAllPrimes fun p V => ∀ h s y, UniformResiduesBelowDepth V C Q s y → inSomeLocalChart (p := p) ⟨V, h⟩ C y
def FullModelReductionAbove : Prop := ∀ (T : AuxiliaryBounds) (m : T.termModel), T.IsCanonicalAction → ForAlmostAllPrimes fun p V => TaggedIndex m V p
def LevelThreeActsFreely : Prop := ∀ (D : Datum2), ∀ γ ∈ D.level2 3, ∀ y ∈ D.X, act2 γ y = y → γ = 1
def SpecialResiduesFromInputs : Prop := Siegel2.F.GaloisTransitivity → F.SpecialPointCountabilityAndDensity → F.InertiaFiniteness → LevelThreeActsFreely → StabilizerFixesCentralizerModLevel → TranscendenceStatement → SpecialPointsUniformResidues
def GoodReductionResiduesFromInputs : Prop := Siegel2.F.GaloisTransitivity → F.InertiaFiniteness → F.SpecialPointCountabilityAndDensity → ExistsJointDomainModels → FullModelReductionAbove → explicitStabilizerConstants → KummerInertiaRootGeneration → vanishingCriterion → ModelTransitionBounds → ModelProjectionProperties → Level3GaloisActionLift → SpecialPointsUniformResidues → GoodReductionLevelWitness
def SimilitudeSquaringFromInputs : Prop := H.PowerGrowthBound → stabilizes → ExistsJointDomainModels → ModelTransitionBounds → BoundedPolynomialForIntegrality → ModelProjectionProperties → SimilitudeValuationSquaring
def LevelWitnessFromInputs : Prop := Siegel2.F.GaloisTransitivity → boundedWeightRealization → SimilitudeValuationSquaring → LevelWitnessToGoodReduction
def MainStatement5 : Prop := Siegel2.F.GaloisTransitivity → F.SpecialPointCountabilityAndDensity → LevelThreeActsFreely → ExistsJointDomainModels → FullModelReductionAbove → explicitStabilizerConstants → KummerInertiaRootGeneration → ReductionTransferUnderTranslation → LevelTransport → ModelProjectionProperties → ReductionMatchesSubfamily → boundedWeightRealization → SpecialPointsUniformResidues → GoodReductionLevelWitness → LevelWitnessToGoodReduction → ∀ S, GoodReductionAndHeckeBounds S

end PureShimura2.isBoundedMeasurable2
