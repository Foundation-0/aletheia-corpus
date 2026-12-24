/- Reading edition
Defines the propositional interfaces of the core argument, covering torsion approximation,
theta characters, cut-out weights, optimal subvariety counts and component bounds, and
records how they combine into the final theorem.
-/

import P.SpecialPoints.H.HermitianDataHeightBounds
import P.SpecialSubvarieties.H.HermitianDomainTransferConditions
import P.PureShimura.T.ThetaPeriodMapFrameworkStatements
import P.PureShimura.A.AnalyticAlgebraicAuxiliaryStatements
import P.AdditionalResults.U.UnlikelyIntersectionStatements
import P.AdditionalResults.T.TowerZeroBoundsForFunctionExtensions
import P.AdditionalResults.E.EffectiveModularRelationAssembly
import P.Siegel.E.ExplicitEstimateStatements
import P.Siegel.E.EffectiveTransferStatements

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.B
open Matrix PureShimura2 MvPolynomial
open HermitianTransfer (PeriodRepresentation)
open Siegel2 (CoordinateFamily MatrixFamily Lie LayeredIndex siegelProof thetaConstantAtLevel diagonal_equalizer_stable CongruentMod NonzeroScalarProportional IsReduced3 GradingRep IsAdmissibleExtension admissibleFamilies)
open GrowthBounds (ScaleAtLeast65536 E CoordDual IsCutOutByThetaEquations)
open GrowthBounds.U (Sub OptimalWithin2 logT OptimalCountBound)
open SubdataAndModularForms (ApproximableFamily thetaChar choices)

section
variable {D : Datum2} {g m : ℕ} (c : PeriodRepresentation D.L D.y₀ g m) (τ : Vec2 D.n ℝ → CoordinateFamily g)
def IsBoundedApproximation (D : Datum2) (R : ℕ) : Prop := ScaleAtLeast65536 R ∧ Small2 D.L R ∧ ∃ y ∈ D.X, ∀ i, |y i| ≤ R
def HasCompatibleGaloisLift : Prop := ∀ x ∈ D.X, c.Corresponds (τ x) x
def TraceSquareProportionalToKilling (q : ℕ) : Prop := ∀ y ∈ D.X, ∀ v ∈ D.pp y, (c.rho2 ℝ v ^ 2).trace = q * (v ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v)
def DiagonalTorsion (D : Datum2) (y : Vec2 D.n ℝ) (u : Fin D.n → Vec2 D.n ℚ) : Prop := y ∈ D.X ∧ (∀ k l, ad D.L ℚ (u k) *ᵥ u l = 0) ∧
  y ∈ Submodule.span ℝ (Set.range fun k => countable_algebraicClosure_rat (u k))
def IsEquivariantLift (γ : IntGL D.n) (δ : Siegel2.SubFamily g) : Prop := γ ∈ D.level2 3 ∧ ∀ x ∈ D.X, τ (act2 γ x) = Siegel2.act2 δ.1 (τ x)
def logBalancedWordCount (M : ℕ) (Λ : Subgroup (IntGL D.n)) : Prop := (∀ γ, γ ∈ Λ ↔ ∃ δ ∈ diagonal_equalizer_stable g M, IsEquivariantLift τ γ δ) ∧
  ∀ δ ∈ diagonal_equalizer_stable g M, ∀ x ∈ D.X, ∀ x' ∈ D.X, τ x' = Siegel2.act2 δ.1 (τ x) → ∃ γ, IsEquivariantLift τ γ δ
def frameZeroSet (D : Datum2) (f : Frame2 D.L D.y₀ → ℂ) : Set (Vec2 D.n ℝ) := {x ∈ D.X | ∀ B, IsAdaptedFrame2 D.L D.y₀ x B → f B = 0}
def SiegelReductionBound (g R : ℕ) : Prop := ∃ c : ℝ, 0 < c ∧ c⁻¹ ≤ R ∧ ∀ σ ∈ siegelProof g, ∃ γ : Siegel2.SubFamily g, IsReduced3 c (Siegel2.act2 γ.1 σ)
def StepFiber {A κ : Type} (X : Set A) (θ : A → κ → ℂ) (Δ : ℕ) : Prop := ∀ (U : Submodule ℂ (κ → ℂ)) (F P : Finset A),
  (∀ x ∈ X, θ x ∈ U → ∃ y ∈ F, y ∈ X ∧ NonzeroScalarProportional (θ y) (θ x)) →
  (∀ x ∈ P, x ∈ X ∧ θ x ∈ U ∧ ∀ x' ∈ P, NonzeroScalarProportional (θ x) (θ x') → x = x') → P.card ≤ Δ
def IsAdapted (M a : ℕ) (S V : Set (CoordinateFamily g)) : Prop := Siegel2.Closed2 (Siegel2.thetaForms M) V ∧ ∀ Y, Sub M Y → Y ⊆ S → ¬ Y ⊆ V →
  ∃ Θ, CoordDual Set.univ a Θ ∧ (∃ σ ∈ Y, eval (thetaConstantAtLevel M σ) Θ ≠ 0) ∧ ∀ σ ∈ Y ∩ V, eval (thetaConstantAtLevel M σ) Θ = 0
def OptimalCountBound2 (M ω : ℕ) (V : Set (CoordinateFamily g)) : Prop := {W | OptimalWithin2 M V W}.Finite ∧ {W | OptimalWithin2 M V W}.ncard ≤ ω ∧
  ∀ W, OptimalWithin2 M V W → IsCutOutByThetaEquations Set.univ M ω W
end
def forAllGenerators (P : ∀ (D : Datum2) {g m : ℕ}, PeriodRepresentation D.L D.y₀ g m → ℕ → Prop) : Prop :=
  ∀ (D : Datum2) g m (c : PeriodRepresentation D.L D.y₀ g m) R, IsBoundedApproximation D R → hermitianDataHeightAtMost c R → P D c R

def BoundedGeneralizedInverse : Prop := ∀ (a b : Type) [Fintype a] [Fintype b] R (A : Matrix a b ℚ), ScaleAtLeast65536 R → Fintype.card a ≤ R → Fintype.card b ≤ R →
  (∀ i j, HeightAtMost2 R (A i j)) → ∃ G : Matrix b a ℚ, A * G * A = A ∧ ∀ i j, HeightAtMost2 (E 1 R) (G i j)
def BoundedDiagonalTorsion : Prop := ∀ D R, IsBoundedApproximation D R → ∃ y u, DiagonalTorsion D y u ∧ ∀ k i, HeightAtMost2 (E 5 R) (u k i)
def DiagonalTorsionFromGeneralizedInverse : Prop := BoundedGeneralizedInverse → BoundedDiagonalTorsion
def BoundedPeriodRepresentationWithKillingTrace : Prop := forAllGenerators fun D _ _ _ R => ∃ g m, ∃ (c : PeriodRepresentation D.L D.y₀ g m) (q : ℕ), 0 < q ∧ q ≤ E 8 R ∧ hermitianDataHeightAtMost c (E 8 R) ∧ TraceSquareProportionalToKilling c q
def PeriodRepresentationFromInverseAndTorsion : Prop := BoundedGeneralizedInverse → BoundedDiagonalTorsion → BoundedPeriodRepresentationWithKillingTrace
def ApproximableFamilyFromKillingTrace : Prop := forAllGenerators fun D _ _ c R => ∀ q τ, 0 < q → TraceSquareProportionalToKilling c q → HasCompatibleGaloisLift c τ → ∃ B ≤ E 3 R, ApproximableFamily D 1 c.ρ τ B q
def ApproximationFromGeneralizedInverse : Prop := BoundedGeneralizedInverse → ApproximableFamilyFromKillingTrace
def ThetaHeightBoundOfGeneratingSet : Prop := forAllGenerators fun _ g _ c R => ∃ N ≤ E 16 R, Siegel2.PrimePowerOrbitLocalSpec (c.logHeight2 : Set (MatrixFamily g ℚ)) N
def TorsionReductionRigidity : Prop := forAllGenerators fun D g _ c R => SiegelReductionBound g R → ∀ τ, HasCompatibleGaloisLift c τ → ∃ N, 0 < N ∧ N ≤ E 20 R ∧ ∀ δ : Siegel2.SubFamily g, CongruentMod N δ.1 1 →
  ∀ x ∈ D.X, ∀ x' ∈ D.X, τ x' = Siegel2.act2 δ.1 (τ x) → ∃ γ, IsEquivariantLift τ γ δ
def TorsionRigidityFromInputs : Prop := BoundedGeneralizedInverse → ThetaHeightBoundOfGeneratingSet → GrowthBounds.ExplicitProjectionEntryBound → TorsionReductionRigidity
def LatticeIndexBound : Prop := ∀ D g r τ (B q N R : ℕ) Λ, IsBoundedApproximation D R → ApproximableFamily (g := g) D 1 r τ B q → SiegelReductionBound g R → g ≤ R → B ≤ R → q ≤ R → 0 < N → N ≤ R →
  (∀ γ ∈ Λ, IsAut2 D.L D.y₀ γ) → (∀ γ δ, CongruentMod N δ.1 1 → IsEquivariantLift τ γ δ → γ ∈ Λ) → Index2 D.L D.y₀ Λ (E 12 R)

def ThetaCharacterExists : Prop := ∀ D g r τ (B q : ℕ) y u, ApproximableFamily (g := g) D 1 r τ B q → DiagonalTorsion D y u → ∃ 𝒥, thetaChar D 1 τ (2 * q) 1 𝒥
def GradingLevelBounds : Prop := ∀ g M 𝒯, GradingRep g M 𝒯 → choices g M (8 * M ^ 2 * (Fintype.card (LayeredIndex g M)).factorial) ∧
  ∀ δ : Siegel2.SubFamily g, CongruentMod (2 * M ^ 2) δ.1 1 → δ ∈ diagonal_equalizer_stable g M
def FormCharacterization : Prop := ∀ D : Datum2, ∀ Γ ≤ D.level2 1, ∀ k Z, (∃ f, IsForm2 D.L D.y₀ Γ k f ∧ Z = frameZeroSet D f) ↔
  ∃ f, D.IsHolomorphicAtIdentity f ∧ HasLocalProductExpansion.AutomorphyHypothesis D Γ k f ∧ EntrywiseAnalyticAt.Control D k f ∧ Z = {x ∈ D.X | f x = 0}
def ForAllCompatiblePeriodData (P : ∀ (D : Datum2) {g m : ℕ}, PeriodRepresentation D.L D.y₀ g m → (Vec2 D.n ℝ → CoordinateFamily g) → ℕ → Subgroup (IntGL D.n) → ℕ → ℕ → Prop) : Prop :=
  ∀ (D : Datum2) g m (c : PeriodRepresentation D.L D.y₀ g m) τ M 𝒯 Λ p b 𝒥, HasCompatibleGaloisLift c τ → GradingRep g M 𝒯 → 3 ∣ M → logBalancedWordCount τ M Λ → 0 < p → 0 < b → Even b →
    choices g M b → thetaChar D 1 τ p 1 𝒥 → P D c τ M Λ p b
def CutOutWeightBound : Prop := ForAllCompatiblePeriodData fun D g _ _ τ M Λ p b => ∀ ω W, IsCutOutByThetaEquations Set.univ M ω W → CutOutInWeight2 D.L D.y₀ Λ (p * b * (ω + 4 ^ g)) {x ∈ D.X | τ x ∈ W}
def CutOutFromCharacterization : Prop := FormCharacterization → CutOutWeightBound
def FormsDescendToSiegel : Prop := ForAllCompatiblePeriodData fun D _ _ c τ M Λ _ b => ∀ k f, IsForm2 D.L D.y₀ Λ k f →
  ∃ u, Siegel4.IsHomogeneousThetaQuotient (Siegel2.domain2 c.logHeight2) M (2 * b * k) u ∧ ∀ x ∈ D.X, u (τ x) = 0 ↔ x ∈ frameZeroSet D f
def DescentFromCharacterization : Prop := FormCharacterization → FormsDescendToSiegel

def RelativeScaledBasisBound : Prop := ∀ g M b₀ b₁ b N (𝔥 : Lie g) σ, GrowthBounds.Good g M b₀ → GrowthBounds.HasBoundedGraphParametrization g M b₁ → b₀ ≤ b → b₁ ≤ b →
  GrowthBounds.projectionEntryBound g (1 / Siegel2.N.reduce2 g) b → IsAdmissibleExtension 𝔥 σ → Siegel2.PrimePowerOrbitLocalSpec (𝔥 : Set (MatrixFamily g ℚ)) N → N ≤ b → StepFiber (Siegel2.domain2 𝔥) (thetaConstantAtLevel M) (E 2 b)
def StepFiberFromInputs : Prop := GrowthBounds.ComplexDegreeClosureRules → EffectiveModularRelations.existsCountingInput → RelativeScaledBasisBound
def ThetaAlgebraicityFromTorsion : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) (h : MvPolynomial κ ℂ) Δ, (∃ x ∈ X, eval (θ x) h ≠ 0) →
  StepFiber X θ Δ → let G := fun b (u : A → ℂ) => HasLocalProductExpansion.weightedScalingOrbit (Sum.elim (fun _ => 1) fun _ : Unit => b) (fun x => Sum.elim (θ x) fun _ => u x) X
  let Ok := fun b (u : A → ℂ) => (∀ x ∈ X, ∀ x' ∈ X, ∀ s : ℂ, θ x' = s • θ x → u x' = s ^ b * u x) ∧
    (∃ C : ℝ, ∀ x ∈ X, ‖u x‖ ≤ C * ‖θ x‖ ^ b) ∧ (vanishingIdeal ℂ (G b u)).IsPrime ∧
    ∀ z ∈ zeroLocus ℂ (vanishingIdeal ℂ (G b u)), eval (z ∘ Sum.inl) h ≠ 0 → z ∈ G b u
  ∃ (d : ℕ) (S : Matrix (Fin d) κ ℂ), (∀ k (P : MvPolynomial (Fin d) ℂ), P.IsHomogeneous k → (∀ x ∈ X, eval (S *ᵥ θ x) P = 0) → P = 0) ∧
    ∀ b u, Ok b u → ∃ Q : Polynomial (MvPolynomial (Fin d) ℂ), Q.Monic ∧ Q.natDegree ≤ Δ ∧
      (∀ j, (Q.coeff j).IsHomogeneous ((Q.natDegree - j) * b)) ∧ ∀ x ∈ X, Q.eval₂ (eval (S *ᵥ θ x)) (u x) = 0
def SliceDimensionReduction : Prop := Z.BoundedQuotientIntegralOver → ThetaAlgebraicityFromTorsion
def AdaptedOrbitClosure : Prop := ∀ g M (𝔥 : Lie g) σ Δ, logT g M → IsAdmissibleExtension 𝔥 σ → StepFiber (Siegel2.domain2 𝔥) (thetaConstantAtLevel M) Δ →
  let S := Siegel2.orbitSet (diagonal_equalizer_stable g M) (Siegel2.domain2 𝔥)
  (∃ Z, IsCutOutByThetaEquations Set.univ M Δ Z ∧ OptimalWithin2 M Z S) ∧ ∀ b u, Siegel4.IsHomogeneousThetaQuotient (Siegel2.domain2 𝔥) M b u →
    IsAdapted M (Δ * b) S (Siegel2.orbitSet (diagonal_equalizer_stable g M) {σ ∈ Siegel2.domain2 𝔥 | u σ = 0})
def AdaptedFromAlgebraicity : Prop := ThetaAlgebraicityFromTorsion → AdaptedOrbitClosure
def EffectiveTowerAndOptimalityBounds : Prop := ∀ g M, 0 < M → GrowthBounds.level2 g ∣ M → logT g M ∧ GrowthBounds.HasBoundedGraphParametrization g M (E 23 M) ∧
  ∀ δ (V : Set (CoordinateFamily g)), IsCutOutByThetaEquations Set.univ M δ V → OptimalCountBound2 M (ack 8 (δ + M + 3)) V
def IterationCountBound : Prop := ∀ g M a (C : ℕ → ℕ) (S V : Set (CoordinateFamily g)), logT g M → Monotone C → (∀ x, x ≤ C x) →
  (∀ δ (V : Set (CoordinateFamily g)), IsCutOutByThetaEquations Set.univ M δ V → OptimalCountBound2 M (C δ) V) → Sub M S → IsCutOutByThetaEquations Set.univ M a S → V ⊆ S → IsAdapted M a S V →
    OptimalCountBound2 M (C^[g ^ 2 + 2] a ^ (g ^ 2 + 2)) V

def ComponentBoundsAssembly : Prop := ∀ (D : Datum2) g m (c : PeriodRepresentation D.L D.y₀ g m) τ M Λ (a w F : ℕ → ℕ), HasCompatibleGaloisLift c τ → logT g M → logBalancedWordCount τ M Λ → Monotone a →
  (∀ x, x ≤ w x) → (∀ ω W, IsCutOutByThetaEquations Set.univ M ω W → CutOutInWeight2 D.L D.y₀ Λ (w ω) {x ∈ D.X | τ x ∈ W}) →
  (∀ k f, IsForm2 D.L D.y₀ Λ k f → IsAdapted M (a k) (Siegel2.orbitSet (diagonal_equalizer_stable g M) (Siegel2.domain2 c.logHeight2)) (Siegel2.orbitSet (diagonal_equalizer_stable g M) (τ '' frameZeroSet D f))) →
  (∀ δ, ∀ V ⊆ Siegel2.orbitSet (diagonal_equalizer_stable g M) (Siegel2.domain2 c.logHeight2), IsAdapted M (a δ) (Siegel2.orbitSet (diagonal_equalizer_stable g M) (Siegel2.domain2 c.logHeight2)) V → OptimalCountBound2 M (F δ) V) →
    HasComponentBounds D.L D.y₀ Λ fun δ => w (F δ)
def HasBoundedEqualityExpansion : Prop := ∀ (D : Datum2) Γ, IsArithmeticSubgroup D.L D.y₀ Γ → Siegel2.F.NoetherianClosedSystem D.X (HasLocalProductExpansion.adjugateTracePairing D Γ) ∧ FinitenessConditions D.L D.y₀ Γ
def CutOutOrbitTransfer : Prop := ∀ (D : Datum2) (Γ₀ Λ : Subgroup (IntGL D.n)) i δ V, Index2 D.L D.y₀ Γ₀ i → Γ₀ ≤ Λ → Λ ≤ D.level2 1 →
  (∀ γ ∈ Λ, ∀ β ∈ Γ₀, γ * β * γ⁻¹ ∈ Γ₀) → CutOutInWeight2 D.L D.y₀ Γ₀ δ V →
    (∀ γ ∈ Λ, CutOutInWeight2 D.L D.y₀ Γ₀ δ (act2 γ '' V)) ∧ CutOutInWeight2 D.L D.y₀ Λ (i ^ 2 * δ) (orbitSet Λ V)
def ComponentBoundsTransfer : Prop := ∀ (D : Datum2) Λ Γ R (C : ℕ → ℕ), ScaleAtLeast65536 R → Index2 D.L D.y₀ Λ R → Index2 D.L D.y₀ Γ R → Monotone C →
  HasComponentBounds D.L D.y₀ Λ C → HasComponentBounds D.L D.y₀ Γ fun δ => E 1 (C (E 1 (δ + R)) + R)
def TransferFromEqualityExpansion : Prop := HasBoundedEqualityExpansion → CutOutOrbitTransfer → ComponentBoundsTransfer
def uniformFromCore : Prop := BoundedDiagonalTorsion → BoundedPeriodRepresentationWithKillingTrace → ApproximableFamilyFromKillingTrace → ThetaHeightBoundOfGeneratingSet → TorsionReductionRigidity → LatticeIndexBound → ThetaCharacterExists → GradingLevelBounds → CutOutWeightBound → FormsDescendToSiegel → RelativeScaledBasisBound → AdaptedOrbitClosure → EffectiveTowerAndOptimalityBounds → IterationCountBound → ComponentBoundsAssembly → ComponentBoundsTransfer →
  GrowthBounds.unipotentGrowth → GrowthBounds.ExplicitProjectionEntryBound → componentBoundsFromHeights

end PureShimuraBounds2.B
