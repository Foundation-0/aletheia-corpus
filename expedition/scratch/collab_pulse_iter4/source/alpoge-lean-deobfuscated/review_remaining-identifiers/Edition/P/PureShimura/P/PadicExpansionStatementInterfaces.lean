/- Reading edition
Declares Prop-valued interfaces for formal curve lifts, power series expansions of modular
quotients and p-adic valuation bounds over Witt families, together with implications
chaining these statements into later steps.
-/

import P.PureShimura.P.PAdicHeckeOrbitStatements
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.I.IsogenyAndFrobeniusAxioms
import P.PureShimura.E.ExpansionAndTorusStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence
open Matrix PureShimura2.LatticeModel Filter Topology
open Transfer4 (RulePiece logT Eqv queryKey CoordDual IsAdaptedPoint digitIndex)
section
variable {D : Datum2} (s : TaggedSlotIndex)
end
variable {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ}
def normBoundReductionStmt : Prop := ThetaCoordinateCompatibility → HeckeCosetFiniteness → HeightBoundsExist
def formalCurveLiftStmt : Prop := forAllLargePrimesLoc (degree18 := (PureShimuraBounds2.Y.affineLineGrading 2)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {p} e _ => ∀ (R : Type) [CommRing R] (a : LocalAlgebraicChart e.s.N e.s.m R) (x : R →+* e.w.V) (Z : Vec2 e.s.N e.w.V),
  a.withinBounds p e.H e.μ ⊤ → ad e.H.L _ Z ^ 3 = 0 → ∃ ψ : R →+* PowerSeries e.w.V, PowerSeries.constantCoeff.comp ψ = x ∧
    (∀ c, (∀ i, a.d i c = 0) → ψ c = .C (x c)) ∧ MatchedBasic e.toTaggedSlotIndex a.t a.A ψ ((p : e.w.V) • Z) ∧
    ∀ ev : PowerSeries e.w.V →ₐ[e.w.V] e.w.V, ∃ Y, IsPrimrecBoundedIndex e.H a (Ideal.span {(p : e.w.V)}) x (ev.toRingHom.comp ψ) Y ∧
      isWeightTriangular e.H e.μ (Y * ex e.H ((ev .X * p) • Z))
variable [Fact p.Prime] {e : Environment D C p}
def wittFamilyParametrizationStmt : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 15)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} e _ => (∀ P : CoordinateFamily e, P.withinBounds → ∃ k y E, ∀ M, HasLocalFactorNetwork M k P y E) ∧
  (∀ M k (P : CoordinateFamily e) y E, logT p M → HasLocalFactorNetwork M k P y E →
    (∀ y' E', HasLocalFactorNetwork M k P y' E' ↔ ∃ γ ∈ D.level2 M, y' = act2 γ y ∧ E' * normProduct.ratMatrixToComplex (castMap2 γ) = E) ∧
    (∀ Q, IntegralChangeOfBasis P Q → Q.withinBounds → ∃ y' E', HasLocalFactorNetwork M k Q y' E') ∧ ∀ j Q k' y' E', SingleStepContraction (p ^ j) P Q → HasLocalFactorNetwork M k' Q y' E' →
      ∃ α ∈ diagonalEqualizer D j M (k' * k⁻¹), y' = normProduct.translateWitt α y ∧ E' * normProduct.ratMatrixToComplex α = E) ∧
  ∀ (P : CoordinateFamily e) h, HasCompatibleGaloisLift P h → (∀ M k y E, HasLocalFactorNetwork M k P y E → productCoeff e.toTaggedSlotIndex (h⁻¹ * E) 0 y) ∧ ∀ Z, Condition e 1 Z →
    (∃ Q, SlotIndex P h Z Q) ∧ ∀ Q, SlotIndex P h Z Q → HasCompatibleGaloisLift Q (h * ex e.H Z) ∧ ∀ Q', SlotIndex P h Z Q' → LatticeModel.Eq Q Q'
def multivariableExpansionStmt : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 15)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {_ C p _} e _ => ∀ M k (P : CoordinateFamily e) c h (σ : Type) [Finite σ] (F : c.R →+* MvPowerSeries σ e.w.V), logT p M →
  FieldInequalityAt P c (MvPowerSeries.constantCoeff.comp F) h → ∀ i f₀, normProduct.ThetaRatioCoordinates c i f₀ → ∀ κ f, CoordDual C e.v M κ f →
    ∃ G : MvPowerSeries σ e.w.V, ∀ (ev : MvPowerSeries σ e.w.V →ₐ[e.w.V] e.w.V) Q h' y E, IntegralChangeOfBasis P Q →
      FieldInequalityAt Q c (ev.toRingHom.comp F) h' → HasLocalFactorNetwork M k Q y E → normProduct.LocalAlgebraicChart e.w C i y ∧ f y / C.θ 3 y i ^ κ = (ev G).1
def curveExpansionStmt : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 16)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {_ C p _} e _ => ∀ M k (P : CoordinateFamily e) h y E Z w, logT p M → HasCompatibleGaloisLift P h → HasLocalFactorNetwork M k P y E → Condition e 1 Z →
  IsNilpotentFrameCurve e.toTaggedSlotIndex (h⁻¹ * E) Z w → ∃ i, normProduct.LocalAlgebraicChart e.w C i y ∧ ∀ κ f, CoordDual C e.v M κ f → ∃ S : PowerSeries e.w.V,
    IsTaylorSeriesAtZero (fun z => f (w z) / C.θ 3 (w z) i ^ κ) (S.map e.w.V.subtype) ∧ ∀ (ev : PowerSeries e.w.V →ₐ[e.w.V] e.w.V) Q y' E',
      SlotIndex P h ((ev .X).1 • Z) Q → HasLocalFactorNetwork M k Q y' E' → normProduct.LocalAlgebraicChart e.w C i y' ∧ f y' / C.θ 3 y' i ^ κ = (ev S).1
def expansionChainImplication : Prop := LatticeModel.IsogenyRelationAxioms → FormalNeighborRelationAxioms → LiftAdmissibleAndUnique → FrameRigidityStatement → ThetaCoordinateCompatibility → ModularFunctionAlgebraicity → PowerSeriesSolutionUniqueness → PowerSeriesSolutionExistence → formalCurveLiftStmt → PadicEvaluationProperties → wittFamilyParametrizationStmt → multivariableExpansionStmt → curveExpansionStmt
def approximationRegionStmt : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 15)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {_ _ p _} e _ => ∀ Λ (P : CoordinateFamily e) (Δ : IsUniformizerLike Λ P), (HasCompatibleGaloisLift P (e.C Δ.h) → ∃ ev, Δ.On2 0 P ev (e.C Δ.h)) ∧
  ∀ ρ U ev g, Δ.On2 ρ U ev g → HasCompatibleGaloisLift U g ∧ ((p : ℝ)⁻¹ ≤ ρ → (∀ Z Q, Condition e 1 Z → SlotIndex U g Z Q → Z ∈ perm2 e.toTaggedSlotIndex Λ →
    ∃ altEval g', Δ.On2 ρ Q altEval g') ∧ ∀ (B : ℕ) (altEval : _ →+* e.w.V), 0 < B → (∀ x, altEval (.C x) = e.ι x) →
      (∀ i, e.v.ν (altEval (.X i) - ev (.X i)).1 ≤ (p : ℝ)⁻¹ ^ B) → ∃ Z Q g', ActiveKeysBounded e.H e.μ Λ Z ∧ Condition e B Z ∧ SlotIndex U g Z Q ∧ Δ.On2 ρ Q altEval g')
def valuationBoundTransferStmt : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 17)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D C p _} e _ => ∀ M k Λ (P : CoordinateFamily e) (Δ : IsUniformizerLike Λ P) ρ U ev g y E U' altEval g' y' E', logT p M → (p : ℝ)⁻¹ ≤ ρ →
  Δ.On2 ρ U ev g → HasLocalFactorNetwork M k U y E → Δ.On2 ρ U' altEval g' → HasLocalFactorNetwork M k U' y' E' →
  (∀ S, LinearGroup.approxClosure D M S → ControlAssignment e.toTaggedSlotIndex Λ (g⁻¹ * E) S → ControlAssignment e.toTaggedSlotIndex Λ (g'⁻¹ * E') S) ∧ ∀ κ f, CoordDual C e.v M κ f →
    (∀ m, IsAdaptedPoint D f y m → budget C e.v κ f y' ≤ ρ ^ m) ∧ ∀ (A : ℝ) (B : ℕ), 0 < B → (∀ Z Q x F, ActiveKeysBounded e.H e.μ Λ Z → Condition e B Z →
      SlotIndex U g Z Q → HasLocalFactorNetwork M k Q x F → budget C e.v κ f x ≤ p ^ (-A)) → budget C e.v κ f y' ≤ ρ ^ (A / B)
def valuationTransferImplication : Prop := LatticeModel.IsogenyRelationAxioms → FrameRigidityStatement → ThetaCoordinateCompatibility → PadicEvaluationProperties → wittFamilyParametrizationStmt → multivariableExpansionStmt → curveExpansionStmt → approximationRegionStmt → valuationBoundTransferStmt
def isogenyTranslateStmt : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 17)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} e _ => ∀ M k k' (U U' Q Q' : CoordinateFamily e) h h' y E y' E' d α Z x F x' F', logT p M → HasCompatibleGaloisLift U h → HasCompatibleGaloisLift U' h' →
  HasLocalFactorNetwork M k U y E → HasLocalFactorNetwork M k' U' y' E' → normProduct.IsBoundedIsogeny D D d α → y' = normProduct.translateWitt α y → E' * normProduct.ratMatrixToComplex α = E → Condition e 2 Z → Condition e 2 ((h'⁻¹ * h) *ᵥ Z) →
  SlotIndex U h Z Q → SlotIndex U' h' ((h'⁻¹ * h) *ᵥ Z) Q' → HasLocalFactorNetwork M k Q x F → HasLocalFactorNetwork M k' Q' x' F' →
    ∃ γ ∈ D.level2 M, ∃ γ' ∈ D.level2 M, x' = act2 γ' (normProduct.translateWitt α (act2 γ x))
def isogenyTranslateImplication : Prop := FrameRigidityStatement → ThetaCoordinateCompatibility → PadicEvaluationProperties → wittFamilyParametrizationStmt → curveExpansionStmt → isogenyTranslateStmt
def heckeValuationDecayStmt : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 18)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D C p _} e c => ∀ M k k' Λ (P P' : CoordinateFamily e) (Δ : IsUniformizerLike Λ P) (Δ' : IsUniformizerLike Λ P') (r j a : ℕ) A U U' A' hAdm4 hDisc5 embeddings
  hAOn g₁ g₂ g₃ g₄ y E y' E', logT p M → 0 < r → HeightBounded C e.v j a → Δ.On2 (p ^ (-1 / r : ℝ)) A hAdm4 g₁ → Δ.On2 (p ^ (-1 / r : ℝ)) U hDisc5 g₂ →
  Δ'.On2 (p ^ (-1 / r : ℝ)) U' embeddings g₃ → Δ'.On2 (p ^ (-1 / r : ℝ)) A' hAOn g₄ → SingleStepContraction (p ^ j) U' U →
  (∀ i i', e.v.ν ((g₂⁻¹ * g₃) i i') ≤ p ^ j) → HasLocalFactorNetwork M k A y E → HasLocalFactorNetwork M k' A' y' E' → ∀ κ f m, CoordDual C e.v M κ f → IsAdaptedPoint D f y m →
    ∃ β ∈ diagonalEqualizer D j M (k * k'⁻¹), budget C e.v κ f (normProduct.translateWitt β y') ≤ p ^ (((a + 1) * κ : ℝ) - m / (r ^ 2 * p ^ (c * (j + 1))))
def valuationDecayImplication : Prop := LatticeModel.IsogenyRelationAxioms → FrameRigidityStatement → BlockDiagonalFactorization → wittFamilyParametrizationStmt → approximationRegionStmt → valuationBoundTransferStmt → isogenyTranslateStmt → heckeValuationDecayStmt
def mainStepImplication : Prop := LatticeModel.IsogenyRelationAxioms → DisplayLiftExists → FormalNeighborRelationAxioms → FrameRigidityStatement → EquivariantFiberLiftExists → GroupTranslatesControlled → ChartFillsSpecialLocus → BlockDiagonalFactorization → wittFamilyParametrizationStmt → approximationRegionStmt → valuationBoundTransferStmt → heckeValuationDecayStmt → PadicApproximationOfOrbits → ArithmeticForwardStepsExist
end PureShimura2.TangentSymplecticCorrespondence
