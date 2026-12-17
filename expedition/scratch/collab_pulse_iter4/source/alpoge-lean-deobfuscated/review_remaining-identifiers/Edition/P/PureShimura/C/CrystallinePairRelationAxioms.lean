/- Reading edition
States uniform hypotheses about a pair relation between points built from ring data,
covering base change, existence and uniqueness of witnesses, equivariance, Frobenius
twisting, frame stability and nearby model existence.
-/

import P.PureShimura.F.ForwardStepConstructionAxioms
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.U.UniformLargePrimeQuantifiers
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix MvPowerSeries
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p}
section
variable {L : ℕ} (a a' : normProduct.GaussianRayAgreement e.w 𝒞 e.s L) {A : Type} [CommRing A]
variable (r : IsRegularCoweight e.toLoc)
end
variable {r : IsRegularCoweight e.toLoc} {N : ℕ} (𝔞 : firstCoordsSubmodule r N)
def forAllRingData (degree18 : ℕ) (Sₜ : PureShimuraBounds2.Y.KernelTestBounds) (Q : ∀ {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] (e : Environment D 𝒞 p), IsRegularCoweight e.toLoc → ℕ → Prop) : Prop :=
  forAllLargePrimesEnv (degree18 := degree18) (Sₜ := Sₜ) fun e c => ∀ r, Q e r c
theorem forAllRingData.up {sourceLevel degree18 targetLevel : ℕ} {Sₜ sourceBounds : PureShimuraBounds2.Y.KernelTestBounds} {Q} (hSource2 : forAllRingData (degree18 := sourceLevel) (Sₜ := sourceBounds) Q) [approachInst : PureShimuraBounds2.Y.Control Sₜ sourceBounds targetLevel]
    [PureShimuraBounds2.Y.Le (Nat.add sourceLevel targetLevel) degree18] : forAllRingData (degree18 := degree18) (Sₜ := Sₜ) Q := PureShimura2.LatticeModel.forAllLargePrimesEnv.up hSource2
def AdjustedDegreeOverTransfer : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 9)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun e _ => ForAllLevels e fun {M} a O _ j φ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ c ∈ e.𝒜 M, ∀ η g κ x G (x' : c.R →+* O) Γ,
  normProduct.Over c a' η g 1 → IsLiftedFrobeniusMatrix e a φ x G → IsUnit (weightOneMinor e.H e.μ G) → pairConsistencyIndicator e c j x' →
  exponentialTransportMatrix e N a a' κ j x (x'.comp η) (g.1.map x' * Γ) → exponentialTransportMatrix e N a c κ j x x' Γ
def BaseChangeInvariance : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 2)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} e _ => ∀ L N, ∀ a ∈ e.𝒜 L, ∀ a' ∈ e.𝒜 L, ∀ κ (A : Type) [CommRing A] (j : e.W →+* A) x x' Γ,
  (∀ (B : Type) [CommRing B] (β : A →+* B), (upperHalf e N a a' κ j x x' Γ → upperHalf e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β)) ∧
    (Function.Injective β → upperHalf e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β) → upperHalf e N a a' κ j x x' Γ) ∧
    (IsSaturated2 p β → IsRegular (p : B) → exponentialTransportMatrix e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β) → exponentialTransportMatrix e N a a' κ j x x' Γ)) ∧
  (exponentialTransportMatrix e N a a' κ j x x' Γ → (∀ (B : Type) [CommRing B] (β : A →+* B), exponentialTransportMatrix e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β)) ∧
    (TorsionApproximation p A → upperHalf e N a a' κ j x x' Γ ∧ isWeightTriangular e.H e.μ Γ) ∧ (∀ κ', congruentModAwayFromP L κ κ' → exponentialTransportMatrix e N a a' κ' j x x' Γ) ∧
    ∀ L' d, ∀ b ∈ e.𝒜 L', ∀ b' ∈ e.𝒜 L', ∀ η g α η' g' α', ∀ κ' ∈ levelCongruenceSet D p 3, Nat.Coprime d p → L' * d ^ 2 ∣ L → 3 ∣ L' → κ ∈ levelCongruenceSet D p 3 →
      normProduct.IsBoundedIsogeny D D d α → normProduct.IsBoundedIsogeny D D d α' → normProduct.Over a b η g α → normProduct.Over a' b' η' g' α' → κ' * auxWidth p α = auxWidth p α' * κ →
      exponentialTransportMatrix e N b b' κ' j (x.comp η) (x'.comp η') (g'.1.map x' * Γ * g⁻¹.1.map x))
def OverCompatibility : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 5)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} e _ => ∀ L L', ∀ a ∈ e.𝒜 L, ∀ b ∈ e.𝒜 L', ∀ η g α d, Nat.Coprime d p → normProduct.IsBoundedIsogeny D D d α →
  normProduct.Over a b η g α → ∀ (A : Type) [CommRing A] (x : a.R →+* A), (∀ φ G k, TorsionApproximation p A → Lift p φ →
    (isFrobeniusGauge a φ G x (k * g.1.map x) ↔ isFrobeniusGauge b φ G (x.comp η) k)) ∧ ∀ I (π : A) x' Y, isChartPlace p I π → AsympMonotone (Ideal.span {π}) x x' →
    isParallelTransport a I x x' Y → isParallelTransport b I (x.comp η) (x'.comp η) (g.1.map x' * Y * g⁻¹.1.map x)
def ApproximateSolutionExists : Prop := forAllRingData (degree18 := (PureShimuraBounds2.Y.affineLineGrading 5)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {_ _ p _} e r _ => LocalHypotheses e → ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M), ∀ a' ∈ e.𝒜 (3 * M),
  ∀ N κ f f' Γ k k' j d, powerSeriesTransportCongruence a a' r N κ f f' (k'⁻¹ * Γ * k) → Upper p e.H ⊤ (2 * N) Γ → (∀ l ∈ ({k, k'} : Set _), isLatticeAutomorphism e.H ⊤ l ∧ isWeightTriangular e.H e.μ l) →
  r.AdmissibleTwist ⊤ j Γ → 2 * j ≤ d → ∀ (i : FormalCoordinateData 1 e.W →+* r.A d) (u π : r.A d), (r.A d).subtype.comp i = r.ι → u.1 = p * r.τ⁻¹.1 ^ d →
  π.1 = p * r.τ⁻¹.1 ^ j → ∃ x' Y, AsympMonotone (Ideal.span {π}) (i.comp f') x' ∧ isParallelTransport a' (Ideal.span {u}) (i.comp f') x' Y ∧
    exponentialTransportMatrix e N a a' κ (r.ι.comp C) (r.ι.comp f) ((r.A d).subtype.comp x') ((Y * (k'⁻¹ * Γ * k).map i).map (r.A d).subtype) ∧
    ∀ t ev, r.consistentBlockSum d t ev → ∃ α y, IsSplitGadget e N a a' κ α y (ev.comp (i.comp f)) (ev.comp x') ((Y * (k'⁻¹ * Γ * k).map i).map ev)
def PairWitnessExists : Prop := forAllRingData (degree18 := (PureShimuraBounds2.Y.affineLineGrading 15)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} e r _ => LocalHypotheses e → ∀ N (𝔞 : firstCoordsSubmodule r N) (P : CoordinateFamily e), Frame2 P 𝔞.h 𝔞.b → P.a ∈ levelCongruenceSet D p 3 →
  ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ x E, a.On2 (e.ι.comp x) P.y E → ∃ a' x' Q, 𝔞.ForwardStep a a' x x' P Q
def PairWitnessIntegral : Prop := forAllRingData (degree18 := (PureShimuraBounds2.Y.affineLineGrading 17)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} e r _ => LocalHypotheses e → ∀ N (𝔞 : firstCoordsSubmodule r N) (M : ℕ) (P Q : CoordinateFamily e), M.Coprime p → Frame2 P 𝔞.h 𝔞.b → 𝔞.FieldInequalityAt M P Q →
  P.a ∈ levelCongruenceSet D p 3 → Q.a ∈ levelCongruenceSet D p 3 → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ a' ∈ e.𝒜 (3 * M ^ 2), ∀ x E x' E', a.On2 x P.y E → a'.On2 x' Q.y E' →
    ∃ x₀ x₀', x = e.ι.comp x₀ ∧ x' = e.ι.comp x₀' ∧ 𝔞.ForwardStep a a' x₀ x₀' P Q
def PairRelationUniqueTarget : Prop := forAllRingData (degree18 := (PureShimuraBounds2.Y.affineLineGrading 21)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun e r _ => LocalHypotheses e → ∀ N (𝔞 : firstCoordsSubmodule r N) (P : CoordinateFamily e), Frame2 P 𝔞.h 𝔞.b → (∃ Q, 𝔞.HasLocalProductExpansion P Q) ∧
  ∀ Q Q', 𝔞.HasLocalProductExpansion P Q → 𝔞.HasLocalProductExpansion P Q' → Eq Q Q'
def SplitHeightDescent : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 5)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} e _ => LocalHypotheses e → ForAllLevels e fun {M} a O _ j φ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ κ ∈ levelCongruenceSet D p 3, ∀ (B : Type) [CommRing B]
  (i : e.W →+* B) (ψ : B →+* B) (β : B →+* PowerSeries O) (φ' : PowerSeries O →+* PowerSeries O) x x' G G' Γ Z, TorsionApproximation p B → Lift p ψ →
  IsSaturated2 p β → β.comp i = PowerSeries.C.comp j → φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (φ c)) → φ'.comp β = β.comp ψ →
  IsLiftedFrobeniusMatrix e a ψ x G → IsLiftedFrobeniusMatrix e a' ψ x' G' → IsUnit (weightOneMinor e.H e.μ G) → Pair p e.H e.μ ⊤ ψ (2 * N) G G' Γ → ActiveKeysBounded e.H e.μ ⊤ Z →
  isWeightTriangular e.H e.μ (ex e.H ((p : B) • Z) * Γ) → let β₀ := PowerSeries.constantCoeff.comp β
  hasSplitHeight a a' N κ j (β₀.comp x) (β₀.comp x') (Γ.map β₀) → hasSplitHeight a a' N κ i x x' Γ
def PairRelationDependsOnData : Prop := forAllRingData (degree18 := (PureShimuraBounds2.Y.affineLineGrading 12)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun e r _ => LocalHypotheses e → ∀ N (𝔞 𝔟 : firstCoordsSubmodule r N) P Q, 𝔞.b = 𝔟.b → 𝔞.h = 𝔟.h → 𝔞.h' = 𝔟.h' → 𝔞.HasLocalProductExpansion P Q → 𝔟.HasLocalProductExpansion P Q
def PairRelationMovesAlong : Prop := forAllRingData (degree18 := (PureShimuraBounds2.Y.affineLineGrading 15)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun e r _ => LocalHypotheses e → ∀ N (𝔞 : firstCoordsSubmodule r N) P Q P' Q' h h' G₀', 𝔞.HasLocalProductExpansion P Q → FormAlgebra P P' → FormAlgebra Q Q' → Frame2 P' h 𝔞.b →
  e.LocalCompatibility2 ⊤ 𝔞.b h' G₀' → e.sameIntegralCoset 𝔞.h' h' → Frame2 Q' (e.iteratedTwist 𝔞.b N h') 𝔞.b → ∃ 𝔟 : firstCoordsSubmodule r N, 𝔟.b = 𝔞.b ∧ 𝔟.h = h ∧ 𝔟.h' = h' ∧ 𝔟.HasLocalProductExpansion P' Q'
def FrameStability2 : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 15)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun e _ => ∀ (P : CoordinateFamily e) h b, (Frame2 P h b → (∃ G, e.LocalCompatibility2 ⊤ b h G) ∧ (∀ Q, Eq P Q → Frame2 Q h b) ∧
    (∀ η ∈ e.hImageMem4, Frame2 (P.rightMulA η) h b) ∧ ∀ N h' G, e.LocalCompatibility2 ⊤ b h' G → e.LocalCompatibility2 ⊤ b (e.iteratedTwist b N h') (G.map (e.frobeniusOnValuationRing ^ N : _ →+* _))) ∧
  ∀ h' G, CombinedMaskIndex P h b → e.sameIntegralCoset h h' → e.LocalCompatibility2 ⊤ b h' G → ∃ Q, FormAlgebra P Q ∧ Frame2 Q h' b
def PairRelationEquivariant : Prop := forAllRingData (degree18 := (PureShimuraBounds2.Y.affineLineGrading 19)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun e r _ => LocalHypotheses e → ∀ N (𝔞 : firstCoordsSubmodule r N) P Q, 𝔞.HasLocalProductExpansion P Q → (∀ η ∈ e.hImageMem4, 𝔞.HasLocalProductExpansion (P.rightMulA η) (Q.rightMulA η)) ∧
  ∀ g ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤, ∃ 𝔟 : firstCoordsSubmodule r N, 𝔟.b = g * 𝔞.b * (g.map e.σ)⁻¹ ∧ 𝔟.h' = g * 𝔞.h' ∧ 𝔟.HasLocalProductExpansion (P.survives g) (Q.survives g)
def PairRelationFrobeniusTwist : Prop := forAllRingData (degree18 := (PureShimuraBounds2.Y.affineLineGrading 12)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun e r _ => ∀ N (𝔞 : firstCoordsSubmodule r N) P Q P' Q', 𝔞.HasLocalProductExpansion P Q → HasBoundedDuplicationModel e.v.σ P P' → HasBoundedDuplicationModel e.v.σ Q Q' →
  ∃ 𝔟 : firstCoordsSubmodule r N, 𝔟.b = 𝔞.b.map e.σ ∧ 𝔟.h' = 𝔞.h'.map e.σ ∧ 𝔟.HasLocalProductExpansion P' Q'
def CloseModelsExist : Prop := forAllRingData (degree18 := (PureShimuraBounds2.Y.affineLineGrading 20)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {_ _ p _} e r c => LocalHypotheses e → ∀ N P h b h' Q Λ (Δ : IsUniformizerLike Λ P) (Δ' : IsUniformizerLike Λ Q), CombinedMaskIndex P h b → ComposedTransition r N P h' Q →
  e.modularRelationBound Λ e.μ b Δ.h → e.modularRelationBound Λ e.μ b h' → ∃ U U' ev altEval g, Δ.On2 (p ^ (-1 / (c * p ^ (N + 1)) : ℝ)) U ev 1 ∧
    Δ'.On2 (p ^ (-1 / (c * p ^ (N + 1)) : ℝ)) U' altEval g ∧ SingleStepContraction (p ^ (2 * N)) U U' ∧
      ∀ i j, e.v.ν (g i j) ≤ p ^ (2 * N) ∧ e.v.ν (g⁻¹ i j) ≤ p ^ (2 * N)
end PureShimura2.LatticeModel
