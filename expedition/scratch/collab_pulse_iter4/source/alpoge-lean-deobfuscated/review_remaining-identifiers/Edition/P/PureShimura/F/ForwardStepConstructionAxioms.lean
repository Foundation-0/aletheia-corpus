/- Reading edition
Introduces Frobenius gauge and transport predicates over power series and states axioms on
forward steps (existence, uniqueness, integrality, equivariance, Galois compatibility,
disc estimates) that jointly imply the step family statement.
-/

import P.PureShimura.F.FrobeniusLiftsAndPowerSeriesStrips
import P.PureShimura.R.ReductiveStructureReductionStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix MvPowerSeries

variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p}
section
variable {L : ℕ} (a a' : normProduct.GaussianRayAgreement e.w 𝒞 e.s L) {A : Type} [CommRing A]
def isFrobeniusGauge (φ : A →+* A) (G : SquareMatrix e.s.N A) (x : a.R →+* A) (k : SquareMatrix e.s.N A) : Prop :=
  ∃ φ₀, normProduct.Lift a φ₀ ∧ StructuralData p e.H e.μ ⊤ (e.selectCoordinateBlock a φ₀) φ G x k
def isParallelTransport (I : Ideal A) (x x' : a.R →+* A) (Y : SquareMatrix e.s.N A) : Prop := ∀ φ₀, IsPrimrecBoundedIndex e.H (e.selectCoordinateBlock a φ₀) I x x' Y
def IsFrameFactorization (P : CoordinateFamily e) (x : a.R →+* e.W) (h : SquareMatrix e.s.N e.K) (k : SquareMatrix e.s.N e.W) : Prop :=
  ∃ E₀, a.On2 (e.ι.comp x) P.y E₀ ∧ P.E = e.C (h * k.map e.W.subtype) * E₀
def hasSplitHeight (N : ℕ) (κ : SquareMatrix D.n (HasBoundedProjectiveCoords p)) (j : e.W →+* A) (x : a.R →+* A) (x'' : a'.R →+* A) (Γ : SquareMatrix e.s.N A) : Prop :=
  ∃ x' Y, isParallelTransport a' (Ideal.span {(p : A)}) x'' x' Y ∧ exponentialTransportMatrix e N a a' κ j x x' (Y * Γ)
variable (r : IsRegularCoweight e.toLoc)
def LiesOverIdeal (P : CoordinateFamily e) (h : SquareMatrix e.s.N e.K) (G : SquareMatrix e.s.N (FormalCoordinateData 1 e.W)) (f : a.R →+* FormalCoordinateData 1 e.W) (k : SquareMatrix e.s.N (FormalCoordinateData 1 e.W)) : Prop :=
  isFrobeniusGauge a r.φ₁ G f k ∧ IsFrameFactorization a P (constantCoeff.comp f) h (k.map constantCoeff)
def powerSeriesTransportCongruence (N : ℕ) (κ : SquareMatrix D.n (HasBoundedProjectiveCoords p)) (f : a.R →+* FormalCoordinateData 1 e.W) (f' : a'.R →+* FormalCoordinateData 1 e.W) (Γ : SquareMatrix e.s.N (FormalCoordinateData 1 e.W)) : Prop :=
  hasSplitHeight a a' N κ (r.ι.comp C) (r.ι.comp f) (r.ι.comp f') (Γ.map r.ι)
end
structure firstCoordsSubmodule (r : IsRegularCoweight e.toLoc) (N : ℕ) where
  b : SquareMatrix e.s.N e.K
  h : SquareMatrix e.s.N e.K
  h' : SquareMatrix e.s.N e.K
  G : SquareMatrix e.s.N (FormalCoordinateData 1 e.W)
  G' : SquareMatrix e.s.N (FormalCoordinateData 1 e.W)
  Γ : SquareMatrix e.s.N (FormalCoordinateData 1 e.W)
  ok : LiftedPairData e.toLoc r ⊤ N b h h' G G' Γ
def Frame2 (P : CoordinateFamily e) (h b : SquareMatrix e.s.N e.K) : Prop := ∃ k ∈ FiniteGrowthAlgebra.G e.H ⊤ e.W.toSubring, isWeightTriangular e.H e.μ k ∧ CombinedMaskIndex P (h * k) b
variable {r : IsRegularCoweight e.toLoc} {N : ℕ} (𝔞 : firstCoordsSubmodule r N)
def firstCoordsSubmodule.ForwardStep {L : ℕ} (a a' : normProduct.GaussianRayAgreement e.w 𝒞 e.s L) (x : a.R →+* e.W) (x' : a'.R →+* e.W) (P Q : CoordinateFamily e) : Prop :=
  a ∈ e.𝒜 L ∧ a' ∈ e.𝒜 L ∧ P.a ∈ levelCongruenceSet D p 3 ∧ Q.a ∈ levelCongruenceSet D p 3 ∧ ∃ f k f' k', constantCoeff.comp f = x ∧ constantCoeff.comp f' = x' ∧
    LiesOverIdeal a r P 𝔞.h 𝔞.G f k ∧ LiesOverIdeal a' r Q (e.iteratedTwist 𝔞.b N 𝔞.h') (𝔞.G'.map (r.φ₁ ^ N : _ →+* _)) f' k' ∧
    powerSeriesTransportCongruence a a' r N (Q.a * P.a⁻¹) f f' (k'⁻¹ * frobTwist r.φ₁ 𝔞.G 𝔞.Γ N * k)
def firstCoordsSubmodule.FieldInequalityAt (M : ℕ) (P Q : CoordinateFamily e) : Prop := ∃ P' Q' a a' x x', Eq P P' ∧ Eq Q Q' ∧ 𝔞.ForwardStep (L := 3 * M ^ 2) a a' x x' P' Q'
def firstCoordsSubmodule.HasLocalProductExpansion (P Q : CoordinateFamily e) : Prop := Frame2 P 𝔞.h 𝔞.b ∧ Frame2 Q (e.iteratedTwist 𝔞.b N 𝔞.h') 𝔞.b ∧ ∀ M : ℕ, M.Coprime p → 𝔞.FieldInequalityAt M P Q
variable (r) in
def ComposedTransition (N : ℕ) (P : CoordinateFamily e) (h' : SquareMatrix e.s.N e.K) (Q : CoordinateFamily e) : Prop := ∃ (𝔞 : firstCoordsSubmodule r N) (P₁ Q₁ : CoordinateFamily e), FormAlgebra P P₁ ∧ FormAlgebra Q₁ Q ∧
  (∃ h, CombinedMaskIndex Q h 𝔞.b) ∧ e.sameIntegralCoset h' 𝔞.h' ∧ 𝔞.HasLocalProductExpansion P₁ Q₁
def forAllDataAndStrips (Q : ∀ {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] (e : Environment D 𝒞 p), IsRegularCoweight e.toLoc → ℕ → Prop) : Prop :=
  forAllLargePrimeData fun e c => ∀ r, Q e r c

def congruenceTransferAlongCovers : Prop := forAllLargePrimeData fun e _ => ForAllLevels e fun {M} a O _ j φ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ c ∈ e.𝒜 M, ∀ η g κ x G (x' : c.R →+* O) Γ,
  normProduct.Over c a' η g 1 → IsLiftedFrobeniusMatrix e a φ x G → IsUnit (weightOneMinor e.H e.μ G) → pairConsistencyIndicator e c j x' →
  exponentialTransportMatrix e N a a' κ j x (x'.comp η) (g.1.map x' * Γ) → exponentialTransportMatrix e N a c κ j x x' Γ
def congruenceBaseChangeInvariance : Prop := forAllLargePrimeData fun {D _ p _} e _ => ∀ L N, ∀ a ∈ e.𝒜 L, ∀ a' ∈ e.𝒜 L, ∀ κ (A : Type) [CommRing A] (j : e.W →+* A) x x' Γ,
  (∀ (B : Type) [CommRing B] (β : A →+* B), (upperHalf e N a a' κ j x x' Γ → upperHalf e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β)) ∧
    (Function.Injective β → upperHalf e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β) → upperHalf e N a a' κ j x x' Γ) ∧
    (IsSaturated2 p β → IsRegular (p : B) → exponentialTransportMatrix e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β) → exponentialTransportMatrix e N a a' κ j x x' Γ)) ∧
  (exponentialTransportMatrix e N a a' κ j x x' Γ → (∀ (B : Type) [CommRing B] (β : A →+* B), exponentialTransportMatrix e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β)) ∧
    (TorsionApproximation p A → upperHalf e N a a' κ j x x' Γ ∧ isWeightTriangular e.H e.μ Γ) ∧ (∀ κ', congruentModAwayFromP L κ κ' → exponentialTransportMatrix e N a a' κ' j x x' Γ) ∧
    ∀ L' d, ∀ b ∈ e.𝒜 L', ∀ b' ∈ e.𝒜 L', ∀ η g α η' g' α', ∀ κ' ∈ levelCongruenceSet D p 3, Nat.Coprime d p → L' * d ^ 2 ∣ L → 3 ∣ L' → κ ∈ levelCongruenceSet D p 3 →
      normProduct.IsBoundedIsogeny D D d α → normProduct.IsBoundedIsogeny D D d α' → normProduct.Over a b η g α → normProduct.Over a' b' η' g' α' → κ' * auxWidth p α = auxWidth p α' * κ →
      exponentialTransportMatrix e N b b' κ' j (x.comp η) (x'.comp η') (g'.1.map x' * Γ * g⁻¹.1.map x))
def isogenyCompatibleStructures : Prop := forAllLargePrimeData fun {D _ p _} e _ => ∀ L L', ∀ a ∈ e.𝒜 L, ∀ b ∈ e.𝒜 L', ∀ η g α d, Nat.Coprime d p → normProduct.IsBoundedIsogeny D D d α →
  normProduct.Over a b η g α → ∀ (A : Type) [CommRing A] (x : a.R →+* A), (∀ φ G k, TorsionApproximation p A → Lift p φ →
    (isFrobeniusGauge a φ G x (k * g.1.map x) ↔ isFrobeniusGauge b φ G (x.comp η) k)) ∧ ∀ I (π : A) x' Y, isChartPlace p I π → AsympMonotone (Ideal.span {π}) x x' →
    isParallelTransport a I x x' Y → isParallelTransport b I (x.comp η) (x'.comp η) (g.1.map x' * Y * g⁻¹.1.map x)
def RepresentationIdentities : Prop := forAllLargePrimeData fun {D _ p _} e _ => (∀ L L', ∀ a ∈ e.𝒜 L, ∀ b ∈ e.𝒜 L', ∀ η g α x x₀, normProduct.Over a b η g α →
    RingHom.comp x η = e.ι.comp x₀ → ∃ x₁, x = e.ι.comp x₁) ∧
  ∀ (P : CoordinateFamily e) h b G₀, Frame2 P h b → e.LocalCompatibility2 ⊤ b h G₀ → P.a ∈ levelCongruenceSet D p 3 → ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ x E,
    a.On2 x P.y E → ∃ x₀ k, x = e.ι.comp x₀ ∧ IsFrameFactorization a P x₀ h k ∧ isFrobeniusGauge a e.frobeniusOnValuationRing G₀ x₀ k
def congruenceLiftsToTubes : Prop := forAllDataAndStrips fun {_ _ p _} e r _ => LocalHypotheses e → ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M), ∀ a' ∈ e.𝒜 (3 * M),
  ∀ N κ f f' Γ k k' j d, powerSeriesTransportCongruence a a' r N κ f f' (k'⁻¹ * Γ * k) → Upper p e.H ⊤ (2 * N) Γ → (∀ l ∈ ({k, k'} : Set _), isLatticeAutomorphism e.H ⊤ l ∧ isWeightTriangular e.H e.μ l) →
  r.AdmissibleTwist ⊤ j Γ → 2 * j ≤ d → ∀ (i : FormalCoordinateData 1 e.W →+* r.A d) (u π : r.A d), (r.A d).subtype.comp i = r.ι → u.1 = p * r.τ⁻¹.1 ^ d →
  π.1 = p * r.τ⁻¹.1 ^ j → ∃ x' Y, AsympMonotone (Ideal.span {π}) (i.comp f') x' ∧ isParallelTransport a' (Ideal.span {u}) (i.comp f') x' Y ∧
    exponentialTransportMatrix e N a a' κ (r.ι.comp C) (r.ι.comp f) ((r.A d).subtype.comp x') ((Y * (k'⁻¹ * Γ * k).map i).map (r.A d).subtype) ∧
    ∀ t ev, r.consistentBlockSum d t ev → ∃ α y, IsSplitGadget e N a a' κ α y (ev.comp (i.comp f)) (ev.comp x') ((Y * (k'⁻¹ * Γ * k).map i).map ev)
def TransitionExistenceStatement : Prop := forAllDataAndStrips fun {D _ p _} e r _ => LocalHypotheses e → ∀ N (𝔞 : firstCoordsSubmodule r N) (P : CoordinateFamily e), Frame2 P 𝔞.h 𝔞.b → P.a ∈ levelCongruenceSet D p 3 →
  ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ x E, a.On2 (e.ι.comp x) P.y E → ∃ a' x' Q, 𝔞.ForwardStep a a' x x' P Q
def forwardStepStability : Prop := forAllDataAndStrips fun {D _ p _} e r _ => ∀ N (𝔞 : firstCoordsSubmodule r N) L, ∀ a a' x x' P Q, 𝔞.ForwardStep (L := 3 * L) a a' x x' P Q → L.Coprime p →
  (∀ L' d, ∀ b ∈ e.𝒜 (3 * L'), ∀ b' ∈ e.𝒜 (3 * L'), ∀ η g α η' g' α' θ (P' Q' : CoordinateFamily e), Nat.Coprime d p → L' * d ^ 2 ∣ L →
    normProduct.IsBoundedIsogeny D D d α → normProduct.IsBoundedIsogeny D D d α' → normProduct.Over a b η g α → normProduct.Over a' b' η' g' α' → P'.a ∈ levelCongruenceSet D p 3 → Q'.a ∈ levelCongruenceSet D p 3 →
    P'.y = normProduct.translateWitt α P.y ∧ P'.a = auxWidth p α * P.a * θ ∧ P'.E * normProduct.ratMatrixToComplex α = P.E → Q'.y = normProduct.translateWitt α' Q.y ∧ Q'.a = auxWidth p α' * Q.a * θ ∧
    Q'.E * normProduct.ratMatrixToComplex α' = Q.E → 𝔞.ForwardStep b b' (x.comp η) (x'.comp η') P' Q') ∧
  (∀ c ∈ e.𝒜 (3 * L), ∀ η g x'' E, normProduct.Over c a' η g 1 → RingHom.comp x'' η = x' → c.On2 (e.ι.comp x'') Q.y E → 𝔞.ForwardStep a c x x'' P Q) ∧
  ∀ k ∈ levelCongruenceSet D p (3 * L), 𝔞.ForwardStep a a' x x' P (Q.rightMulA k)
def forwardStepUniqueness : Prop := forAllDataAndStrips fun {D _ p _} e r _ => LocalHypotheses e → ∀ N (𝔞 : firstCoordsSubmodule r N) L a a₁ a₂ x x₁ x₂ P Q₁ Q₂, L.Coprime p →
  𝔞.ForwardStep (L := 3 * L) a a₁ x x₁ P Q₁ → 𝔞.ForwardStep a a₂ x x₂ P Q₂ → ∃ k ∈ levelCongruenceSet D p (3 * L), Eq Q₁ (Q₂.rightMulA k)
def forwardStepIntegrality : Prop := forAllDataAndStrips fun {D _ p _} e r _ => LocalHypotheses e → ∀ N (𝔞 : firstCoordsSubmodule r N) (M : ℕ) (P Q : CoordinateFamily e), M.Coprime p → Frame2 P 𝔞.h 𝔞.b → 𝔞.FieldInequalityAt M P Q →
  P.a ∈ levelCongruenceSet D p 3 → Q.a ∈ levelCongruenceSet D p 3 → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ a' ∈ e.𝒜 (3 * M ^ 2), ∀ x E x' E', a.On2 x P.y E → a'.On2 x' Q.y E' →
    ∃ x₀ x₀', x = e.ι.comp x₀ ∧ x' = e.ι.comp x₀' ∧ 𝔞.ForwardStep a a' x₀ x₀' P Q
def ExistsUniqueTransitionStatement : Prop := forAllDataAndStrips fun e r _ => LocalHypotheses e → ∀ N (𝔞 : firstCoordsSubmodule r N) (P : CoordinateFamily e), Frame2 P 𝔞.h 𝔞.b → (∃ Q, 𝔞.HasLocalProductExpansion P Q) ∧
  ∀ Q Q', 𝔞.HasLocalProductExpansion P Q → 𝔞.HasLocalProductExpansion P Q' → Eq Q Q'
def ProjectedTransportBound : Prop := forAllLargePrimeData fun {D _ p _} e _ => LocalHypotheses e → ForAllLevels e fun {M} a O _ j φ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ κ ∈ levelCongruenceSet D p 3, ∀ (B : Type) [CommRing B]
  (i : e.W →+* B) (ψ : B →+* B) (β : B →+* PowerSeries O) (φ' : PowerSeries O →+* PowerSeries O) x x' G G' Γ Z, TorsionApproximation p B → Lift p ψ →
  IsSaturated2 p β → β.comp i = PowerSeries.C.comp j → φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (φ c)) → φ'.comp β = β.comp ψ →
  IsLiftedFrobeniusMatrix e a ψ x G → IsLiftedFrobeniusMatrix e a' ψ x' G' → IsUnit (weightOneMinor e.H e.μ G) → Pair p e.H e.μ ⊤ ψ (2 * N) G G' Γ → ActiveKeysBounded e.H e.μ ⊤ Z →
  isWeightTriangular e.H e.μ (ex e.H ((p : B) • Z) * Γ) → let β₀ := PowerSeries.constantCoeff.comp β
  hasSplitHeight a a' N κ j (β₀.comp x) (β₀.comp x') (Γ.map β₀) → hasSplitHeight a a' N κ i x x' Γ
def stepDependsOnlyOnData : Prop := forAllDataAndStrips fun e r _ => LocalHypotheses e → ∀ N (𝔞 𝔟 : firstCoordsSubmodule r N) P Q, 𝔞.b = 𝔟.b → 𝔞.h = 𝔟.h → 𝔞.h' = 𝔟.h' → 𝔞.HasLocalProductExpansion P Q → 𝔟.HasLocalProductExpansion P Q
def transferAcrossDomain : Prop := forAllDataAndStrips fun e r _ => LocalHypotheses e → ∀ N (𝔞 : firstCoordsSubmodule r N) P Q P' Q' h h' G₀', 𝔞.HasLocalProductExpansion P Q → FormAlgebra P P' → FormAlgebra Q Q' → Frame2 P' h 𝔞.b →
  e.LocalCompatibility2 ⊤ 𝔞.b h' G₀' → e.sameIntegralCoset 𝔞.h' h' → Frame2 Q' (e.iteratedTwist 𝔞.b N h') 𝔞.b → ∃ 𝔟 : firstCoordsSubmodule r N, 𝔟.b = 𝔞.b ∧ 𝔟.h = h ∧ 𝔟.h' = h' ∧ 𝔟.HasLocalProductExpansion P' Q'
def Level3FrobFrameTransfer : Prop := forAllLargePrimeData fun e _ => ∀ (P : CoordinateFamily e) h b, (Frame2 P h b → (∃ G, e.LocalCompatibility2 ⊤ b h G) ∧ (∀ Q, Eq P Q → Frame2 Q h b) ∧
    (∀ η ∈ e.hImageMem4, Frame2 (P.rightMulA η) h b) ∧ ∀ N h' G, e.LocalCompatibility2 ⊤ b h' G → e.LocalCompatibility2 ⊤ b (e.iteratedTwist b N h') (G.map (e.frobeniusOnValuationRing ^ N : _ →+* _))) ∧
  ∀ h' G, CombinedMaskIndex P h b → e.sameIntegralCoset h h' → e.LocalCompatibility2 ⊤ b h' G → ∃ Q, FormAlgebra P Q ∧ Frame2 Q h' b
def stepEquivariance : Prop := forAllDataAndStrips fun e r _ => LocalHypotheses e → ∀ N (𝔞 : firstCoordsSubmodule r N) P Q, 𝔞.HasLocalProductExpansion P Q → (∀ η ∈ e.hImageMem4, 𝔞.HasLocalProductExpansion (P.rightMulA η) (Q.rightMulA η)) ∧
  ∀ g ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤, ∃ 𝔟 : firstCoordsSubmodule r N, 𝔟.b = g * 𝔞.b * (g.map e.σ)⁻¹ ∧ 𝔟.h' = g * 𝔞.h' ∧ 𝔟.HasLocalProductExpansion (P.survives g) (Q.survives g)
def stepGaloisCompatibility : Prop := forAllDataAndStrips fun e r _ => ∀ N (𝔞 : firstCoordsSubmodule r N) P Q P' Q', 𝔞.HasLocalProductExpansion P Q → HasBoundedDuplicationModel e.v.σ P P' → HasBoundedDuplicationModel e.v.σ Q Q' →
  ∃ 𝔟 : firstCoordsSubmodule r N, 𝔟.b = 𝔞.b.map e.σ ∧ 𝔟.h' = 𝔞.h'.map e.σ ∧ 𝔟.HasLocalProductExpansion P' Q'
def stepDiscProximity : Prop := forAllDataAndStrips fun {_ _ p _} e r c => LocalHypotheses e → ∀ N P h b h' Q Λ (Δ : IsUniformizerLike Λ P) (Δ' : IsUniformizerLike Λ Q), CombinedMaskIndex P h b → ComposedTransition r N P h' Q →
  e.modularRelationBound Λ e.μ b Δ.h → e.modularRelationBound Λ e.μ b h' → ∃ U U' ev altEval g, Δ.On2 (p ^ (-1 / (c * p ^ (N + 1)) : ℝ)) U ev 1 ∧
    Δ'.On2 (p ^ (-1 / (c * p ^ (N + 1)) : ℝ)) U' altEval g ∧ SingleStepContraction (p ^ (2 * N)) U U' ∧
      ∀ i j, e.v.ν (g i j) ≤ p ^ (2 * N) ∧ e.v.ν (g⁻¹ i j) ≤ p ^ (2 * N)
def stepFamilyReduction : Prop := FiniteGrowthAlgebra.BoundedSeminormKernelGenerators → boundedFiberWitnesses → RetractionForLocalCharts → StripDataExists → transcendentalRatioDiscVariation → tubeRelationProperties → galoisConjugationProperties → Level3FrobFrameTransfer → ExistsUniqueTransitionStatement → stepDependsOnlyOnData → transferAcrossDomain → stepEquivariance → stepGaloisCompatibility → stepDiscProximity → HasModel2

end PureShimura2.LatticeModel
