/- Reading edition
States the interface propositions for the definability argument, covering closure of
specialisable predicates, the monic remainder criterion, root conditions, tangent and
integral equations, coefficient encoding, spanning, and the assembly implications.
-/

module
public import P.Arithmetic.I.IntegralityWitnessVariablesPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.UniformBoundsImplyCenteredGaussian
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses
open Fintype (card)

def specialisationClosure : Prop :=
  (∀ (γ ι : Type) (P : ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (ι → S) → Prop) (b b' : ℕ), b ≤ b' →
    BoundedExistentialPresentation P b → BoundedExistentialPresentation P b') ∧
  (∀ (γ ι : Type) (P Q : ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (ι → S) → Prop) (b : ℕ),
    (∀ (S : Type) [Field S] [CharZero S] (c : γ → S) (u : ι → S), P S c u ↔ Q S c u) → BoundedExistentialPresentation P b → BoundedExistentialPresentation Q b) ∧
  ∀ (γ ι J : Type) [Fintype J] (P : J → ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (ι → S) → Prop) (b : ℕ),
    (∀ j, BoundedExistentialPresentation (P j) b) → BoundedExistentialPresentation (fun S _ _ c u => ∀ j, P j S c u) ((card J + 1) * b)

def monicRootRemainderCriterion : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] (W f : Polynomial R), W.Monic →
  ((∀ (K : Type) [Field K] [Algebra R K] (ϑ : K), Polynomial.aeval ϑ W = 0 → Polynomial.aeval ϑ f = 0) ↔
    f ^ W.natDegree %ₘ W = 0)

def rootConditionDefinable : Prop := ∀ (γ ι : Type) (s b : ℕ) (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (D P : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ)), W.Monic → UnivariateCoefficientBound b W → UnivariateCoefficientBound b D →
  UnivariateCoefficientBound b P → ∃ (κ : Type) (_ : Fintype κ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), (∀ i, Bounded2 ((b + 2) ^ 4) (Y i)) ∧
    ∀ (S : Type) [Field S] (c : γ → S) (u : ι → S),
      ((∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
        evalCoeffPoly (algebraMap S S' ∘ c) t ϑ W = 0 → evalCoeffPoly (algebraMap S S' ∘ Sum.elim c u) t ϑ D ≠ 0 →
          evalCoeffPoly (algebraMap S S' ∘ Sum.elim c u) t ϑ P = 0) ↔ ∀ i, aeval (Sum.elim c u) (Y i) = 0)

def rootCriterionGivesDefinable : Prop := monicRootRemainderCriterion → rootConditionDefinable

def tangentRelationDefinable : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), IsGrowthFunction a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ]
  [DecidableEq σ] (s r n g : ℕ) (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), s ≤ card σ →
  (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.Size2 ρ g → ∀ (b : Fin (card σ)) (i : Fin r),
    ∃ D P : Polynomial (MvPolynomial ((γ ⊕ IntegralVars γ σ s r n) ⊕ Fin s) ℤ), UnivariateCoefficientBound (G g) D ∧
      UnivariateCoefficientBound (G g) P ∧ ∀ (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'] (c : γ → S)
        (u : IntegralVars γ σ s r n → S) (t : Fin s → S') (ϑ : S'),
        let c' := algebraMap S S' ∘ c
        let baseMap5 := algebraMap S S' ∘ Sum.elim c u
        ((𝒮.Regular2 c' t ϑ → ∑ l, aeval (𝒮.coord2 c' t ϑ) (pderiv l (ρ i)) *
            (𝒮.coord2 c' t ϑ l * 𝒮.logDeriv4 c' t ϑ (Sum.elim (algebraMap S S' ∘ directionVectors u b) 0) l) = 0) ↔
          (evalCoeffPoly c' t ϑ 𝒮.W = 0 → evalCoeffPoly baseMap5 t ϑ D ≠ 0 → evalCoeffPoly baseMap5 t ϑ P = 0))

def integralEquationDefinable : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), IsGrowthFunction a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ]
  [DecidableEq σ] (s r n g : ℕ) (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), s ≤ card σ →
  (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.Size2 ρ g →
  ∀ (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r),
    ∃ D P : Polynomial (MvPolynomial ((γ ⊕ IntegralVars γ σ s r n) ⊕ Fin s) ℤ), UnivariateCoefficientBound (G g) D ∧
      UnivariateCoefficientBound (G g) P ∧ ∀ (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'] (c : γ → S)
        (u : IntegralVars γ σ s r n → S) (t : Fin s → S') (ϑ : S'),
        let c' := algebraMap S S' ∘ c
        let baseMap5 := algebraMap S S' ∘ Sum.elim c u
        ((𝒮.Regular2 c' t ϑ → ∀ y, 𝒮.logDerivMinor c' t ϑ I ≠ 0 →
            let v := 𝒮.logDeriv4 c' t ϑ (Sum.elim (algebraMap S S' ∘ directionVectors u b) y)
            (∀ j, v (I j) = 0) → v l ^ n +
              ∑ k, aeval (fun I' => 𝒮.logDerivMinor c' t ϑ I' / 𝒮.logDerivMinor c' t ϑ I) (coeffPolys u b I l k) * v l ^ (k : ℕ) = 0) ↔
          (evalCoeffPoly c' t ϑ 𝒮.W = 0 → evalCoeffPoly baseMap5 t ϑ D ≠ 0 → evalCoeffPoly baseMap5 t ϑ P = 0))

def integralityDefinable : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), IsGrowthFunction a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ]
  (s r n g : ℕ) (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), s ≤ card σ →
  (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.Size2 ρ g →
    BoundedExistentialPresentation (fun S _ _ c (u : IntegralVars γ σ s r n → S) => integralityHolds 𝒮 ρ c n (directionVectors u) (coeffPolys u)) (G^[3] g)

def integralityAssembly : Prop := specialisationClosure → rootConditionDefinable → tangentRelationDefinable → integralEquationDefinable → integralityDefinable

def regularSpanningDefinable : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), IsGrowthFunction a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ]
  (s r n g : ℕ) (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), s ≤ card σ →
  (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.Size2 ρ g →
    BoundedExistentialPresentation (fun S _ _ c (u : IntegralVars γ σ s r n → S) =>
      𝒮.Regular2 c (basePointCoords u) (rootValue u) ∧ 𝒮.TangentDirectionsSpan c (basePointCoords u) (rootValue u) (directionVectors u)) (G g)

def coefficientEncodingSpec : Prop := ∀ (γ σ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S] (s r n : ℕ),
  (∀ (u : IntegralVars γ σ s r n → S) b I l k, (coeffPolys u b I l k).totalDegree ≤ n ∧
    ∀ α, (coeffPolys u b I l k).coeff α ∈ insert 0 (Set.range u)) ∧
  ∀ (z : Fin (card σ) → γ → S) (q : Fin (card σ) → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n →
    MvPolynomial (Fin s → σ ⊕ Fin r) S) (t₀ : Fin s → S) (hRatePos : S), (∀ b I l k, (q b I l k).totalDegree ≤ n) →
    ∃ u : IntegralVars γ σ s r n → S, directionVectors u = z ∧ coeffPolys u = q ∧ basePointCoords u = t₀ ∧ rootValue u = hRatePos

def generatorAssembly : Prop := specialisationClosure → coefficientEncodingSpec → regularSpanningDefinable → integralityDefinable →
  ∀ a G G', ForwardStep a G G' → generatorDataDefinable a G'

def standardRelationsDefinable : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), IsGrowthFunction a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ]
  (s r g : ℕ) (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (e : Fin s ↪ σ),
  card σ + r ≤ a → 𝒮.Size2 ρ g → ∃ (J : Type) (_ : Fintype J) (D P : J → Polynomial (MvPolynomial ((γ ⊕ Empty) ⊕ Fin s) ℤ)),
    (∀ j, UnivariateCoefficientBound (G g) (D j) ∧ UnivariateCoefficientBound (G g) (P j)) ∧ ∀ (S : Type) [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S),
      ((𝒮.Regular2 c t ϑ → (∀ i, aeval (𝒮.coord2 c t ϑ) (ρ i) = 0) ∧ ∀ j, 𝒮.coord2 c t ϑ (.inl (e j)) = t j) ↔
        ∀ j, evalCoeffPoly c t ϑ 𝒮.W = 0 → evalCoeffPoly (Sum.elim c Empty.elim) t ϑ (D j) ≠ 0 →
          evalCoeffPoly (Sum.elim c Empty.elim) t ϑ (P j) = 0)

def standardLocusAssembly : Prop := rootConditionDefinable → standardRelationsDefinable → ∀ a G G', ForwardStep a G G' → standardRegularLocusDefinable a G'

end ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.UniformBoundsImplyCenteredGaussian
