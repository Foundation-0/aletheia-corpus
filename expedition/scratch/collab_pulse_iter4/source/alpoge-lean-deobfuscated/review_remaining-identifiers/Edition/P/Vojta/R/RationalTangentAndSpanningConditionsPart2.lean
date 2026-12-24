/- Reading edition
Defines regularity and tangent derivative conditions for rational tangent systems and a
bounded alternative for transferring spanning to a rational point.
-/

module
public import P.Vojta.S.ScaledEmbeddingGeneratorStatementsPart2
public import P.Vojta.C.CoordinateRelationsFromPolynomialKernelsPart4

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open MvPolynomial NumberField StatementData ArithmeticCore.V.Vojta
open ArithmeticCore.V.Main7.SubstMap (subst RegularSystemExtension)
open Fintype (card)

namespace RationalTangentConditions

def jacobianMatrix {σ : Type} {r : ℕ} (𝓛 : RationalPolynomialData σ r) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ σ ⊕ Fin r) ℤ :=
  Sum.elim (fun i => rename (Sum.map id Sum.inl) (𝓛.R i)) 𝓛.ρ

def leftIndexEmbedding {σ : Type} {r : ℕ} (𝓛 : RationalPolynomialData σ r) : Fin 𝓛.s ↪ σ ⊕ Fin r :=
  𝓛.e.trans ⟨Sum.inl, Sum.inl_injective⟩

def RationalTangentRegularity : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : RationalPolynomialData σ r) (x : σ ⊕ Fin r → ℚ) V A,
  𝓛.FieldInequalityAt x V A → IsRegularSystemAt (Finset.univ.map (leftIndexEmbedding 𝓛)) (fun i => subst 𝓛.c (jacobianMatrix 𝓛 i)) x

def ScaledEmbeddingTangentIdentity : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : RationalPolynomialData σ r) (x : σ ⊕ Fin r → ℚ) V A
  (γ : Type) [Fintype γ] (𝒮 : ScaledEmbedding γ 𝓛.s (σ ⊕ Fin r)) (c : γ → ℚ) (j : 𝓛.γ → γ) (ϑ : ℚ), c ∘ j = 𝓛.c →
  𝓛.FieldInequalityAt x V A → 𝒮.Regular2 c (fun i => x (.inl (𝓛.e i))) ϑ → 𝒮.coord2 c (fun i => x (.inl (𝓛.e i))) ϑ = x →
  (∀ (S : Type) [CommRing S] [Algebra ℚ S] (t : Fin 𝓛.s → S) (θ : S), evalCoeffPoly (algebraMap ℚ S ∘ c) t θ 𝒮.W = 0 →
    IsUnit (evalCoeffPoly (algebraMap ℚ S ∘ c) t θ 𝒮.B) →
    let y := fun l => evalCoeffPoly (algebraMap ℚ S ∘ c) t θ (𝒮.A l) * Ring.inverse (evalCoeffPoly (algebraMap ℚ S ∘ c) t θ 𝒮.B)
    (∀ i, evaluationHom2 (algebraMap ℚ S ∘ c) y (rename (Sum.map j id) (jacobianMatrix 𝓛 i)) = 0 ∨ i ∈ Set.range (leftIndexEmbedding 𝓛)) ∧
      ∀ i, y (leftIndexEmbedding 𝓛 i) = t i) →
  ∀ i l, 𝒮.logDeriv4 c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim 0 (Pi.single i 1)) l = A i l / x l

def SpanningSpecializationAlternative2 : Prop := ∀ (a : ℕ) (G G' : ℕ → ℕ), ForwardStep a G G' → QuotientHeightBound G → BoundedInverseAtRoot G →
  ∀ (γ σ K : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field K] [Algebra ℚ K] (s r g : ℕ)
    (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (T : Fin s → K) (outerShift : K)
    (t : Fin s → ℚ) (ϑ : ℚ) (H : ℝ), card σ + r ≤ a → 𝒮.Size2 ρ (G g) → 1 ≤ H → (∀ k, ht (c k) ≤ G g * H) →
    AlgebraicIndependent ℚ T → evalCoeffPoly (algebraMap ℚ K ∘ c) T outerShift 𝒮.W = 0 →
    ArithmeticCore.V.Derivations2.IsMinimalForEvaluation (algebraMap ℚ K ∘ c) T outerShift 𝒮.W → 𝒮.Regular2 c t ϑ →
    ∀ (E : Type) [Field E] [CharZero E] (z : Fin (card σ) → γ → ℤ) (t₀ : Fin s → E) (hRatePos : E) (h : ℝ),
      (∀ b k, ht (z b k : ℚ) ≤ h) → 𝒮.Regular2 (algebraMap ℚ E ∘ c) t₀ hRatePos →
      𝒮.TangentDirectionsSpan (algebraMap ℚ E ∘ c) t₀ hRatePos (fun b k => (z b k : E)) →
        HasBoundedRelation (G' g) (G' g * (H + |h|)) t ∨ 𝒮.TangentDirectionsSpan c t ϑ fun b k => (z b k : ℚ)

end RationalTangentConditions
end ArithmeticCore.V.FourPointHypotheses
