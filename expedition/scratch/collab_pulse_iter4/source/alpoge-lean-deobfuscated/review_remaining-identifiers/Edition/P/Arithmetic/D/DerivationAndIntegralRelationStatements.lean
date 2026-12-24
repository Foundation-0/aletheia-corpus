/- Reading edition
Defines statements relating implicit differentiation, specialization of root identities,
spanning derivations, tangent directions and bounded monic relations for logarithmic
derivatives.
-/

module
public import P.Vojta.S.ScaledEmbeddingGeneratorStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses
open Fintype (card)

def DerivationEvalFormula : Prop := ∀ (γ σ S : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] (s r : ℕ)
  (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (D : Derivation ℤ S S) (c : γ → S) (t : Fin s → S) (ϑ : S)
  (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)), evalCoeffPoly c t ϑ 𝒮.W = 0 →
  evalCoeffPoly c t ϑ (Polynomial.derivative 𝒮.W) ≠ 0 → D (evalCoeffPoly c t ϑ f) = 𝒮.residueRatio c t ϑ (Sum.elim (D ∘ c) (D ∘ t)) f

def GenericRootVanishingTransfer : Prop := ∀ (κ : Type) [Field κ] (s : ℕ) (W f : Polynomial (MvPolynomial (Fin s) κ)), W.Monic →
  (∀ ϑ : AlgebraicClosure (FractionRing (MvPolynomial (Fin s) κ)), Polynomial.aeval ϑ W = 0 →
    Polynomial.aeval ϑ f = 0) →
  ∀ (S : Type) [Field S] [Algebra κ S] (t : Fin s → S) (ϑ : S), W.eval₂ (aeval t).toRingHom ϑ = 0 →
    f.eval₂ (aeval t).toRingHom ϑ = 0

def DerivationSpanning : Prop := ∀ (γ σ Ω : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field Ω] [CharZero Ω]
  [IsAlgClosed Ω] (s r : ℕ) (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (c : γ → Ω) (t : Fin s → Ω) (ϑ : Ω), 𝒮.Regular2 c t ϑ →
  AlgebraicIndependent ℚ (𝒮.coord2 c t ϑ ∘ .inl) → ∃ (κ : IntermediateField ℚ Ω) (hc : ∀ k, c k ∈ κ)
    (D : Fin (card σ) → Derivation ℚ κ κ), κ.FG ∧ 𝒮.TangentDirectionsSpan c t ϑ fun b k => (D b ⟨c k, hc k⟩ : Ω)

def DerivationTangency : Prop := ∀ (γ σ Ω : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field Ω] [CharZero Ω]
  [IsAlgClosed Ω] (s r : ℕ) (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (e : Fin s ↪ σ)
  (c : γ → Ω) (κ : IntermediateField ℚ Ω) (hc : ∀ k, c k ∈ κ) (D : Derivation ℚ κ κ), κ.FG → 𝒮.IsStandard ρ c e →
  ∀ (S' : Type) [Field S'] [Algebra Ω S'] (t : Fin s → S') (ϑ : S'), 𝒮.Regular2 (algebraMap Ω S' ∘ c) t ϑ →
    𝒮.isScaledTangentDirection ρ (algebraMap Ω S' ∘ c) t ϑ fun k => algebraMap Ω S' (D ⟨c k, hc k⟩)

variable (a : ℕ) (G : ℕ → ℕ)

def LogDerivIntegralRelations : Prop := ∀ (γ σ Ω : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field Ω] [CharZero Ω]
  [IsAlgClosed Ω] (s r g : ℕ) (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → Ω)
  (κ : IntermediateField ℚ Ω) (hc : ∀ k, c k ∈ κ) (D : Derivation ℚ κ κ), κ.FG → s ≤ card σ → card σ + r ≤ a →
  𝒮.Size2 ρ g → ∃ q : (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin (G g) → MvPolynomial (Fin s → σ ⊕ Fin r) Ω,
    (∀ I l k, (q I l k).totalDegree ≤ G g) ∧
    ∀ (S' : Type) [Field S'] [Algebra Ω S'] (t : Fin s → S') (ϑ : S'), let c' := algebraMap Ω S' ∘ c
      𝒮.Regular2 c' t ϑ → ∀ I y, 𝒮.logDerivMinor c' t ϑ I ≠ 0 →
        let v := 𝒮.logDeriv4 c' t ϑ (Sum.elim (fun k => algebraMap Ω S' (D ⟨c k, hc k⟩)) y)
        (∀ j, v (I j) = 0) → ∀ l, v l ^ G g +
          ∑ k, aeval (fun I' => 𝒮.logDerivMinor c' t ϑ I' /
              𝒮.logDerivMinor c' t ϑ I) (q I l k) * v l ^ (k : ℕ) = 0

def DerivationSpanningAssembly : Prop := LogJacobianBounds.DualDerivationsExist2 → DerivationEvalFormula → DerivationSpanning
def DerivationTangencyAssembly : Prop := LogJacobianBounds.DualDerivationsExist2 →
    LogJacobianBounds.DerivationBasisExtensionality → DerivationEvalFormula →
  GenericRootVanishingTransfer → DerivationTangency
def IntegralRelationsAssembly : Prop := LogJacobianBounds.SeparatingLogValuation →
    LogJacobianBounds.DualDerivationsExist2 → LogJacobianBounds.DerivationBasisExtensionality →
  DerivationEvalFormula → GenericRootVanishingTransfer → ∀ a G G', ForwardStep a G G' →
      RationalExpressionDegreeBound a G → LogDerivIntegralRelations a G'

end ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated
