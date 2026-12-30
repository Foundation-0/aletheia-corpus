module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.NormalFields

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Normal
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four
open Fintype (card)

def DerivationSlope : Prop := ∀ (γ σ S : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] (s r : ℕ)
  (𝒮 : Sheet γ s (σ ⊕ Fin r)) (D : Derivation ℤ S S) (c : γ → S) (t : Fin s → S) (ϑ : S)
  (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)), evalRoot c t ϑ 𝒮.W = 0 →
  evalRoot c t ϑ (Polynomial.derivative 𝒮.W) ≠ 0 → D (evalRoot c t ϑ f) = 𝒮.slope c t ϑ (Sum.elim (D ∘ c) (D ∘ t)) f

def RootsSpecialise : Prop := ∀ (κ : Type) [Field κ] (s : ℕ) (W f : Polynomial (MvPolynomial (Fin s) κ)), W.Monic →
  (∀ ϑ : AlgebraicClosure (FractionRing (MvPolynomial (Fin s) κ)), Polynomial.aeval ϑ W = 0 →
    Polynomial.aeval ϑ f = 0) →
  ∀ (S : Type) [Field S] [Algebra κ S] (t : Fin s → S) (ϑ : S), W.eval₂ (aeval t).toRingHom ϑ = 0 →
    f.eval₂ (aeval t).toRingHom ϑ = 0

def SpanningDirections : Prop := ∀ (γ σ Ω : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field Ω] [CharZero Ω]
  [IsAlgClosed Ω] (s r : ℕ) (𝒮 : Sheet γ s (σ ⊕ Fin r)) (c : γ → Ω) (t : Fin s → Ω) (ϑ : Ω), 𝒮.Regular c t ϑ →
  AlgebraicIndependent ℚ (𝒮.coord c t ϑ ∘ .inl) → ∃ (κ : IntermediateField ℚ Ω) (hc : ∀ k, c k ∈ κ)
    (D : Fin (card σ) → Derivation ℚ κ κ), κ.FG ∧ 𝒮.Spanning c t ϑ fun b k => (D b ⟨c k, hc k⟩ : Ω)

def TangentialDirections : Prop := ∀ (γ σ Ω : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field Ω] [CharZero Ω]
  [IsAlgClosed Ω] (s r : ℕ) (𝒮 : Sheet γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (e : Fin s ↪ σ)
  (c : γ → Ω) (κ : IntermediateField ℚ Ω) (hc : ∀ k, c k ∈ κ) (D : Derivation ℚ κ κ), κ.FG → 𝒮.Valid ρ c e →
  ∀ (S' : Type) [Field S'] [Algebra Ω S'] (t : Fin s → S') (ϑ : S'), 𝒮.Regular (algebraMap Ω S' ∘ c) t ϑ →
    𝒮.Tangential ρ (algebraMap Ω S' ∘ c) t ϑ fun k => algebraMap Ω S' (D ⟨c k, hc k⟩)

variable (a : ℕ) (G : ℕ → ℕ)

def IntegralDirections : Prop := ∀ (γ σ Ω : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field Ω] [CharZero Ω]
  [IsAlgClosed Ω] (s r g : ℕ) (𝒮 : Sheet γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → Ω)
  (κ : IntermediateField ℚ Ω) (hc : ∀ k, c k ∈ κ) (D : Derivation ℚ κ κ), κ.FG → s ≤ card σ → card σ + r ≤ a →
  𝒮.Size ρ g → ∃ q : (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin (G g) → MvPolynomial (Fin s → σ ⊕ Fin r) Ω,
    (∀ I l k, (q I l k).totalDegree ≤ G g) ∧
    ∀ (S' : Type) [Field S'] [Algebra Ω S'] (t : Fin s → S') (ϑ : S'), let c' := algebraMap Ω S' ∘ c
      𝒮.Regular c' t ϑ → ∀ I y, 𝒮.minor c' t ϑ I ≠ 0 →
        let v := 𝒮.logSlope c' t ϑ (Sum.elim (fun k => algebraMap Ω S' (D ⟨c k, hc k⟩)) y)
        (∀ j, v (I j) = 0) → ∀ l, v l ^ G g +
          ∑ k, aeval (fun I' => 𝒮.minor c' t ϑ I' / 𝒮.minor c' t ϑ I) (q I l k) * v l ^ (k : ℕ) = 0

def SpanningDirectionsOf : Prop := Bertini.DualDerivations → DerivationSlope → SpanningDirections
def TangentialDirectionsOf : Prop := Bertini.DualDerivations → Bertini.DerivationExt → DerivationSlope →
  RootsSpecialise → TangentialDirections
def IntegralDirectionsOf : Prop := Bertini.LogPlace → Bertini.DualDerivations → Bertini.DerivationExt →
  DerivationSlope → RootsSpecialise → ∀ a G G', Step a G G' → IntegralDegree a G → IntegralDirections a G'

end AbcNumberFields.Extra.Towers.Normal
