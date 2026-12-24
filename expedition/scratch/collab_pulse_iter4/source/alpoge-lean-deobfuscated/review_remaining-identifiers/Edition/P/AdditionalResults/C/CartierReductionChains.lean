/- Reading edition
States reduction modulo primes of certified subfamilies under Cartier-type operators,
builds Frobenius-compatible chains of submodules, and propagates reduction span conditions
to products, assembled into a mod p span witness.
-/

import P.AdditionalResults.M.ModPSpanWitnessesAndAnalyticLifts

set_option autoImplicit false
noncomputable section
namespace UniformBounds2
open IntermediateField GT BoundContext Submodule Set Filter
open DerivationHeights.Frame2 (Frame2 IsCartierOperator2 primesAtTop upperThreshold residueImage2 Corresponds residueImageSpan)
open DerivationHeights.ModPReduction (boundedStrip ValuationFamily IntegralChangeOfBasis)
open Coordinates4 (Qbar)
section
variable {Ω R L τ κ I : Type} [Field Ω] [Field R] [Field L] [Algebra Qbar Ω] [Algebra Ω R] [Algebra Qbar R] [Algebra Ω L] [Algebra Qbar L] [Fintype τ] [Fintype κ] [Fintype I]
  [DecidableEq τ] [DecidableEq κ] (W : ValuationFamily Qbar)
def consistentBlockSum (t : τ → Ω) (y : κ → R) (m N : ℕ) (P : ∀ p [Corresponds (W Ω p) (W R p)], (upperThreshold (W R p) →+ upperThreshold (W R p)) → ℕ → Prop) : Prop :=
  ∀ᶠ p in primesAtTop, ∀ [Corresponds (W Ω p) (W R p)] C j J, IsCartierOperator2 p (residueImage2 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C → p = m * j + 1 → J + N = (m - 1) * j + 1 → P p C J
def exists_finite_orbit_representatives2 (V : Submodule Ω R) (p : ℕ) (F : Set (upperThreshold (W R p))) : Set R := {g | g ∈ V ∧ g ∈ W R p ∧ residueImage2 _ g ∈ F}
def ReductionSpanGenerated (ι : I → R →ₐ[Ω] L) (p : ℕ) (F : Set R) (M : Set L) : Prop := ∀ [Corresponds (W Ω p) (W L p)] (T : Submodule (upperThreshold (W Ω p)) (upperThreshold (W L p))),
  T = span _ {a | ∃ g : I → R, (∀ i, g i ∈ F) ∧ a = residueImage2 _ (∏ i, ι i (g i))} → T ≤ span _ {a | a ∈ T ∧ a ∈ residueImage2 (W L p) '' M}
def FrobeniusFiltrationStable (t : τ → Ω) (y : κ → R) (m N ρ : ℕ) (V : Submodule Ω R) (K : ℕ → Submodule Ω R) : Prop :=
  consistentBlockSum W t y m N fun p _ C J => ∀ i ≤ ρ, ∀ g ∈ residueImageSpan (W Ω p) (W R p) V ^ (J - i) * residueImageSpan _ _ (K i), C g ∈ residueImageSpan (W Ω p) (W R p) V
def CartierCompatible (t : τ → Ω) (y : κ → R) (m N : ℕ) (E K : Submodule Ω R) : Prop :=
  consistentBlockSum W t y m N fun p _ C J => CartierImageCondition p (residueImage2 _ ∘ y) C (residueImageSpan (W Ω p) (W R p) E ^ J * residueImageSpan _ _ K) (residueImageSpan _ _ E)
end
def CertificateSameWeightHeight : Prop := ForAllTranscendenceBases Qbar fun Ω R _ κ _ _ _ _ _ _ _ _ _ _ t y D => ∀ W, IntegralChangeOfBasis W → ∀ M (x : Fin M → R) θ e N l (K : Submodule Ω R), UniformBoundCertificate Ω y (D ·) x θ e N →
  ∀ m, m = e * (Fintype.card κ + 2) + 1 → ∀ d ∈ toFamily2 Ω x ^ (m * l), d ≠ 0 → θ ^ (m * l) * d ∈ K → CartierCompatible W t y m (e * l) (SubFamily Ω (D ·) x θ (Fintype.card κ + 2) 1) K
def ConstancyOfGeneralTypeSubfields : Prop := ForAllTranscendenceBases Qbar fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ W, IntegralChangeOfBasis W → ∀ m > 1, ∀ N ρ (V : Submodule Ω R) (K : ℕ → Submodule Ω R), V.FG → (∀ g, g ∈ V ↔ TaggedIndex D m (fun _ => 1) g) →
  (∀ i ≤ ρ, (K i).FG ∧ ∀ g ∈ K i, TaggedIndex D (m * (N + i)) (fun _ => 1) g) → FrobeniusFiltrationStable W t y m N ρ V K
def FrobeniusChainConstruction : Prop := ForAllTranscendenceBases Qbar fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => ∀ W, IntegralChangeOfBasis W → ∀ m > 1, ∀ N ρ (E V : Submodule Ω R) K D', TranscendenceBasisWithDualDerivations (k := Qbar) (Sum.elim (algebraMap Ω R ∘ t) y) D' →
  V.FG → Module.finrank Ω V < ρ → E ≤ V → ImportedChain (D' <| .inl ·) V K ρ → FrobeniusFiltrationStable W t y m N ρ V K → CartierCompatible W t y m N E (K 0) →
  consistentBlockSum W t y m N fun p _ C J => ∃ (F : ℕ → Submodule (upperThreshold (W Ω p)) (upperThreshold (W R p))) (n : ℕ → ℕ), F 0 = residueImageSpan _ _ E ∧ ∀ a, n a ≤ ρ ∧ residueImageSpan _ _ E ≤ F a ∧ F a ≤ residueImageSpan _ _ V ∧
    IsRightInvertible p (residueImage2 _ ∘ y) C (F a ^ (J - n a) * residueImageSpan _ _ (K (n a))) (F (a + 1)) ∧ (ρ ≤ a → F a = F ρ)
def ReductionSpanPropagation : Prop := ForAllTranscendenceBases Qbar fun Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y _ => ∀ W, IntegralChangeOfBasis W → ∀ (I : Type) [Fintype I] [DecidableEq I], ForAllIndependentEmbeddings Qbar Ω R I fun L _ _ _ _ ι =>
  ∀ (V : Submodule Ω R) (M : Submodule Qbar L), V.FG → M.FG → (∀ E ≤ V, span Ω M = ∏ i, E.map (ι i).toLinearMap →
    ∀ᶠ p in primesAtTop, ∀ [Corresponds (W Ω p) (W R p)], ReductionSpanGenerated W ι p (exists_finite_orbit_representatives2 W V p (residueImageSpan (W Ω p) (W R p) E)) M) ∧
  ∀ m > 1, ∀ N ρ c l (b : Fin l → Ω) K (𝒦 : ℕ → Submodule Qbar L), range t ⊆ range b → FrobeniusFiltrationStable W t y m N ρ V K →
    (∀ i ≤ ρ, (K i).FG ∧ (𝒦 i).FG ∧ span Ω (𝒦 i) = ∏ j, (K i).map (ι j).toLinearMap ∧ ∃ c', ∀ g ∈ 𝒦 i, Good Qbar t y ι (m * (N + i)) c' b g) →
    (∀ g ∈ M, Good Qbar t y ι m c b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) → ∃ M' : Submodule Qbar L, M'.FG ∧
      (∀ g ∈ M', Good Qbar t y ι m (max (c - 1) ((Fintype.card τ + 1) * m)) b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧
      consistentBlockSum W t y m N fun p _ C J => ∀ i ≤ ρ, ∀ F ≤ residueImageSpan (W Ω p) (W R p) V, ∀ F' ≤ residueImageSpan (W Ω p) (W R p) V, IsRightInvertible p (residueImage2 _ ∘ y) C (F ^ (J - i) * residueImageSpan _ _ (K i)) F' →
        ReductionSpanGenerated W ι p (exists_finite_orbit_representatives2 W V p F) M → ReductionSpanGenerated W ι p (exists_finite_orbit_representatives2 W V p F') M'
def ReductionSpanAssembly : Prop := DualDerivationsAndJacobianChange → localJacobianBoundProperties → GenericCompositumExists → GeneralTypeHasCertificate → CertificateBoundsSubFamily → SubFamilyProductsHaveGrowth → TaggedSpanBound → DimensionGrowthBound → CertificateSameWeightHeight → ConstancyOfGeneralTypeSubfields → FrobeniusChainConstruction → ReductionSpanPropagation → ModPSpanWitness
end UniformBounds2
