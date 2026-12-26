/- Reading edition
Formulates characteristic-p operator bounds, scaled initial submodules, stabilizing
reduction chains, and fiber-power span propagation across primes, together with assembly
implications into the global reduction bundle and downstream targets.
-/

import P.AdditionalResults.V.ValuationControlAssignments
import P.AdditionalResults.C.CartierReductionChains

set_option autoImplicit false
noncomputable section
namespace UniformBounds2
open IntermediateField GT BoundContext Submodule Set Filter
open DerivationHeights.Frame2 (Frame2 IsCartierOperator2 primesAtTop upperThreshold residueImage2 Corresponds residueImageSpan)
open DerivationHeights.ModPReduction (boundedStrip ValuationFamily IntegralChangeOfBasis)
open Coordinates4 (Qbar)
def CharPOperatorInitBound : Prop := ForAllPrimeFrameData fun p _ Ω R _ κ _ _ _ _ _ _ _ _ _ _ _ y D C => ∀ M n b l N (x : Fin M → R) (s : Fin n → R) (X : Fin b → R) (e : Fin b → Fin l → R) h (θ d : R) (m c a q j J : ℕ),
  FactoredFrameData (k := Ω) y (D <| .inr ·) x m s X e h N → (∀ i, θ * x i ∈ toFamily2 Ω s ^ c) → d ≠ 0 → 0 < m → a = l + 2 + N → p = m * (c * a + 1) * j + 1 →
  J + m * c * q = (m * (c * a + 1) - 1) * j + 1 → m * q ≤ a * j → (∀ i, ∃ (P : MvPolynomial κ Ω) (γ : κ →₀ ℕ) (A B : ℕ), γ ∈ P.support ∧ P.totalDegree < p ∧ B ≤ j ∧
    A + m * (c * a + 1) * q ≤ p ∧ X i ^ A * (∏ j, e i j) ^ B * (X i ^ (m * (c * a + 1) * q) * MvPolynomial.aeval (h i) P / (d * ∏ a, h i a ^ γ a)) ∈ toFamily2 Ω x ^ A) →
  CartierImageCondition p y C ((span Ω {θ ^ a} * toFamily2 Ω s * toFamily2 Ω x ^ a) ^ J * span Ω {θ ^ (m * (c * a + 1) * q) * d}) (span Ω {θ ^ a} * toFamily2 Ω s * toFamily2 Ω x ^ a)
def ExistsScaledInitSubmodule : Prop := ForAllEmbeddedDomainCoordinates Qbar fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D _ => ∀ W, IntegralChangeOfBasis W → ∀ m > 0, ∀ n (s : Fin n → R), s ≠ 0 → (∀ i, UniformLevelControl D m (s i)) → RatiosGenerate Ω (range s) →
  ∃ (M a c : ℕ) (x : Fin M → R) (θ : R), insert 1 (range y) ⊆ range x ∧ adjoin Ω (range x) = ⊤ ∧ θ ≠ 0 ∧ 0 < a ∧ 0 < c ∧ (∀ i, θ * x i ∈ toFamily2 Ω s ^ c) ∧
    ∀ q, ∀ d ≠ (0 : R), ∀ K : Submodule Ω R, θ ^ (m * (c * a + 1) * q) * d ∈ K → CartierCompatible W t y (m * (c * a + 1)) (m * c * q) (span Ω {θ ^ a} * toFamily2 Ω s * toFamily2 Ω x ^ a) K
def FrobeniusPowerStability : Prop := ForAllEmbeddedDomainCoordinates Qbar fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D μ => ∀ W, IntegralChangeOfBasis W → ∀ m > 1, ∀ N ρ (V : Submodule Ω R) (K : ℕ → Submodule Ω R), V.FG → (∀ g, g ∈ V ↔ AdaptedHeightBound D μ.one2 m (fun _ => 1) g) →
  (∀ i ≤ ρ, (K i).FG ∧ ∀ g ∈ K i, AdaptedHeightBound D μ.one2 (m * (N + i)) (fun _ => 1) g) → FrobeniusFiltrationStable W t y m N ρ V K
def FrobeniusFiltrationChain : Prop := ForAllEmbeddedDomainCoordinates Qbar fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ _ => ∀ W, IntegralChangeOfBasis W → ∀ m > 1, ∀ N ρ (E V : Submodule Ω R) K D', TranscendenceBasisWithDualDerivations (k := Qbar) (Sum.elim (algebraMap Ω R ∘ t) y) D' →
  V.FG → Module.finrank Ω V < ρ → E ≤ V → ImportedChain (D' <| .inl ·) V K ρ → FrobeniusFiltrationStable W t y m N ρ V K → CartierCompatible W t y m N E (K 0) →
  consistentBlockSum W t y m N fun p _ C J => ∃ (F : ℕ → Submodule (upperThreshold (W Ω p)) (upperThreshold (W R p))) (n : ℕ → ℕ), F 0 = residueImageSpan _ _ E ∧ ∀ a, n a ≤ ρ ∧ residueImageSpan _ _ E ≤ F a ∧ F a ≤ residueImageSpan _ _ V ∧
    IsRightInvertible p (residueImage2 _ ∘ y) C (F a ^ (J - n a) * residueImageSpan _ _ (K (n a))) (F (a + 1)) ∧ (ρ ≤ a → F a = F ρ)
def FiberPowerReductionPropagation : Prop := ForAllEmbeddedDomainCoordinates Qbar fun Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y _ μ => ∀ W, IntegralChangeOfBasis W → ∀ (I : Type) [Fintype I] [DecidableEq I], ForAllIndependentEmbeddings Qbar Ω R I fun L _ _ _ _ ι =>
  ∀ (V : Submodule Ω R) (M : Submodule Qbar L), V.FG → M.FG → (∀ E ≤ V, span Ω M = ∏ i, E.map (ι i).toLinearMap →
    ∀ᶠ p in primesAtTop, ∀ [Corresponds (W Ω p) (W R p)], ReductionSpanGenerated W ι p (exists_finite_orbit_representatives2 W V p (residueImageSpan (W Ω p) (W R p) E)) M) ∧
  ∀ m > 1, ∀ N ρ c l (b : Fin l → Ω) K (𝒦 : ℕ → Submodule Qbar L), range t ⊆ range b → FrobeniusFiltrationStable W t y m N ρ V K →
    (∀ i ≤ ρ, (K i).FG ∧ (𝒦 i).FG ∧ span Ω (𝒦 i) = ∏ j, (K i).map (ι j).toLinearMap ∧ ∃ c', ∀ g ∈ 𝒦 i, IsControlledGrowthFunction Qbar μ t y ι (m * (N + i)) c' b g) →
    (∀ g ∈ M, IsControlledGrowthFunction Qbar μ t y ι m c b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) → ∃ M' : Submodule Qbar L, M'.FG ∧
      (∀ g ∈ M', IsControlledGrowthFunction Qbar μ t y ι m (max (c - 1) ((Fintype.card τ + 1) * m)) b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧
      consistentBlockSum W t y m N fun p _ C J => ∀ i ≤ ρ, ∀ F ≤ residueImageSpan (W Ω p) (W R p) V, ∀ F' ≤ residueImageSpan (W Ω p) (W R p) V, IsRightInvertible p (residueImage2 _ ∘ y) C (F ^ (J - i) * residueImageSpan _ _ (K i)) F' →
        ReductionSpanGenerated W ι p (exists_finite_orbit_representatives2 W V p F) M → ReductionSpanGenerated W ι p (exists_finite_orbit_representatives2 W V p F') M'
def FrobeniusStableSpanExists : Prop := ForAllEmbeddedDomainCoordinates Qbar fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D μ => ∀ W : ValuationFamily Qbar, IntegralChangeOfBasis W → ∃ m > 1, ∃ (c l : ℕ) (b : Fin l → Ω) (E V : Submodule Ω R) (F : ℕ → Set R),
  V.FG ∧ E ≠ ⊥ ∧ E ≤ V ∧ RatiosGenerate Ω (E : Set R) ∧ (∀ g ∈ V, AdaptedHeightBound D μ.one2 m (fun _ => 1) g) ∧ (∀ p g, (g ∈ E → g ∈ W R p → g ∈ F p) ∧ (g ∈ F p → g ∈ V ∧ g ∈ W R p)) ∧
  ∀ (I : Type) [Fintype I] [DecidableEq I], ForAllIndependentEmbeddings Qbar Ω R I fun L _ _ _ _ ι => ∃ M : Submodule Qbar L, M.FG ∧
    (∀ g ∈ M, IsControlledGrowthFunction Qbar μ t y ι m c b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧ ∀ᶠ p in primesAtTop, p % m = 1 → ReductionSpanGenerated W ι p (F p) M
def FiberPowerReductionBundleStep : Prop := DualDerivationsAndJacobianChange → localJacobianBoundProperties → TaggedSpanBound → ControlAssignmentProperties → DerivationFiltrationBound → ExistsScaledInitSubmodule → FrobeniusPowerStability → FrobeniusFiltrationChain → FiberPowerReductionPropagation → FrobeniusStableSpanExists
def FiberPowerTargetStep : Prop := DualDerivationsAndJacobianChange → localJacobianBoundProperties → GenericCompositumExists → ControlAssignmentProperties → UltralimitVanishing → FrobeniusStableSpanExists → WindowValuationStep ∧ ControlledWindowCriterion
end UniformBounds2
