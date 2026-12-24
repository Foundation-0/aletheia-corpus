/- Reading edition
States the intermediate propositions of a long argument and assembles them, showing that
combined height, mass, uniqueness, and recurrence statements imply finiteness or
progression structure of orbit zero sets.
-/

import P.AdditionalResults.O.OrbitTowerRelativeDegrees
import P.AdditionalResults.T.TowerConstantsStructure
import P.AdditionalResults.D.DetControlledDerivationStatement
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext
open MvPolynomial IntermediateField Filter ArithmeticBackground ENNReal
noncomputable section

def SeparationOrDenseAlternative : Prop := ∀ (S : Scheme2 Qbar) (Ω : Type) [Field Ω] [Algebra Qbar Ω] [IsAlgClosed Ω] (T : OrbitDerivationData S Ω),
  (∀ β, IsNegligible {u | ¬ T.SeparatedByPoints u β}) ∨ ∃ s E m β, T.DenseSubfieldFamily s E m β
def DerivativeHeightBound : Prop := ∀ t, ∃ C : ℕ, ∀ (S : Scheme2 Qbar) (x) (σ : InfiniteDepthScaling) (Ω : Type) [Field Ω] [Algebra Qbar Ω] [IsAlgClosed Ω]
  (T : TowerConstants2 S x σ Ω), S.HasDenseRange x → T.t = t → ∀ (u n : ℕ) (ι : Type) [Fintype ι] (a : ι → Ω), (∀ i, a i ∈ T.A u n) →
    σ.indicatorWeight (T.e.val ∘ a) ≤ C * n * σ.indicatorWeight (T.e.val ∘ T.w u)
def ConjugateResidueMassBound : Prop := ∀ (S : Scheme2 Qbar) (x) (σ : InfiniteDepthScaling) (Ω : Type) [Field Ω] [Algebra Qbar Ω] [IsAlgClosed Ω]
  (T : TowerConstants2 S x σ Ω), S.HasDenseRange x → (∀ β, IsNegligible {u | ¬ T.SeparatedByPoints u β}) → ∀ (l : ℕ) (ε : ℝ≥0∞), ε ≠ 0 →
    IsNegligible {u | ¬ σ.canonicalPlaceSystem.mass {q | ∃ τ : Ω ≃ₐ[Qbar] Ω, (∀ a ∈ T.fullField u, τ a = a) ∧ ∃ a ∈ embed2 (τ ∘ T.w (u + l)),
      T.e.val a ∉ σ.canonicalPlaceSystem.UniformResiduesBelowDepth q} ≤ ε * σ.indicatorWeight (T.e.val ∘ T.w u)}
def ReductionMassLowerBound : Prop := ∀ (S : Scheme2 Qbar) (x) (D), S.HasDenseRange x → S.IsPrimeDivisor D → Hom D → ¬ S.IsExceptional D → ∃ (i₁ : ℕ) (c : ℝ≥0∞), c ≠ 0 ∧
  ∀ (σ : InfiniteDepthScaling) (n : σ.I → ℕ), σ.IsComparableToPower S.d n →
    (∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → aeval (σ.iteratePoint S x n) P = 0 → P ∈ S.I) → c * σ.indicatorWeight (σ.iteratePoint S x n) ≤
      σ.canonicalPlaceSystem.mass {q | ∃ i ≤ i₁, ∀ P ∈ D, (σ.canonicalPlaceSystem.O q).valuation (aeval (S.map_mem2^[i] (σ.iteratePoint S x n)) P) < 1}
def GenericBackwardOrbitCoincidence : Prop := ∀ (S : Scheme2 Qbar) (x) (σ : InfiniteDepthScaling) (n : σ.I → ℕ) (Ω : Type) [Field Ω] [Algebra Qbar Ω] [IsAlgClosed Ω]
  (e : σ.CoordinateFamily Ω) (y y' : ℤ → S.ι → Ω), S.HasDenseRange x → σ.IsComparableToPower S.d n → S.isGenericBackwardOrbit y → S.isGenericBackwardOrbit y' → (∃ a, y a = y' a) →
  (∀ b i, y b i ∈ e.O ∧ e.val (y b i) = σ.iteratePoint S x (fun j => (n j - b).toNat) i) →
  (∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → aeval (σ.iteratePoint S x n) P = 0 → P ∈ S.I) →
  (∀ b, ∀ a ∈ embed2 (y' b), σ.Small2 (e.val a)) → S.VectorFiltrationSystem y y'
def PeriodicReductionUniqueness : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (S : PolarizedDynamicalSystem k), S.ShiftChainCondition → ∀ (Ω : Type) [Field Ω] [Algebra k Ω]
  [IsAlgClosed Ω] (y y' : ℤ → S.ι → Ω) (O : ValuationSubring Ω) (z : ℤ → S.ι → k) (π : ℕ), S.IsAdmissibleZeta y y' → Over k O →
  0 < π → (∀ b, z (b + π) = z b) → S.hasDenseBackwardOrbits (z 0) →
  (∀ b i, O.valuation (y b i - algebraMap k Ω (z b i)) < 1 ∧ O.valuation (y' b i - algebraMap k Ω (z b i)) < 1) → y = y'
def IntegralChangeOfBasis : Prop := ∀ (S : Scheme2 Qbar) (x), S.HasDenseRange x → ∃ m : ℕ, 0 < m ∧ ∀ (Ω : Type) [Field Ω] [Algebra Qbar Ω] [IsAlgClosed Ω]
  (y y' : ℤ → S.ι → Ω) (O : ValuationSubring Ω) (p : ℕ), p.Prime → ¬ p ∣ m → O.valuation (p : Ω) < 1 → S.IsAdmissibleZeta y y' →
  (∀ b, ∃ n, ∀ i, O.valuation (y b i - algebraMap Qbar Ω (S.map_mem2^[n] x i)) < 1 ∧
    O.valuation (y' b i - algebraMap Qbar Ω (S.map_mem2^[n] x i)) < 1) → y = y'
def AdicRecurrenceProgression : Prop := ∀ (K : IntermediateField ℚ Qbar) [FiniteDimensional ℚ K] (O : ValuationSubring Qbar), O ≠ ⊤ →
  ∀ (ι : Type) [Fintype ι] (G : ι → MvPolynomial ι Qbar) (ζ : ℤ → ι → Qbar) (N : ℕ → ℕ),
  (∀ i α, (G i).coeff α ∈ K ∧ (G i).coeff α ∈ O) → (∀ b i, eval (ζ b) (G i) = ζ (b + 1) i) →
  (∀ i, ζ 0 i ∈ K ∧ ζ 0 i ∈ O) → (∀ b i, O.valuation (ζ b i - ζ 0 i) < 1) →
  (∀ b : ℕ, {z | ∃ ρ : Qbar ≃ₐ[K] Qbar, (∀ a ∈ O, O.valuation (ρ a - a) < 1) ∧ z = ρ ∘ ζ (-b)}.ncard ≤ N b) →
  (∀ c r : ℕ, ∃ b, c * N (r * b) < 2 ^ b) → ∀ H : MvPolynomial ι Qbar, {j : ℕ | eval (ζ j) H = 0}.Infinite →
    ∃ a b : ℕ, 0 < b ∧ ∀ j : ℕ, eval (ζ (a + b * j : ℕ)) H = 0

def DetControlImpliesDiscriminants : Prop := LinearVojtaBound → DerivativeHeightBound → SeparatedPointsGiveVanishingSection → ConjugateResidueMassBound
def VojtaImpliesHeightBound : Prop := LinearVojtaBound → DerivativeHeightBound
def VojtaImpliesReductionMass : Prop := LinearVojtaBound → ReductionMassLowerBound
def OrbitCoincidenceStep : Prop := LinearVojtaBound → SeparationOrDenseAlternative → ConjugateResidueMassBound → ReductionMassLowerBound → GenericBackwardOrbitCoincidence
def ResidueToIntegralUniqueness : Prop := PeriodicReductionUniqueness → IntegralChangeOfBasis
def ComponentsImplyFiniteZeros : Prop := SeparationOrDenseAlternative → ConjugateResidueMassBound → GenericBackwardOrbitCoincidence → IntegralChangeOfBasis → AdicRecurrenceProgression → ∀ S : Scheme2 Qbar, S.HasFiniteHypersurfaceReturns
def SchemeCriterionImpliesFull : Prop := (∀ S : Scheme2 Qbar, S.HasFiniteHypersurfaceReturns) → Full2

theorem full_of_auxiliary_results (hV : LinearVojtaBound) (c : SeparationOrDenseAlternative) (s : SeparatedPointsGiveVanishingSection) (a : VojtaImpliesHeightBound) (p : DetControlImpliesDiscriminants) (w : VojtaImpliesReductionMass) (x : OrbitCoincidenceStep) (z : PeriodicReductionUniqueness)
    (r : ResidueToIntegralUniqueness) (l : AdicRecurrenceProgression) (t : ComponentsImplyFiniteZeros) (f : SchemeCriterionImpliesFull) : Full2 :=
  f (t c (p hV (a hV) s) (x hV c (p hV (a hV) s) (w hV)) (r z) l)

end
end BoundContext
