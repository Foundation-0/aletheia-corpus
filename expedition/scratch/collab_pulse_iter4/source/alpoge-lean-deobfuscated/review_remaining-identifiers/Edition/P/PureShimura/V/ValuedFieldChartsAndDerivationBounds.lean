/- Reading edition
Defines uniformizers, inseparable residue conditions, integral power series and good local
charts, and states valuation bounds for derivation determinants, bounded search closures,
and local chart existence with integrality.
-/

import P.PureShimura.M.ModularFieldTheoryFramework

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModPFrobenius
open Matrix MvPowerSeries PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds

section
variable {Ω : Type} [Field Ω] (K L : Subfield Ω) (w : ValuationSubring Ω)
def HasSpanningSetOfCard (N : ℕ) : Prop := K ≤ L ∧ ∃ b : Fin N → Ω, ∀ y ∈ L, y ∈ Submodule.span K (Set.range b)
def isUniformizerFor (π : Ω) : Prop := π ∈ K ∧ π ≠ 0 ∧ w.valuation π < 1 ∧ (∀ a ∈ K, w.valuation a < 1 → w.valuation a ≤ w.valuation π) ∧
  ∀ y, ∃ j : ℕ, π ^ j * y ∈ w
def IsNondegenerate2 {f : ℕ} (x : Fin f → Ω) : Prop := (∀ i, x i ∈ L ∧ x i ∈ w) ∧ ∀ c : Fin f → Ω, (∀ i, c i ∈ K ∧ c i ∈ w) →
  w.valuation (∑ i, c i * x i) < 1 → ∀ i, w.valuation (c i) < 1
def BadPrimesBound (p : ℕ) (π : Ω) {ι : Type} (t : ι → Ω) : Prop := (∀ y ∈ L, w.valuation y < 1 → w.valuation y ≤ w.valuation π) ∧
  (∀ y ∈ L, y ∈ w → ∃ a ∈ K, w.valuation (y ^ p - a) < 1) ∧ ∃ b, ∀ a ∈ K, 1 ≤ w.valuation (t b - a)
end
def LocalLogApproximationAndSeparation : Prop := ∀ (Ω : Type) [Field Ω] (S : Subring Ω) (w : ValuationSubring Ω) (P : Polynomial Ω) y, (∀ i, P.coeff i ∈ S ∧
  P.coeff i ∈ w) → (∃ i, w.valuation (P.coeff i) = 1) → P.eval y = 0 → y ∈ w → ∃ s ∈ Subring.closure (insert y (S : Set Ω)),
    w.valuation s = 1 ∧ ∀ O : ValuationSubring Ω, (∀ i, P.coeff i ∈ O) → s ∈ O ∧ s * y ∈ O
def ResidueDegreeBound2 : Prop := ∀ (Ω : Type) [Field Ω] (K L : Subfield Ω) N, HasSpanningSetOfCard K L N → ∀ (r : ℕ) (w : Fin r → ValuationSubring Ω)
  (f : Fin r → ℕ) (x : ∀ i, Fin (f i) → Ω), (∀ i j, ∀ a ∈ K, a ∈ w i → a ∈ w j) →
  (∀ i j, (∀ y ∈ L, y ∈ w i ↔ y ∈ w j) → i = j) → (∀ i, IsNondegenerate2 K L (w i) (x i)) → ∑ i, f i ≤ N
def DerivationIntegralityStatement : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (K L : Subfield Ω) w π N, HasSpanningSetOfCard K L N → isUniformizerFor K w π → ∀ θ : Ω →+ Ω,
  (∀ a ∈ L, ∀ b ∈ L, a ∈ w → b ∈ w → θ (a * b) - a * θ b - b * θ a ∈ w) → (∀ a ∈ K, a ∈ w → θ a ∈ w) →
    ∃ C : ℕ, ∀ y ∈ L, y ∈ w → π ^ C * θ y ∈ w
def galoisApprox : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (K L : Subfield Ω) w π (p : ℕ), p.Prime → HasSpanningSetOfCard K L (p + 1) → isUniformizerFor K w π →
  w.valuation p < 1 → ∀ (r : ℕ) (D : Fin r → Derivation ℤ Ω Ω) (t : Fin r → Ω), (∀ i, D i π = 0 ∧ t i ∈ L ∧ t i ∈ w ∧
    ∀ a ∈ K, a ∈ w → D i a ∈ w) → w.valuation (p * (of fun i b => D i (t b)).det) ≤ 1 ∧
  (w.valuation (p * (of fun i b => D i (t b)).det) = 1 → BadPrimesBound K L w p π t ∧ ∀ P : MvPolynomial (Fin r) ℤ,
    w.valuation (MvPolynomial.aeval t P) < 1 → ∀ μ, (p : ℤ) ∣ P.coeff μ)

variable {T : AuxiliaryBounds} (m m' : T.termModel) (V : ValuationSubring ℂ)
abbrev LayeredIndex := Fin (T.n + 1) → m.κ
abbrev productCoeff (T : AuxiliaryBounds) (R : Type) := MvPowerSeries (Fin (T.n + 1)) R
def TaggedIndex (p : ℕ) : Prop := p.Prime ∧ ∃ K π s, m.IsLinearlyDisjoint K ∧ m.Good V K π s p
def logHeight2 (c : m.κ →₀ ℕ) (I : LayeredIndex m) : T.R := m.generatorMonomial c * (m.z (I 0) * m.J I)
def InputCodeIndex (x : T.X) (I : LayeredIndex m) (τ : T.R →ₐ[AlgNumbers] productCoeff T ℂ) : Prop :=
  (∀ f, constantCoeff (τ f) = T.ev x f) ∧ ∀ b, τ (m.z (I b)) = C (T.ev x (m.z (I b))) + X b
def rescaleRange {σ : Type} (F : MvPowerSeries σ ℂ) : Prop := ∀ a, coeff a F ∈ V
def Condition {σ : Type} (F : MvPowerSeries σ ℂ) : Prop := ∀ a, V.valuation (coeff a F) < 1
def IsGoodPoint4 (x : T.X) (I : LayeredIndex m) (τ : T.R →ₐ[AlgNumbers] productCoeff T ℂ) : Prop :=
  m.CoordinateFamily V x ∧ (∃ c ∈ m.χ, V.valuation (T.ev x (logHeight2 m c I)) = 1) ∧ InputCodeIndex m x I τ
def encodedChartWitness (s : ℂˣ) (g : T.G) (Φ : T.R ≃ₐ[AlgNumbers] T.R) : Prop := ∀ x f, T.ev x (Φ f) = T.ev (s • g • x) f
def scaledBoxBudget (Φ : T.R ≃ₐ[AlgNumbers] T.R) (w : ValuationSubring T.Ω) : ValuationSubring T.Ω := w.comap (T.ext Φ.toRingEquiv).toRingHom
def HasCompatibleGaloisLift (T : AuxiliaryBounds) (K : IntermediateField ℚ ℂ) (u : Set T.R) : Subfield T.Ω := .closure (T.ι '' ((T.constantLift ⊤ K : Set T.R) ∪ u))
abbrev algToOmega (T : AuxiliaryBounds) (a : AlgNumbers) : T.Ω := T.ι (algebraMap AlgNumbers T.R a)
def EventuallyForUniformizers (P : IntermediateField ℚ ℂ → AlgNumbers → Prop) : Prop := ∃ K₀ : IntermediateField ℚ ℂ, FiniteDimensional ℚ K₀ ∧ ∀ K, K₀ ≤ K →
  FiniteDimensional ℚ K → ∀ π : AlgNumbers, π.1 ∈ K → π ≠ 0 → V.valuation π.1 < 1 → (∀ a ∈ K, V.valuation a < 1 → a / π.1 ∈ V) → P K π
def ForAllGaloisExtensions (P : ∀ (T : AuxiliaryBounds) (_ : T.termModel), ValuationSubring ℂ → ℕ → Prop) : Prop := ∀ T m V p, TaggedIndex m V p → P T m V p

def GoodReductionBound2 : Prop := ∀ T : AuxiliaryBounds, (∀ f, (∀ x, T.ev x f = 0) → f = 0) ∧ (∃ γ : T.R →ₐ[AlgNumbers] Polynomial T.R,
  ∀ f x (s : ℂˣ), (γ f).eval₂ (T.ev x : T.R →+* ℂ) s.1 = T.ev (s • x) f) ∧ ∀ (s : ℂˣ) (g : T.G), s.1 ∈ AlgNumbers → ∃ Φ, encodedChartWitness s g Φ
def totalVGram : Prop := ForAllGaloisExtensions fun T m V p => (∃ w, m.IsAdaptedValuation2 V w) ∧ (∀ f : T.R, (∃ j : ℕ, IsIntegral (m.A V ⊤) (p ^ j * f)) ∧
    ((∀ w, m.IsAdaptedValuation2 V w → T.ι f ∈ w) → IsIntegral (m.A V ⊤) f) ∧ (IsIntegral (m.A V ⊤) f → ∃ N : ℕ,
      ∀ w, m.IsAdaptedValuation2 V w → w.valuation (T.ι f) < 1 → w.valuation (T.ι f) ^ N ≤ w.valuation p)) ∧
  ∀ w, m.IsAdaptedValuation2 V w → ∀ y, ∃ c : AlgNumbers, w.valuation y = w.valuation (algToOmega T c)
def PrimeToPTorsionGeneration : Prop := ForAllGaloisExtensions fun _ m V p => ∀ (L : Type) [Field L] (χ : m.A V ⊤ →+* L) (y : Fin (_ + 1) → m.A V ⊤) (I : LayeredIndex m),
  (∀ b, (y b).1 = m.z (I b)) → (∀ a ∈ m.toFamily2 V ⊤, χ a = 0) → (∀ P : MvPolynomial _ ℤ, χ (MvPolynomial.aeval y P) = 0 →
    ∀ μ, (p : ℤ) ∣ P.coeff μ) → ∀ a, χ a = 0 → a ∈ m.toFamily2 V ⊤
def UniformConstantsImplication : Prop := ForAllGaloisExtensions fun T m V _ => ∀ c ∈ m.χ, ∀ I (M : Type) [AddCommGroup M],
  (∀ [Module T.R M] (δ : T.R →+ M), (∀ f g, δ (f * g) = f • δ g + g • δ f) → (∀ a, δ (algebraMap AlgNumbers T.R a) = 0) →
    (∀ b, δ (m.z (I b)) = 0) → ∀ f, ∃ N : ℕ, logHeight2 m c I ^ N • δ f = 0) ∧
  ∀ [Module (m.A V ⊤) M] (δ : m.A V ⊤ →+ M), (∀ f g, δ (f * g) = f • δ g + g • δ f) →
    (∀ a, a.1 ∈ T.constantLift V ⊤ ∨ a.1 ∈ Set.range (m.z ∘ I) → δ a = 0) → ∀ f h : m.A V ⊤, h.1 = logHeight2 m c I → ∃ N : ℕ, h ^ N • δ f = 0
structure thetaChar (c : m.κ →₀ ℕ) (I : LayeredIndex m) (Θ : T.Ω →+* productCoeff T T.Ω) : Prop where
  c0 : ∀ y, constantCoeff (Θ y) = y
  cs : ∀ a, Θ (algToOmega T a) = C (algToOmega T a)
  co : ∀ b, Θ (T.ι (m.z (I b))) = C (T.ι (m.z (I b))) + X b
  reg : ∀ f a, ∃ (N : ℕ) (g : T.R), T.ι (logHeight2 m c I ^ N) * coeff a (Θ (T.ι f)) = T.ι g ∧ (f ∈ m.A V ⊤ → g ∈ m.A V ⊤)
  ev : ∀ x, T.ev x (logHeight2 m c I) ≠ 0 → ∃ τ, InputCodeIndex m x I τ ∧ ∀ f a h g, T.ι h * coeff a (Θ (T.ι f)) = T.ι g →
    T.ev x h * coeff a (τ f) = T.ev x g
def boundedCoordinateWitness : Prop := ForAllGaloisExtensions fun _ m V _ => ∀ c ∈ m.χ, ∀ I, logHeight2 m c I ≠ 0 → ∃ Θ, thetaChar m V c I Θ
def DensePeriodSubspaceIsTop : Prop := ForAllGaloisExtensions fun T m _ _ => ∀ c ∈ m.χ, ∀ x I τ, T.ev x (logHeight2 m c I) ≠ 0 → InputCodeIndex m x I τ → ∀ (r : ℕ)
  (σ : T.R →ₐ[AlgNumbers] MvPowerSeries (Fin r) ℂ), (∀ f, constantCoeff (σ f) = T.ev x f) →
    ∀ f, σ f = subst (fun b => σ (m.z (I b)) - C (T.ev x (m.z (I b)))) (τ f)
def GoodPointStatement : Prop := ForAllGaloisExtensions fun _ m V _ => ∀ x, (m.CoordinateFamily V x → ∃ I τ, IsGoodPoint4 m V x I τ) ∧ ∀ I τ, IsGoodPoint4 m V x I τ →
  ∀ a : m.A V ⊤, rescaleRange V (τ a.1) ∧ (Condition V (τ a.1) ↔ a ∈ m.toFamily2 V ⊤)
def existsUnitJacobianMinor : Prop := ∀ (T : AuxiliaryBounds) (m m' : T.termModel) s g Φ s' g' Φ' (a a' : AlgNumbers), T.IsCanonicalAction → encodedChartWitness s g Φ → encodedChartWitness s' g' Φ' → a.1 = s.1 → a'.1 = s'.1 →
  ∀ (I : LayeredIndex m) (I' : LayeredIndex m') (D : Fin (T.n + 1) → Derivation ℤ T.Ω T.Ω), (of fun i b => D i (T.ι (Φ (m.z (I b))))) = 1 →
    algToOmega T a * T.ι (Φ' (m'.J I')) = algToOmega T a' * T.ι (Φ (m.J I)) * (of fun i b => D i (T.ι (Φ' (m'.z (I' b))))).det ^ T.k
def uniformGeneralTypeBound : Prop := (∀ (T : AuxiliaryBounds) V (p : ℕ) P, p.Prime → V.valuation p < 1 → EventuallyForUniformizers V P → ∀ (r : ℕ) (u : Fin r → Set T.R) (y : Fin r → T.Ω),
    (∀ i, y i ∈ HasCompatibleGaloisLift T ⊤ (u i)) → ∃ K π, P K π ∧ ∀ i, y i ∈ HasCompatibleGaloisLift T K (u i)) ∧
  ForAllGaloisExtensions fun T m V _ => ∀ A ∈ T.Op, ∀ u ⊆ T.fixedPoints A, u.Finite → EventuallyForUniformizers V fun K π =>
    HasSpanningSetOfCard (HasCompatibleGaloisLift T K (.range m.z)) (HasCompatibleGaloisLift T K (.range m.z ∪ u)) (A.relIndex m.Γ) ∧
      ∀ w, m.IsAdaptedValuation2 V w → isUniformizerFor (HasCompatibleGaloisLift T K (.range m.z)) w (algToOmega T π) ∧ ∀ y ∈ HasCompatibleGaloisLift T K (.range m.z), y ∈ w →
        ∃ a b : m.A V ⊤, b ∉ m.toFamily2 V ⊤ ∧ y * T.ι b.1 = T.ι a.1

end PureShimura2.ModPFrobenius
