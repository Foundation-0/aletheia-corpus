/- Reading edition
States, as propositional interfaces, how formal expansions, integral closures, valuations
and Frobenius lifts behave on models of a period setup at almost all primes, without
proving them.
-/

import P.PureShimura.M.ModPFrobeniusLiftReductionSteps

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Lattice3
open Matrix MvPowerSeries PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius
open scoped Classical

variable {T : AuxiliaryBounds} (m : T.termModel) (V : ValuationSubring ℂ)
abbrev IsIntegralAutomorph (T : AuxiliaryBounds) := T.R ≃ₐ[AlgNumbers] T.R
abbrev ExponentVector (T : AuxiliaryBounds) := T.R →ₐ[AlgNumbers] productCoeff T ℂ
def logT (A : Subgroup T.G) : Prop := A ∈ T.Op ∧ A ≤ m.Γ ∧ (A.subgroupOf m.Γ).Normal
abbrev powAct (g : T.G) (A : Subgroup T.G) : Subgroup T.G := A.comap (MulAut.conj g).toMonoidHom
structure hBound6 (q : ℕ) (s : ℂˣ) (g : T.G) (Φ : IsIntegralAutomorph T) (x : T.X) (I : LayeredIndex m) (τ : ExponentVector T) : Prop where
  center2 : IsGoodPoint4 m V x I τ ∧ m.CoordinatesIn AlgNumbers x
  pb : encodedChartWitness s g Φ ∧ s • g • x = x
  fr : ∀ i, rescaleRange V (τ (Φ (m.z i))) ∧ ∀ j, Condition V (τ (Φ (m.z i) * m.z j ^ q - Φ (m.z j) * m.z i ^ q))
def BoundedGraphInput (q : ℕ) (σ : ℂ ≃+* ℂ) : Prop := ∀ a ∈ V, IsAlgebraic ℚ a → V.valuation (σ a - a ^ q) < 1
def IsCompatibleTwist (σ : ℂ ≃+* ℂ) (Ψ : T.R ≃+* T.R) (A : Subgroup T.G) (x : T.X) : Prop :=
  T.IsFrobeniusMatrix σ Ψ ∧ (∀ i, Ψ (m.z i) = m.z i) ∧ (∀ f, Ψ f ∈ T.fixedPoints A ↔ f ∈ T.fixedPoints A) ∧ T.SingleStepContraction σ Ψ A x x
def LaurentPoly (τ : ExponentVector T) (w : ValuationSubring T.Ω) : Prop :=
  m.IsAdaptedValuation2 V w ∧ ∀ f, rescaleRange V (τ f) → T.ι f ∈ w ∧ (w.valuation (T.ι f) < 1 ↔ Condition V (τ f))
def On2 (w : ValuationSubring T.Ω) (A : Subgroup T.G) (y : T.X) : Prop :=
  m.CoordinateFamily V y ∧ ∀ f ∈ m.B V A, w.valuation (T.ι f) < 1 → V.valuation (T.ev y f) < 1
def EtaleCoordinates3 (Φ : IsIntegralAutomorph T) (A : Subgroup T.G) (y : T.X) : Prop := ∃ e ∈ m.B V A, V.valuation (T.ev y e) = 1 ∧ ∀ i, e * Φ (m.z i) ∈ m.B V A

namespace isBoundedMeasurable2
def KummerInertiaRootGeneration : Prop := ForAllGaloisExtensions fun _ m V p => ∀ A, logT m A → ¬ p ∣ A.relIndex m.Γ → m.EtaleIdentityChart V A
def LevelTransport : Prop := ∀ (T : AuxiliaryBounds) (m m' : T.termModel) V p (g : T.G) A A', T.IsCanonicalAction → TaggedIndex m V p → TaggedIndex m' V p → A ≤ m.Γ → A' ≤ m'.Γ → m.EtaleIdentityChart V A →
  m'.EtaleIdentityChart V A' → (∀ a ∈ A, g * a * g⁻¹ ∈ m'.Γ) → (∀ a ∈ A', g⁻¹ * a * g ∈ m.Γ) →
  (∀ x, (∃ s : ℂˣ, m.CoordinateFamily V (s • x)) ↔ ∃ s : ℂˣ, m'.CoordinateFamily V (s • g • x)) → m.EquivariantBasisChanges V m' g
def ModelTransitionBounds : Prop := ∀ (T : AuxiliaryBounds) (m m' : T.termModel), (∀ g, ForAlmostAllPrimes fun _ V => m.EquivariantBasisChanges V m' g) ∧ ∀ x, m.CoordinatesIn AlgNumbers x → ForAlmostAllPrimes fun _ V => m.CoordinateFamily V x
def FullModelReductionAbove : Prop := ∀ (T : AuxiliaryBounds) (m : T.termModel), T.IsCanonicalAction → ForAlmostAllPrimes fun p V => TaggedIndex m V p
end isBoundedMeasurable2

def LinearLeafMapIntoTarget : Prop := ∀ (T : AuxiliaryBounds) (m : T.termModel) A, A ∈ T.Op → (∀ (L : Type) [CommRing L] [IsDomain L] (a b : T.R →+* L) B, B ≤ m.Γ →
    (∀ f ∈ T.fixedPoints B, a f = b f) → ∃ γ ∈ B, ∀ f ∈ T.fixedPoints A, a f = b (T.ρ γ f)) ∧
  ∀ a : T.R →ₐ[AlgNumbers] ℂ, (∃ c ∈ m.χ, a (m.generatorMonomial c) ≠ 0) → ∃ y, ∀ f ∈ T.fixedPoints A, a f = T.ev y f
def exists_invariant_sum_detecting_subgroup : Prop := ∀ (T : AuxiliaryBounds) (m : T.termModel) A, logT m A → ∀ c ∈ m.χ, ∃ (N l : ℕ) (d : Fin l → ℕ) (a b : Fin l → T.R),
  (∀ i, a i ∈ T.fixedPoints A ∧ b i ∈ T.fixedPoints A ∧ T.extendedDegree (d i) (a i)) ∧ ∀ γ ∈ m.Γ, ∑ i, a i * T.ρ γ (b i) = if γ ∈ A then m.generatorMonomial c ^ N else 0
def stabilizer_fixed_algebraic_over_generators : Prop := ∀ (T : AuxiliaryBounds) (m : T.termModel) (E : Set T.R) f, E.Finite → (∀ γ ∈ m.Γ, (∀ e ∈ E, T.ρ γ e = e) → T.ρ γ f = f) →
  T.ι f ∈ HasCompatibleGaloisLift T ⊤ (.range m.z ∪ E)
def jetRowReconstruction : Prop := ForAllGaloisExtensions fun T m V _ => ∀ A x I τ, A ∈ T.Op → A ≤ m.Γ → IsGoodPoint4 m V x I τ → ∀ τ' : ExponentVector T,
  (∀ f ∈ T.fixedPoints A, constantCoeff (τ' f) = T.ev x f) → (∀ b, τ' (m.z (I b)) = τ (m.z (I b))) → ∀ f ∈ T.fixedPoints A, τ' f = τ f
def expansion_coeff_algebraic_and_equivariant : Prop := ForAllGaloisExtensions fun T m V _ => ∀ x I τ, IsGoodPoint4 m V x I τ → (m.CoordinatesIn AlgNumbers x → ∀ f a, coeff a (τ f) ∈ AlgNumbers) ∧
  ∀ σ Ψ, ∀ A ∈ T.Op, A ≤ m.Γ → T.IsFrobeniusMatrix σ Ψ → (∀ i, Ψ (m.z i) = m.z i) → T.SingleStepContraction σ Ψ A x x → ∀ f ∈ T.fixedPoints A,
    τ (Ψ f) = map (σ : ℂ →+* ℂ) (τ f)
def integral_of_bounded_denominator_powers : Prop := ∀ (V : ValuationSubring ℂ) (r : ℕ) (F d : MvPowerSeries (Fin r) ℂ), d ≠ 0 → (∀ a, coeff a F ∈ AlgNumbers ∧ coeff a d ∈ AlgNumbers) →
  (∀ n, rescaleRange V (d * F ^ n)) → rescaleRange V F
def integral_expansion_and_rigid_ring_maps : Prop := ForAllGaloisExtensions fun T m V _ => ∀ A ∈ T.Op, A ≤ m.Γ → m.EtaleIdentityChart V A → (∀ x I τ, IsGoodPoint4 m V x I τ → ∀ f ∈ m.B V A, rescaleRange V (τ f)) ∧
  ∀ (L : Type) [CommRing L] [IsDomain L] (𝔪 : Ideal L) (a b : m.B V A →+* L), 𝔪 ≠ ⊤ → (∀ f, f.1 ∈ m.A V ⊤ → a f = b f) →
    (∃ c ∈ m.χ, ∀ f, f.1 = m.generatorMonomial c → IsUnit (a f)) → (∀ f, a f - b f ∈ 𝔪) → a = b
def integral_closure_graded_description : Prop := ForAllGaloisExtensions fun T m V _ => m.B V m.Γ = m.A V ⊤ ∧ ∀ A f, (f ∈ m.B V A ↔ f ∈ T.fixedPoints A ∧ IsIntegral (m.A V ⊤) f) ∧
  (f ∈ m.B V A → ∃ (N : ℕ) (u : ℕ → T.R), (∀ j, T.extendedDegree j (u j) ∧ u j ∈ m.B V A) ∧ f = ∑ j ∈ Finset.range N, u j)
def exists_adapted_valuation_of_chart : Prop := ForAllGaloisExtensions fun _ m V _ => ∀ x I τ, IsGoodPoint4 m V x I τ → ∃ w, LaurentPoly m V τ w
def exists_translate_compatible_reduction : Prop := ForAllGaloisExtensions fun T m V _ => ∀ w, m.IsAdaptedValuation2 V w → ∀ A ∈ T.Op, ∀ y, m.CoordinateFamily V y → ∃ γ ∈ m.Γ, On2 m V w A (γ • y)

def exists_etale_subgroup_with_invariants : Prop := ForAllGaloisExtensions fun T m V _ => ∀ x I τ, IsGoodPoint4 m V x I τ → m.CoordinatesIn AlgNumbers x → ∀ E : Finset T.R,
  (∀ f ∈ E, ∀ γ ∈ m.Γ, rescaleRange V (τ (T.ρ γ f))) → ∃ A, logT m A ∧ m.EtaleIdentityChart V A ∧ ∀ f ∈ E, f ∈ T.fixedPoints A
def frobenius_lift_of_scaled_point : Prop := ForAllLevelData fun T m _ V p _ _ _ _ r _ => ∀ x s δ Φ φ, StructuralData p r x s δ Φ φ →
  (∀ j l, (List.ofFn φ).prod (r (intCastMatrixHom m V j) / r (intCastMatrixHom m V l)) = (r (intCastMatrixHom m V j) / r (intCastMatrixHom m V l)) ^ p) → ∀ (t : ℂˣ) I τ,
    IsGoodPoint4 m V (t • x) I τ → m.CoordinatesIn AlgNumbers (t • x) → ∃ s' Φ', hBound6 m V p s' (List.ofFn δ).prod Φ' (t • x) I τ

def hasFamilySizeWithAdvice : Prop := ForAllGaloisExtensions fun T m V p => ∀ s g Φ x I τ A, hBound6 m V p s g Φ x I τ → logT m A →
  (∀ γ ∈ m.Γ, (∀ f ∈ T.fixedPoints A, T.ρ (g * γ * g⁻¹) f = f) → γ ∈ A) → m.EtaleIdentityChart V A
def ForAllAdmissibleData2 (P : ∀ (T : AuxiliaryBounds) (m : T.termModel) (_ : ValuationSubring ℂ) (_ : ℕ) (_ : ℂˣ) (_ : T.G) (_ : IsIntegralAutomorph T) (_ : ExponentVector T)
    (_ : ℂ ≃+* ℂ) (_ : T.R ≃+* T.R), Subgroup T.G → Prop) : Prop := ForAllGaloisExtensions fun T m V p => ∀ (e : ℕ) s g Φ x I τ σ Ψ A,
  hBound6 m V (p ^ e) s g Φ x I τ → BoundedGraphInput V (p ^ e) σ → IsCompatibleTwist m σ Ψ A x → logT m A → m.EtaleIdentityChart V A → P T m V (p ^ e) s g Φ τ σ Ψ A
def lift_preserves_integral_frob_congruence : Prop := ForAllAdmissibleData2 fun T m V q _ _ Φ τ _ Ψ A => (∀ f, Ψ f ∈ m.B V A ↔ f ∈ m.B V A) ∧ ∀ j, ∀ f ∈ m.B V A, T.extendedDegree j f →
  rescaleRange V (τ (Φ (Ψ f))) ∧ ∀ i, Condition V (τ (m.z i ^ (q * j) * Φ (Ψ f) - Φ (m.z i) ^ j * f ^ q))
def factorial_power_intertwined_mod_subgroup : Prop := ForAllAdmissibleData2 fun T m V _ _ g _ _ _ Ψ A => m.MonomialRadical V → ∀ γ ∈ m.Γ, ∃ d ∈ m.Γ ⊓ powAct g m.Γ,
  d⁻¹ * γ ^ (finiteIndex m m g).factorial ∈ A ∧ ∀ f ∈ T.fixedPoints A, Ψ (T.ρ d f) = T.ρ (g * d * g⁻¹) (Ψ f)
def FrobeniusLiftingProperty : Prop := ForAllAdmissibleData2 fun T m V q s g Φ τ σ Ψ A => ∀ w A' y y', LaurentPoly m V τ w → A' ≤ A ⊓ powAct g A → On2 m V w A' y → m.CoordinateFamily V (s • g • y) →
  EtaleCoordinates3 m V Φ A' y → T.SingleStepContraction σ Ψ A y y' → (∀ f ∈ m.B V A, V.valuation (σ (T.ev y f) - T.ev y f ^ q) < 1) →
    ∃ t : ℂˣ, m.sameValueAt V A (t • g • y) y'

variable {m} in
def complexDimension2 (x : T.X) (I : LayeredIndex m) (τ : ExponentVector T) (F : IsIntegralAutomorph T) : Matrix (Fin T.n) (Fin T.n) ℂ := of fun b c =>
  coeff (.single c.succ 1) (τ (F (m.z (I b.succ)))) - T.ev x (m.z (I b.succ)) * coeff (.single c.succ 1) (τ (F (m.z (I 0))))
def SymplecticGrowth (p : ℕ) (Φ : IsIntegralAutomorph T) (τ : ExponentVector T) : Prop := ∀ i j a, coeff a (τ (Φ (m.z i) * m.z j ^ p - Φ (m.z j) * m.z i ^ p)) / p ∈ V
def SimultaneousDiagonalization : Prop := ForAllGaloisExtensions fun T m V _ => ∀ x I τ v, IsGoodPoint4 m V x I τ → T.ev x (m.z (I 0)) = 1 → IsTangentDerivationFamily m x v → ∃ P : Matrix _ _ ℂ, P.det ≠ 0 ∧
  ∀ s g F (l : Fin T.n → ℂ), encodedChartWitness s g F → s • g • x = x → (∀ i f, v i (F f) = l i * v i f) → complexDimension2 x I τ F * P = P * diagonal l
def div_prime_integral_of_galois_fixed : Prop := ∀ (V : ValuationSubring ℂ) (p : ℕ) (a : ℂ), p.Prime → V.valuation p < 1 → a ∈ AlgNumbers → V.valuation a < 1 →
  (∀ σ, BoundedGraphInput V 1 σ → σ a = a) → a / p ∈ V
def exists_canonical_frobenius_evaluation : Prop := ∀ (V : ValuationSubring ℂ) (p r : ℕ) (π : ℂ) (ψ : Fin r → MvPowerSeries (Fin r) ℂ) (S₀ : Fin r → ℂ)
  (𝒪 : Subring (MvPowerSeries (Fin r) ℂ)), p.Prime → V.valuation p < 1 → π ^ (p - 1) = -p →
  (∀ F, F ∈ 𝒪 ↔ rescaleRange V F ∧ ∀ a, coeff a F ∈ AlgNumbers) → (∀ b, ψ b ∈ 𝒪 ∧ constantCoeff (ψ b) = 0 ∧ S₀ b ∈ V ∧ S₀ b ∈ AlgNumbers ∧
    V.valuation (S₀ b ^ p - ∑ c, coeff (.single c 1) (ψ b) * S₀ c) < 1) →
  V.valuation (of fun b c => coeff (.single c 1) (ψ b)).det = 1 → ∃ ε : 𝒪 →+* ℂ, (∀ F a, F.1 = C a → ε F = a) ∧
    (∀ F G : 𝒪, F.1 = subst (fun b => MvPowerSeries.X b ^ p + p • ψ b) G.1 → ε F = constantCoeff G.1) ∧ ∀ F, ε F ∈ AlgNumbers →
      V.valuation ((ε F - constantCoeff F.1) / π - ∑ c, coeff (.single c 1) F.1 * S₀ c) < 1
def exists_lifted_point_with_pi_expansion : Prop := ForAllGaloisExtensions fun T m V p => ∀ s g Φ x I τ A (π : ℂ) (S₀ : Fin T.n → ℂ), hBound6 m V p s g Φ x I τ → SymplecticGrowth m V p Φ τ →
  T.ev x (m.z (I 0)) = 1 → V.valuation ((p : ℂ)⁻¹ • complexDimension2 x I τ Φ).det = 1 → A ∈ T.Op → A ≤ m.Γ → (∀ f ∈ m.B V A, rescaleRange V (τ f)) →
  π ^ (p - 1) = -p → (∀ b, S₀ b ∈ V ∧ S₀ b ∈ AlgNumbers ∧ V.valuation (S₀ b ^ p - (((p : ℂ)⁻¹ • complexDimension2 x I τ Φ) *ᵥ S₀) b) < 1) →
  ∃ y, (∃ a ∈ A, ∃ t : ℂˣ, t • g • y = a • x) ∧ m.CoordinatesIn AlgNumbers y ∧ ∀ f ∈ T.fixedPoints A, rescaleRange V (τ f) →
    V.valuation ((T.ev y f - T.ev x f) / π - ∑ c : Fin T.n, coeff (.single c.succ 1) (τ f) * S₀ c) < 1
def SymplecticValuationCriterion : Prop := ForAllGaloisExtensions fun T m V p => ∀ s g Φ x I τ A (π : ℂ) s' θ Θ σ, hBound6 m V p s g Φ x I τ → SymplecticGrowth m V p Φ τ → T.ev x (m.z (I 0)) = 1 →
  V.valuation ((p : ℂ)⁻¹ • complexDimension2 x I τ Φ).det = 1 → A ∈ T.Op → A ≤ m.Γ ⊓ powAct θ m.Γ → (∀ f ∈ m.B V A, rescaleRange V (τ f)) → π ^ (p - 1) = -p →
  encodedChartWitness s' θ Θ → s' • θ • x = x → (∀ i, rescaleRange V (τ (Θ (m.z i)))) → BoundedGraphInput V 1 σ → (∀ i, σ (T.ev x (m.z i)) = T.ev x (m.z i)) →
  (∀ a ∈ A, ∃ t : ℂ, ∀ i, σ (T.ev (g⁻¹ • a • x) (m.z i)) = t * T.ev (θ • g⁻¹ • a • x) (m.z i)) →
    ∀ b c, V.valuation (complexDimension2 x I τ Θ b c - if b = c then σ π / π else 0) < 1

def VanishesAtPoint (Δ : Subgroup T.G) (x : T.X) (f : T.R) : Prop := ∀ η ∈ Δ, ∀ t : ℂˣ, V.valuation t.1 = 1 → V.valuation (T.ev (t • η • x) f) < 1
def Lower2 (Δ : Subgroup T.G) (x : T.X) : Prop := ∀ a : m.A V ⊤, VanishesAtPoint V Δ x a.1 → a ∈ m.toFamily2 V ⊤
def SmallAtGaussianPlaces (f : T.R) : Prop := ∀ w, m.IsAdaptedValuation2 V w → w.valuation (T.ι f) < 1
def PrimeFieldClosure2 (Δ : Subgroup T.G) : Prop := ∀ η ∈ Δ, m.EquivariantBasisChanges V m η ∧ ∀ y I τ, IsGoodPoint4 m V y I τ → ∀ i, rescaleRange V (τ (T.ρ η (m.z i)))
def lower_of_linear_coeff_vanishing : Prop := ForAllGaloisExtensions fun T m V _ => ∀ Δ x I τ, PrimeFieldClosure2 m V Δ → IsGoodPoint4 m V x I τ → (∀ j, ∀ f ∈ m.B V ⊥, T.extendedDegree j f →
  (∀ y I τ, IsGoodPoint4 m V y I τ → rescaleRange V (τ f)) → VanishesAtPoint V Δ x f → ∀ b, V.valuation (coeff (.single b 1) (τ f)) < 1) → Lower2 m V Δ x
def nilpotent_family_prime_criterion : Prop := ForAllGaloisExtensions fun T m V _ => (∀ f ∈ m.B V ⊥, SmallAtGaussianPlaces m V f → ∀ y, m.CoordinateFamily V y → V.valuation (T.ev y f) < 1) ∧
  ∀ Δ x, PrimeFieldClosure2 m V Δ → m.Γ ≤ Δ → m.CoordinateFamily V x → Lower2 m V Δ x → (∀ f ∈ m.B V ⊥, VanishesAtPoint V Δ x f → SmallAtGaussianPlaces m V f) ∧
    (m.MonomialRadical V → m.CoordinatesIn AlgNumbers x → ∀ Δ' : Subgroup T.G, Δ'.relIndex Δ ≠ 0 → ∀ f ∈ m.B V ⊥, ∀ f' ∈ m.B V ⊥,
      (∀ y I τ, IsGoodPoint4 m V y I τ → m.CoordinatesIn AlgNumbers y → rescaleRange V (τ f) ∧ rescaleRange V (τ f')) → VanishesAtPoint V Δ' x (f * f') → SmallAtGaussianPlaces m V f ∨ SmallAtGaussianPlaces m V f')
structure RationalPeriodMap (T T₁ : AuxiliaryBounds) where
  l : T₁.X → T.X
  N : ℕ
  lam : Fin N → T.R →ₐ[AlgNumbers] T₁.R
  s : Fin N → T₁.X → ℂ
  b : ℕ
  ev : 0 < b ∧ ∀ a j f, T.extendedDegree j f → T₁.extendedDegree (b * j) (lam a f) ∧ ∀ y, T₁.ev y (lam a f) = s a y ^ j * T.ev (l y) f
  cast_val_of_dvd : ∀ y, ∃ a, s a y ≠ 0
def BoundedSymplecticDiagonalization : Prop := ∀ (T T₁ : AuxiliaryBounds) (m : T.termModel) (m₁ : T₁.termModel) (L : RationalPeriodMap T T₁), (ForAlmostAllPrimes fun _ V => (∀ a, ∀ f ∈ m.B V ⊥, L.lam a f ∈ m₁.B V ⊥) ∧
    ∀ y, m₁.CoordinateFamily V y → ∃ a, ∃ t : ℂˣ, t.1 = L.s a y ∧ m.CoordinateFamily V (t • L.l y)) ∧
  ∀ V p x I τ a y (t : ℂˣ) (τ₁ : ExponentVector T₁), TaggedIndex m V p → IsGoodPoint4 m V x I τ → t.1 = L.s a y → x = t • L.l y →
    (∀ f, constantCoeff (τ₁ f) = T₁.ev y f) → ∀ f c, coeff (.single c 1) (τ₁ (L.lam a f)) =
      ∑ b, coeff (.single b 1) (τ f) * coeff (.single c 1) (τ₁ (L.lam a (m.z (I b))))

def InertiaAutoFixesIntegral : Prop := ∀ (T : AuxiliaryBounds) (m : T.termModel) (E : Finset T.R), ForAlmostAllPrimes fun _ V => ∀ x (k : IntermediateField ℚ ℂ) (σ : ℂ ≃+* ℂ), m.CoordinateFamily V x →
  m.CoordinatesIn k x → (∀ a ∈ V, IsAlgebraic k a → V.valuation (σ a - a) < 1) → (∀ i, σ (T.ev x (m.z i)) = T.ev x (m.z i)) →
    ∀ f ∈ E, σ (T.ev x f) = T.ev x f
structure Ext {T' : AuxiliaryBounds} (m' : T'.termModel) where
  x : T'.X ≃ T.X
  g : T'.G ≃* T.G
  r : T.R →ₐ[AlgNumbers] T'.R
  κ : m'.κ ≃ m.κ
  n : T'.n = T.n
  act : ∀ y, (∀ t : ℂˣ, x (t • y) = t • x y) ∧ (∀ a, x (a • y) = g a • x y) ∧ ∀ f, T'.ev y (r f) = T.ev (x y) f
  hFinMod : (∀ i, m'.z i = r (m.z (κ i))) ∧ (∀ a, a ∈ m'.Γ ↔ g a ∈ m.Γ) ∧ (∀ c, c ∈ m'.χ ↔ c.mapDomain κ ∈ m.χ) ∧
    ∀ I, m'.J I = r (m.J fun b => κ (I (b.cast (congrArg (· + 1) n.symm))))
def extension_transfers_reduction_props : Prop := ∀ (T T' : AuxiliaryBounds) (m : T.termModel) (m' : T'.termModel) (e : Ext m m') V p, TaggedIndex m V p → TaggedIndex m' V p →
  (∀ y, m'.CoordinateFamily V y ↔ m.CoordinateFamily V (e.x y)) ∧ (m.MonomialRadical V → m'.MonomialRadical V) ∧ ∀ Δ, (PrimeFieldClosure2 m V Δ → PrimeFieldClosure2 m' V (Δ.comap e.g.toMonoidHom)) ∧
    ∀ y, Lower2 m V Δ (e.x y) → Lower2 m' V (Δ.comap e.g.toMonoidHom) y

end PureShimura2.Lattice3
