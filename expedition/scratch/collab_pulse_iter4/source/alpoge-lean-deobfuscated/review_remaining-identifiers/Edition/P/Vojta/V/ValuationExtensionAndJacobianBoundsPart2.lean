/- Reading edition
Combines conditional results on algebraic extensions, ultrafilter valuations and
derivations to obtain uniform lower bounds for logarithmic Jacobians and upper bounds for
determinant ratios.
-/

module
public import P.Vojta.P.PairHeightConjectureReductionPart2
public import P.Vojta.L.LogJacobianSpecializationFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.TensorValuationExtension
open Polynomial LogJacobianBounds

section Defs
variable {M : Type} [Field M] [CharZero M] (O : ValuationSubring M)

def LogDerivBounded (strict : Prop) (D : Derivation ℚ M M) (g : M) : Prop :=
  O.valuation (D g / g) ≤ 1 ∧ (strict → O.valuation g = 1 → O.valuation (D g / g) < 1)

def DerivationExtensionProperty (K₀ K₁ : IntermediateField ℚ M) : Prop := ∀ Ξ : Finset M, (∀ g ∈ Ξ, g ∈ K₁) →
  ∃ candidates : Finset M, (∀ g ∈ candidates, g ∈ K₀) ∧ ∀ strict D, (∀ g ∈ candidates, LogDerivBounded O strict D g) →
    ∃ D' : Derivation ℚ M M, (∀ x ∈ K₀, D' x = D x) ∧ ∀ g ∈ Ξ, LogDerivBounded O strict D' g
end Defs

def valuationSubringPrinciple : Prop := ∀ (M : Type) [Field M] [CharZero M] (O : ValuationSubring M) (strict : Prop)
  (D : Derivation ℚ M M) (f : M[X]) (x : M), f.eval x = 0 → x * f.derivative.eval x ≠ 0 →
  (∀ j, O.valuation (f.coeff j * x ^ j) ≤ O.valuation (x * f.derivative.eval x)) →
  (∀ i j, LogDerivBounded O strict D (f.coeff i / f.coeff j)) → LogDerivBounded O strict D x

def valuationRootStatement : Prop := ∀ (M : Type) [Field M] (O : ValuationSubring M) (x : M) (R : Multiset M),
  (∀ y ∈ R, O.valuation x ≤ O.valuation (x - y)) → ∀ j,
    O.valuation (((X - C x) * (R.map fun y => X - C y).prod).coeff j * x ^ j) ≤
      O.valuation (x * (R.map fun y => x - y).prod)

def ValuationSubringEstimate : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M),
  (∀ q : ℚ, (q : M) ∈ O) → ∀ (x y₀ : M) (R : Multiset M), y₀ ∈ R → y₀ ≠ x →
  (∀ y ∈ R, O.valuation (x - y₀) ≤ O.valuation (x - y)) →
  ∃ a, (derivative ((X - C x) * (R.map fun y => X - C y).prod)).eval a = 0 ∧ O.valuation (x - a) = O.valuation (x - y₀)

def AlgebraicLogDerivativeControl : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M),
  (∀ q : ℚ, (q : M) ∈ O) → ∀ (K₀ : IntermediateField ℚ M) (x : M), IsAlgebraic K₀ x →
  ∃ candidates : Finset M, (∀ g ∈ candidates, g ∈ K₀) ∧ ∀ strict D, (∀ g ∈ candidates, LogDerivBounded O strict D g) →
    LogDerivBounded O strict D x

def SimpleAdjunctionExtension : Prop := ∀ (M : Type) [Field M] [CharZero M] (O : ValuationSubring M) (K₀ : IntermediateField ℚ M),
  IsAlgClosed K₀ → ∀ x : M, DerivationExtensionProperty O K₀ (K₀ ⊔ IntermediateField.adjoin ℚ {x})

def AmbientFieldExtension : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M),
  (∀ q : ℚ, (q : M) ∈ O) → ∀ K₀ : IntermediateField ℚ M, DerivationExtensionProperty O K₀ ⊤

structure ScaledPoint (K : Type) [Field K] : Type 1 where
  F : Type
  [field : Field F]
  z : RationalPoint2 K F
  w : AbsoluteValue F ℝ
  μ : ℝ
  one_le : 1 ≤ μ
  add_le : ∀ a b, w (a + b) ≤ μ * max (w a) (w b)

attribute [instance] ScaledPoint.field

def ScaledPoint.size {K : Type} [Field K] (σ : ScaledPoint K) (g : K) : ℝ := σ.w (σ.z.val g)

def ScaledPoint.AdmissibleScale {K : Type} [Field K] (σ : ScaledPoint K) (G S : Finset K) : Prop :=
  (∀ g ∈ G, g ∈ σ.z.A) ∧ ∀ c ∈ S, σ.size c ≤ σ.μ

def UltrafilterValuationLimit : Prop := ∀ (K : Type) [Field K] (ι : Type) (U : Ultrafilter ι) (σ : ι → ScaledPoint K),
  (∀ g, ∀ᶠ i in U, g ∈ (σ i).z.A) → ∃ O : ValuationSubring (AlgebraicClosure K), ∀ g : K,
    (algebraMap K _ g ∈ O ↔ ∃ n : ℕ, ∀ᶠ i in U, (σ i).size g ≤ (σ i).μ ^ n) ∧
    (O.valuation (algebraMap K _ g) < 1 ↔ ∀ n : ℕ, ∀ᶠ i in U, (σ i).μ ^ n * (σ i).size g < 1)

def relativeDerivationSpace {K ι : Type} [Field K] [CharZero K] [DecidableEq ι] (κ : IntermediateField ℚ K)
    (D : ι → Derivation ℚ K K) (ξ : ι → K) : Prop :=
  (∀ i, VanishesOnBaseField κ (D i)) ∧ ∀ i j, D i (ξ j) / ξ j = if i = j then 1 else 0

def adjoinParameters {K ι : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K) (T : ι → K) : IntermediateField ℚ K :=
  κ ⊔ IntermediateField.adjoin ℚ (Set.range T)

def ValuationAdaptedLogJacobian : Prop := ∀ (M : Type) [Field M] [CharZero M] (O : ValuationSubring M) (t : ℕ)
  (D : Fin t → Derivation ℚ M M) (Ξ : Finset M) (τ₀ : Fin t → M), (∀ a, τ₀ a ∈ Ξ) → logJacobianDet D τ₀ ≠ 0 →
  ∃ (τ : Fin t → M) (D' : Fin t → Derivation ℚ M M), (∀ a, τ a ∈ Ξ) ∧ logJacobianDet D τ ≠ 0 ∧
    (∀ a g, D' a g / g = logJacobianDet D (Function.update τ a g) / logJacobianDet D τ) ∧
    ∀ a, ∀ g ∈ Ξ, LogDerivBounded O (O.valuation (τ a) ≠ 1) (D' a) g

def UniformLogJacobianLowerBound : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s t : ℕ) (ξ : Fin s → K)
  (E : Fin s → Derivation ℚ K K) (T : Fin t → K), IsTranscendenceBasis κ ξ → relativeDerivationSpace κ E ξ → AlgebraicIndependent κ T →
  ∃ (𝒯 : Finset (Fin t → K)) (S G : Finset K) (n : ℕ), (∀ τ ∈ 𝒯, ∀ a, τ a ∈ adjoinParameters κ T) ∧
    (∀ c ∈ S, c ∈ (⊥ : IntermediateField ℚ K)) ∧ ∀ σ : ScaledPoint K, σ.AdmissibleScale G S → ∃ τ ∈ 𝒯, ∃ B : Fin t → Fin s,
      1 ≤ σ.μ ^ n * σ.size (logJacobianDet (E ∘ B) τ) ∧
      (σ.μ = 1 → (∀ j, σ.size (ξ j) = 1) → 1 < σ.size (logJacobianDet (E ∘ B) τ) ∨ ∀ a, σ.size (τ a) = 1)

def UniformLogJacobianRatioBound : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis κ T → IsDualDerivationFamily κ D T → ∀ U : Finset K,
  ∃ (𝒯 : Finset (Fin s → K)) (G : Finset K) (n : ℕ), (∀ τ ∈ 𝒯, logJacobianDet D τ ≠ 0 ∧ ∀ a, τ a ∈ adjoinParameters κ T) ∧
    ∃ S : Finset K, (∀ c ∈ S, c ∈ (⊥ : IntermediateField ℚ K)) ∧ ∀ σ : ScaledPoint K, σ.AdmissibleScale G S → ∃ τ ∈ 𝒯, ∀ u ∈ U, ∀ a,
      σ.size (logJacobianDet D (Function.update τ a u) / logJacobianDet D τ) ≤ σ.μ ^ n ∧ (σ.μ = 1 → σ.size u = 1 → σ.size (τ a) ≠ 1 →
        σ.size (logJacobianDet D (Function.update τ a u) / logJacobianDet D τ) < 1)

def DerivationStatement : Prop := ∀ (K : Type) [Field K] [CharZero K] (D : Derivation ℚ K K),
  ∃ D' : Derivation ℚ (AlgebraicClosure K) (AlgebraicClosure K), ∀ g : K, D' (algebraMap K _ g) = algebraMap K _ (D g)

def AlgebraicControlFromRootBounds : Prop := valuationSubringPrinciple → valuationRootStatement → ValuationSubringEstimate → AlgebraicLogDerivativeControl
def SimpleExtensionFromDualDerivations : Prop := DualDerivationsExist2 → SimpleAdjunctionExtension
def AmbientExtensionFromLocalSteps : Prop := AlgebraicLogDerivativeControl → SimpleAdjunctionExtension → AmbientFieldExtension
def JacobianLowerBoundFromExtension : Prop :=
  DualDerivationsExist2 → DerivationBasisExtensionality → DerivationStatement → UltrafilterValuationLimit → ValuationAdaptedLogJacobian → AmbientFieldExtension → UniformLogJacobianLowerBound
def JacobianRatioBoundFromControl : Prop := DerivationStatement → UltrafilterValuationLimit → ValuationAdaptedLogJacobian → AlgebraicLogDerivativeControl → UniformLogJacobianRatioBound

theorem uniform_log_jacobian_bounds (dual : DualDerivationsExist2) (ext : DerivationBasisExtensionality) (simple : valuationSubringPrinciple)
    (hSeparatedRootCoeffBound : valuationRootStatement) (hNearestRootCriticalPoint : ValuationSubringEstimate) (limit : UltrafilterValuationLimit) (lift : DerivationStatement) (hWeightRelation2 : ValuationAdaptedLogJacobian)
    (logDeriv6 : AlgebraicControlFromRootBounds) (step : SimpleExtensionFromDualDerivations) (top : AmbientExtensionFromLocalSteps) (primal : JacobianLowerBoundFromExtension)
    (bound : JacobianRatioBoundFromControl) : UniformLogJacobianLowerBound ∧ UniformLogJacobianRatioBound :=
  ⟨primal dual ext lift limit hWeightRelation2 (top (logDeriv6 simple hSeparatedRootCoeffBound hNearestRootCriticalPoint) (step dual)),
    bound lift limit hWeightRelation2 (logDeriv6 simple hSeparatedRootCoeffBound hNearestRootCriticalPoint)⟩

end ArithmeticCore.V.TensorValuationExtension
