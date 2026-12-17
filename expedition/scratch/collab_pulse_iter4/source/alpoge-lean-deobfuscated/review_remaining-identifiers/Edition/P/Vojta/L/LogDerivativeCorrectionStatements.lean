/- Reading edition
Defines hypotheses for bounded polynomial test families and formulates derivation
corrections controlling logarithmic derivatives under absolute values and at large primes.
-/

module
public import P.Vojta.L.LogDerivApproxAndTransferStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open Matrix ArithmeticCore.V.Vojta
open Fintype (card)

namespace Germ
variable {F : Type} [Field F] (𝒢 : Germ F)

def LogCorrectionHypotheses (a a' X L r : ℕ) {ι γ β : Type} [Fintype ι] [Fintype γ] [Fintype β] (ξ : ι → 𝒢.K)
    (y : γ → 𝒢.K) (I : Fin r → ι) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) :
    Prop :=
  elimSizeBound r a ^ 2 ≤ a' ∧ 𝒢.s ≤ a ∧ 𝒢.Admissible4 a' X L 6 ∧ 𝒢.NonexceptionalSUnitValuationBound a X L ξ ∧
      𝒢.CompleteDerivationFrame X L v u ∧
    card γ ≤ a ∧ (∀ k, 𝒢.weightedSimplex X L (y k) ∧ ∃ c : ℚ, 𝒢.z.val (y k) = c) ∧
    (∀ k, ∃ c : ℚ, 𝒢.z.val (ξ (I k)) = c) ∧ (∀ i k, v i (y k) = 0) ∧ logJacobianDet v (ξ ∘ I) ≠ 0 ∧
    LinearIndependent F (𝒢.derivationEvalMatrix u y).row ∧ BoundedAlgebraicRelation a y (ξ ∘ I) ξ

def ControlsDerivationCorrections (b : ℕ) {γ ι μ : Type} {r : ℕ} (y : γ → 𝒢.K) (t : Fin r → 𝒢.K) (ξ : ι → 𝒢.K)
    (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (f : μ → 𝒢.K) : Prop :=
  ∀ v' : Fin r → Derivation ℚ (AlgebraicClosure 𝒢.K) (AlgebraicClosure 𝒢.K),
    (∀ i g, v' i (algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) g) = algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (v i g)) →
    ∀ (O : ValuationSubring (AlgebraicClosure 𝒢.K)) (𝒲 : ValuationCharData O b)
      (D : Derivation ℚ (AlgebraicClosure 𝒢.K) (AlgebraicClosure 𝒢.K)),
      (∀ P : MvPolynomial (γ ⊕ Fin r) ℤ, Bounded2 b P →
        algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (MvPolynomial.aeval (Sum.elim y t) P) = 0 ∨
          algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (MvPolynomial.aeval (Sum.elim y t) P) ∈ 𝒲.H) →
      (∀ l, 𝒲.ControlledApprox D (algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (f l))) →
        ∃ c : Fin r → AlgebraicClosure 𝒢.K, ∀ l, 𝒲.ControlledApprox (D + ∑ i, c i • v' i) (algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (ξ l))

def LogDerivativeCorrectionBounds (n M : ℕ) {ι μ κ β : Type} [Fintype κ] [Fintype β] (ξ : ι → 𝒢.K) (f : μ → 𝒢.K)
    (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) : Prop :=
  ∀ (w : AbsoluteValue F ℝ) (C : β → ℚ), let a := fun l => ((Rat.cast ∘ C) ᵥ* 𝒢.derivationEvalMatrix u f) l / 𝒢.z.val (f l)
    let b := fun (C' : κ → F) l => (C' ᵥ* 𝒢.derivationEvalMatrix v ξ + (Rat.cast ∘
        C) ᵥ* 𝒢.derivationEvalMatrix u ξ) l / 𝒢.z.val (ξ l)
    (∀ d : ℕ, (∀ j : ℕ, j ≠ 0 → 1 ≤ w j * j ^ d) → (∀ l, w (a l) ≤ 1) → ∃ C', ∀ l, w (b C' l) ≤ M ^ (d + 1)) ∧
    ∀ q : ℕ, q.Prime → n < q → IsNonarchimedean w → w q < 1 → (∀ l, w (a l) ≤ 1) → ∃ C', ∀ l, w (b C' l) ≤ 1

def LargePrimeLogCorrection (n : ℕ) {ι μ κ β : Type} [Fintype κ] [Fintype β] (ξ : ι → 𝒢.K) (f : μ → 𝒢.K)
    (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) : Prop :=
  ∀ (w : AbsoluteValue F ℝ) (C : β → ℚ), let a := fun l => ((Rat.cast ∘ C) ᵥ* 𝒢.derivationEvalMatrix u f) l / 𝒢.z.val (f l)
    let b := fun (C' : κ → F) l => (C' ᵥ* 𝒢.derivationEvalMatrix v ξ + (Rat.cast ∘
        C) ᵥ* 𝒢.derivationEvalMatrix u ξ) l / 𝒢.z.val (ξ l)
    ∀ q : ℕ, q.Prime → n < q → IsNonarchimedean w → w q < 1 →
      ∀ ρ : ℚ, w (q * ρ) ≤ 1 → (∀ l, ∃ e : ℤ, w (𝒢.z.val (f l)) = w q ^ e ∧ w (a l - ρ * e) ≤ 1) →
        ∃ C', ∀ l, w (q * b C' l) ≤ 1 ∧ ∀ e : ℤ, w (𝒢.z.val (ξ l)) = w q ^ e → w (q * (b C' l - ρ * e)) < 1
end Germ

def ControlledTestFamilyExistence : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a a' X L r : ℕ) (ι γ β : Type)
  [Fintype ι] [Fintype γ] [Fintype β] (ξ : ι → 𝒢.K) (y : γ → 𝒢.K) (I : Fin r → ι)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.LogCorrectionHypotheses a a' X L r ξ y I v u →
    ∃ (N : ℕ) (τ : Fin N → MvPolynomial γ ℤ), let f := fun l => MvPolynomial.aeval y (τ l)
      (∀ l, Bounded2 (elimSizeBound r a) (τ l)) ∧ 𝒢.NonexceptionalSUnitValuationBound (2 * elimSizeBound r a) X (L +
          endpointCutWeight a' 1) f ∧
        LinearIndependent F (𝒢.derivationEvalMatrix u f).row ∧ 𝒢.ControlsDerivationCorrections
            (elimSizeBound r a) y (ξ ∘ I) ξ v f

def LogCorrectionFromTestFamily : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a a' X L r N : ℕ)
  (ι γ β : Type) [Fintype ι] [Fintype γ] [Fintype β] (ξ : ι → 𝒢.K) (y : γ → 𝒢.K) (I : Fin r → ι)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (τ : Fin N → MvPolynomial γ ℤ),
  𝒢.LogCorrectionHypotheses a a' X L r ξ y I v u → let f := fun l => MvPolynomial.aeval y (τ l)
    (∀ l, Bounded2 (elimSizeBound r a) (τ l)) → 𝒢.NonexceptionalSUnitValuationBound (2 * elimSizeBound r a) X (L +
        endpointCutWeight a' 1) f →
    LinearIndependent F (𝒢.derivationEvalMatrix u f).row → 𝒢.ControlsDerivationCorrections
        (elimSizeBound r a) y (ξ ∘ I) ξ v f →
      𝒢.LogDerivativeCorrectionBounds a' (X ^ size (L + endpointCutWeight a' 6)) ξ f v u

def PrimeCorrectionFromTestFamily : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a a' X L r N : ℕ)
  (ι γ β : Type) [Fintype ι] [Fintype γ] [Fintype β] (ξ : ι → 𝒢.K) (y : γ → 𝒢.K) (I : Fin r → ι)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (τ : Fin N → MvPolynomial γ ℤ),
  𝒢.LogCorrectionHypotheses a a' X L r ξ y I v u → let f := fun l => MvPolynomial.aeval y (τ l)
    (∀ l, Bounded2 (elimSizeBound r a) (τ l)) → 𝒢.NonexceptionalSUnitValuationBound (2 * elimSizeBound r a) X (L +
        endpointCutWeight a' 1) f →
    LinearIndependent F (𝒢.derivationEvalMatrix u f).row → 𝒢.ControlsDerivationCorrections
        (elimSizeBound r a) y (ξ ∘ I) ξ v f →
      𝒢.LargePrimeLogCorrection a' ξ f v u

def TestFamilyFromDerivationLifts : Prop := TensorValuationExtension.DerivationStatement → GermBasicProperties →
    PerturbationStabilityStatement → DualFrameNormalization → MultiVarElimApproxStatement → ControlledTestFamilyExistence
def LogCorrectionFromValuationBounds : Prop := TensorValuationExtension.DerivationStatement →
    ValuationAdaptedLogJacobian → GermBasicProperties → PerturbationStabilityStatement → DualFrameNormalization →
  IntegralValueAbsBound → NonarchValuationCharStatement → LogCorrectionFromTestFamily
def PrimeCorrectionFromValuationLifts : Prop := TensorValuationExtension.DerivationStatement →
    ValuationAdaptedLogJacobian → GermBasicProperties → PerturbationStabilityStatement → DualFrameNormalization →
  NonarchValuationCharStatement → PrimeCorrectionFromTestFamily
def LogCorrectionAssembly : Prop := ControlledTestFamilyExistence → LogCorrectionFromTestFamily →
    PrimeCorrectionFromTestFamily → GermLogDerivTransferStatement

end ArithmeticCore.V.AtlasAssembly
