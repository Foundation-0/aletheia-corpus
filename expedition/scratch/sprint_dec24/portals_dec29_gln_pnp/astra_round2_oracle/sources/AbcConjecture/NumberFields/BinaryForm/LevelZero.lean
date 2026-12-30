module
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

noncomputable section
namespace AbcNumberFields.BinaryForm
open MvPolynomial

def coLinear {K : Type} [Field K] {q : ℕ} (g₀ : K) (θ : Fin q → K) (v : Fin q) : MvPolynomial (Fin 2) K :=
  C g₀ * ∏ w ∈ Finset.univ.erase v, (X 1 - C (θ w) * X 0)

def PartialFractions : Prop :=
  ∀ (K : Type) [Field K] (q C N : ℕ) (g₀ : K) (θ : Fin q → K), 1 ≤ q → g₀ ≠ 0 → Function.Injective θ → q * C ≤ N →
    ∀ P : MvPolynomial (Fin 2) K, P.IsHomogeneous N →
      ∃ h : Fin q → MvPolynomial (Fin 2) K, (∀ v, (h v).IsHomogeneous (N - (q - 1) * C)) ∧
        P = ∑ v, h v * coLinear g₀ θ v ^ C

end AbcNumberFields.BinaryForm
