/- Reading edition
Defines explicit regular kernel coefficients and formulates reductions from derivative
estimates and matrix identities to weighted filtration bounds for kernel coefficients.
-/

module
public import P.Consequences.D.DifferentialKernelExpansionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves
open ArithmeticResults.Curves2 Finset

section Defs
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : IntegralBasisData k K} {ι : Type} [DecidableEq ι]
  (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι))

def copyTaylorCoeff (p : 𝓑.Index2 ⊕ ι) (f : K) (a : ℕ) : P.L := ((a.factorial : ℚ)⁻¹) • P.x p ((⇑𝓑.D)^[a] f)

def inversePowerTaylorCoeff (δ : P.L) (N b : ℕ) : P.L := (-1) ^ b * ((N + b - 1).choose b : P.L) * δ⁻¹ ^ (N + b)

def kernelCorrectionTaylorCoeff (l : ι) (n : ℕ) (j : 𝓑.Index2) : P.L :=
  ((n.factorial : ℚ)⁻¹) • (P.pd (.inr l))^[n] (kernelCorrectionCoeff P l j)

def dualBasisKernel (i : ι) (j : 𝓑.Index2) : P.L :=
  (∑ l, P.x (.inl j) (𝓑.dual l) * P.x (.inr i) (𝓑.ω l)) / (P.x (.inr i) 𝓑.t - P.x (.inl j) 𝓑.t)

def regularKernelCoeff (l : ι) (n : ℕ) (i : ι) (j : ℕ) : P.L :=
  (if l = i then
    ∑ l', ∑ r ∈ range (n + 1), copyTaylorCoeff P (.inr l) (𝓑.dual l') r * copyTaylorCoeff P (.inr i) (𝓑.ω l') (j + n + 1 - r)
  else
    ∑ l', ∑ r ∈ range (n + 1), copyTaylorCoeff P (.inr l) (𝓑.dual l') r * ∑ a ∈ range (j + 1),
      copyTaylorCoeff P (.inr i) (𝓑.ω l') a *
        inversePowerTaylorCoeff P (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) (n - r + 1) (j - a)) -
  ∑ j', kernelCorrectionTaylorCoeff P l n j' * ((j.factorial : ℚ)⁻¹) • (P.pd (.inr i))^[j] (dualBasisKernel P i j')

end Defs

def RegularKernelPartExpansion : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : IntegralBasisData k K)
  (ι : Type) [DecidableEq ι] (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)) (Y : IndependentDifferentialExtension P) (𝒪 : KernelLocalData Y) (l : ι) (n : ℕ) (i : ι)
    (j : ℕ), 𝒪.coeff (.inr i) j (Y.regularKernelPart l n i) = regularKernelCoeff P l n i j

def KernelCorrectionMatrixIdentity : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : IntegralBasisData k K)
  (ι : Type) [DecidableEq ι] (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)) (Y : IndependentDifferentialExtension P) (e : ℕ) (Φ : RelativeHeightBounds Y e) (l : ι) (n : ℕ),
    Φ.matrixValue (Y.normalizedKernelTaylorCoeff l n) = ((n.factorial : ℚ)⁻¹) • ((Φ.matrixValue (Y.kernel (.inr l))).map (P.pd (.inr l))^[n] -
      ∑ j, (P.pd (.inr l))^[n] (kernelCorrectionCoeff P l j) • Φ.matrixValue (Y.kernel (.inl j)))

def IteratedDerivativeFiltrationBound : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (𝓑 : IntegralBasisData k K) (ι M : Type)
  [DecidableEq ι] [DecidableEq M] (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)) (p : M → ι) (Γ : Finset P.L)
  (S : WeightedFiltration P.L M), AdmissibleCurveFiltration P p Γ S → ∀ (i : M) (f : P.L),
    f ∈ P.sub2 (insert (.inr (p i)) (Set.range Sum.inl)) → ∀ α ρ, f ∈ S.V α ρ → ∀ r : ℕ,
      (P.pd (.inr (p i)))^[r] f ∈ S.V (α + (r : ℤ) • Pi.single i 1) ρ

def RegularKernelCoeffFiltrationBound : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : IntegralBasisData k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] [DecidableEq M] (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)) (p : M ↪ ι),
    ∃ Γ : Finset P.L, ∀ S, AdmissibleCurveFiltration P p Γ S → ∀ (l : M) (n : ℕ) (i : M) (j : ℕ),
      regularKernelCoeff P (p l) n (p i) j ∈ S.V (Pi.single l (n + 1 : ℤ) + Pi.single i (j : ℤ)) 3

def KernelMatrixFiltrationBound : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : IntegralBasisData k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] [DecidableEq M] (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)) (Y : IndependentDifferentialExtension P)
  (p : M ↪ ι) (e : ℕ) (Φ : RelativeHeightBounds Y e), ∃ Γ : Finset P.L, ∀ S, AdmissibleCurveFiltration P p Γ S → ∀ (l : M) (n : ℕ) a b,
    Φ.matrixValue (Y.normalizedKernelTaylorCoeff (p l) n) a b ∈ S.V (Pi.single l (n + 1 : ℤ)) 3

def DerivativeToRegularKernelBound : Prop := IteratedDerivativeFiltrationBound → RegularKernelCoeffFiltrationBound
def DerivativeToKernelMatrixBound : Prop := KernelCorrectionMatrixIdentity → IteratedDerivativeFiltrationBound → KernelMatrixFiltrationBound
def KernelCoefficientBoundsReduction : Prop := RegularKernelPartExpansion → RegularKernelCoeffFiltrationBound → KernelMatrixFiltrationBound → KernelCoefficientBounds

end ArithmeticCore.HankelDeterminantsAndCurves
