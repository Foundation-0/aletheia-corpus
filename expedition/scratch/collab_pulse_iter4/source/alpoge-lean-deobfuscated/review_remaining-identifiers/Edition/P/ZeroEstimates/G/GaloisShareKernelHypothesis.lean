/- Reading edition
Defines a uniform Frobenius share kernel hypothesis for Galois number fields and sets up
cyclotomic Galois actions for evaluating Dirichlet characters.
-/

module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import P.ZeroEstimates.F.FrobeniusSharesAndKernelPrimeSums

@[expose] public section

namespace ZeroEstimates.FieldBounds

open NumberField Polynomial

def galoisShareKernelHypothesis : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L], ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
    shareKernelBound (frobeniusShare L) (splitPrimes L) δ

instance cyclotomicFieldIsCyclotomic (N : ℕ) [NeZero N] :
    IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) := by
  have h : @IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) _ _ (CyclotomicField.algebra N ℚ) :=
    inferInstance
  convert h
  exact Subsingleton.elim _ _

instance cyclotomicFieldIsGalois (N : ℕ) [NeZero N] : IsGalois ℚ (CyclotomicField N ℚ) :=
  IsCyclotomicExtension.isGalois {N} ℚ (CyclotomicField N ℚ)

instance dirichletConductorNeZero {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : NeZero χ.conductor :=
  ⟨χ.conductor_ne_zero⟩

noncomputable def dirichletValueOnGalois (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    (c : CyclotomicField N ℚ ≃ₐ[ℚ] CyclotomicField N ℚ) : ℂ :=
  χ ((IsCyclotomicExtension.Rat.galEquivZMod N (CyclotomicField N ℚ) c : (ZMod N)ˣ) : ZMod N)

end ZeroEstimates.FieldBounds
