import GaussianModel.Foundations.Statement.Codes
import GaussianModel.Foundations.CodesAndCurves.SymmetricFamilies
import GaussianModel.Foundations.Defs.FactorExchange

namespace GaussianFoundations.Integers
open Filter MeasureTheory Probe

def Classes.Lipschitz {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {ι : Type} [Finite ι]
    (θ : Classes D Z) (A : Z → L.Sub ι) : Prop := ∃ C, ∀ h > 0, ∀ z, ∀ᶠ P in atTop,
  ∫ x in θ.given, thickDist D x (h * Z.exp z) (A z) (A (z * (θ.cls x)⁻¹)) ∂window D θ.length P ≤ C * h

class CodesHaveTestExtension : Prop where
  out (L : Lin) [World L] [Sheaves L] [Places L] : ∃ (L' : Lin) (_ : World L') (φ : Ext L L'), φ.Conservative ∧
    ((Neutral : Class L).HasSwaps → (Neutral : Class L').HasSwaps) ∧
    ∀ {D : PrimeDivisors L Nat.Primes} {Z : Flow} (θ : Classes D Z) {A : Z → L.Sub Unit}, θ.IsCode A → FiniteHeight A → symmetries A = .univ →
      ∃ b : Bounds Z, Rich b Neutral (fun z => φ (A z)) ∧ Probe.Symmetric Neutral (fun z => φ (A z)) ∧ (θ.Lipschitz A → b.Lipschitz)

class ReducedFamilies : Prop where
  out {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (θ : Classes D Z) {A : Z → L.Sub Unit} :
    θ.IsCode A → FiniteHeight A → (∃ z, ¬Neutral (A z)) →
    ∃ (Z' Z'' : Flow) (i : Z' →ₜ* Z) (q : Z'.Hom Z'') (ρ : Acts Z' (fieldOf A)) (A' : Z'' → L.Sub Unit),
      Function.Injective i ∧ (∀ u, Z.pos (i u) = Z'.pos u) ∧ Set.range i = symmetries A ∧ (∀ u, q u = 1 ↔ ∀ z, A (z * i u) = A z) ∧
      (∀ u z, ρ u (A z) = A (z * i u)) ∧ (∀ u z, ρ u (A' z) = A' (z * q u)) ∧ fieldOf A' = fieldOf A ∧ A'.Injective ∧
      ∃ (L' : Lin) (_ : World L') (φ : Ext L L') (b : Bounds Z''), Rich b Neutral (fun z => φ (A' z)) ∧
        Probe.Symmetric Neutral (fun z => φ (A' z)) ∧ φ.Conservative ∧ ((Neutral : Class L).HasSwaps → (Neutral : Class L').HasSwaps) ∧
        (θ.Lipschitz A → b.Lipschitz)

end GaussianFoundations.Integers
