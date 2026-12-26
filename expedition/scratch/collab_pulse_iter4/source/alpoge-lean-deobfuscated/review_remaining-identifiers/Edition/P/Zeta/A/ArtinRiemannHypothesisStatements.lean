/- Reading edition
States zero restrictions for the entire factors of Dedekind zeta and Artin Euler products after accounting
for the pole at 1. Every numerator zero in Re(s) > 0 must lie on the critical line. The factored Artin version
imposes this on every zero of its additional denominator and sets that factor equal to 1 in dimension one.
-/

module

public import P.Zeta.A.ArtinLFunctionStatements

@[expose] public section

namespace ZetaTheory

open NumberField IsDedekindDomain

noncomputable section

def internalERH : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
    (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta K s) ∧
    ∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2

def artinRiemannFactoredStatement : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ Gal(L/K) V) (P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ),
    (∀ v, IsEulerFactor2 ρ v (P v)) →
    ∃ f g : ℂ → ℂ, Differentiable ℂ f ∧ Differentiable ℂ g ∧ (∃ s, g s ≠ 0) ∧
      (∀ s : ℂ, g s = 0 → s.re = 1 / 2) ∧ (∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
      (∀ s : ℂ, 1 < s.re →
        HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
          (f s / (g s * (s - 1) ^ Module.finrank ℂ ρ.invariants))) ∧
      (Module.finrank ℂ V = 1 → ∀ s, g s = 1)

def artinRiemannHypothesis : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ Gal(L/K) V) (P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ),
    (∀ v, IsEulerFactor2 ρ v (P v)) →
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
      ∀ s : ℂ, 1 < s.re →
        HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
          (f s / (s - 1) ^ Module.finrank ℂ ρ.invariants)

end

end ZetaTheory
