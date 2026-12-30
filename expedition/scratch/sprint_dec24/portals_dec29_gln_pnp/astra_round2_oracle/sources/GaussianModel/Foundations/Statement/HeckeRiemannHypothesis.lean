import Mathlib

namespace GaussianFoundations.Statement
open NumberField Complex Filter

structure Hecke (K : Type) [Field K] [NumberField K] where
  χ : Ideal (𝓞 K) →*₀ ℂ
  𝔪 : Ideal (𝓞 K)
  ne_bot : 𝔪 ≠ ⊥
  norm_eq (𝔞) : 𝔞 ≠ ⊥ → IsCoprime 𝔞 𝔪 → ‖χ 𝔞‖ = 1
  eq_zero (𝔞) : ¬IsCoprime 𝔞 𝔪 → χ 𝔞 = 0
  t : InfinitePlace K → ℝ
  n : InfinitePlace K → ℤ
  principal (a : 𝓞 K) : a ≠ 0 → a - 1 ∈ 𝔪 →
    χ (.span {a}) = ∏ v : InfinitePlace K, (v (a : K) : ℂ) ^ (t v * I) * (v.embedding a / v (a : K)) ^ n v

variable {K : Type} [Field K] [NumberField K]

def Hecke.Radial (ψ : Hecke K) : Prop := ∀ v : InfinitePlace K, v.IsComplex → ψ.n v = 0

def Hecke.IsPower (ψ : Hecke K) (s : ℂ) : Prop := ∀ 𝔞 ≠ ⊥, IsCoprime 𝔞 ψ.𝔪 → ψ.χ 𝔞 = (𝔞.absNorm : ℂ) ^ s

structure Hecke.IsHeckeLFunction (ψ : Hecke K) (L : ℂ → ℂ) : Prop where
  hasSum (s : ℂ) : 1 < s.re → HasSum (fun 𝔞 : Ideal (𝓞 K) => ψ.χ 𝔞 / (𝔞.absNorm : ℂ) ^ s) (L s)
  meromorphic : MeromorphicOn L Set.univ
  analytic (s : ℂ) : ¬ψ.IsPower (s - 1) → AnalyticAt ℂ L s

def RiemannHypothesis : Prop := ∀ (K : Type) [Field K] [NumberField K] (ψ : Hecke K),
  ∃ L, ψ.IsHeckeLFunction L ∧ ∀ s : ℂ, 1 / 2 < s.re → ¬ψ.IsPower (s - 1) → L s ≠ 0

def PrimeSums : Prop := ∀ (K : Type) [Field K] [NumberField K] (ψ : Hecke K), (∀ s, ¬ψ.IsPower s) → ∀ ε > (0 : ℝ),
  (fun x : ℝ => ∑ᶠ (𝔭 : Ideal (𝓞 K)) (_ : 𝔭.IsMaximal ∧ 𝔭.absNorm ≤ x), ψ.χ 𝔭) =O[atTop] fun x => x ^ (1 / 2 + ε)

open IsDedekindDomain IdeleClassGroup

def IdelicRiemannHypothesis : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (χ : IdeleClassGroup (𝓞 K) K →ₜ* Circle)
    (ϖ : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ), (∀ v, Valued.v (ϖ v).val = WithZero.exp (-1 : ℤ)) →
    ∃ (E : ℂ → ℂ) (m : ℕ) (τ : ℝ), Differentiable ℂ E ∧ m ≤ 1 ∧ (∀ s : ℂ, 1 / 2 < s.re → E s ≠ 0) ∧ ∀ s : ℂ, 1 < s.re →
      HasProd (fun v : {v | ∀ u, Valued.v u.val = 1 → χ (ofAdicCompletion (𝓞 K) K v u) = 1} =>
        (1 - χ (ofAdicCompletion (𝓞 K) K v (ϖ v)) / (v.val.asIdeal.absNorm : ℂ) ^ s)⁻¹) (E s / (s - τ * I - 1) ^ m)

def SameCharacters : Prop := ∀ (K : Type) [Field K] [NumberField K],
  let Same (χ : IdeleClassGroup (𝓞 K) K →ₜ* Circle) (ψ : Hecke K) := ∀ v ϖ, IsCoprime v.asIdeal ψ.𝔪 →
    Valued.v ϖ.val = WithZero.exp (-1 : ℤ) → χ (ofAdicCompletion (𝓞 K) K v ϖ) = ψ.χ v.asIdeal
  (∀ χ, ∃ ψ, Same χ ψ ∧ ∀ v, (∀ u, Valued.v u.val = 1 → χ (ofAdicCompletion (𝓞 K) K v u) = 1) → IsCoprime v.asIdeal ψ.𝔪) ∧
    (∀ ψ, ∃! χ, Same χ ψ) ∧
    ∀ χ ψ, Same χ ψ → (ψ.Radial ↔ ∀ w u, w.IsComplex → ‖u.val‖ = 1 → χ (ofCompletion (𝓞 K) K w u) = 1)

end GaussianFoundations.Statement
