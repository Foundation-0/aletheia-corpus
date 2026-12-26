/- Reading edition
Defines Witt coordinate symbols and Frobenius symbols of integer polynomials, kernel
series expansions and period representations over number fields, and states the existence
of good primes where admissible polynomials vanish at twisted points.
-/

import P.Arithmetic.U.UniformGoodPrimeStatement

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Flat
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField HeightElimination
    ArithmeticCore.NumberFields Module IsDedekindDomain

section CombinationSystem
variable (p : ℕ) [Fact p.Prime] (n : ℕ) {ι κ Ψ : Type}
abbrev CombinationSystem (ι : Type) : Type := CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n
def symbol (f : MvPolynomial ι ℤ) : WittVector p (CombinationSystem p n ι) :=
  eval₂ (Int.castRingHom _) (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) f
def frobeniusSymbol (f : MvPolynomial ι ℤ) : CombinationSystem p n ι := wittFrobeniusSubstitution p _ _ (map
    (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)) f)
def truncatedRelationSpace (k : ℕ) (ρ : κ → MvPolynomial ι ℤ) : Submodule (PrimeCoordinates.PrimeFieldClosure p)
    (CombinationSystem p n ι) :=
  relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k (fun i => symbol p n (ρ i)) * weightAtMost p _ _ 1 k
def InWeightedSpanModuloRelations (k : ℕ) (ρ : κ → MvPolynomial ι ℤ) (w : ι → ℕ) (Λ : MvPolynomial ι ℤ) (μ : Ψ →
    MvPolynomial ι ℤ) (m : Ψ → ℕ)
    (use : Finset Ψ) (E : ℕ) (P : CombinationSystem p n ι) : Prop :=
  frobeniusSymbol p n Λ * P ∈ (⨆ ψ ∈ use, Submodule.span (PrimeCoordinates.PrimeFieldClosure p) {frobeniusSymbol p n (μ ψ)} *
    (weightAtMost p _ _ 1 k ⊓ weightAtMost p _ _ (fun l => (w l : ℝ)) ((E : ℝ) - m ψ))) ⊔ truncatedRelationSpace p n k ρ
end CombinationSystem

def primeMultiplicity2 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) : ℕ :=
  multiplicity v.asIdeal (Ideal.span {x})
def mass2 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) : ℝ := Real.log (Ideal.absNorm v.asIdeal)
def BoundedWeightedHomogeneous {ι : Type} (k : ℕ) (w : ι → ℕ) (f : MvPolynomial ι ℤ) (D : ℕ) : Prop :=
  f.totalDegree ≤ k ∧ (∀ a, |f.coeff a| ≤ 2 ^ k) ∧ f.IsWeightedHomogeneous w D ∧ D ≤ k ^ 2

structure WeightedPolynomialPlaceData (F : Type) [Field F] [NumberField F] (n k : ℕ) (ι κ Φ Ψ : Type) where
  θ : ℝ
  w : ι → ℕ
  z : ι → 𝓞 F
  ρ : κ → MvPolynomial ι ℤ
  Λ : Φ → MvPolynomial ι ℤ
  lam : Φ → ℕ
  μ : Φ → Ψ → MvPolynomial ι ℤ
  mu : Φ → Ψ → ℕ
  use : Φ → Finset Ψ
  S : Finset (HeightOneSpectrum (𝓞 F))
  fin : HeightOneSpectrum (𝓞 F) → Φ
  up : HeightOneSpectrum (𝓞 F) → ℕ
  inf : InfinitePlace F → Φ
  V : InfinitePlace F → ℝ
  E : ℕ
  size : taylorJetHeightBound n F ≤ θ ∧ E ≤ k ∧ ∀ l, 0 < w l ∧ w l ≤ k ∧ HasConstantTaylorJet n (z l) ∧ logHouse (z l) ≤ w l * θ
  rel : ∀ i, (∃ D, BoundedWeightedHomogeneous k w (ρ i) D) ∧ aeval z (ρ i) = 0
  lead : ∀ f, BoundedWeightedHomogeneous k w (Λ f) (lam f) ∧ aeval z (Λ f) ≠ 0 ∧ logHouse (aeval z (Λ f)) ≤ lam f * θ
  term : ∀ f, ∀ ψ ∈ use f, BoundedWeightedHomogeneous k w (μ f ψ) (mu f ψ) ∧ logHouse (aeval z (μ f ψ)) ≤ mu f ψ * θ
  finite : ∀ v ∈ S, ∀ ψ ∈ use (fin v), aeval z (μ (fin v) ψ) ∈ v.asIdeal ^ up v
  infinite : ∀ v : InfinitePlace F, ∀ ψ ∈ use (inf v),
    v ((aeval z (μ (inf v) ψ) : 𝓞 F) : F) * Real.exp (V v + lam (inf v) * θ) ≤
      v ((aeval z (Λ (inf v)) : 𝓞 F) : F) * Real.exp (mu (inf v) ψ * θ)
  bounded : ∑ v ∈ S, up v * mass2 v + ∑ v : InfinitePlace F, v.mult * |V v| ≤ finrank ℚ F * (k ^ 3 * θ)
  weightedDifferenceLowerBound : finrank ℚ F * ((E + 4) * θ) ≤
    ∑ v ∈ S, ((up v : ℝ) - primeMultiplicity2 v (aeval z (Λ (fin v)))) * mass2 v + ∑ v : InfinitePlace F, v.mult * V v

def WeightedPolynomialPlaceData.admitsExpansions {F : Type} [Field F] [NumberField F] {n k : ℕ} {ι κ Φ Ψ :
    Type} (c : WeightedPolynomialPlaceData F n k ι κ Φ Ψ) (p : ℕ)
    [Fact p.Prime] (P : CombinationSystem p n ι) : Prop :=
  P ∈ weightAtMost p _ _ 1 k ∧ ∀ f, InWeightedSpanModuloRelations p n k c.ρ c.w (c.Λ f) (c.μ f) (c.mu f) (c.use f) (c.E + c.lam f) P

def degreeScale2 (k : ℕ) : ℕ := 1000 * k ^ 4
def constantFromBound (B : ℕ → ℕ) (k : ℕ) : ℕ := (100 * degreeScale2 k * (B (degreeScale2 k) + 1)) ^ 2

def vanishingModPrimeStatement (E n a : ℕ) (C : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype ι] [Fintype κ] [Fintype Φ] [Fintype Ψ] (k : ℕ)
    (c : WeightedPolynomialPlaceData F n k ι κ Φ Ψ) (M : 𝓞 F), Fintype.card ι ≤ a → Fintype.card κ ≤ a → Fintype.card Φ ≤ a →
    Fintype.card Ψ ≤ a → a ≤ k → M ≠ 0 → logNorm2 M ≤ k * c.θ → C k * (1 + Real.log (finrank ℚ F)) ^ E ≤ c.θ →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* ResidueClosureWittVectors p) (u : ResidueClosureWittVectors p),
        IsUnit u ∧ IsUnit (σ M) ∧ k < p ∧
      ∀ P, c.admitsExpansions p P → ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) (fun l => u ^ c.w l * σ (c.z l)) P = 0

def QuadraticParameterReduction : Prop := ∀ (E n a : ℕ) (B : ℕ → ℕ), 0 < n → 3 ≤ a → uniformGoodPrimeStatement E n (5 * a ^ 2) B →
  vanishingModPrimeStatement E n a (constantFromBound B)

end ArithmeticCore.Flat
