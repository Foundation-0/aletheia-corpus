import Motives.AbelianVarieties.Shtukas.Fibre.Defs
import Motives.AbelianVarieties.Weights.NumberField.GaloisGroup

namespace ShtukaTheory.Statement
open Filter Weights.Statement
open Weights.Field (toQ)

variable (W : HeightedPlaceSystem) {ℓ : ℕ} [Fact ℓ.Prime] {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V]
  [Module ℚ_[ℓ] V] [Module ℤ_[ℓ] V] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V] (ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) V)

noncomputable abbrev Spanned : Subalgebra ℤ_[ℓ] (Module.End ℚ_[ℓ] V) := Algebra.adjoin ℤ_[ℓ] (.range ρ)

noncomputable def matrixOf (g : NumberFieldGaloisGroup K) : Spanned ρ := ⟨ρ g, Algebra.subset_adjoin ⟨g, rfl⟩⟩

structure GoodPrime (p : ℕ) : Prop where
  prime : p.Prime
  large : 3 < p
  field : ¬ (p : ℤ) ∣ NumberField.discr K
  rep (u : Place K) (σ : NumberFieldGaloisGroup K) : ↑p ∈ u.asIdeal → IsInertiaAt u σ → ρ σ = 1

structure FrobAt {I : Index} (ω : I → W.Place) (F : I → NumberFieldGaloisGroup K) : Prop where
  moderate : I.Moderate fun i => W.char (ω i)
  good : ∀ᶠ i in I.𝒰, GoodPrime ρ (W.char (ω i))
  frob : ∀ᶠ i in I.𝒰, toQ K (F i) = W.frob (ω i)

def AtPrimes (I : Index) (P : ℝ → (I → W.Place) → (I → NumberFieldGaloisGroup K) → Prop) : Prop :=
  ∀ (p : I → ℕ) (a : ℝ), I.SizeLE (fun i => p i) a → (∀ᶠ i in I.𝒰, GoodPrime ρ (p i)) →
    ∀ᶠ ω in I.nearly fun i => W.above (p i), ∀ F, FrobAt W ρ ω F → P a ω F

structure ShtukaOf (θ : ℝ) (tr : Spanned ρ →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) (Z : ℝ → W.Boxes ℤ_[ℓ] (Spanned ρ)) (I : Index)
    (s : I → ℝ) : Prop where
  low : W.LowLattice (Z ∘ s) s
  scale (m : I → ℝ) (n t : I → ℕ) : I.HasSize m 0 → I.Modulus n → t ≤ n →
    (W.generic I).Same (fun i => Z (m i * s i) (n i) (t i)) fun i => Z (s i) (n i) (t i)
  value (ω F) (Δ : I → ℝ) : FrobAt W ρ ω F → (W.fibre I ω Δ).IsLattice (Z ∘ s)
  frobenius (ω F) (j : I → ℕ) : FrobAt W ρ ω F →
    let s' i := (W.char (ω i) : ℝ) ^ j i * s i
    let conj g := LinearMap.mulLeftRight ℤ_[ℓ] (matrixOf ρ g, matrixOf ρ g⁻¹)
    (W.fibre I ω s).Bdd (Z ∘ s') (Z ∘ s) (fun i => conj (F i ^ j i)) 0 ∧
    (W.fibre I ω s).Bdd (Z ∘ s) (Z ∘ s') (fun i => conj (F i ^ j i)⁻¹) 0
  short : AtPrimes W ρ I fun a ω F => (W.fibre I ω s).Vec (Z ∘ s) (fun i => matrixOf ρ (F i)) (θ * a)
  unique (Y : I → W.Boxes ℤ_[ℓ] (Spanned ρ)) : W.LowLattice Y s →
    AtPrimes W ρ I (fun a ω F => (W.fibre I ω s).Vec Y (fun i => matrixOf ρ (F i)) (θ * a)) →
    ∀ n t : I → ℕ, I.Modulus n → t ≤ n → (W.generic I).Same (fun i => Z (s i) (n i) (t i)) fun i => Y i (n i) (t i)
  algebra : AtPrimes W ρ I fun _ ω _ => let φ := W.fibre I ω s
    φ.Vec (Z ∘ s) 1 0 ∧ (∀ x y a b, φ.Vec (Z ∘ s) x a → φ.Vec (Z ∘ s) y b → φ.Vec (Z ∘ s) (x * y) (a + b)) ∧
    ∀ x a, φ.Vec (Z ∘ s) x a ↔ φ.Bdd (Z ∘ s) (fun _ => W.β ℤ_[ℓ]) (fun i => tr ∘ₗ .mulRight ℤ_[ℓ] (x i)) a

def RepresentationHasShtuka : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) [Field K] [NumberField K] (V : Type) [AddCommGroup V]
    [Module ℚ_[ℓ] V] [Module ℤ_[ℓ] V] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V] [FiniteDimensional ℚ_[ℓ] V] [Nontrivial V]
    (ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) V) (C θ : ℝ), IsNumberFieldGaloisRepresentation ρ → ρ.IsSemisimpleRepresentation → 0 ≤ θ →
  (∀ᶠ u : Place K in cofinite, ∀ σ, IsFrobeniusAt u σ → SmallTrace (ρ σ) (C * (ResidueFieldSize u : ℝ) ^ θ)) →
  ∃ (tr : Spanned ρ →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) (Z : ℝ → W.Boxes ℤ_[ℓ] (Spanned ρ)), (∀ x, tr x = LinearMap.trace ℚ_[ℓ] V x.1) ∧
    ∀ (I : Index) (s : I → ℝ), (∀ i, 0 < s i) → ShtukaOf W ρ θ tr Z I s

end ShtukaTheory.Statement
