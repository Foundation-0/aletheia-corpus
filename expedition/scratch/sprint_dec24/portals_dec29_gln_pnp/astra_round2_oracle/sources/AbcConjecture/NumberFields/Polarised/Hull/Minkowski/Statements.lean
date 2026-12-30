module
public import AbcConjecture.NumberFields.Consequences.PolarisedMaps.AbsoluteSiegelLemma
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers

@[expose] public section

noncomputable section
namespace AbcNumberFields.Polarised.Hull
open AbcNumberFields.Polarised Module Real NumberField NumberField.mixedEmbedding NumberField.InfinitePlace MeasureTheory Matrix
open scoped nonZeroDivisors Classical

def placeNorm {K : Type} [Field K] [NumberField K] (w : FinitePlace K) : ℝ :=
  (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)

def idealBox {K : Type} [Field K] [NumberField K] {n : ℕ} (e : FinitePlace K → Fin n → ℤ) : Set (Fin n → K) :=
  {x | ∀ w j, size (.inr w) (x j) ≤ placeNorm w ^ (-e w j)}

def embedVec {K : Type} [Field K] [NumberField K] {n : ℕ} (x : Fin n → K) : Fin n → mixedSpace K :=
  fun j => mixedEmbedding K (x j)

def infBox {K : Type} [Field K] [NumberField K] {n : ℕ} (M : InfinitePlace K → Matrix (Fin n) (Fin n) K)
    (ρ : InfinitePlace K → Fin n → ℝ) : Set (Fin n → mixedSpace K) :=
  {z | ∀ v j, normAtPlace v (∑ i, mixedEmbedding K (M v j i) * z i) ≤ ρ v j}

def ColumnPivot : Prop := ∀ (K : Type) [Field K] (f : AbsoluteValue K ℝ) (n : ℕ) (A : Matrix (Fin n) (Fin n) K)
  (y : Fin n → ℝ), A.det ≠ 0 → ∃ U : Matrix (Fin n) (Fin n) K, U.BlockTriangular id ∧ (∀ i, U i i = 1) ∧
    ∏ j, (⨆ i, f ((A * U) i j) * exp (y i)) = f A.det * exp (∑ i, y i)

def Approximation : Prop := ∀ (K : Type) [Field K] [NumberField K] (S : Finset (FinitePlace K))
  (t : FinitePlace K → K), ∀ ε > (0 : ℝ), ∃ a : K, (∀ w ∈ S, size (.inr w) (a - t w) ≤ ε) ∧
    ∀ w ∉ S, size (.inr w) a ≤ 1

def Perturb : Prop := ∀ (K : Type) [Field K] (f : AbsoluteValue K ℝ), IsNonarchimedean f →
  ∀ (m : ℕ) (b c : Fin m → K) (y : Fin m → ℝ), (∀ i, f (c i) * exp (y i) < ⨆ i, f (b i) * exp (y i)) →
    ⨆ i, f (b i + c i) * exp (y i) = ⨆ i, f (b i) * exp (y i)

def FiniteLattice : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (g : Gauge K n),
  ∃ (U : Matrix (Fin n) (Fin n) K) (e : FinitePlace K → Fin n → ℤ), U.det = 1 ∧ (Function.support e).Finite ∧
    (∀ x ∈ idealBox e, ∀ w j, size (.inr w) (((g.A (.inr w) * U) *ᵥ x) j) * exp (g.y (.inr w) j) ≤ 1) ∧
    ∑ᶠ w, ∑ j, (e w j : ℝ) * log (placeNorm w) ≤
      ∑ᶠ w : FinitePlace K, (log (size (.inr w) (g.A (.inr w)).det) + ∑ j, g.y (.inr w) j) +
        n * ∑ᶠ (w : FinitePlace K) (_ : g.y (.inr w) ≠ 0), log (placeNorm w)

def IdealOfExponents : Prop := ∀ (K : Type) [Field K] [NumberField K] (e : FinitePlace K → ℤ),
  (Function.support e).Finite → ∃ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
    (∀ a : K, a ∈ (I : FractionalIdeal (𝓞 K)⁰ K) ↔ ∀ w, size (.inr w) a ≤ placeNorm w ^ (-e w)) ∧
    (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) = exp (∑ᶠ w, (e w : ℝ) * log (placeNorm w))

def ProductDomain : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (I : Fin n → (FractionalIdeal (𝓞 K)⁰ K)ˣ),
  ∃ (L : AddSubgroup (Fin n → mixedSpace K)) (F : Set (Fin n → mixedSpace K)),
    (L : Set (Fin n → mixedSpace K)) = embedVec '' {x | ∀ j, x j ∈ (I j : FractionalIdeal (𝓞 K)⁰ K)} ∧
    IsAddFundamentalDomain L F volume ∧
    volume F = ENNReal.ofReal ((2 ^ (-(nrComplexPlaces K : ℤ)) * √|(discr K : ℝ)|) ^ n *
      ∏ j, (FractionalIdeal.absNorm (I j : FractionalIdeal (𝓞 K)⁰ K) : ℝ))

def IdealBoxDomain : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (e : FinitePlace K → Fin n → ℤ),
  (Function.support e).Finite → ∃ (L : AddSubgroup (Fin n → mixedSpace K)) (F : Set (Fin n → mixedSpace K)),
    (L : Set (Fin n → mixedSpace K)) = embedVec '' idealBox e ∧ IsAddFundamentalDomain L F volume ∧
    volume F ≤ ENNReal.ofReal ((2 ^ (-(nrComplexPlaces K : ℤ)) * √|(discr K : ℝ)|) ^ n *
      exp (∑ᶠ w, ∑ j, (e w j : ℝ) * log (placeNorm w)))

def RealBoxVolume : Prop := ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (ρ : Fin n → ℝ), M.det ≠ 0 → (∀ j, 0 < ρ j) →
  volume {z : Fin n → ℝ | ∀ j, |(M *ᵥ z) j| ≤ ρ j} = ENNReal.ofReal (|M.det|⁻¹ * ∏ j, 2 * ρ j)

def ComplexBoxVolume : Prop := ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (ρ : Fin n → ℝ), M.det ≠ 0 →
  (∀ j, 0 < ρ j) → volume {z : Fin n → ℂ | ∀ j, ‖(M *ᵥ z) j‖ ≤ ρ j} =
    ENNReal.ofReal ((‖M.det‖ ^ 2)⁻¹ * ∏ j, π * ρ j ^ 2)

def BoxShape : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (M : InfinitePlace K → Matrix (Fin n) (Fin n) K)
  (ρ : InfinitePlace K → Fin n → ℝ), (∀ v, (M v).det ≠ 0) →
    IsCompact (infBox M ρ) ∧ Convex ℝ (infBox M ρ) ∧ ∀ z ∈ infBox M ρ, -z ∈ infBox M ρ

def BoxVolume : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (M : InfinitePlace K → Matrix (Fin n) (Fin n) K)
  (ρ : InfinitePlace K → Fin n → ℝ), (∀ v, (M v).det ≠ 0) → (∀ v j, 0 < ρ v j) →
    volume (infBox M ρ) = ENNReal.ofReal (∏ v, (size (.inl v) (M v).det)⁻¹ *
      ∏ j, if v.IsReal then 2 * ρ v j else π * ρ v j ^ 2)

def FiniteLatticeOf : Prop := ColumnPivot → Approximation → Perturb → FiniteLattice
def IdealBoxDomainOf : Prop := IdealOfExponents → ProductDomain → IdealBoxDomain
def BoxVolumeOf : Prop := RealBoxVolume → ComplexBoxVolume → BoxVolume
def GaugeMinkowskiOf : Prop := FiniteLattice → IdealBoxDomain → BoxShape → BoxVolume → GaugeMinkowski

end AbcNumberFields.Polarised.Hull
