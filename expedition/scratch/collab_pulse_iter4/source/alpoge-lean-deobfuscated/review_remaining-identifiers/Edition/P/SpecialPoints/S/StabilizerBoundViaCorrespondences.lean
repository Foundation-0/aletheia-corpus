/- Reading edition
Defines admissible correspondence data and states that bounded families of
correspondences, whose composites act as the identity on minimal subspaces, yield an
effective stabilizer witness bound.
-/

import P.SpecialPoints.P.PolynomialExponentAndMatrixEntryBounds

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.EffectiveStabilizerBounds
open PureShimura2 Setup6 EffectiveBounds3 Matrix
variable (S : Scheme2)
structure BoundedHomAndStabilizerData {D D' : Datum2} (𝒰 : Set (RationalSubspace D'.n)) (R : ℕ) (α : GeometricPointStabilizers.SymplecticGrowth D D') : Prop where
  hom : D.Hom D' α ∧ ∃ U₀, Top.boundedSubspaceWithPrime D' U₀ ∧ (∀ a, α *ᵥ a ∈ U₀) ∧ (∃ N ≤ R, D'.PrimePowerOrbitLocalSpec U₀ N) ∧ ∀ γ ∈ D'.level2 3,
    D'.Sub (U₀.map (castMap2 γ).mulVecLin) → LinearGroup.SpannedByBounded (U₀.map (castMap2 γ).mulVecLin) (R * R ^ 2) → U₀.map (castMap2 γ).mulVecLin ∈ 𝒰
  hDist7 : hzPrimeBound D' R ∧ boundedIntegralVector D' R
  ht : existsBounded R (homomorphismWitness S D D' α) ∧ existsBounded R (combinedStabilizerWitness S D')
def PeriodWitnessBoundFromFactorizations : Prop := ∀ (D : Datum2) R R' (ι : Type) [Fintype ι] (E : ι → Datum2) (α : ∀ j, GeometricPointStabilizers.SymplecticGrowth D (E j)) (β : ∀ j, GeometricPointStabilizers.SymplecticGrowth (E j) D) (𝒰 : ∀ j, Set (RationalSubspace (E j).n)),
  ScaleAtLeast65536 R → R ≤ R' → D.n ≤ R → Fintype.card ι ≤ R → (∀ j, BoundedHomAndStabilizerData S (𝒰 j) R (α j) ∧ ReducedFourVertexData R (β j) ∧ ∀ W ∈ 𝒰 j, existsBounded R' (KillingProjectionExponent S (E j) W) ∧ ∀ j', ∀ W' ∈ 𝒰 j',
    existsBounded R' (pairedSubspaceWitness S (E j) (E j') W W')) → (∀ U y, PureShimura2.E.IsMinimalFlat D U y → Minimal (fun V => D.IsMinimalLie V y ∧ V ≠ ⊥) U → ∀ a ∈ U,
      ∑ j, β j *ᵥ α j *ᵥ a = a) → existsBounded (A 99 R') (periodWitness2 S D)
end PureShimuraBounds2.EffectiveStabilizerBounds
