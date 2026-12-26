/- Reading edition
States input propositions on modular nonmembership witnesses, subgroup closure and
stabilizer bounds, and pullback of automorphic forms along embeddings, then records their
conditional assembly into a simple stabilizer statement.
-/

import P.PureShimura.A.ArithmeticGroupCellStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers
open Matrix
open Transfer4 (queryKey Lower2)
open W (reindexRat AdmissibleExtension isIrreducibleDatum)
def weights5 (D : Datum2) (U : RationalSubspace D.n) : Prop := ∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U
def ModularNonmembershipWitness : Prop := ∀ n : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ m ≤ n, ∀ (v : Fin m → Fin m → ℤ) (S : Set (Fin m)) i, (∀ j k, |v j k| ≤ n) →
  v i ∉ Submodule.span ℤ (v '' S) → ∃ ν, ¬ (q : ℤ) ∣ ν ⬝ᵥ v i ∧ ∀ j ∈ S, (q : ℤ) ∣ ν ⬝ᵥ v j
def SubgroupClosureAndRationality : Prop := ∀ n (L : LieLattice2 n) T (R : PadicLevelBounds.RootDecomposition L T) (V : Submodule ℂ (Vec2 n ℂ)), (periodPoints2 L).Nonempty → Lie.Sub L V →
  (∀ j, R.z j ∈ V → R.z (R.conjIndex2 j) ∈ V) → ∀ i, (R.A · i) ∈ Submodule.span ℤ ((fun j => (R.A · j)) '' {j | R.z j ∈ V}) → R.z i ∈ V
def projectionStabilizerBound : Prop := ∀ D : Datum2, ∃ c : ℕ, ∀ y U (B : ℕ), D.IsAdmissibleExtension U y → D.PrimePowerOrbitLocalSpec U B → weights5 D U →
  ∃ x 𝔱 δ, DiagonalTorsion D y U 0 ((B + 2) ^ c) x 𝔱 δ ∧ 𝔱 ≤ U
def simpleDomainStabilizerBound : Prop := ∀ D, isIrreducibleDatum D → ∃ n c : ℕ, ∀ y U (B : ℕ), D.IsAdmissibleExtension U y → D.PrimePowerOrbitLocalSpec U B → weights5 D U →
  ∃ (D₁ : Datum2) (ι : SymplecticGrowth D D₁) (X N s : ℕ) (τ : Fin s → SquareMatrix D₁.n ℚ), isIrreducibleDatum D₁ ∧ D₁.n ≤ n ∧ AdmissibleExtension D D₁ ι X X ∧ X + N ≤ (B + 2) ^ c ∧ 0 < N ∧
    (∀ j, D₁.Hom D₁ (τ j) ∧ Lower2 N (τ j)) ∧ (∀ a, a ∈ U ↔ ∀ j, τ j *ᵥ ι *ᵥ a = ι *ᵥ a) ∧
    ∀ M, 0 < M → 3 ∣ M → ∀ γ ∈ D.level2 M, ∃ β ∈ D₁.level2 M, ι * queryKey γ.1 = queryKey β.1 * ι
def SimpleStabilizerAssembly : Prop := ModularNonmembershipWitness → SubgroupClosureAndRationality → projectionStabilizerBound → PadicLevelBounds.BoundedDenominatorStatement → PadicLevelBounds.FieldEnlargementBound → PadicLevelBounds.reductionExistsStatement → PadicLevelBounds.ResiduePowerLifting → PadicLevelBounds.arithmeticGroupFacts → simpleDomainStabilizerBound
def ModularFormPullback : Prop := ∀ D D₁ (ι : SymplecticGrowth D D₁) N X, isIrreducibleDatum D → isIrreducibleDatum D₁ → AdmissibleExtension D D₁ ι N X → ∃ (e : ℕ) (j : Vec2 D.n ℝ → ℂ), 0 < e ∧ e ≤ D₁.n ∧
  (∀ y ∈ D.X, j y ≠ 0) ∧ ∀ Γ ≤ D.level2 3, ∀ Γ₁ ≤ D₁.level2 3, (∀ γ ∈ Γ, ∃ β ∈ Γ₁, ι * queryKey γ.1 = queryKey β.1 * ι) → ∀ k, ∀ f ∈ modularFormSet D₁ Γ₁ k,
    (fun y => j y ^ k * f (reindexRat ι y)) ∈ modularFormSet D Γ (e * k)
def ModularPullbackAssembly (S : Scheme2) : Prop := SubdataAndModularForms.ModelProjectiveEmbeddingBounds S → simpleDomainStabilizerBound → ModularFormPullback → FiniteDegreeClosureCardBound → uniformRestrictedStabilizerBound
end PureShimura2.GeometricPointStabilizers
