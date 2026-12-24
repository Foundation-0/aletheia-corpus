/- Reading edition
Defines saturated Lie algebras on doubled period spaces and generic fibers cut out by
rational subspaces, stating invariance under modular action and a correspondence between
fibers and product loci.
-/

import P.Shimura.J.JacobianControlAndWeaklySpecialSets

set_option autoImplicit false
noncomputable section
namespace MixedShimura3
open Matrix PureShimura2 MixedDatum
section
variable {n : ℕ} (D : ActionCompatibilityData n) (μ₀ a : Vec2 n ℂ) (G : Submodule ℚ (Fin n ⊕ Fin n → ℚ))
def IsLieClosed2 : Prop := (∀ x ∈ G, ∀ y ∈ G, Sum.elim (ad D.L ℚ (x ∘ .inl) *ᵥ y ∘ .inl) (ad D.L ℚ (x ∘ .inr) *ᵥ y ∘ .inr) ∈ G) ∧
  ∀ s ∈ D.u, Sum.elim s (fun _ => 0) ∈ G ∧ Sum.elim (fun _ => 0) s ∈ G
def eval2 : Set (Vec2 n ℂ) := {μ ∈ hermitianDomain2 D μ₀ | Sum.elim a μ ∈ MixedShimura2.spanOver2 ℂ (G : Set (Fin n ⊕ Fin n → ℚ))}
end
def IsSaturated2 {g r : ℕ} (𝔲 : MixedShimura2.Sub r) (𝔥 : Siegel2.Lie ((g + g) + (r + r))) : Prop := ∀ T T', MixedShimura2.IsAdmissibleExtension 𝔥 (MixedShimura2.reindexedBlockDiagonal T T') →
  ∀ Z ∈ MixedShimura2.lieLocus (MixedShimura2.modular_uniform_below_budget g 𝔲) T, ∀ Z' ∈ MixedShimura2.lieLocus (MixedShimura2.modular_uniform_below_budget g 𝔲) T', MixedShimura2.IsAdmissibleExtension 𝔥 (MixedShimura2.reindexedBlockDiagonal Z Z')
def SaturatedActionInvariance : Prop := ForAllBoundedTuples fun _ r B => ∀ 𝔲 (E₂ : Datum2) e₂ 𝔥 (G : RationalSubspace E₂.n) γ, ∀ δ ∈ B.D.level2 3, LinearGroup.IsProductDatum (E := E₂) e₂ → MixedShimura2.FixesLowVectors γ → IsSaturated2 𝔲 𝔥 →
  ∃ hPrime7 G', IsSaturated2 𝔲 hPrime7 ∧ ∀ a, ∀ z ∈ B.X r, ExplicitAbc B B e₂ 𝔥 G a z ↔ ExplicitAbc B B e₂ hPrime7 G' a (modularAction γ δ z)
def GenericFiberCorrespondence : Prop := forAllCoordinateEmbeddings fun _ D μ₀ _ _ B 𝔲 e => ∀ a ∈ hermitianDomain2 D μ₀, ∀ (E₂ : Datum2) e₂, LinearGroup.IsProductDatum (E := E₂) e₂ →
  (∀ G, IsLieClosed2 D G → (eval2 D μ₀ a G).Nonempty → ∃ 𝔥 G₂, IsSaturated2 𝔲 𝔥 ∧ {z | ExplicitAbc B B e₂ 𝔥 G₂ (e.σ a) z} = e.σ '' eval2 D μ₀ a G) ∧
  ∀ 𝔥 G₂, IsSaturated2 𝔲 𝔥 → ∀ μ ∈ hermitianDomain2 D μ₀, ExplicitAbc B B e₂ 𝔥 G₂ (e.σ a) (e.σ μ) →
    ∃ G, IsLieClosed2 D G ∧ eval2 D μ₀ a G = {μ' ∈ hermitianDomain2 D μ₀ | ExplicitAbc B B e₂ 𝔥 G₂ (e.σ a) (e.σ μ')}
def GenericFiberAssembly : Prop := frameTransportUnderBasisChange → SpecialSubvarietyAxioms → FamilyCriterionAndCountableCover → coordinateEmbeddingExists → embeddingDomainCorrespondence → domainAutomorphismProperties → formClosureAndSeparation → compatibleLevelsExist → CoordinateClosedImpliesGrowthClosed → FormClosedImpliesCoordinateClosed → SaturatedActionInvariance → GenericFiberCorrespondence → weaklySpecialIrreducible → graphSpecialIsWeaklySpecial → ProductModelAndOrbitCriterion → SliceSubvarietyAndDimension →
  (∃ S, jacobianControlledLociFinite S) → graphZilberPink
end MixedShimura3
