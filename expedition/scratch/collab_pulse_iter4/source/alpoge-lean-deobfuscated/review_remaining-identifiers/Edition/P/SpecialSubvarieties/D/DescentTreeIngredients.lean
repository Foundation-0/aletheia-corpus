/- Reading edition
States the ingredients for building descent trees, namely Galois conjugate compatibility,
Lie span enlargement, bounded levels for joins, refinement existence and product
complexity bounds, and combines them to yield the lifted descent tree.
-/

import P.SpecialSubvarieties.Z.ZilberPinkStepImplications

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds
open Matrix PureShimura2 MixedShimura3 MixedShimura3.MixedDatum
open PureShimuraBounds2 (ScaleAtLeast65536 flagWeightsSatisfy coeffBound2 isBoundedDatum)
open Siegel2 (NonzeroScalarProportional)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable (F : ℕ → ℕ) (S : Scheme2)
def boundedProductDatum : Prop := ∀ (D D' : Datum2) R, isBoundedDatum D R → isBoundedDatum D' R → ∃ (E : Datum2) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n), LinearGroup.IsProductDatum e ∧ isBoundedDatum E (F R)
def GaloisConjugateCompat : Prop := On2 S 8 fun _ _ a _ R => ∀ σ : ℂ ≃+* ℂ, (∀ z, flagWeightsSatisfy (F R) z → σ z = z) → ∀ x x', Siegel2.F.GaloisRelated (a.B.X a.r) (a.θ S) σ x x' →
  ∃ u, (S.C a.B.E).GaloisCompatibleData σ (a.B.flipFirstBlock x) (a.B.flipFirstBlock x') u
def LieSpanEnlargement : Prop := ∀ g r R, ScaleAtLeast65536 R → g + r ≤ R → ∀ (𝔮 𝔫 ambientLie : Siegel2.Lie (g + r)) (𝔲 uPrime2 : MixedShimura2.Sub r) T T', MixedShimura2.Special2.depth4 𝔲 → MixedShimura2.Special2.depth4 uPrime2 →
  MixedShimura2.AdmissibleLieDecomposition 𝔮 𝔫 ambientLie uPrime2 → MixedShimura2.modular_uniform_below_budget g 𝔲 ≤ 𝔫 → MixedShimura2.IsAdmissibleExtension 𝔮 T → MixedShimura2.TorsionMatrixCompatibility 𝔫 T → T' ∈ MixedShimura2.lieLocus 𝔫 T → MixedShimura2.IsAdmissibleExtension ambientLie T' → MixedShimura2.lieLocus 𝔫 T ⊆ MixedShimura2.lieLocus (MixedShimura2.specialHull 𝔲 T) T →
  MixedShimura2.SizeAtMost2 𝔫 R → MixedShimura2.Special2.hasSmallSubSpecial uPrime2 R T' →
    ∃ 𝔪, MixedShimura2.TorsionMatrixCompatibility 𝔪 T ∧ MixedShimura2.modular_uniform_below_budget g 𝔲 ≤ 𝔪 ∧ MixedShimura2.lieLocus 𝔪 T ⊆ MixedShimura2.lieLocus (MixedShimura2.specialHull 𝔲 T) T ∧ MixedShimura2.hFinMod 𝔫 T < MixedShimura2.hFinMod 𝔪 T ∧ MixedShimura2.SizeAtMost2 𝔪 (F R)
def JoinLevelBound : Prop := ∀ (D : Datum2) R, isBoundedDatum D R → ∀ (U V : RationalSubspace D.n) y, D.TorsionMatrixCompatibility U y → D.TorsionMatrixCompatibility V y → D.TorsionMatrixCompatibility (U ⊔ V) y →
  (∃ n ≤ R, D.PrimePowerOrbitLocalSpec U n) → (∃ n ≤ R, D.PrimePowerOrbitLocalSpec V n) → ∃ n ≤ F R, D.PrimePowerOrbitLocalSpec (U ⊔ V) n
structure Sc {g r : ℕ} {B : MixedDatum g} {E' E₂ : Datum2} {e' : Fin B.IsDirectSumDecomposition.n ⊕ Fin B.E.n ≃ Fin E'.n} (h : LinearGroup.IsProductDatum e') (e₂ : Fin B.E.n ⊕ Fin E'.n ≃ Fin E₂.n)
    (l : B.L r) (𝔮 ambientLie : Siegel2.Lie (g + r)) (uPrime2 : MixedShimura2.Sub r) (t : Vec2 B.E.n ℤ) (b : ℕ) : Prop where
  sl : MixedShimura2.AdmissibleLieDecomposition 𝔮 l.1 ambientLie uPrime2
  fix_advice : ∀ y, B.E.TorsionMatrixCompatibility l.2 y → ∃ y' ∈ B.E.subspaceSlice l.2 y, LinearGroup.RationalSlTwoFrame B.E l.2 t y'
  sz : SizeAtMost2 l b
  two : ∃ 𝔥 G, MixedShimura2.SizeAtMost2 𝔥 b ∧ (∃ n ≤ b, E₂.PrimePowerOrbitLocalSpec G n) ∧ (∀ Y, MixedShimura2.IsAdmissibleExtension 𝔥 Y ↔ ∃ T T', Y = MixedShimura2.reindexedBlockDiagonal T T' ∧ MixedShimura2.IsAdmissibleExtension 𝔮 T ∧ MixedShimura2.IsAdmissibleExtension ambientLie T' ∧ T' ∈ MixedShimura2.lieLocus l.1 T) ∧
    ∀ z z', ExplicitAbc B (B.up h) e₂ 𝔥 G z z' ↔ MixedShimura2.IsAdmissibleExtension 𝔮 z.1 ∧ BoxRow l ambientLie t z z'
def RefinementExists : Prop := On2 S 6 fun g M a _ R => ∀ (E' E₂ : Datum2) e' (h : LinearGroup.IsProductDatum (E := E') e') e₂, LinearGroup.IsProductDatum (E := E₂) e₂ → isBoundedDatum E' R → isBoundedDatum E₂ R →
  ∀ (l : a.B.L a.r) x, TorsionMatrixCompatibility l x → MixedShimura2.modular_uniform_below_budget g a.𝔲 ≤ l.1 → SizeAtMost2 l R → ∃ 𝔟 𝔮 ambientLie uPrime2, ∃ (hAsymp : MixedShimura2.AsympMonotone g a.r M uPrime2), ∃ t, MixedShimura2.IsAdmissibleExtension 𝔮 x.1 ∧ MixedShimura2.modular_uniform_below_budget g a.𝔲 ≤ 𝔟 ∧
    MixedShimura2.lieLocus 𝔟 x.1 = MixedShimura2.lieLocus l.1 x.1 ∧ ZilberPink3.HasBoundedPresentation hAsymp (F R) ∧ Sc h e₂ (𝔟, l.2) 𝔮 ambientLie uPrime2 t (F R)
def ProductComplexityBound : Prop := On2 S 9 fun g M a f R => ∀ otherSub (otherMono : MixedShimura2.AsympMonotone g a.r M otherSub) (B' : MixedDatum g) (E₂ : Datum2) e₂ 𝔥 (G : RationalSubspace E₂.n), layeredSizeAtMost ⟨a.r, otherSub, otherMono, B'⟩ R →
  LinearGroup.IsProductDatum (E := E₂) e₂ → isBoundedDatum E₂ R → MixedShimura2.SizeAtMost2 𝔥 R → (∃ n ≤ R, E₂.PrimePowerOrbitLocalSpec G n) → (∀ X, MixedShimura2.IsAdmissibleExtension 𝔥 X → ∃ T T', X = MixedShimura2.reindexedBlockDiagonal T T') →
  coeffBound2 (F R) fun w : (f.toFamily2.κ → ℂ) × (Fin otherMono.n × Fin ((S.C B'.D).r M) → ℂ) => ∃ z z', ExplicitAbc a.B B' e₂ 𝔥 G z z' ∧
    NonzeroScalarProportional (a.θ S z) w.1 ∧ NonzeroScalarProportional (LayeredIndex.θ S ⟨a.r, otherSub, otherMono, B'⟩ z') w.2
def ProductComplexityStep : Prop := ZilberPinkAssembly (fun F S => boundedProductDatum F ∧ WeaklySpecialComplexity F S) ProductComplexityBound
def DescentTreeAssembly : Prop := PureShimuraBounds2.K.BoundedResidueBasisDegree → ZilberPinkAssembly (fun F S => boundedProductDatum F ∧ GaloisConjugateCompat F S ∧ LieSpanEnlargement F ∧ JoinLevelBound F ∧ RefinementExists F S ∧ ProductComplexityBound F S ∧ embeddingFactorizationBound F S ∧ LiftedSourceBounds F S) LiftedDescentTree
end ShimuraComponentBounds
