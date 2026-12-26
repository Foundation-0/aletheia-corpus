/- Reading edition
Defines group schemes over fields, torsion parametrizations and Galois frames, then states
reductions deriving endomorphism, homomorphism lifting, subgroup and torsion count bounds
from matrix-level properties.
-/

import P.AdditionalResults.A.AbelianVarietyUniformBoundStatements
import P.AdditionalResults.P.PreliminaryMatrixHeightHypotheses

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2
open NumberFieldHeights4 CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative
open Siegel2 (SymplecticIndex)
open Siegel2.ThetaAndLieBounds (ComplexSubfield)
open Fintype (card)

abbrev GroupSchemeOver (F : Type) [Field F] := Grp (CategoryTheory.Over (Spec (.of F)))
abbrev PointsOverEmbedding {F : Type} [Field F] (i : F →+* Algebraic2) (G : GroupSchemeOver F) : Type := CategoryTheory.Over.mk (specMap2 i) ⟶ G.X
abbrev TorsionFamily (α C : Type) [Group C] : Type := ∀ n : ℕ+, Multiplicative (α → ZMod n) →* C
abbrev absoluteGaloisGroup (K : Ground2) : Type := Algebraic2 ≃ₐ[K] Algebraic2
def IsTorsionParametrization {α C : Type} [Group C] (t : TorsionFamily α C) : Prop :=
  ∀ n, Function.Injective (t n) ∧ ∀ P, P ∈ (t n).range ↔ P ^ (n : ℕ) = 1

section
variable {F α κ : Type} [Field F] {i : F →+* Algebraic2} {G H : GroupSchemeOver F} [Fintype α] [DecidableEq α] [Fintype κ]
  (t : TorsionFamily α (PointsOverEmbedding i G)) (t' : TorsionFamily κ (PointsOverEmbedding i H))
def IsTorsionCompatible (f : G ⟶ H) (a : Matrix κ α ℤ) : Prop :=
  ∀ n p, t n (ofAdd p) ≫ f.hom.hom = t' n (ofAdd (intMatrixCast4 (ZMod n) a *ᵥ p))
structure Dual (U : AddSubgroup (Matrix κ α ℤ)) : Prop where
  mat : ∀ f, ∃ a ∈ U, IsTorsionCompatible t t' f a ∧ ∀ δ, HasScaledLeftInverse a δ → ∀ P ∈ kernel i f, P ^ δ = 1
  mor : ∀ a ∈ U, ∃ f, IsTorsionCompatible t t' f a
  ext : ∀ f f' a, IsTorsionCompatible t t' f a → IsTorsionCompatible t t' f' a → f = f'
  add : ∀ f f' : G ⟶ H, ∃ f'' : G ⟶ H, f''.hom.hom = f.hom.hom * f'.hom.hom
end

variable {K : Ground2}
structure LevelStructure3 (A : AbelianVariety2 K) (g : ℕ) where
  L : LatticeRepresentationData (absoluteGaloisGroup K) (SymplecticIndex g)
  t : TorsionFamily (SymplecticIndex g) (GeometricPoint2 A)
  tEmbedding : IsTorsionParametrization t
  law : ∀ s n p, act2 s (t n (ofAdd p)) = t n (ofAdd (reduceMod4 n (L.ρ s) *ᵥ p))
variable {A : AbelianVariety2 K} {g : ℕ}
def IsBaseChangeCompatible (u : GeometricPoint2 A ≃* PointsOverEmbedding (RingHom.id _) (baseChangedGroupObject A)) : Prop := ∀ P, (u P).left ≫ Limits.pullback.fst _ _ = P.left
def LevelStructure3.up (Φ : LevelStructure3 A g) (u : GeometricPoint2 A ≃* PointsOverEmbedding (RingHom.id _) (baseChangedGroupObject A)) : TorsionFamily (SymplecticIndex g) (PointsOverEmbedding (RingHom.id _) (baseChangedGroupObject A)) :=
  fun n => u.toMonoidHom.comp (Φ.t n)
def IsEmbeddingCompatible (e : Algebraic2 →+* ℂ) {k : ComplexSubfield} (r : FixingAutomorphisms k →* absoluteGaloisGroup K) : Prop := ∀ σ x, e (r σ x) = σ.1 (e x)
def ForAllAbelianVarietyPairs (P : ∀ {K : Ground2} [NumberField K], AbelianVariety2 K → AbelianVariety2 K → Prop) : Prop :=
  ∀ (K : Ground2) [NumberField K] (A B : AbelianVariety2 K), P A B

def BaseChangeEquivalenceExists : Prop := ForAllAbelianVarietyPairs fun A _ => ∃ u, IsBaseChangeCompatible (A := A) u
def CompatibleGaloisRestrictionExists : Prop := ∀ (K : Ground2) (e : Algebraic2 →+* ℂ) (k : ComplexSubfield), (∀ x : K, e x ∈ k) → ∃ r : FixingAutomorphisms k →* absoluteGaloisGroup K, IsEmbeddingCompatible e r
def EndOrderFromDual : Prop := ∀ (F α : Type) [Field F] [Fintype α] [DecidableEq α] (i : F →+* Algebraic2) (G : GroupSchemeOver F) (t : TorsionFamily α (PointsOverEmbedding i G))
  U (v : GL α ℤ) (O : Subring (Matrix α α ℤ)), IsTorsionParametrization t → Dual t t U → (∀ a, a ∈ O ↔ v.1 * a * v⁻¹.1 ∈ U) → IsEndomorphismRing G O
def SmallKernelIsogenyFromScaledInverse : Prop := ∀ (F α κ : Type) [Field F] [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] (i : F →+* Algebraic2)
  (G H : GroupSchemeOver F) (t : TorsionFamily α (PointsOverEmbedding i G)) (t' : TorsionFamily κ (PointsOverEmbedding i H)) U X Y, IsTorsionParametrization t → IsTorsionParametrization t' → Dual t t' U → X ^ card α ≤ Y →
    ((∃ a ∈ U, ∃ δ, HasScaledLeftInverse a δ) → ∃ a ∈ U, ∃ δ ≤ X, HasScaledLeftInverse a δ) → SmallKernelIsogenyExists i G H Y
def HomAndGaloisLiftReduction : Prop := ForAllAbelianVarietyPairs fun A B => ∀ g g' (Φ : LevelStructure3 A g) (Φ' : LevelStructure3 B g') X,
  (Dual (G := A.toGrp) (H := B.toGrp) Φ.t Φ'.t (Hom Φ.L Φ'.L ⊤) → HomLiftBound Φ.L Φ'.L X → GaloisMapsLiftToHom X A B) ∧
    (Dual (G := A.toGrp) (H := A.toGrp) Φ.t Φ.t (Hom Φ.L Φ.L ⊤) → CommutantGeneratedBound Φ.L X → GaloisSpansEndomorphisms X A)
def SubgroupProjectorReduction : Prop := ForAllAbelianVarietyPairs fun A _ => ∀ g (Φ : LevelStructure3 A g) X,
  Dual (G := A.toGrp) (H := A.toGrp) Φ.t Φ.t (Hom Φ.L Φ.L ⊤) → Sub Φ.L X → PairedBlockConstruction Φ.L X → StableSubgroupProjector X A
def TorsionCountReduction : Prop := ForAllAbelianVarietyPairs fun {K} _ A _ => ∀ e g (Φ : LevelStructure3 A g) (k : ComplexSubfield) (r : FixingAutomorphisms k →* absoluteGaloisGroup K) c X Y, IsEmbeddingCompatible e r → IsComplexConjugation c →
  X ^ card (SymplecticIndex g) ≤ Y → DiagonalTorsion (Φ.L.comap2 r) c X → importedTorsionCM Y A
def FixedTorsionBound : Prop := ForAllAbelianVarietyPairs fun A _ => ∀ (_ : LevelStructure3 A A.dim2) X, importedTorsionCM X A → LadicPrimeBound X A

end TorsionPoints2
