/- Reading edition
Establishes Noetherianity for blowups of Noetherian schemes and propagates it through
blowup sequences starting from finite-dimensional affine spaces over fields.
-/

import Mathlib
import R.AdditionalResults.B.BlowupProperOverNoetherian
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.A.AffineSpaceCoordinateExtensions
import R.AdditionalResults.A.AffineEmbeddingsAndSequenceDescent
import R.AdditionalResults.A.AffineOpenNeighborhoods
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization
import R.AdditionalResults.A.AffineBlowupsWithDroppedComponents
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace SchemeGeometry

theorem noetherian_of_finite_type {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsNoetherian Y] [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] :
    AlgebraicGeometry.IsNoetherian X := by
  have : AlgebraicGeometry.IsLocallyNoetherian X :=
    AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace ↥X := AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace f
  constructor

theorem noetherian_of_iso {X Y : Scheme.{u}} (e : X ≅ Y)
    [AlgebraicGeometry.IsNoetherian X] :
    AlgebraicGeometry.IsNoetherian Y := by
  have : AlgebraicGeometry.LocallyOfFiniteType e.inv := inferInstance
  have : AlgebraicGeometry.QuasiCompact e.inv := inferInstance
  exact noetherian_of_finite_type e.inv

theorem noetherian_of_blowup {X X' : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
    {π : X' ⟶ X} {I : X.IdealSheafData} (h : isBlowup π I) :
    AlgebraicGeometry.IsNoetherian X' := by
  have : AlgebraicGeometry.IsProper π := blowup_properness_holds.{u} X X' π I h
  have : AlgebraicGeometry.LocallyOfFiniteType π := inferInstance
  have : AlgebraicGeometry.QuasiCompact π := inferInstance
  exact noetherian_of_finite_type π

theorem isBlowup.is_noetherian {X X' : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
    {π : X' ⟶ X} {I : X.IdealSheafData} (h : isBlowup π I) :
    AlgebraicGeometry.IsNoetherian X' :=
  noetherian_of_blowup h

instance instNoetherianAffineSpaceOverField (k : Type u) [Field k] (n : Type u) [Finite n] :
    AlgebraicGeometry.IsNoetherian (affineSpaceOverField k n) := by
  have : IsNoetherianRing ↑(CommRingCat.of (MvPolynomial n k)) :=
    inferInstanceAs (IsNoetherianRing (MvPolynomial n k))
  have : AlgebraicGeometry.IsNoetherian
      (Spec (CommRingCat.of (MvPolynomial n k))) := inferInstance
  exact noetherian_of_iso
    (AlgebraicGeometry.AffineSpace.SpecIso n (CommRingCat.of k)).symm

theorem noetherian_model_over {X : Scheme.{u}} (B : BlowupSequence2 X)
    [AlgebraicGeometry.IsNoetherian X] (i : ℕ) (hi : i ≤ B.length) :
    AlgebraicGeometry.IsNoetherian (B.obj2 i) := by
  revert hi
  induction i with
  | zero =>
    intro _
    exact noetherian_of_iso B.isoZero.symm
  | succ n ih =>
    intro hi
    have hn : n < B.length := hi
    exact @noetherian_of_blowup (B.obj2 n) (B.obj2 (n + 1)) (ih (le_of_lt hn)) _ _
      (B.step_center_spec n hn)

instance BlowupSequence2.instNoetherianTop {X : Scheme.{u}} (B : BlowupSequence2 X)
    [AlgebraicGeometry.IsNoetherian X] : AlgebraicGeometry.IsNoetherian B.top :=
  noetherian_model_over B B.length le_rfl

theorem affine_embedding_level_noetherian {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {hDimY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] (S : AffineSpaceEmbedding k Y hDimY) (i : ℕ)
    (hi : i ≤ S.length3) :
    AlgebraicGeometry.IsNoetherian (S.stageScheme i) := by
  revert hi
  induction i with
  | zero =>
    intro _
    have : AlgebraicGeometry.IsNoetherian S.ambient2 :=
      instNoetherianAffineSpaceOverField k (ULift.{u, 0} (Fin S.dim))
    exact noetherian_of_iso S.blowupSequence.isoZero.symm
  | succ n ih =>
    intro hi
    have hn : n < S.length3 := hi
    exact @noetherian_of_blowup (S.stageScheme n) (S.stageScheme (n + 1)) (ih (le_of_lt hn)) _ _
      (S.blowupSequence.step_center_spec n hn)

theorem affine_levels_noetherian (A : PrincipalizationAlgorithm.{u}) (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u})
    (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u}) (hSmooth31 : AffineSpaceProjectionSmooth.{u}) :
    AffineLevelsNoetherian A hClosedEmbed hNormalCrossings2 hSmooth31 := by
  intro k _ _ Y hDimY _ _ _ _ i hi
  exact affine_embedding_level_noetherian (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY) i hi

end SchemeGeometry
