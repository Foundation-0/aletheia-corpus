/- Reading edition
Defines projection and irreducibility conditions for Lie domains and formulates hypotheses
on their dimensions, arithmetic translates, special points and transport under field
automorphisms.
-/

import P.PureShimura.Z.ZilberPinkReductionInputs
import P.Siegel.Z.ZilberPinkFromThetaAndCountingInputs

set_option autoImplicit false
noncomputable section
namespace PureShimura2
open Matrix Complex MvPolynomial
open Siegel2 (NonzeroScalarProportional EventuallyOnPositiveMultiples HasTranscendenceDegreeAtMost partitionEntropy ex)
open Datum2

def castMap2 {n : ℕ} (γ : IntGL n) : SquareMatrix n ℚ := γ.1.map (Int.cast : ℤ → ℚ)
def degreeBlock {n : ℕ} (U : RationalSubspace n) : Submodule ℂ (Vec2 n ℂ) := Submodule.span ℂ ((fun x => permutationTags (countable_algebraicClosure_rat x)) '' (U : Set (Vec2 n ℚ)))
def realMatrix {n n' : ℕ} (α : Matrix (Fin n') (Fin n) ℚ) : Matrix (Fin n') (Fin n) ℝ := α.map (Rat.cast : ℚ → ℝ)
namespace Datum2
variable (D : Datum2)
def lieCenter (U : RationalSubspace D.n) : RationalSubspace D.n := ⨅ x ∈ U, LinearMap.ker (ad D.L ℚ x).mulVecLin
def shiftDerivation (U : RationalSubspace D.n) : RationalSubspace D.n := Submodule.span ℚ {z | ∃ x ∈ U, ∃ x' ∈ U, z = ad D.L ℚ x *ᵥ x'}
def slice (U : RationalSubspace D.n) (y : Vec2 D.n ℝ) : Submodule ℂ (Vec2 D.n ℂ) := degreeBlock U ⊓ LinearMap.range (D.pm y).mulVecLin
def IsCellProjection (U : RationalSubspace D.n) (N : ℕ) (v : SquareMatrix D.n ℤ) : Prop := 0 < N ∧ ∀ a, matrixCentralizer (v *ᵥ a) ∈ U ∧
  ∀ x ∈ U, ((N : ℚ) • matrixCentralizer a - matrixCentralizer (v *ᵥ a)) ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ x = 0
def IsSpecialPoint (y : Vec2 D.n ℝ) : Prop := y ∈ D.X ∧ D.shiftDerivation (D.partner y) = ⊥
def translatesMeeting (S K : Set (Vec2 D.n ℝ)) : Set (Set (Vec2 D.n ℝ)) :=
  {Y | (∃ γ, IsAut2 D.L D.y₀ γ ∧ Y = act2 γ '' S) ∧ (Y ∩ K).Nonempty}
def GeneralPosition2 (S : Set (Vec2 D.n ℝ)) (x : Vec2 D.n ℝ) : Prop := x ∈ S ∧ ∀ γ ∈ D.level2 3, act2 γ x ∈ S → act2 γ '' S = S
def IsAnalyticallyIrreducible (B : Set (Vec2 D.n ℝ)) : Prop :=
  ∀ f f', D.IsHolomorphicAtIdentity f → D.IsHolomorphicAtIdentity f' → (∀ y ∈ B, f y * f' y = 0) → (∀ y ∈ B, f y = 0) ∨ ∀ y ∈ B, f' y = 0
def IsMonotoneSubadditive (B : Set (Vec2 D.n ℝ)) (U : RationalSubspace D.n) : Prop := ∀ x ∈ U, ∃ (m : ℕ) (c : Fin m → ℚ) (γ : Fin m → IntGL D.n),
  (∀ i, γ i ∈ D.level2 3 ∧ ∀ y ∈ B, act2 (γ i) y ∈ B) ∧ ad D.L ℚ x = ∑ i, c i • (castMap2 (γ i) - 1)
variable {D} (C : D.ThetaFamilyData)
def ThetaFamilyData.IsConjugateAtLevel (σ : ℂ ≃+* ℂ) (u : ℕ → SquareMatrix D.n ℤ) (N : ℕ) (x x' : Vec2 D.n ℝ) : Prop := ∃ v, C.GaloisCompatibleData σ x x' v ∧ sameValueAt N (v N) (u N)
def ThetaFamilyData.MapsIntoAtAllLevels (σ : ℂ ≃+* ℂ) (u : ℕ → SquareMatrix D.n ℤ) (B S : Set (Vec2 D.n ℝ)) : Prop :=
  ∀ N, 0 < N → ∀ x ∈ B, ∃ x' ∈ S, C.IsConjugateAtLevel σ u N x x'
end Datum2
namespace F
def CanonicalHeights2 : Prop := ∀ (D : Datum2) (M : ℕ), (∀ γ, γ ∈ D.level2 M ↔ IsAut2 D.L D.y₀ γ ∧ sameValueAt M γ.1 1) ∧
  ∀ γ, IsAut2 D.L D.y₀ γ → D.EquivariantBasisChanges D (castMap2 γ)
def SpecialLieStructure : Prop := ∀ (D : Datum2) U y, D.TorsionMatrixCompatibility U y → (∃ N, D.PrimePowerOrbitLocalSpec U N) ∧ (∀ N, D.PrimePowerOrbitLocalSpec U N ↔ ∃ v, D.IsCellProjection U N v) ∧
  (∃ a ∈ project2 U, y - a ∈ project2 (D.lieCenter U)) ∧ D.TorsionMatrixCompatibility (D.lieCenter U) y ∧ D.IsAdmissibleExtension (D.partner y) y ∧
  (∀ x ∈ D.X, x ∈ D.subspaceSlice U y ↔ D.co y x ∈ D.slice U y) ∧ Module.finrank ℂ (D.slice U y) = D.hFinMod U y ∧ D.IsAnalyticallyIrreducible (D.subspaceSlice U y) ∧
  ∀ N v, D.IsCellProjection U N v → ∀ x ∈ D.X, D.PreservesPeriodFlag (v.map (Int.cast : ℤ → ℂ)) x ↔ D.TorsionMatrixCompatibility U x
def SubvarietyBasicProperties : Prop := ∀ (D : Datum2) U y, D.TorsionMatrixCompatibility U y → (∀ x ∈ D.subspaceSlice U y, D.TorsionMatrixCompatibility U x ∧ D.hFinMod U x = D.hFinMod U y) ∧
  (∀ U', D.TorsionMatrixCompatibility U' y → D.subspaceSlice U y ⊆ D.subspaceSlice U' y → D.hFinMod U y ≤ D.hFinMod U' y ∧ (D.hFinMod U' y ≤ D.hFinMod U y → D.subspaceSlice U y = D.subspaceSlice U' y)) ∧
  ∀ (O : Set (Vec2 D.n ℝ)) (𝒳 : Set (Set (Vec2 D.n ℝ))), IsOpen O → y ∈ O → 𝒳.Finite →
    (∀ S ∈ 𝒳, ∃ U' y', D.TorsionMatrixCompatibility U' y' ∧ S = D.subspaceSlice U' y') → O ∩ D.subspaceSlice U y ⊆ ⋃₀ 𝒳 → ∃ S ∈ 𝒳, D.subspaceSlice U y ⊆ S
def MinimalLieDomainProperties : Prop := ∀ (D : Datum2) U y, (D.TorsionMatrixCompatibility U y → ∃ U₀ ≤ U, D.IsMinimalLie U₀ y ∧ D.subspaceSlice U₀ y = D.subspaceSlice U y) ∧
  (D.IsMinimalLie U y → (∀ x ∈ D.subspaceSlice U y, D.IsMinimalLie U x) ∧ D.shiftDerivation U = U ∧
    ∀ U' y', D.TorsionMatrixCompatibility U' y' → D.subspaceSlice U y ⊆ D.subspaceSlice U' y' → U ≤ U')
def BlockLieProducts : Prop := ∀ (D : Datum2) U y, (D.IsAdmissibleExtension U y → (∀ x, x ∈ D.subspaceSlice U y → D.IsAdmissibleExtension U x) ∧ D.sd y ≤ D.hFinMod U y ∧
    ∀ x, D.TorsionMatrixCompatibility U x → D.hFinMod U x = D.hFinMod U y → x ∈ D.subspaceSlice U y) ∧
  (D.TorsionMatrixCompatibility U y → D.IsAdmissibleExtension (U ⊔ D.partner y) y ∧
    D.hFinMod (U ⊔ D.partner y) y + Module.finrank ℂ ↥(D.slice U y ⊓ D.slice (D.partner y) y) = D.sd y + D.hFinMod U y)
def LieDomainTransportByIsomorphism : Prop := ∀ (D D' : Datum2) α U y, D.EquivariantBasisChanges D' α → D.TorsionMatrixCompatibility U y → D'.TorsionMatrixCompatibility (U.map α.mulVecLin) (realMatrix α *ᵥ y) ∧
  (realMatrix α).mulVec '' D.subspaceSlice U y = D'.subspaceSlice (U.map α.mulVecLin) (realMatrix α *ᵥ y) ∧
  D'.hFinMod (U.map α.mulVecLin) (realMatrix α *ᵥ y) = D.hFinMod U y ∧ D'.partner (realMatrix α *ᵥ y) = (D.partner y).map α.mulVecLin ∧
  (D.IsMinimalLie U y → D'.IsMinimalLie (U.map α.mulVecLin) (realMatrix α *ᵥ y))
def SpecialPointCountabilityAndDensity : Prop := ∀ D : Datum2, {y | D.IsSpecialPoint y}.Countable ∧ (∀ y ∈ D.X, D.IsSpecialPoint y ↔ D.sd y = 0) ∧
  ∀ U y, D.IsAdmissibleExtension U y → y ∈ closure {x ∈ D.subspaceSlice U y | D.IsSpecialPoint x}
def FiniteCompatibleSubspacesAtLevel : Prop := ∀ (D : Datum2) P (c : ℝ) N, 0 < c → {U | D.PrimePowerOrbitLocalSpec U N ∧ ∃ y, D.IntegralChangeOfBasis P c y ∧ D.TorsionMatrixCompatibility U y}.Finite
def FiniteTranslatesMeetingReducedSet : Prop := ∀ (D : Datum2) P (c : ℝ) U y, 0 < c → D.TorsionMatrixCompatibility U y → (D.translatesMeeting (D.subspaceSlice U y) {x | D.IntegralChangeOfBasis P c x}).Finite
def LocalFinitenessAndTranslateLifting : Prop := ∀ (D : Datum2) U y, D.TorsionMatrixCompatibility U y → (∀ K ⊆ D.X, IsCompact K → (D.translatesMeeting (D.subspaceSlice U y) K).Finite) ∧
  ∀ M U' y', D.TorsionMatrixCompatibility U' y' → D.subspaceSlice U' y' ⊆ orbitSet (D.level2 M) (D.subspaceSlice U y) → ∃ γ ∈ D.level2 M, D.subspaceSlice U' y' ⊆ act2 γ '' D.subspaceSlice U y
def GeneralPositionDensity : Prop := ∀ (D : Datum2) U y (O : Set (Vec2 D.n ℝ)), D.TorsionMatrixCompatibility U y → IsOpen O → (O ∩ D.subspaceSlice U y).Nonempty →
  ∃ x ∈ O, D.GeneralPosition2 (D.subspaceSlice U y) x
def ArithmeticComputability : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) σ y y' u, C.GaloisCompatibleData σ y y' u → ∀ γ ∈ D.level2 3, ∀ y'' u'',
  C.GaloisCompatibleData σ (act2 γ y) y'' u'' → ∃ β ∈ D.level2 3, y'' = act2 β y' ∧ ∀ N, 0 < N → sameValueAt N (u'' N * γ.1) (β.1 * u N)
def PointMorphisms : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) σ y y' u M, C.GaloisCompatibleData σ y y' u → 0 < M → 3 ∣ M →
  Siegel2.F.IsZeroLocusCorrespondence D.X (Siegel2.F.coordForm (C.θ M)) (C.IsConjugateAtLevel σ u M)
def hTwoLeC : Prop := ∀ (D : Datum2) U y, ∀ β ∈ D.level2 3, D.IsMinimalLie U y → act2 β '' D.subspaceSlice U y = D.subspaceSlice U y →
  U.map (castMap2 β).mulVecLin = U ∧ ∀ z ∈ D.lieCenter U, castMap2 β *ᵥ z = z
def FieldEmbeddingTransfer : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) σ y y' u U U', C.GaloisCompatibleData σ y y' u → IsModularlyIntertwined u U U' →
  Module.finrank ℚ U ≤ Module.finrank ℚ U' ∧ (∀ subspace4, IsModularlyIntertwined u U subspace4 → IsModularlyIntertwined u U (U' ⊓ subspace4)) ∧
  IsModularlyIntertwined u (D.shiftDerivation U) (D.shiftDerivation U') ∧ (Module.finrank ℚ U' ≤ Module.finrank ℚ U → IsModularlyIntertwined u (D.lieCenter U) (D.lieCenter U'))
def DiagonalAbsoluteValueEstimates : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) σ x' x u U y B, C.GaloisCompatibleData σ x' x u → D.TorsionMatrixCompatibility U y → x' ∈ B → B ⊆ D.X → D.IsAnalyticallyIrreducible B →
  (∀ b ∈ B, ∃ z ∈ orbitSet (D.level2 3) (D.subspaceSlice U y), C.IsConjugateAtLevel σ u 3 b z) →
    ∃ γ ∈ D.level2 3, x ∈ act2 γ '' D.subspaceSlice U y ∧ C.MapsIntoAtAllLevels σ u B (act2 γ '' D.subspaceSlice U y)
def ValuativeCertificate : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) σ x' x u U U' B, C.GaloisCompatibleData σ x' x u → D.IsMinimalLie U x → D.GeneralPosition2 (D.subspaceSlice U x) x →
  x' ∈ B → C.MapsIntoAtAllLevels σ u B (D.subspaceSlice U x) → D.IsMinimalLie U' x' → D.IsMonotoneSubadditive B U' → IsModularlyIntertwined u U' U
def MinimalLieDomainGaloisTransport : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) σ y y' u U, C.GaloisCompatibleData σ y y' u → D.IsMinimalLie U y → ∃ U', D.IsMinimalLie U' y' ∧
  IsModularlyIntertwined u U U' ∧ Module.finrank ℚ U' = Module.finrank ℚ U ∧ D.hFinMod U' y' = D.hFinMod U y ∧ C.MapsIntoAtAllLevels σ u (D.subspaceSlice U y) (D.subspaceSlice U' y')
def ProductDomainWithGaloisAction : Prop := ∀ (D D' : Datum2), ∃ (E : Datum2) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n),
  (∀ (R : Type) [CommRing R] x x', ad E.L R (Sum.elim x x' ∘ e.symm) =
    reindex e e (fromBlocks (ad D.L R x) 0 0 (ad D'.L R x'))) ∧
  (∀ x x', Sum.elim x x' ∘ e.symm ∈ E.X ↔ x ∈ D.X ∧ x' ∈ D'.X) ∧ ∀ (C : D.ThetaFamilyData) (C' : D'.ThetaFamilyData), ∃ P : E.ThetaFamilyData,
    ∀ σ x y u x' y' u', C.GaloisCompatibleData σ x y u → C'.GaloisCompatibleData σ x' y' u' → P.GaloisCompatibleData σ (Sum.elim x x' ∘ e.symm)
      (Sum.elim y y' ∘ e.symm) fun N => reindex e e (fromBlocks (u N) 0 0 (u' N))
def ProjectiveHeightLaws : Prop := ∀ (D D' : Datum2) (C : D.ThetaFamilyData) (C' : D'.ThetaFamilyData) σ α y y' y'' u u'', D.EquivariantBasisChanges D' α → C.GaloisCompatibleData σ y y' u →
  C'.GaloisCompatibleData σ (realMatrix α *ᵥ y) y'' u'' → ∃ β, D.EquivariantBasisChanges D' β ∧ IsRationallyIntertwined u u'' α β ∧ y'' = realMatrix β *ᵥ y'
def SpecialPointFixingAutomorphism : Prop := ∀ (D : Datum2) y, D.IsSpecialPoint y → ∃ α, D.EquivariantBasisChanges D α ∧ realMatrix α *ᵥ y = y ∧
  (∀ x, α *ᵥ x = x ↔ x ∈ D.lieCenter (D.partner y)) ∧ ∃ P : Polynomial ℂ, D.complexAdjoint y = Polynomial.aeval (α.map (Rat.cast : ℚ → ℂ)) P
def GaloisEquivarianceOfCharpoly : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) σ α β y y' u, D.EquivariantBasisChanges D α → D.EquivariantBasisChanges D β → realMatrix α *ᵥ y = y → realMatrix β *ᵥ y' = y' →
  C.GaloisCompatibleData σ y y' u → IsRationallyIntertwined u u α β →
    (α.map (Rat.cast : ℚ → ℂ) * D.bracket2 y).charpoly.map (σ : ℂ →+* ℂ) = (β.map (Rat.cast : ℚ → ℂ) * D.bracket2 y').charpoly
def InertiaFiniteness : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) σ y y' u, C.GaloisCompatibleData σ y y' u → D.IsSpecialPoint y → D.IsSpecialPoint y' ∧ IsModularlyIntertwined u (D.partner y) (D.partner y')
def IntegralBasisChangeBound : Prop := ∀ g, ∃ (D : Datum2) (C : D.ThetaFamilyData) (ρ : Vec2 D.n ℚ →ₗ[ℚ] Siegel2.MatrixFamily g ℚ) (π : Siegel2.CoordinateFamily g → Vec2 D.n ℝ),
  (∀ A, Siegel2.IsInfinitesimallySymplectic A ↔ A ∈ LinearMap.range ρ) ∧ (∀ a, (∃ b, a = matrixCentralizer b) ↔ ∃ B, ρ a = Siegel2.intToRat B) ∧
  (∀ τ ∈ Siegel2.siegelProof g, Real D ⊤ ρ (π τ) τ) ∧ ∀ σ τ τ' v, Siegel2.GaloisCompatibleData σ τ τ' v → Siegel2.CongruentMod 3 (v 3) 1 →
    ∃ u, C.GaloisCompatibleData σ (π τ) (π τ') u ∧ ∀ N, 0 < N → ∀ a A B, Siegel2.intToRat A = ρ (matrixCentralizer a) → Siegel2.intToRat B = ρ (matrixCentralizer (u N *ᵥ a)) →
      Siegel2.CongruentMod N (v N * A) (B * v N)
def LevelThreeSpecialSetDescription : Prop := ForAllThetaBases fun D M _ _ θ => M = 3 → (∀ S, D.SpecialSet2 S ↔ ∃ U y, D.IsAdmissibleExtension U y ∧ S = orbitSet (D.level2 3) (D.subspaceSlice U y)) ∧
  ∀ p ∈ D.X, IsLeast {S | D.SpecialSet2 S ∧ p ∈ S} (D.pointSpecialClosure p) ∧ Siegel2.F.dim D.X (Siegel2.F.coordForm θ) (D.pointSpecialClosure p) = D.sd p ∧
    ∀ N, D.HasSpecialLevel (D.pointSpecialClosure p) N ↔ ∃ U, D.IsAdmissibleExtension U p ∧ D.hFinMod U p = D.sd p ∧ D.PrimePowerOrbitLocalSpec U N
def HeightSizeComparisons : Prop := ∀ (D : Datum2) U U' N v (y : ℂ → Vec2 D.n ℝ) (w : ℂ → SquareMatrix D.n ℂ), D.LocalModelGrowth y → Siegel2.IsHolomorphicAtIdentity (partitionEntropy w) → HasTranscendenceDegreeAtMost 1 (partitionEntropy w) →
  w 0 = v.map (Int.cast : ℤ → ℂ) → D.IsCellProjection U N v → D.IsAdmissibleExtension U (y 0) → D.TorsionMatrixCompatibility U' (y 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ D.subspaceSlice U' (y 0) ∧ D.PreservesPeriodFlag (w t) (y t)) →
    HasTranscendenceDegreeAtMost (1 + Module.finrank ℂ ↥(D.slice U' (y 0) ⊓ D.slice U (y 0))) fun t => D.co D.y₀ (y t)
def hMulLe17 : Prop := ForAllThetaBases fun D M _ _ θ => M = 3 → ∀ V U N v (y : ℂ → Vec2 D.n ℝ) (w : ℂ → SquareMatrix D.n ℂ),
  Siegel2.F.Closed2 D.X (Siegel2.F.coordForm θ) V → D.LocalModelGrowth y → Siegel2.IsHolomorphicAtIdentity (partitionEntropy w) → HasTranscendenceDegreeAtMost 1 (partitionEntropy w) → w 0 = v.map (Int.cast : ℤ → ℂ) →
  D.IsCellProjection U N v → D.IsAdmissibleExtension U (y 0) → D.hFinMod U (y 0) = D.sd (y 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.PreservesPeriodFlag (w t) (y t)) → Siegel2.F.IsOptimalAt D.X θ D.pointSpecialClosure V (y 0)
end F

end PureShimura2
