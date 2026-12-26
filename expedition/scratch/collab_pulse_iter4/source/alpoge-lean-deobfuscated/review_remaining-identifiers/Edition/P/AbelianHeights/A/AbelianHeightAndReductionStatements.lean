/- Reading edition
Defines group scheme base change, tori, semiabelian reduction, and a height infimum, then
formulates height bounds, counterexamples, and smooth model existence statements.
-/

import P.AbelianHeights.M.ModelMultiplierDegreeCriteria
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semiabelian2
open CategoryTheory AlgebraicGeometry Limits MonObj CartesianMonoidalCategory NumberField IsDedekindDomain
open Neron2 ArithmeticCore.AbelianHeights2.Dual Module

abbrev GroupScheme2 (R : Type) [CommRing R] : Type 1 := Grp (Over (Spec (.of R)))

abbrev baseChange2 {R S : Type} [CommRing R] [CommRing S] (e : R →+* S) (G : GroupScheme2 R) : GroupScheme2 S :=
  (Over.pullback (Spec.map (CommRingCat.ofHom e))).mapGrp.obj G

def splitTorus2 (R : Type) [CommRing R] (r : ℕ) : GroupScheme2 R :=
  .mk ((Spec (.of (AddMonoidAlgebra R (Fin r → ℤ)))).asOver (Spec (.of R)))

variable {k : Type} [Field k]

def IsTorus2 (T : GroupScheme2 k) : Prop :=
  ∃ r, Nonempty (baseChange2 (algebraMap k (AlgebraicClosure k)) T ≅ splitTorus2 _ r)

def IsSemiabelian2 (G : GroupScheme2 k) : Prop := ∃ (T : GroupScheme2 k) (B : AbelianVariety2 k) (i : T ⟶ G)
  (π : G ⟶ .mk B.toOver), IsTorus2 T ∧ Surjective π.hom.hom.left ∧ IsPullback i.hom.hom (toUnit _) π.hom.hom η

def HasSemiabelianComponent2 (G : GroupScheme2 k) : Prop :=
  ∃ (G₀ : GroupScheme2 k) (j : G₀ ⟶ G), IsOpenImmersion j.hom.hom.left ∧ IsSemiabelian2 G₀

variable {R : Type} [CommRing R] [Algebra R k] {A : AbelianVariety2 k}

def IsLaw2 (𝒩 : ImportedSmoothModel A R) (_ : GrpObj (Over.mk 𝒩.hom)) : Prop :=
  ∃ φ : Grp.mk A.toOver ⟶ baseChange2 (algebraMap R k) (.mk (Over.mk 𝒩.hom)),
    φ.hom.hom.left ≫ pullback.fst _ _ = 𝒩.generic2

def HasSemiabelianReduction2 (𝒩 : ImportedSmoothModel A R) : Prop := ∃ law : GrpObj (Over.mk 𝒩.hom), IsLaw2 𝒩 law ∧
  ∀ (κ : Type) [Field κ] (e : R →+* κ), Function.Surjective e →
    HasSemiabelianComponent2 (baseChange2 e (.mk (Over.mk 𝒩.hom)))

def bounds2 [NumberField k] (m : ImportedTopFormModel k A.functionField2 A.dim) : Set ℝ := {H |
  Eventually2 k A.functionField2 fun L' K' _ _ _ _ _ => DegreeBelow2 m (smoothMultipliers2 L' (𝓞 L') (m.formIn2 L' K')) H}

def stableHeight2 [NumberField k] (m : ImportedTopFormModel k A.functionField2 A.dim) : ℝ := sInf (bounds2 m)

def UniqueCompatibleGroupLaw : Prop := ∀ (k R : Type) [Field k] [CommRing R] [Algebra R k] (A : AbelianVariety2 k)
  (𝒩 : ImportedSmoothModel A R), 𝒩.IsNeron2 → ∃! law, IsLaw2 𝒩 law

def SemistableOfSemiabelianReduction : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety2 K) (𝒩 : ImportedSmoothModel A (𝓞 K)),
  HasSemiabelianReduction2 𝒩 → Semistable2.IsSemistable2 𝒩

def DegreeIsStable2 : Prop := ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [NumberField L]
  (A : AbelianVariety2 K) (m : ImportedTopFormModel K A.functionField2 A.dim) (b : K →+* L) (A' : AbelianVariety2 L)
  [Algebra A.functionField2 A'.functionField2], m.Regular2 →
  IsCompositum2 b (algebraMap K _) (algebraMap L _) (algebraMap A.functionField2 A'.functionField2) →
    ∀ 𝒢 𝒩 : ImportedSmoothModel A' (𝓞 L), HasSemiabelianReduction2 𝒢 → 𝒩.IsNeron2 ∨ 𝒩 = 𝒢 →
      ∀ H, DegreeBelow2 m (𝒩.multiplierSet (m.formIn2 L A'.functionField2)) H ↔ stableHeight2 m ≤ H

def StableHeightWith2 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ConductorHeightBoundShape C fun _ _ _ _ m H => IsGLB (bounds2 m) (stableHeight2 m) ∧ stableHeight2 m ≤ H

def SlopeSharp2 : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (g : ℕ) (a C : ℝ),
  0 < g → a < g / 2 → ∃ (A : AbelianVariety2 K) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (m : ImportedTopFormModel K A.functionField2 A.dim), A.dim = g ∧ (∀ w ∉ S, A.HasGoodReductionAt2 w) ∧ m.Regular2 ∧
      a * ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K) + C < stableHeight2 m

def SplitToriAndAbelianVarietiesAreSemiabelian : Prop := ∀ (k : Type) [Field k], (∀ r, IsSemiabelian2 (splitTorus2 k r)) ∧
  ∀ B : AbelianVariety2 k, IsSemiabelian2 (.mk B.toOver)

def SemistableNeronModelsInEveryDimension : Prop := ∀ g, ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K) (A : AbelianVariety2 K)
  (𝒩 : ImportedSmoothModel A (𝓞 K)), A.dim = g ∧ 𝒩.IsNeron2 ∧ HasSemiabelianReduction2 𝒩

end ArithmeticCore.AbelianHeights2.Semiabelian2
