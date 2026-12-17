/- Reading edition
Defines when a matrix frame is realized by a complex uniformization of an abelian variety,
and states compatibility of torsion, duality of homomorphisms, and bounded fields where
the Galois image becomes modular.
-/

import P.AdditionalResults.T.TorsionParametrizationReductions
import P.Periods.P.PeriodMatricesAndGaloisHomomorphisms

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2
open NumberFieldHeights4 CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative
open PeriodLatticeRealization (UniformizationData symplecticIndex IsGeometricHom)
open Siegel2.ThetaAndLieBounds (ComplexSubfield)

variable {K : Ground2}
abbrev mollify (A : AbelianVariety2 K) : AbelianVarietyGalois.AbelianVariety3 K := ⟨A.X, A.grp, A.proper, A.integral⟩
def toAbelianVarietyGaloisGroup (s : absoluteGaloisGroup K) : AbelianVarietyGalois.absoluteGaloisGroup K := ⟨s.toRingEquiv, fun z m => s.commutes ⟨z, m⟩⟩
variable {A B : AbelianVariety2 K} {g g' : ℕ}
def Real (e : Algebraic2 →+* ℂ) (Φ : LevelStructure3 A g) : Prop := ∃ F : UniformizationData (mollify A) e g, Φ.L.j = F.complex ∧
  (∀ s, (Φ.L.ρ s).map Subtype.val = F.law (toAbelianVarietyGaloisGroup s)) ∧
    ∀ (n : ℕ+) (m : symplecticIndex g → ℤ), Φ.t n (ofAdd fun i => (m i : ZMod n)) = (F.torsion fun i => m i / n).hom
def IsUniformizedHom {e : Algebraic2 →+* ℂ} (F : UniformizationData (mollify A) e g) (F' : UniformizationData (mollify B) e g')
    (φ : AbelianVarietyGalois.GeometricPoint2 (mollify A) →+ AbelianVarietyGalois.GeometricPoint2 (mollify B)) (a : Matrix (symplecticIndex g') (symplecticIndex g) ℤ) : Prop :=
  ∀ P (x : symplecticIndex g → ℝ), AbelianVarietyGalois.CoordinateFamily.map (mollify A) e rfl P = F.exp (F.period *ᵥ fun i => (x i : ℂ)) →
    AbelianVarietyGalois.CoordinateFamily.map (mollify B) e rfl (φ P) = F'.exp (F'.period *ᵥ fun i => ((intMatrixCast4 ℝ a *ᵥ x) i : ℂ))

def RealizedLevelStructureExists : Prop := ForAllAbelianVarietyPairs fun A _ => ∀ e, ∃ Φ : LevelStructure3 A A.dim2, Real e Φ
def CommonCharacterForRealizedForms : Prop := ∀ (K : Ground2) [NumberField K], ∃ χ, ∀ (A : AbelianVariety2 K) e g (Φ : LevelStructure3 A g), Real e Φ → ArithmeticCompatibleForms χ Φ.L
def UniformizedHomMatrixCorrespondence : Prop := ForAllAbelianVarietyPairs fun A B => ∀ e g g' (F : UniformizationData (mollify A) e g) (F' : UniformizationData (mollify B) e g'),
  (∀ a, intMatrixCast4 ℝ a * F.complex = F'.complex * intMatrixCast4 ℝ a → ∃ φ, IsGeometricHom φ ∧ IsUniformizedHom F F' φ a) ∧
    ∀ φ, IsGeometricHom φ → ∃ a, intMatrixCast4 ℝ a * F.complex = F'.complex * intMatrixCast4 ℝ a ∧ IsUniformizedHom F F' φ a
def TorsionCompatibilityOfRealizations : Prop := ForAllAbelianVarietyPairs fun A B => ∀ e g g' (Φ : LevelStructure3 A g) (Φ' : LevelStructure3 B g'), Real e Φ → Real e Φ' → TorsionMatrixCompatibility Φ.L Φ'.L
def TorsionHomDuality : Prop := ForAllAbelianVarietyPairs fun A B => ∀ e g g' (Φ : LevelStructure3 A g) (Φ' : LevelStructure3 B g'), Real e Φ → Real e Φ' →
  Dual (G := A.toGrp) (H := B.toGrp) Φ.t Φ'.t (Hom Φ.L Φ'.L ⊤)
def UniformizationHomDuality : Prop := ForAllAbelianVarietyPairs fun A B => ∀ e g g' (Φ : LevelStructure3 A g) (Φ' : LevelStructure3 B g') u u', Real e Φ → Real e Φ' → IsBaseChangeCompatible u → IsBaseChangeCompatible u' →
  Dual (Φ.up u) (Φ'.up u') (Hom Φ.L Φ'.L ⊥)
def SiegelModelFieldBound : Prop := ForAllAbelianVarietyPairs fun {K} _ A _ => ∀ e g (Φ : LevelStructure3 A g) R, Real e Φ → GrowthBounds.ScaleAtLeast65536 R → g ≤ R → ∃ k : ComplexSubfield,
  FiniteDimensional ℚ k ∧ finrank ℚ k ≤ GrowthBounds.E 1 R * finrank ℚ K ∧ (∀ x : K, e x ∈ k) ∧
    ∀ k', k ≤ k' → ∀ r : FixingAutomorphisms k' →* absoluteGaloisGroup K, IsEmbeddingCompatible e r → HasSiegelModel k' (Φ.L.comap2 r)
def EmbeddingAndPeriodMatrixExistence : Prop := ForAllAbelianVarietyPairs fun {K} _ A _ => ∀ σ, (∃ e : Algebraic2 →+* ℂ, e.comp (algebraMap K _) = σ) ∧ (∃ Λ, A.PeriodLatticeRealization2 σ Λ) ∧
  ∀ e g (Φ : LevelStructure3 A g) Λ, Real e Φ → A.PeriodLatticeRealization2 (e.comp (algebraMap K _)) Λ → ∃ P, IsLatticePeriodMatrix Λ P Φ.L.j

end TorsionPoints2
