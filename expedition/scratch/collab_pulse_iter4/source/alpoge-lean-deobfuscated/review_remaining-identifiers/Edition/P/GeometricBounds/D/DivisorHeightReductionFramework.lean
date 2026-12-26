/- Reading edition
Defines the scalar extension, splitting, separation and ramification conditions used to
deduce divisor height bounds from marked height bounds.
-/

import P.GeometricBounds.I.IdealReductionHeightStatements
import P.GeometricBounds.F.FiltrationTheoremDependencies
import P.GeometricBounds.A.AbcConsequenceAssembly

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.StepBounds.Divisor2
open ArithmeticModel
open Genus2.LaurentFiltrations (CellDecomposition)

section
variable {F L : Type} [Field F] [Field L] [Algebra F L] {A : Subalgebra F F⸨X⸩}

def IsLaurentScalarExtension {A' : Subalgebra L L⸨X⸩} (j : A →+* A') : Prop :=
  (∀ f, (j f).1 = f.1.map (algebraMap F L)) ∧ Submodule.span L (Set.range j) = ⊤

def IsSmoothIntegralModel (g : ℕ) (w : AbsoluteValue F ℝ) (ι : A →ₐ[F] F⸨X⸩) (μ : F) {O : Subring F} (B : Subalgebra O A) : Prop :=
  IsSmoothFormDisk g w ι μ ∧ (∀ a, a ∈ O ↔ w a ≤ 1) ∧ (∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) ∧
    Submodule.span F (B : Set A) = ⊤ ∧ Algebra.Smooth O B

def IsBoundedAndSeparated {R : Type} [CommRing R] [Algebra F R] {n : ℕ} (χ : Fin n → R →ₐ[F] L) (B : Set R) (v : L → ℝ) : Prop :=
  ∀ i, (∀ f ∈ B, v (χ i f) ≤ 1) ∧ ∀ j ≠ i, ∃ f ∈ B, v (χ i f - χ j f) = 1
end

def LaurentSubalgebraBaseChange : Prop := ∀ (F L : Type) [Field F] [Field L] [Algebra F L] (A : Subalgebra F F⸨X⸩),
  (∃ (A' : Subalgebra L L⸨X⸩) (j : A →+* A'), IsLaurentScalarExtension j) ∧ ∀ (A' : Subalgebra L L⸨X⸩) (j : A →+* A'),
    IsLaurentScalarExtension j → (∀ (ι : Type) (b : ι → A), LinearIndependent F b → LinearIndependent L (j ∘ b)) ∧
      ∀ (T : Type) [CommRing T] [Algebra L T] (φ : A →+* T),
        (∀ c, φ (algebraMap F A c) = algebraMap L T (algebraMap F L c)) → ∃ φ' : A' →ₐ[L] T, ∀ f, φ' (j f) = φ f

def PointedCurveBaseChange : Prop := ∀ (F L : Type) [Field F] [Field L] [Algebra F L] (g : ℕ) (A : Subalgebra F F⸨X⸩)
  (A' : Subalgebra L L⸨X⸩) (j : A →+* A'), IsLaurentScalarExtension j → IsPointedCurve2 g A → IsPointedCurve2 g A'

def SmoothIntegralModelBaseChange : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (g : ℕ)
  (A : Subalgebra F F⸨X⸩) (A' : Subalgebra L L⸨X⸩) (j : A →+* A') (w : FinitePlace F) (v : FinitePlace L) ι μ
  (O : Subring F) (B : Subalgebra O A), 0 < g → IsLaurentScalarExtension j → IsPointedCurve2 g A → v ∈ four_point_height_bound L {w} →
  IsSmoothIntegralModel g w.1 ι μ B → ∃ (ι' : A' →ₐ[L] L⸨X⸩) (O' : Subring L) (B' : Subalgebra O' A'),
    IsSmoothIntegralModel g v.1 ι' (algebraMap F L μ) B' ∧ (B' : Set A') = Submodule.span O' (j '' B)

def FinitePointedCurveQuotient : Prop := ∀ (F : Type) [Field F] (g : ℕ) (A : Subalgebra F F⸨X⸩) (I : Ideal A), IsPointedCurve2 g A →
  I ≠ ⊥ → Module.Finite F (A ⧸ I)

def GaloisSplittingOfRadicalQuotients : Prop := ∀ (F R : Type) [Field F] [NumberField F] [CommRing R] [Algebra F R] (I : Ideal R),
  I.IsRadical → Module.Finite F (R ⧸ I) → ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L)
    (χ : Fin (finrank F (R ⧸ I)) → R →ₐ[F] L), IsGalois F L ∧ finrank F L ≤ (finrank F (R ⧸ I)).factorial ∧
      Function.Injective χ ∧ (∀ i, ∀ f ∈ I, χ i f = 0) ∧ ∀ σ : L ≃ₐ[F] L, (∀ i, ∃ i', ∀ f, σ (χ i f) = χ i' f) ∧
        ((∀ i f, σ (χ i f) = χ i f) → σ = 1)

def SeparationOfUnramifiedQuotient : Prop := ∀ (F L R : Type) [Field F] [Field L] [NumberField L] [Algebra F L] [CommRing R]
  [Algebra F R] (n : ℕ) (I : Ideal R) (χ : Fin n → R →ₐ[F] L) (v : FinitePlace L) (O : Subring F) (B : Subalgebra O R),
  (∀ a ∈ O, v (algebraMap F L a) ≤ 1) → Submodule.span F (B : Set R) = ⊤ → Module.Finite O (B ⧸ I.comap B.val) →
  Algebra.FormallyUnramified O (B ⧸ I.comap B.val) → Function.Injective χ → (∀ i, ∀ f ∈ I, χ i f = 0) →
    IsBoundedAndSeparated χ B v

def UnramifiedOfGaloisSeparation : Prop := ∀ (F L R : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [IsGalois F L] [CommRing R] [Algebra F R] (n : ℕ) (χ : Fin n → R →ₐ[F] L) (B : Set R) (w : FinitePlace F),
  (∀ σ : L ≃ₐ[F] L, (∀ i, ∃ i', ∀ f, σ (χ i f) = χ i' f) ∧ ((∀ i f, σ (χ i f) = χ i f) → σ = 1)) →
  (∀ v ∈ four_point_height_bound L {w}, IsBoundedAndSeparated χ B v) → Algebra.IsUnramifiedIn (𝓞 L) w.maximalIdeal.asIdeal

def PointedDiskRestriction : Prop := ∀ (F L E : Type) [Field F] [Field L] [Field E] [Algebra F L] [Algebra L E] [Algebra F E]
  [IsScalarTower F L E] (g n : ℕ) (A : Subalgebra F F⸨X⸩) (A' : Subalgebra L L⸨X⸩) (j : A →+* A')
  (χ : Fin n → A →ₐ[F] E) (χ' : Fin n → A' →ₐ[L] L) (v : AbsoluteValue E ℝ) ι' μ, IsLaurentScalarExtension j →
  (∀ i f, χ i f = algebraMap L E (χ' i (j f))) → IsMarkedDisc2 g χ' v ι' μ → ∃ ι, IsTwistedSmoothFormDisk g χ v ι μ

def EvalHeightRestricts : Prop := ∀ (g n r : ℕ) (ε B : ℝ), 0 < g → 0 ≤ ε → ε ≤ 1 → 0 ≤ B →
  MarkedHeightAt2 g n (r * n.factorial) ε B → DivisorHeightAt2 g n r ε (B + 2 * r * n.factorial)

def PointedCurveBaseChangeFromCells : Prop := CellDecomposition → LaurentSubalgebraBaseChange → PointedCurveBaseChange
def IntegralModelBaseChangeFromCells : Prop := CellDecomposition → FinitePlaceFacts → LaurentSubalgebraBaseChange → SmoothIntegralModelBaseChange
def FiniteQuotientFromCells : Prop := CellDecomposition → FinitePointedCurveQuotient
def DivisorHeightReductionAssembly : Prop := FinitePlaceFacts → DiscriminantRamificationBound → LaurentSubalgebraBaseChange → PointedCurveBaseChange → SmoothIntegralModelBaseChange → FinitePointedCurveQuotient →
  GaloisSplittingOfRadicalQuotients → SeparationOfUnramifiedQuotient → UnramifiedOfGaloisSeparation → PointedDiskRestriction → EvalHeightRestricts

theorem divisor_height_of_marked_height (ext : LaurentSubalgebraBaseChange) (saturated_of_lift_base : PointedCurveBaseChangeFromCells) (model : IntegralModelBaseChangeFromCells) (discriminantPart : FiniteQuotientFromCells)
    (split : GaloisSplittingOfRadicalQuotients) (pairwise_first_rows_independent : SeparationOfUnramifiedQuotient) (unramifiedOfGaloisSep : UnramifiedOfGaloisSeparation) (additional_joint_input_proof : PointedDiskRestriction)
    (last : DivisorHeightReductionAssembly) (c : CellDecomposition) (hFacts : FinitePlaceFacts) (ramificationBound : DiscriminantRamificationBound) : EvalHeightRestricts :=
  last hFacts ramificationBound ext (saturated_of_lift_base c ext) (model c hFacts ext) (discriminantPart c) split pairwise_first_rows_independent unramifiedOfGaloisSep additional_joint_input_proof

end ArithmeticCore.MilnorWood2.StepBounds.Divisor2
