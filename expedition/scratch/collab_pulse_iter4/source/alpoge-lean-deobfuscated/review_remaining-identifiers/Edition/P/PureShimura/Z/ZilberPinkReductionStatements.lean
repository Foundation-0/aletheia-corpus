/- Reading edition
Packages Zilber–Pink style finiteness statements as propositions, including product fibre
descent, counts of optimal subvarieties cut out by homogeneous equations, period transfer
under group quotients, and theta-ratio polynomial characterisations of form vanishing.
-/

import P.PureShimura.G.GaloisCorrespondenceAxiomsAndReductions
import P.SpecialSubvarieties.F.FiniteIndexClosedSetTransfer

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteCoords
open Matrix MvPolynomial PureShimura2.HasLocalProductExpansion
open Siegel2 (NonzeroScalarProportional)
open Siegel2.F (coordForm ImportedModel)
open PureShimura2.EntrywiseAnalyticAt (Control)

section
variable {A κ : Type} (X : Set A) (θ : A → κ → ℂ)
def CutOutInWeight2 (δ : ℕ) (V : Set A) : Prop :=
  ∃ T : Set (MvPolynomial κ ℂ), (∀ P ∈ T, P.IsHomogeneous δ) ∧ V = {x ∈ X | ∀ P ∈ T, eval (θ x) P = 0}
def SeparatedCountBound (c : ℕ) (V : Set A) : Prop :=
  ∀ S : Finset A, ↑S ⊆ V → (∀ p ∈ S, ∀ q ∈ S, NonzeroScalarProportional (θ p) (θ q) → p = q) → S.card ≤ c
end
def RelativeScaledBasisBound : Prop := ∀ (A A' B κ κ' : Type) [Fintype κ] [Fintype κ'] (X : Set A) (X' : Set A') (Y : Set B) (j : A → A' → B)
  (θ : A → κ → ℂ) (θ' : A' → κ' → ℂ) (η : B → κ × κ' → ℂ) 𝒯 blockFamily2, ImportedModel X θ 𝒯 → ImportedModel X' θ' blockFamily2 →
  (∀ z, ∃ x y, z = j x y) → (∀ x y, (j x y ∈ Y ↔ x ∈ X ∧ y ∈ X') ∧ ∀ p, η (j x y) p = θ x p.1 * θ' y p.2) →
  ∀ Z W, Siegel2.F.Subvariety2 X (coordForm θ) Z → Siegel2.F.Subvariety2 Y (coordForm η) W → (∀ x y, j x y ∈ W → x ∈ Z) →
    ∃ (m c : ℕ) (W' : Set B), Siegel2.F.Closed2 Y (coordForm η) W' ∧ ¬ W ⊆ W' ∧ Siegel2.F.dim Y (coordForm η) W ≤ Siegel2.F.dim X (coordForm θ) Z + m ∧
      (∀ x y, j x y ∈ W \ W' → ∃ F, Siegel2.F.Subvariety2 X' (coordForm θ') F ∧ y ∈ F ∧ (∀ t ∈ F, j x t ∈ W) ∧
        m ≤ Siegel2.F.dim X' (coordForm θ') F) ∧ (m = 0 → ∀ x, SeparatedCountBound θ' c {y | j x y ∈ W \ W'})
def RelativeBasisReduction : Prop := Siegel2.F.AdjointPairs → Siegel2.F.OperatorAnticommutators → Siegel2.F.ModelDimensionFormula → RelativeScaledBasisBound
def FiniteOptimalCount : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 SpecialSet2 sp KernelTestBounds ζ, ImportedModel X θ 𝒯 →
  Siegel2.F.Spec X θ SpecialSet2 sp KernelTestBounds ζ → (∀ δ, ∃ c, ∀ V, CutOutInWeight2 X θ δ V → SeparatedCountBound θ c {p ∈ V | ¬ Siegel2.F.IsOptimalAt X θ sp V p}) →
    ∀ δ, ∃ c : ℕ, ∀ V, CutOutInWeight2 X θ δ V → {W | Siegel2.F.Optimal2 X (coordForm θ) SpecialSet2 V W}.encard ≤ c
def OptimalCountReduction : Prop := Siegel2.F.domainAutomorphismProperties → Siegel2.F.GaloisTransitivity → Siegel2.F.hNPos4 → Siegel2.F.ModelDimensionFormula → Siegel2.F.ProductExpansionNormBounds → Siegel2.F.BinaryPolynomial2 → Siegel2.F.hErrorNonneg2 → Siegel2.F.hRate2 → FiniteOptimalCount
def PeriodRepresentationOfChartBounds : Prop := ∀ (A G : Type) [Group G] (a : G → A → A) (Λ : Subgroup G) (X : Set A) (𝓕 𝓕' : Set (A → ℂ))
  (SpecialSet2 isSpecial : Set A → Prop), Siegel4.FiniteIndexZilberPink.PeriodRepresentation a Λ X 𝓕 𝓕' → Siegel2.F.NoetherianClosedSystem X 𝓕 → (∀ S, SpecialSet2 S → ∀ γ, SpecialSet2 (a γ '' S)) →
  (∀ S', isSpecial S' ↔ ∃ S, SpecialSet2 S ∧ S' = Siegel2.F.hom_isSaturated a ⊤ S) → Siegel2.F.hasSpecialClosure X 𝓕 SpecialSet2 →
    (∀ V, Siegel2.F.Closed2 X 𝓕' V → {W | Siegel2.F.Optimal2 X 𝓕' isSpecial V W}.encard ≤ {W | Siegel2.F.Optimal2 X 𝓕 SpecialSet2 V W}.encard) ∧
    ∀ c : ℕ, ∃ c' : ℕ, ∀ 𝒦 : Set (Set A), (∀ V ∈ 𝒦, Siegel2.F.Closed2 X 𝓕 V ∧ (∀ γ, a γ '' V ∈ 𝒦) ∧ (∀ V' ∈ 𝒦, V ∩ V' ∈ 𝒦) ∧
      {W | Siegel2.F.Optimal2 X 𝓕' isSpecial (Siegel2.F.hom_isSaturated a ⊤ V) W}.encard ≤ c) → ∀ V ∈ 𝒦, {W | Siegel2.F.Optimal2 X 𝓕 SpecialSet2 V W}.encard ≤ c'
def PeriodBoundsReduction : Prop := Siegel2.F.hNPos4 → PeriodRepresentationOfChartBounds
def GaloisEquivThetaRatios : Prop := ForAllThetaBases fun D M κ _ θ => ∀ Λ w, IntegralOverCoordinates D M Λ → ∃ N : ℕ, ∀ (ι : Type) [Fintype ι] (u : ι → Vec2 D.n ℝ → ℂ),
  (∀ i, u i ∈ D.polynomialGrowthFunctions ∧ AutomorphyHypothesis D Λ w (u i)) → ∃ P : MvPolynomial ι (MvPolynomial κ ℂ), (∀ m, (P.coeff m).IsHomogeneous N) ∧
    ∀ a, ∀ y ∈ D.X, eval a (map (eval (θ y)) P) = 0 ↔ ∃ γ ∈ D.level2 M, ∑ i, a i * u i (act2 γ y) = 0
def GaloisThetaReduction : Prop := F.CanonicalHeights2 → HolomorphicFunctionAxioms → NumericalBounds → GaloisEquivThetaRatios
def HasFrameModularForms : Prop := ∀ D : Datum2, ∃ B : Vec2 D.n ℝ → Frame2 D.L D.y₀, (∀ y ∈ D.X, IsAdaptedFrame2 D.L D.y₀ y (B y)) ∧
  (∀ y F, IsAdaptedFrame2 D.L D.y₀ y F → ∃ s : ℂ, s ≠ 0 ∧ ∀ Γ k f, IsForm2 D.L D.y₀ Γ k f → f F = s ^ k * f (B y)) ∧
  ∀ Γ ≤ D.level2 1, ∀ k, (∀ f, IsForm2 D.L D.y₀ Γ k f → D.IsHolomorphicAtIdentity (f ∘ B) ∧ AutomorphyHypothesis D Γ k (f ∘ B) ∧ Control D k (f ∘ B)) ∧
    ∀ u, D.IsHolomorphicAtIdentity u → AutomorphyHypothesis D Γ k u → Control D k u → ∃ f, IsForm2 D.L D.y₀ Γ k f ∧ ∀ y ∈ D.X, f (B y) = u y
def FrameworkReduction : Prop := F.CanonicalHeights2 → LocalStructureStatement → HolomorphicFunctionAxioms → HasFrameModularForms
structure SeparatingFamily (D : Datum2) (Γ : Subgroup (IntGL D.n)) (k : ℕ) {ι : Type} (u : Vec2 D.n ℝ → ι → ℂ) : Prop where
  hFinMod : ∀ i, (fun y => u y i) ∈ D.polynomialGrowthFunctions ∧ AutomorphyHypothesis D Γ k fun y => u y i
  ne : ∀ y ∈ D.X, u y ≠ 0
  sep : ∀ x ∈ D.X, ∀ y ∈ D.X, NonzeroScalarProportional (u x) (u y) → y ∈ orbitSet Γ {x}
def BoundedDenominatorProperty : Prop := LinearGroup.ForAllThetaCoordinateModels fun D D' E e => ∃ c : ℕ, ∀ (G : RationalSubspace E.n) (X : ℕ), LinearGroup.SpannedByBounded G X →
  (∀ b, LinearGroup.prob e 0 b ∈ G → LinearGroup.bounded_generated_field_properties D' b b = 0 → b = 0) → ∃ N : ℕ, 0 < N ∧ N ≤ (X + 2) ^ c ∧ ∀ (a : Vec2 D.n ℤ) (b : Vec2 D'.n ℚ),
    LinearGroup.prob e (matrixCentralizer a) b ∈ G → (∀ z, LinearGroup.prob e 0 z ∈ G → LinearGroup.bounded_generated_field_properties D' b z = 0) → ∃ t, (N : ℚ) • b = matrixCentralizer t

end PureShimura2.FiniteCoords
