/- Reading edition
Defines bounded projective presentations of abelian varieties and formulates effective
coefficient bounds and an isomorphism criterion using geometric coordinates and the
origin.
-/

import P.Periods.C.ComputableGoodReductionFiniteness

namespace PeriodLatticeRealization

open AbelianVarietyGalois AlgebraicGeometry CategoryTheory NumberField Height

structure importedCharts {K : Type} [Field K] (X : Over (Spec (.of K))) (ι : Type) where
  domain : ι → X.left.Opens
  ratio : ∀ j, ι → Γ(X.left, domain j)
  affine : ∀ j, IsAffineOpen (domain j)
  cover : ⨆ j, domain j = ⊤
  ratio_self2 : ∀ j, ratio j j = 1
  inf_eq : ∀ i j, domain j ⊓ domain i = X.left.basicOpen (ratio j i)
  ratio_mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ X.left) i j k, ⊤ ≤ P ⁻¹ᵁ domain i →
    ⊤ ≤ P ⁻¹ᵁ domain j → ev P (domain j) (ratio j k) = ev P (domain j) (ratio j i) * ev P (domain i) (ratio i k)
  generate : ∀ j (s : Γ(X.left, domain j)), ∃ p : MvPolynomial ι K, ∀ (R : Type) [CommRing R]
    (e : K →+* R) (P : spec e ⟶ X), ⊤ ≤ P.left ⁻¹ᵁ domain j →
      ev P.left (domain j) s = p.eval₂ e fun i => ev P.left (domain j) (ratio j i)

def importedCharts.IsChartCoordinates {K : Type} [Field K] {X : Over (Spec (.of K))} {ι : Type} (c : importedCharts X ι) {R : Type}
    [CommRing R] (P : Spec (.of R) ⟶ X.left) (x : ι → R) : Prop :=
  ∃ j, ⊤ ≤ P ⁻¹ᵁ c.domain j ∧ IsUnit (x j) ∧ ∀ i, x i = x j * ev P (c.domain j) (c.ratio j i)

def HasBoundedPolynomialRoot (H : ℕ) (R : List (List ℤ)) {K : Type} [Field K] [NumberField K] (x : K) : Prop :=
  logHeight₁ x ≤ H ∧ ∃ l ∈ R, (∃ a ∈ l, a ≠ 0) ∧ l.foldr (fun (a : ℤ) s => a + x * s) 0 = 0

def HasBoundedProjectivePresentation (H : ℕ) {K : ComplexSubfield} (p : K → Prop) (A : AbelianVariety3 K) : Prop :=
  ∃ m ≤ H, ∃ d ≤ H, ∃ (c : importedCharts A.X (Fin m)) (o : Fin m → K) (S : Set ((Fin d → Fin m) → K)),
    c.IsChartCoordinates (0 : GeometricPoint2 A).schemeHom (fun i => o i) ∧ (∀ i, p (o i)) ∧ (∀ Q ∈ S, ∀ μ, p (Q μ)) ∧
      ∀ y : Fin m → AlgNumbers, (∃ P : GeometricPoint2 A, c.IsChartCoordinates P.schemeHom y) ↔
        y ≠ 0 ∧ ∀ Q ∈ S, ∑ μ, (Q μ : AlgNumbers) * ∏ j, y (μ j) = 0

def EffectiveProjectivePresentationBound (β : ℕ → ℕ) : Prop := ∃ (H : ℕ → ℕ) (R : ℕ → List (List ℤ)), Computable H ∧ Computable R ∧
  ∀ (n : ℕ) (K : ComplexSubfield) [NumberField K] (A : AbelianVariety3 K), Module.finrank ℚ K ≤ β n → dim A ≤ β n →
    Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → (∀ (w : FinitePlace6 K) (E : CoordinateRankEmbedding w), n < E.p → GoodReduction3 A w) →
      HasBoundedProjectivePresentation (H n) (HasBoundedPolynomialRoot (H n) (R n)) A

def IsomorphismFromPointCoordinates : Prop := ∀ (K : ComplexSubfield) (A B : AbelianVariety3 K) (ι : Type) (c : importedCharts A.X ι) (c' : importedCharts B.X ι) (o : ι → AlgNumbers),
  (∀ y : ι → AlgNumbers, (∃ P : GeometricPoint2 A, c.IsChartCoordinates P.schemeHom y) ↔ ∃ Q : GeometricPoint2 B, c'.IsChartCoordinates Q.schemeHom y) →
    c.IsChartCoordinates (0 : GeometricPoint2 A).schemeHom o → c'.IsChartCoordinates (0 : GeometricPoint2 B).schemeHom o → Isomorphic2 A B

def ProjectivePresentationCriteria : Prop :=
  (HeightFunctions.CenteredGaussianCombinations → ∀ b, EffectiveProjectivePresentationBound fun _ => b) ∧ (HeightFunctions.IsEffective → EffectiveProjectivePresentationBound id) ∧ IsomorphismFromPointCoordinates

end PeriodLatticeRealization
