/- Reading edition
Defines chart coordinates on projective models and propositions on elliptic curves as
abelian varieties, smooth integral models, multiplication polynomials and torsion
finiteness, chaining them toward a semistable elliptic example.
-/

import P.AbelianHeights.S.SemistableExistenceInEveryDimension
import P.AbelianHeights.G.GoodReductionAbelianVarietyStatements

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2
open CategoryTheory AlgebraicGeometry NumberField Neron2 Dual AbelianVarietyArithmetic Hypotheses Torsion5 MvPolynomial PeriodLatticeRealization

def hasChartCoords {O ι R : Type} [CommRing O] [CommRing R] {I : Ideal (MvPolynomial ι O)} (M : ProjectiveChartModel I)
    (Q : Spec (.of R) ⟶ M.space.left) (e : O →+* R) (y : ι → R) : Prop := ∃ (k : ι) (u : Rˣ) (α : M.ring k →+* R),
  Q = Spec.map (CommRingCat.ofHom α) ≫ M.chart2 k ∧ (∀ o, α (M.chartEval8 k (C o)) = e o) ∧ ∀ i, y i = u * α (M.chartEval8 k (X i))

def weierstrassCurveWithUnitAThree {O : Type} [CommRing O] (a : O) : WeierstrassCurve.Projective O := ⟨a, 0, 1, 0, 0⟩

def ellipticAsAbelianVariety : Prop := ∀ (K : ComplexSubfield) [NumberField K] (W : WeierstrassCurve.Projective K) [W.IsElliptic],
  ∃ (A : AbelianVariety3 K) (c : ProjectiveCoordCover A.X (Fin 3)) (θ : Hypotheses.GeometricPoint2 A ≃+ (W.baseChange AlgNumbers).toProjective.Point), Hypotheses.dim A = 1 ∧
    IsCutOutByEquation A c W.polynomial ∧ ∀ P, ∃ y, c.FieldInequalityAt P.schemeHom y ∧ (θ P).point = ⟦y⟧

def smoothIntegralModelExists : Prop := ∀ (K : ComplexSubfield) [NumberField K] (W : WeierstrassCurve.Projective (𝓞 K)) (A : AbelianVariety3 K)
  (c : ProjectiveCoordCover A.X (Fin 3)), IsUnit W.Δ → IsCutOutByEquation A c (map (algebraMap (𝓞 K) K) W.polynomial) →
    ∃ (M : ProjectiveChartModel (Ideal.span {W.polynomial})) (j : A.X.left ⟶ M.space.left), Smooth M.space.hom ∧
      IsReduced M.space.left ∧ IsPullback j A.X.hom M.space.hom (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))) ∧
      ∀ (R : Type) [CommRing R] (e : K →+* R) (P : CoordinateFamily A e) y, c.FieldInequalityAt P.schemeHom y →
        hasChartCoords M (P.schemeHom ≫ j) (e.comp (algebraMap (𝓞 K) K)) y

def multiplicationByPolys : Prop := ∀ (O : Type) [CommRing O] (a : O) (n : ℕ), 0 < n → ∃ (N : ℕ) (d : Fin N → ℕ)
  (p : Fin N → Fin 3 → MvPolynomial (Fin 3) O), (∀ α i, (p α i).IsHomogeneous (d α)) ∧
    ∀ (F : Type) [Field F] (e : O →+* F) (P : (weierstrassCurveWithUnitAThree (e a)).Point) (y z : Fin 3 → F), P.point = ⟦y⟧ →
      (n • P).point = ⟦z⟧ → (∀ α, ∃ t : F, (fun i => eval₂ e y (p α i)) = t • z) ∧ ∃ α i, eval₂ e y (p α i) ≠ 0

def FiniteTorsionOfCubeEqTwentyEight : Prop := multiplicationByPolys → ∀ (F : Type) [Field F] (a : F) (n : ℕ), a ^ 3 = 28 → 0 < n →
  {P : (weierstrassCurveWithUnitAThree a).Point | n • P = 0}.Finite

def chartMorphismFromPolys : Prop := ∀ (O ι : Type) [CommRing O] (f : MvPolynomial ι O) (d₀ : ℕ) (M : ProjectiveChartModel (Ideal.span {f})),
  f.IsHomogeneous d₀ → (∀ (F : Type) [Field F] (Q : Spec (.of F) ⟶ M.space.left), (∃ e y, hasChartCoords M Q e y) ∧
    ∀ e y, hasChartCoords M Q e y → y ≠ 0 ∧ eval₂ e y f = 0 ∧ Q ≫ M.space.hom = Spec.map (CommRingCat.ofHom e) ∧
      ∀ Q' y', hasChartCoords M Q' e y' → (Q' = Q ↔ ∃ t : F, y' = t • y)) ∧
  ∀ (N : ℕ) (d : Fin N → ℕ) (p : Fin N → ι → MvPolynomial ι O), IsReduced M.space.left →
    (∀ α i, (p α i).IsHomogeneous (d α)) → (∀ (F : Type) [Field F] (e : O →+* F) (y : ι → F), y ≠ 0 → eval₂ e y f = 0 →
      (∃ z, eval₂ e z f = 0 ∧ ∀ α, ∃ t : F, (fun i => eval₂ e y (p α i)) = t • z) ∧ ∃ α i, eval₂ e y (p α i) ≠ 0) →
    ∃ g : M.space ⟶ M.space, ∀ (F : Type) [Field F] Q (e : O →+* F) y α, hasChartCoords M Q e y →
      (fun i => eval₂ e y (p α i)) ≠ 0 → hasChartCoords M (Q ≫ g.left) e fun i => eval₂ e y (p α i)

def hasSemistableModel {K : Type} [Field K] (A : AbelianVariety2 K) : Prop :=
  ∃ 𝒩 : ImportedSmoothModel A (𝓞 K), IsSemistable2 𝒩

def semistableElliptic_of_inputs : Prop := ellipticAsAbelianVariety → smoothIntegralModelExists → multiplicationByPolys → FiniteTorsionOfCubeEqTwentyEight → chartMorphismFromPolys →
  ∃ (K : ComplexSubfield) (_ : NumberField K) (A : AbelianVariety2 K), A.dim = 1 ∧ hasSemistableModel A

def target_of_semistableElliptic : Prop :=
  (∃ (K : ComplexSubfield) (_ : NumberField K) (A : AbelianVariety2 K), A.dim = 1 ∧ hasSemistableModel A) → ExistsSemistableOfEveryDim

end ArithmeticCore.AbelianHeights2.Semistable2
