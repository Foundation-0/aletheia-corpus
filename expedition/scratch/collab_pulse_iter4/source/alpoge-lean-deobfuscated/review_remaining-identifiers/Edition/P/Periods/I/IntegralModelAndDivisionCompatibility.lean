/- Reading edition
Defines proper flat models with prescribed generic fibers, local point extension criteria
and affine charts, together with compatibility of a division morphism on the generic
fiber.
-/

import P.Periods.G.GoodReductionAndThetaIntegrality

namespace PeriodLatticeRealization

open AbelianVarietyGalois CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory CartesianMonoidalCategory
  TensorProduct

variable {K : ComplexSubfield} {A : AbelianVariety3 K} {ι : Type} {c : importedCharts A.X ι} {O : ValuationSubring K}
  {G : Over (Spec (.of O))} {j : A.X.left ⟶ G.left}

structure IsIntegralModel (c : importedCharts A.X ι) (G : Over (Spec (.of O))) (j : A.X.left ⟶ G.left) : Prop where
  proper : IsProper G.hom
  flat : Flat G.hom
  generic2 : IsPullback j A.X.hom G.hom (specMap2 O.subtype)
  points : ∀ (F : Type) [Field F] (i : K →+* F) (R : Subring F) [IsLocalRing R] (P : CoordinateFamily A i), (∀ a ∈ O, i a ∈ R) →
    ((∃ Q : Spec (.of R) ⟶ G.left, specMap2 R.subtype ≫ Q = P.schemeHom ≫ j) ↔
      ∃ x, c.IsChartCoordinates P.schemeHom x ∧ IsContentGenerator R x 1)
  toChartAtlas : ∀ y : G.left, ∃ (U : G.left.Opens) (k : ι) (φ : MvPolynomial ι O →+* Γ(G.left, U)), y ∈ U ∧
    IsAffineOpen U ∧ Function.Surjective φ ∧ j ⁻¹ᵁ U = c.domain k ∧ ∀ (F : Type) [Field F] (i : K →+* F) (P : CoordinateFamily A i) x,
      c.IsChartCoordinates P.schemeHom x → x k = 1 → ∀ p, ev (P.schemeHom ≫ j) U (φ p) = eval₂ (i.comp O.subtype) x p

open MonObj in
def IsGenericDivision (j : A.X.left ⟶ G.left) (d : G ⊗ G ⟶ G) : Prop := ∀ {T : Over (Spec (.of K))} (P Q : T ⟶ A.X)
  (s : T.left ⟶ (G ⊗ G).left), s ≫ (fst G G).left = P.left ≫ j → s ≫ (snd G G).left = Q.left ≫ j →
    s ≫ d.left = (P / Q).left ≫ j

end PeriodLatticeRealization
