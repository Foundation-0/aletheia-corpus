/- Reading edition
Defines propositions about vanishing of invariant functions on short words, bounded
congruence covers of valuation conditions, bounded integral equations, homogeneous
invariant presentations, common denominators and bounded theta ratios.
-/

import P.SpecialPoints.M.ModularFieldHeightPropagation
import P.PureShimura.T.TorusCoactionAndInvariantCoordinateRings

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.M
open PureShimura2 PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius PureShimura2.Lattice3 Matrix MvPolynomial
open normProduct (IsBoundedIsogeny queryKey ratMatrixToComplex translateWitt)
variable (F : ℕ → ℕ) (S : Scheme2)
def ShortWordVanishingCriterion : Prop := ForAllBoundedModels fun T m R => ∀ (E : Set T.G) x, (∀ g ∈ E, g⁻¹ ∈ E ∧ generators6 m R m g) → m.Γ ≤ .closure (E ∩ m.Γ) →
  (∀ j, ∀ f ∈ T.fixedPoints m.Γ, T.extendedDegree j f → (∀ g ∈ Subgroup.closure E, T.ev (g • x) f = 0) → f = 0) → ∀ j ≤ R, ∀ f ∈ T.fixedPoints m.Γ, T.extendedDegree j f →
    (∀ w : List T.G, w.length ≤ F R → (∀ g ∈ w, g ∈ E) → T.ev (w.prod • x) f = 0) → f = 0
def BoundedCongruenceUnitCover : Prop := ∀ (D : Datum2) c R, isBoundedDatum D R → c ∈ D.X → hasBoundedCoords ℝ R c → ∃ s : Finset (IntGL D.n), s.card ≤ F R ∧ (∀ a ∈ s, a ∈ D.level2 3 ∧ CellAssignment (F R) a) ∧
  setB (F R) fun p v => ∀ (d : ℕ) g, d.Coprime p → IsBoundedIsogeny D D d g → ∃ a ∈ s, v.V.valuation (D.pm c * ratMatrixToComplex g⁻¹ * ratMatrixToComplex (queryKey a.1) * D.pm c +
    (1 - D.pm c) * ratMatrixToComplex g⁻¹ * ratMatrixToComplex (queryKey a.1) * (1 - D.pm c)).det = 1
def BoundedIntegralEquation : Prop := ForAllBoundedModels fun T m R => ∀ (x : Fin (T.n + 1) → T.R) f, (∀ b, IsBoundedIntegral m R (x b)) → AlgebraicIndependent AlgNumbers x →
  (∀ i, IsIntegral (Algebra.adjoin AlgNumbers (Set.range x)) (m.z i)) → IsBoundedIntegral m R f → ∃ q : Polynomial (MvPolynomial (Fin (T.n + 1)) AlgNumbers),
    q.Monic ∧ Irreducible q ∧ q.natDegree ≤ F R ∧ (∀ i, productCoeff (F R) (q.coeff i)) ∧ q.eval₂ (aeval x : _ →ₐ[AlgNumbers] T.R) f = 0
def HomogeneousInvariantPresentation : Prop := ForAllBoundedModels fun T m R => ∀ f, IsBoundedIntegral m R f → (T.indicatorWeight f).natDegree ≤ R ∧ (∀ j, IsBoundedIntegral m (F R) ((T.indicatorWeight f).coeff j)) ∧
  (f ∈ T.fixedPoints m.Γ → ∃ P : MvPolynomial m.κ AlgNumbers, productCoeff (F R) P ∧ f = aeval m.z P ∧ ∀ j, T.extendedDegree j f → P.IsHomogeneous j)
def BoundedCommonDenominator : Prop := ForAllBoundedModels fun T m R => ∀ (ι : Type) [Fintype ι] (u : ι → T.R) (ξ : T.X), ∀ j ≤ R, Fintype.card ι ≤ R → GeneralPosition2 ξ →
  (∀ i, u i ∈ T.fixedPoints m.Γ ∧ T.extendedDegree j (u i) ∧ ∀ l, firstRadius ℂ R (hCrossIntegral m ξ) (T.ev ξ (u i) / T.ev ξ (u l))) → (∀ x, ∃ i, T.ev x (u i) ≠ 0) →
    ∃ c : AlgNumbers, c ≠ 0 ∧ ∀ i, SubFamily m (F R) (c • u i)
def ThetaRatioBounded : Prop := ∀ (D : Datum2) M R y, isBoundedDatum D R → logT M R → D.IsSpecialPoint y → hasBoundedCoords ℝ R y → ∀ i j, flagWeightsSatisfy (F R) ((S.C D).θ M y i / (S.C D).θ M y j)

end PureShimuraBounds2.M
