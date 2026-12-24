/- Reading edition
Packages definability and computable uniformity hypotheses and combines them with
arithmetic and geometric inputs to derive four effective bounds for forms.
-/

import P.AdditionalResults.C.ComplexDefinabilityClosureAxioms
import P.Hypersurfaces.E.EffectiveFormBoundsAndCertificates

noncomputable section

open MvPolynomial Complexes.FirstOrder3

namespace SmoothHypersurfaces2.Vojta

def FormulaClosureProperties : Prop := (∀ Γ P Q, IsFormula Γ P → IsFormula Γ Q → (IsFormula Γ fun a => P a ∨ Q a) ∧ IsFormula Γ fun a => P a → Q a) ∧
  (∀ Γ F G, AdmissibleSubspaceSequence Γ F → AdmissibleSubspaceSequence Γ G → (AdmissibleSubspaceSequence Γ fun a => (F a)⁻¹) ∧ AdmissibleSubspaceSequence Γ fun a => F a / G a) ∧
  (ForBoundedPolynomialFamilies fun Γ ι _ _ => (∀ P : ∀ a, ι a → Prop, (IsFormula (Γ.finiteIndex ι) fun z => P z.1 z.2) → IsFormula Γ fun a => ∃ i, P a i) ∧
    ∀ P : ∀ a, (ι a → ℂ) → Prop, (IsFormula (Γ.flattenMatrix ι) fun z => P z.1 z.2) → IsFormula Γ fun a => ∃ x, P a x) ∧
  ∀ (Γ : EncodedContext) (p : Γ.α → ℕ) (M : ∀ a, Fin (p a) × Fin (p a) → ℂ), bigN Γ p → Vec2 Γ M →
    AdmissibleSubspaceSequence Γ fun a => (Matrix.of fun i j => M a (i, j)).det

def BoundedValueFormulas : Prop := ForBoundedPolynomialFamilies fun Γ ι _ _ => ∀ (b : Γ.α → ℕ) (y : ∀ a, ι a → ℂ) (t : Γ.α → ℂ), bigN Γ b → Vec2 Γ y → AdmissibleSubspaceSequence Γ t →
  (IsFormula Γ fun a => Val (b a) (y a) (t a)) ∧ (IsFormula Γ fun a => HasBoundedRationalExpression (b a) (y a) (t a)) ∧ IsFormula Γ fun a => HasBoundedAlgebraicRelation (b a) (y a) (t a)

def IndependenceAndDerivativeFormulas : Prop := ForBoundedPolynomialFamilies fun Γ ι _ _ => ∀ (b : Γ.α → ℕ) (y : ∀ a, ι a → ℂ), bigN Γ b → Vec2 Γ y →
  (IsFormula Γ fun a => GridBoundary (b a) (y a)) ∧ ∀ (t : Γ.α → ℂ) (v : ∀ a, ι a → ℂ), AdmissibleSubspaceSequence Γ t → Vec2 Γ v →
    IsFormula Γ fun a => HasBoundedImplicitDerivative (b a) (y a) (t a) (v a)

def DiagonalRestrictionFormulas2 : Prop := ForBoundedPolynomialFamilies fun Γ ι _ _ => ∀ (κ : Γ.α → Type) [∀ a, NatCoded (κ a)] [∀ a, Fintype (κ a)] (b c : Γ.α → ℕ)
  (y : ∀ a, ι a → ℂ) (h h' : ∀ a, Fin (c a) → κ a → ℂ), IsPrimrecBoundedIndex Γ κ → bigN Γ b → bigN Γ c → Vec2 Γ y →
  (Vec2 Γ fun a (q : Fin (c a) × κ a) => h a q.1 q.2) → (Vec2 Γ fun a (q : Fin (c a) × κ a) => h' a q.1 q.2) →
    IsFormula Γ fun a => RestrictsWithDiagonal (b a) (y a) (h a) (h' a)

def BoundedJacobianDataFormulas : Prop := ForBoundedPolynomialFamilies fun Γ ι _ _ => ∀ (E b p : Γ.α → ℕ) (y : ∀ a, ι a → ℂ) (τ : ∀ a, Fin (p a) → ℂ), bigN Γ E → bigN Γ b →
  bigN Γ p → Vec2 Γ y → Vec2 Γ τ → IsFormula Γ fun a => HasBoundedJacobianData (E a) (b a) (y a) (τ a)

def JacobianEncodingFormulas : Prop := ∀ (Γ : EncodedContext) (n d N : Γ.α → ℕ) (y : ∀ a, FormCertificateIndex (n a) (d a) (N a) → ℂ), bigN Γ n → bigN Γ d → bigN Γ N → Vec2 Γ y →
  (IsPrimrecBoundedIndex Γ fun a => FormCertificateIndex (n a) (d a) (N a)) ∧ (IsDefinablePolynomialFamily Γ fun a => formOfCoefficients (y a)) ∧ IsFormula Γ fun a => HasJacobianPowerIdentity (y a)

def BoundedFormRepresentationFormulas : Prop := ForBoundedPolynomialFamilies fun Γ ι _ _ => ∀ (E b n : Γ.α → ℕ) (y : ∀ a, ι a → ℂ) (F : ∀ a, MvPolynomial (Fin (n a)) ℂ),
  bigN Γ E → bigN Γ b → bigN Γ n → Vec2 Γ y → IsDefinablePolynomialFamily Γ F → IsFormula Γ fun a => HasBoundedFormRepresentation (E a) (b a) (F a) (y a)

structure EffectiveFormulaIngredients : Prop where
  hQZero2 : GaloisBasis → FormulaClosureProperties
  hGammaEq11 : GaloisBasis → FormulaClosureProperties → BoundedValueFormulas
  hIdentity15 : GaloisBasis → FormulaClosureProperties → IndependenceAndDerivativeFormulas
  DiagonalRestrictionFormulas : GaloisBasis → FormulaClosureProperties → BoundedValueFormulas → DiagonalRestrictionFormulas2
  JacobianCertificateFormulas : GaloisBasis → FormulaClosureProperties → BoundedValueFormulas → IndependenceAndDerivativeFormulas → DiagonalRestrictionFormulas2 → BoundedJacobianDataFormulas
  jacobian_formulas : GaloisBasis → FormulaClosureProperties → JacobianEncodingFormulas
  bounded_form_formulas : GaloisBasis → FormulaClosureProperties → SubstitutionLaws → BoundedValueFormulas → BoundedJacobianDataFormulas → BoundedFormRepresentationFormulas
  FormRepresentationCompactness : JacobianOrPowerRatioBasis → GaloisBasis → UniformComputableBound → FormulaClosureProperties → JacobianEncodingFormulas → BoundedFormRepresentationFormulas → HasEventualBound → ComputableFormRepresentationBound

theorem cases_of_input_bound (size2 : JacobianOrPowerRatioBasis) (k : GaloisBasis) (s : UniformComputableBound) (q : EffectiveFormulaIngredients) (l : EffectiveFormIngredients) (ce : CellDecomposition) (ch : JacobianParameterHeightBound) (bounds_pull : UniformFrameExistence)
    (substLaws : SubstitutionLaws) (gi : GoodReductionCriterion) (hCertificates : EliminationExists) (valuationIntegralityCriteria : ValuationIntegralityCriteria) (sh : SizeHeightComparison) (hValChange : ValuationChangeOfVariablesBounds) (hTraceDual4 : TraceDualDenominatorBounds)
    (ta : TracePairingEmbeddingBound) : SIntegralFormHeightBound ∧ IntegerFormCoefficientBound ∧ Szpiro2 ∧ Count2 :=
  have m := q.hQZero2 k
  have v := q.hGammaEq11 k m
  have sz := l.hTwoLeC l.C1
  have hStep := q.FormRepresentationCompactness size2 k s m (q.jacobian_formulas k m) (q.bounded_form_formulas k m substLaws v (q.JacobianCertificateFormulas k m v (q.hIdentity15 k m) (q.DiagonalRestrictionFormulas k m v)))
    (l.EventualFormRepresentation substLaws bounds_pull sz l.FieldEmbeddingTransfer (l.growthStatement sz (l.ValuativeCertificate l.C1) ce) l.jacobian_encoding)
  have el := l.D2 l.C0 l.D1
  have ge := l.annihilated_size_bound l.C0 l.D_one_pos substLaws sh l.FieldEmbeddingTransfer l.jacobian_encoding hStep ch el (l.integral_jacobian_encoding substLaws gi l.jacobian_encoding) (l.SizeArithmetic l.C0 l.D_one_pos l.C1)
  have hInterleave := l.ScaledFormElimination l.C0 l.D_one_pos el substLaws valuationIntegralityCriteria
  have hOrthogonal := l.hUPowFive l.C0 substLaws
  have hFiniteness := l.LatticeBound
  have hDescent := l.FormCoefficientDescent l.C0 l.D_one_pos substLaws valuationIntegralityCriteria sh hInterleave hValChange hOrthogonal (l.GaloisMatrixDescent l.C0 l.D_one_pos valuationIntegralityCriteria hFiniteness hTraceDual4 ta) ge
  have sp := l.hUPowFifteen l.C0 l.D_one_pos hCertificates substLaws gi valuationIntegralityCriteria sh (l.arithmeticConsequence l.C0 l.D_one_pos) hDescent
  ⟨l.hUExp l.C0 l.D_one_pos substLaws valuationIntegralityCriteria sh hDescent, l.hPowPos5 l.C0 l.D_one_pos substLaws valuationIntegralityCriteria hInterleave hValChange hOrthogonal hFiniteness hDescent, sp, l.FormCounting l.C0 (l.NorthcottCounting sh) sp⟩

end SmoothHypersurfaces2.Vojta
