/- Reading edition
Formulates quantitative claims about algebraic heights, equivalence extensions, definable
fibers, valuation rings, polynomial linear systems and generators of vanishing ideals.
-/

import P.SpecialPoints.A.AckermannGrowthAndDefinableCoordinates

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.K
open MvPolynomial Matrix Filter

def On2 (K : Type) [Field K] (P : ∀ (α β : Type) [FiniteCoords K α] [FiniteCoords K β], ℕ → Prop) : Prop :=
  ∀ (α β : Type) [FiniteCoords K α] [FiniteCoords K β] (R : ℕ), ScaleAtLeast65536 R → lexKey K α ≤ R → lexKey K β ≤ R → P α β R

def algebraicHeightProperties : Prop := ∀ R (z : ℂ), flagWeightsSatisfy R z → ‖z‖ ≤ R + 1 ∧ (z ≠ 0 → 1 ≤ (R + 1) * ‖z‖) ∧ flagWeightsSatisfy R z⁻¹ ∧ (∀ σ : ℂ ≃+* ℂ, flagWeightsSatisfy R (σ z)) ∧
  IsIntegral ℤ (R.factorial * z) ∧ (Ab R fun _ V => z ∈ V) ∧ ∀ q : ℚ, z = q → q.den ≤ R ∧ |q.num| ≤ R
def coordinateHeightTransfer : Prop := (On2 ℂ fun α β _ _ R => ∀ (a : α) (b : β), hasBoundedCoords ℂ R a → firstRadius ℂ R a b → hasBoundedCoords ℂ (A 1 R) b) ∧
  (On2 ℝ fun α β _ _ R => ∀ (a : α) (b : β), hasBoundedCoords ℝ R a → firstRadius ℝ R a b → hasBoundedCoords ℝ (A 1 R) b) ∧
  ∀ R (z : ℂ), ScaleAtLeast65536 R → (flagWeightsSatisfy R z → hasBoundedCoords ℝ (A 1 R) z) ∧ (hasBoundedCoords ℝ R z → flagWeightsSatisfy (A 1 R) z)
def boundedPrimitiveElementStatement : Prop := ∀ R (S : Set ℂ), ScaleAtLeast65536 R → (∀ z ∈ S, flagWeightsSatisfy R z) → S.Finite ∧ S.ncard ≤ A 1 R ∧ ∃ ζ, flagWeightsSatisfy (A 1 R) ζ ∧ IsIntegral ℤ ζ ∧
  IntermediateField.adjoin ℚ {ζ} = IntermediateField.adjoin ℚ S ∧
  (∀ z ∈ S, ∃ q : Polynomial ℚ, q.natDegree ≤ A 1 R ∧ (∀ i, flagWeightsSatisfy (A 1 R) (q.coeff i)) ∧ Polynomial.aeval ζ q = z) ∧
  ∀ [NumberField (IntermediateField.adjoin ℚ S)], Module.finrank ℚ (IntermediateField.adjoin ℚ S) ≤ A 1 R ∧
    |NumberField.discr (IntermediateField.adjoin ℚ S)| ≤ A 1 R
def boundedFieldExtensionStatement : Prop := ∀ (σ τ : Type) [Fintype σ] [Fintype τ] R (x : σ → ℂ) (z : τ → ℂ) k η, ScaleAtLeast65536 R → Fintype.card σ ≤ R →
  Fintype.card τ ≤ R → diagonalEqualizer k η x → firstRadius ℂ R x z → ∃ k', k ≤ k' ∧ Module.finrank ℚ k' ≤ A 1 R * Module.finrank ℚ k ∧
    diagonalEqualizer k' (A 1 R * (η + 1)) z
def boundedIntegralKernelStatement : Prop := ∀ (σ : Type) [Fintype σ] R (𝓛 : Set (σ → ℂ)), ScaleAtLeast65536 R → Fintype.card σ ≤ R → (∀ l ∈ 𝓛, hasBoundedCoords ℂ R l) →
  let U := {x : σ → ℚ | ∀ l ∈ 𝓛, l ⬝ᵥ (fun i => (x i : ℂ)) = 0}
  let S := {x ∈ U | ∀ i, (x i).den = 1 ∧ |x i| ≤ A 1 R}
  (∀ x ∈ U, (∀ i, (x i).den = 1) → x ∈ AddSubgroup.closure S) ∧ ∀ P : MvPolynomial σ ℂ, P.totalDegree ≤ R →
    (∃ x ∈ U, eval (fun i => (x i : ℂ)) P ≠ 0) → ∃ x ∈ S, eval (fun i => (x i : ℂ)) P ≠ 0

def equivalenceExtension {K : Type} [Field K] (T : thetaChar K) : Prop := On2 K fun α β _ _ R => ∀ w (a : α) w' a', Eqv T (A 1 R) w a w' a' →
  ∀ b : β, ∃ b', Eqv T R w (a, b) w' (a', b')
def complexEquivalenceExtension : Prop := equivalenceExtension complexEquality
def realEquivalenceExtension : Prop := equivalenceExtension realOrder
def valuationEquivalenceExtension : Prop := equivalenceExtension valuationOrder
def polynomialClosureProperties (K : Type) [Field K] : Prop := On2 K fun α β _ _ R => ArithmeticCompatibleForms K R (id : α → α) ∧ ArithmeticCompatibleForms K R (Prod.fst : α × β → α) ∧
  ArithmeticCompatibleForms K R (Prod.snd : α × β → β) ∧ (∀ b : β, hasBoundedCoords K R b → ArithmeticCompatibleForms K R fun _ : α => b) ∧
  (∀ (γ : Type) [FiniteCoords K γ] (f : α → β) (g : β → γ), ArithmeticCompatibleForms K R f → ArithmeticCompatibleForms K R g → ArithmeticCompatibleForms K (A 1 R) (g ∘ f)) ∧
  (∀ (ι : Type) (s : Finset ι) (f : ι → α → K), s.card ≤ R → (∀ i ∈ s, ArithmeticCompatibleForms K R (f i)) →
    ArithmeticCompatibleForms K (A 1 R) (fun a => ∑ i ∈ s, f i a) ∧ ArithmeticCompatibleForms K (A 1 R) fun a => ∏ i ∈ s, f i a) ∧
  ∀ (T : thetaChar K) (f : α → β) S, ArithmeticCompatibleForms K R f → isTypeInvariant T R S → isTypeInvariant T (A 1 R) fun w a => S w (f a)
def BoundedResidueBasisDegree : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℂ) → Prop), ScaleAtLeast65536 R → Fintype.card σ ≤ R → coeffBound2 R S →
  PointedDifferentialAlgebra (A 1 R) S ∧ (valuedInvariant (A 1 R) fun _ => S) ∧ ∀ τ : ℂ ≃+* ℂ, (∀ z, flagWeightsSatisfy R z → τ z = z) → ∀ x, S x → S (τ ∘ x)
def boundedFiberWitnesses {K : Type} [Field K] (T : thetaChar K) : Prop := On2 K fun α β _ _ R => ∀ S : T.W → α × β → Prop, isTypeInvariant T R S → ∀ w a b, S w (a, b) →
  (∃ b', S w (a, b') ∧ firstRadius K (A 2 R) a b') ∧ ({b' | S w (a, b')}.Countable → firstRadius K (A 2 R) a b ∧ {b' | S w (a, b')}.ncard ≤ A 2 R)
def complexFiberWitnesses : Prop := boundedFiberWitnesses complexEquality
def realFiberWitnesses : Prop := boundedFiberWitnesses realOrder
def effectiveRealTailBounds : Prop := ∀ R, ScaleAtLeast65536 R → (∀ S : ℝ → Prop, PointedDifferentialAlgebra R S → (∃ᶠ u in atTop, S u) → ∀ u ≥ (A 1 R : ℝ), S u) ∧
  ∀ S : ℝ × ℝ → Prop, PointedDifferentialAlgebra R S → ∀ t ≥ (A 1 R : ℝ), (∃ᶠ u in atTop, S (t, u)) → ∀ u ≥ t ^ A 1 R, S (t, u)
def boundedRationalInteriorBall : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℝ) → Prop), ScaleAtLeast65536 R → Fintype.card σ ≤ R → PointedDifferentialAlgebra R S →
  (interior {x | S x}).Nonempty → ∃ q : σ → ℚ, (∀ i, flagWeightsSatisfy (A 5 R) (q i)) ∧
    ∀ x, dist x (fun i => (q i : ℝ)) ≤ 1 / A 5 R → S x
def UniformBoundStatement : Prop := ∀ R (S : ValuationSubring ℂ → Unit → Prop), ScaleAtLeast65536 R → valuedInvariant R S →
  (∀ b, ∃ p : ℕ, p.Prime ∧ b < p ∧ ∃ V : ValuationSubring ℂ, V.valuation p < 1 ∧ S V ()) → Ab R fun _ V => S V ()
def ValuationDenominatorBound : Prop := ∀ R (S : ValuationSubring ℂ → ℂ × ℂ → Prop) (V : ValuationSubring ℂ) (c : ℕ), ScaleAtLeast65536 R → valuedInvariant R S →
  (∀ x y u u', V.valuation u = 1 → V.valuation u' = 1 → S V (x, y) → S V (u * x, u' * y)) →
  (∀ x ∈ V, ∀ y, S V (x, y) → (c.factorial * x) ^ c * y ∈ V) →
  ∀ x ∈ V, ∀ y, S V (x, y) → ((A 1 R).factorial * x) ^ A 1 R * y ∈ V
def boundedSubspaceSpanning : Prop := ∀ (σ : Type) [Fintype σ] R (U : Submodule ℂ (σ → ℂ)), ScaleAtLeast65536 R → Fintype.card σ ≤ R → coeffBound2 R (· ∈ U) →
  U = Submodule.span ℂ {x ∈ U | hasBoundedCoords ℂ (A 5 R) x}

def polynomialMatrixDegreeBounds : Prop := ∀ (k σ μ ν : Type) [Field k] [Fintype σ] [Fintype ν] R (M : Matrix μ ν (MvPolynomial σ k)), ScaleAtLeast65536 R →
  Fintype.card σ ≤ R → Fintype.card ν ≤ R → (∀ i j, (M i j).totalDegree ≤ R) →
  (∀ x, M *ᵥ x = 0 → x ∈ Submodule.span (MvPolynomial σ k) {y | M *ᵥ y = 0 ∧ ∀ j, (y j).totalDegree ≤ A 1 R}) ∧
  ∀ x d, (∀ i, ((M *ᵥ x) i).totalDegree ≤ d) → ∃ y, M *ᵥ y = M *ᵥ x ∧ ∀ j, (y j).totalDegree ≤ A 1 R * (d + 1)
def valuationIntegralMatrixLifting : Prop := ∀ (σ μ ν : Type) [Fintype σ] [Fintype ν] R (M : Matrix μ ν (MvPolynomial σ ℂ)), ScaleAtLeast65536 R →
  Fintype.card σ ≤ R → Fintype.card ν ≤ R → (∀ i j, productCoeff R (M i j)) → Ab (A 3 R) fun _ V => ∀ x,
    (∀ i m, ((M *ᵥ x) i).coeff m ∈ V) → ∃ y, M *ᵥ y = M *ᵥ x ∧ ∀ j m, (y j).coeff m ∈ V
def LatticeIndexBound : Prop := ∀ (α σ : Type) [FiniteCoords ℂ α] [Fintype σ] R (S : α × (σ → ℂ) → Prop) a, ScaleAtLeast65536 R → lexKey ℂ α ≤ R → Fintype.card σ ≤ R →
  coeffBound2 R S → let I := vanishingIdeal ℂ {x | S (a, x)}
  I.minimalPrimes.ncard ≤ A 4 R ∧ ∀ q ∈ insert I I.minimalPrimes, q = Ideal.span {f ∈ q | f.totalDegree ≤ A 4 R} ∧
    (hasBoundedCoords ℂ R a → q = Ideal.span {f ∈ q | productCoeff (A 9 R) f})
def integralFractionGeneratorBounds : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [Algebra (MvPolynomial σ ℂ) L] R (η : L)
  (q : Polynomial (MvPolynomial σ ℂ)), ScaleAtLeast65536 R → Fintype.card σ ≤ R → Function.Injective (algebraMap (MvPolynomial σ ℂ) L) →
  q.Monic → Irreducible q → q.natDegree ≤ R → (∀ i, (q.coeff i).totalDegree ≤ R) → Polynomial.aeval η q = 0 →
  let N := {g : Fin q.natDegree → MvPolynomial σ ℂ |
    IsIntegral (MvPolynomial σ ℂ) ((∑ i, g i • η ^ (i : ℕ)) / Polynomial.aeval η q.derivative)}
  ∀ g ∈ N, g ∈ Submodule.span (MvPolynomial σ ℂ) {g' ∈ N | ∀ i, (g' i).totalDegree ≤ A 9 R}

end PureShimuraBounds2.K
