/- Reading edition
Defines regular differential coefficients, independent copies of curve fields, Taylor
series and Hankel determinants, and states reductions connecting their algebraic and
growth properties.
-/

module
public import P.Consequences.W.WeightedFiltrationsAndHankelCriteria
public import P.Vojta.V.ValuationExtensionAndJacobianBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open Module Polynomial IntermediateField ArithmeticCore.V Finset

structure IntegralBasisData (k K : Type) [Field k] [Field K] [Algebra k K] where
  t : K
  transcendental : Transcendental k t
  m : ℕ
  ω : Basis (Fin (m + 1)) k⟮t⟯ K
  d : Fin (m + 1) → ℕ
  atZero : ω 0 = 1
  d_zero : d 0 = 0
  d_pos : ∀ l, l ≠ 0 → 0 < d l
  traceZero : ∀ l, l ≠ 0 → Algebra.trace k⟮t⟯ K (ω l) = 0
  table : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → k[X]
  mul_eq : ∀ l l', ω l * ω l' = ∑ a, aeval t (table l l' a) * ω a
  tableIntegral : ∀ l l' a, table l l' a ≠ 0 → (table l l' a).natDegree + d a ≤ d l + d l'
  dual : Fin (m + 1) → K
  deltaBound : ∀ l l', Algebra.trace k⟮t⟯ K (ω l * dual l') = if l = l' then 1 else 0
  D : Derivation k K K
  hTrans4 : D t = 1

section Defs
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def IsRegularDifferentialCoeff (k : Type) [Field k] [Algebra k K] (t s : K) : Prop := s • KaehlerDifferential.D k K t ∈ regularDifferentials k K

abbrev IntegralBasisData.Index2 (𝓑 : IntegralBasisData k K) : Type := (l : Fin (𝓑.m + 1)) × Fin (𝓑.d l - 1)

def IntegralBasisData.s (𝓑 : IntegralBasisData k K) (a : 𝓑.Index2) : K := 𝓑.t ^ (a.2 : ℕ) * 𝓑.dual a.1

def IntegralBasisData.Smooth2 (𝓑 : IntegralBasisData k K) : Prop := ∀ a, IsRegularDifferentialCoeff k 𝓑.t (𝓑.s a)

structure IndependentCurveCopies (D : Derivation k K K) (ι : Type) [DecidableEq ι] : Type 1 where
  L : Type
  [field : Field L]
  [charZero : CharZero L]
  [algebra : Algebra k L]
  x : ι → K →ₐ[k] L
  independent : ∀ i (n : ℕ) (f : Fin n → K), LinearIndependent k f →
    LinearIndependent (adjoin k (⋃ j ∈ ({i}ᶜ : Set ι), Set.range (x j))) (x i ∘ f)
  adjoin_eq : adjoin k (⋃ j, Set.range (x j)) = ⊤
  pd : ι → Derivation k L L
  pdOnVars : ∀ i j f, pd i (x j f) = if i = j then x i (D f) else 0

attribute [instance] IndependentCurveCopies.field IndependentCurveCopies.charZero IndependentCurveCopies.algebra

def IndependentCurveCopies.sub2 {D : Derivation k K K} {ι : Type} [DecidableEq ι] (P : IndependentCurveCopies D ι) (I : Set ι) : IntermediateField k P.L :=
  adjoin k (⋃ j ∈ I, Set.range (P.x j))

variable {𝓑 : IntegralBasisData k K} {ι : Type} [DecidableEq ι] (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι))

def coordinateValue (j : 𝓑.Index2 ⊕ ι) (a : 𝓑.Index2) : P.L := P.x j (𝓑.s a)

def coordinateDerivation (a : 𝓑.Index2) : Derivation k P.L P.L :=
  ∑ j, (Matrix.of fun j b => coordinateValue P (.inl j) b)⁻¹ a j • P.pd (.inl j)

def directionalDerivation (p : MvPolynomial 𝓑.Index2 P.L) : MvPolynomial 𝓑.Index2 P.L :=
  ∑ a, MvPolynomial.X a * ∑ β ∈ p.support, MvPolynomial.monomial β (coordinateDerivation P a (p.coeff β))

def taylorCoeff (f : P.L) (m : ℕ) : MvPolynomial 𝓑.Index2 P.L :=
  ((m.factorial : P.L)⁻¹) • (directionalDerivation P)^[m] (MvPolynomial.C f)

def shiftedParameterProduct (e : ℕ) : P.L := ∏ j, ((e : P.L) - P.x (.inl j) 𝓑.t)

def taylorHankelDet (e D : ℕ) : MvPolynomial 𝓑.Index2 P.L := shiftedHankelDet (taylorCoeff P (shiftedParameterProduct P e / shiftedParameterProduct P 0)) D

def restrictedTaylorSeries {M : Type} [Fintype M] (p : M → ι) (f : P.L) : PowerSeries (MvPolynomial M P.L) :=
  PowerSeries.mk fun m => segmentPoint (fun i => coordinateValue P (.inr (p i))) (taylorCoeff P f m)

structure AdmissibleCurveFiltration {M : Type} [DecidableEq M] (p : M → ι) (Γ : Finset P.L) (S : WeightedFiltration P.L M) : Prop where
  hGammaMem16 : ∀ g ∈ Γ, g ∈ S.V 0 1
  hDerivMem29 : ∀ i, ∀ f ∈ P.sub2 (insert (.inr (p i)) (Set.range Sum.inl)), P.pd (.inr (p i)) f / f ∈ S.V (Pi.single i 1) 0
  diff : ∀ i l, (P.x (.inr (p i)) 𝓑.t - P.x (.inr (p l)) 𝓑.t)⁻¹ ∈ S.V (Pi.single i 1) 0
end Defs

def TwoChartIntegralBasisExistence : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ t : K, Transcendental k t → ∃ 𝓑 : IntegralBasisData k K, 𝓑.t = t ∧
    (∀ f : K, IsIntegral (Algebra.adjoin k {t}) f → ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval t (c l) * 𝓑.ω l) ∧
    ∀ f : K, IsIntegral (Algebra.adjoin k {t⁻¹}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval t⁻¹ (c l) * (𝓑.ω l / t ^ 𝓑.d l)

def TraceDualCriterion : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t s : K), Transcendental k t →
  FiniteDimensional k⟮t⟯ K →
    ((∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → t ∈ O → s • KaehlerDifferential.D k K t ∈
        Submodule.span k {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u}) ↔
      ∀ f : K, IsIntegral (Algebra.adjoin k {t}) f → (Algebra.trace k⟮t⟯ K (s * f) : K) ∈ Algebra.adjoin k {t})

def DifferentialBasisProperties : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : IntegralBasisData k K),
  LinearIndependent k 𝓑.s ∧ (∀ s, IsRegularDifferentialCoeff k 𝓑.t s → s ∈ Submodule.span k (Set.range 𝓑.s)) ∧
    genus2 k K ≤ Fintype.card 𝓑.Index2 ∧ (𝓑.Smooth2 → genus2 k K = Fintype.card 𝓑.Index2) ∧
      Function.Bijective fun s : K => s • KaehlerDifferential.D k K 𝓑.t

def RegularDualBasisExistence : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ t : K, Transcendental k t → ∃ 𝓑 : IntegralBasisData k K, 𝓑.t = t ∧ 𝓑.Smooth2

def Constructions3 (n : ℕ → ℕ) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ (t s : K), Transcendental k t → s ≠ 0 → IsRegularDifferentialCoeff k t s → IsRegularDifferentialCoeff k t (t * s) →
    ∀ σ : Fin (genus2 k K) → K, LinearIndependent k σ → (∀ a, IsRegularDifferentialCoeff k t (σ a)) →
      ∃ (e : ℕ) (G : k[X][X]), e ≤ n (genus2 k K) ∧ importedIsModel G t (∑ a, σ a * (e : K) ^ a.val) ∧
        DegreeLe2 G (n (genus2 k K)) ∧ G.IsPrimitive

def PeriodRepresentation : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (t : K),
  IsCurveFunctionField k K → D t = 1 → ∀ (A : Type) [Fintype A] (s : A → K), (∀ a, IsRegularDifferentialCoeff k t (s a)) →
    ∃ (Ξ Γ : Finset K) (S : Finset k) (N : ℕ), (∀ u ∈ Ξ, D u ≠ 0) ∧
      ∀ (F : Type) [Field F] (z : RationalPoint2 K F), (∀ g ∈ Γ, g ∈ z.A) →
        (∀ (w : AbsoluteValue F ℝ) (ν : ℝ), 1 ≤ ν → (∀ c ∈ S, w (z.val (algebraMap k K c)) ≤ ν) →
          ∃ u ∈ Ξ, ∀ a, w (z.val (s a)) ≤ N * ν ^ N * w (z.val (D u / u))) ∧
        ∀ O : ValuationSubring F, (∀ c ∈ S, z.val (algebraMap k K c) ∈ O) → ∃ u ∈ Ξ, O.valuation (z.val u) = 1 ∧
          (∀ a, z.val (s a / D u) ∈ O) ∧ ∀ a b, z.val ((s a * D (s b) - s b * D (s a)) / D u ^ 3) ∈ O

def CurveBaseChangeWithDerivations : Prop := ∀ (k K L : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra k L],
  IsCurveFunctionField k K → ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (_ : Algebra L E) (_ : IsScalarTower k L E) (y : K →ₐ[k] E),
    IsCurveFunctionField L E ∧ adjoin L (Set.range y) = ⊤ ∧
    (∀ (n : ℕ) (f : Fin n → K), LinearIndependent k f → LinearIndependent L (y ∘ f)) ∧
    ∀ (D₁ : Derivation k L L) (D₂ : Derivation k K K), ∃ D : Derivation k E E,
      (∀ c, D (algebraMap L E c) = algebraMap L E (D₁ c)) ∧ ∀ f, D (y f) = y (D₂ f)

def IndependentCurveCopiesExistence : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ (D : Derivation k K K) (ι : Type) [Fintype ι] [DecidableEq ι], Nonempty (IndependentCurveCopies D ι)

def CurveCopiesEmbedding : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (D : Derivation k K K) (ι ι' : Type)
  [Fintype ι] [DecidableEq ι] [DecidableEq ι'] (P : IndependentCurveCopies D ι) (P' : IndependentCurveCopies D ι') (e : ι ↪ ι'),
    ∃ ψ : P.L →ₐ[k] P'.L, (∀ i f, ψ (P.x i f) = P'.x (e i) f) ∧ (∀ i g, P'.pd (e i) (ψ g) = ψ (P.pd i g)) ∧
      ∀ j, j ∉ Set.range e → ∀ g, P'.pd j (ψ g) = 0

def IndependentEvaluationDetNonzero : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (D : Derivation k K K) (ι A : Type)
  [DecidableEq ι] [Fintype A] [DecidableEq A] (P : IndependentCurveCopies D ι) (e : A ↪ ι) (f : A → K), LinearIndependent k f →
    (Matrix.of fun j b => P.x (e j) (f b)).det ≠ 0

def TaylorHomAndHankelProperties : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (𝓑 : IntegralBasisData k K) (ι : Type) [DecidableEq ι]
  (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)),
    (∃ T : P.L →+* PowerSeries (MvPolynomial 𝓑.Index2 P.L), (∀ f m, PowerSeries.coeff m (T f) = taylorCoeff P f m) ∧
      ∀ f, PowerSeries.derivativeFun (T f) = ∑ a, PowerSeries.C (MvPolynomial.X a) * T (coordinateDerivation P a f)) ∧
    ∀ e D, (taylorHankelDet P e D).IsHomogeneous (D ^ 2) ∧ ∀ β, (taylorHankelDet P e D).coeff β ∈ P.sub2 (Set.range Sum.inl)

def HankelCommonZeroRigidity : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : IntegralBasisData k K),
  𝓑.Smooth2 → ∀ (ι : Type) [DecidableEq ι] (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)) (D₀ : ℕ) (y : 𝓑.Index2 → AlgebraicClosure P.L),
    (∀ e ≤ Fintype.card 𝓑.Index2, ∀ D, D₀ ≤ D → MvPolynomial.aeval y (taylorHankelDet P e D) = 0) → y = 0

def FilteredTaylorSeriesRepresentation : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ (𝓑 : IntegralBasisData k K) (ι M : Type) [DecidableEq ι] [Fintype M] [DecidableEq M] (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι))
    (p : M ↪ ι) (e₀ : ℕ), ∃ (Γ : Finset P.L) (A : M → ℕ → M → ℕ → P.L)
      (W : ℕ → M → ℕ → Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) P.L) (κ : PowerSeries (MvPolynomial M P.L))
      (γ χ : M → ℕ → PowerSeries (MvPolynomial M P.L)),
      SeriesMatchingConditions MvPolynomial.X (fun l j i j' => MvPolynomial.C (A l j i j')) κ γ χ ∧
      (∀ e n : ℕ, PowerSeries.X ^ n ∣ PowerSeries.C (MvPolynomial.C (shiftedParameterProduct P e)) *
          (κ • (1 : Matrix _ _ _) + ∑ l, ∑ j ∈ range n,
            γ l j • (W e l j).map fun a => PowerSeries.C (MvPolynomial.C a)).det -
        expSeries2 (∑ i, MvPolynomial.C ((e : P.L) - P.x (.inr (p i)) 𝓑.t)⁻¹ * MvPolynomial.X i) *
          restrictedTaylorSeries P p (shiftedParameterProduct P e)) ∧
      ∀ S, AdmissibleCurveFiltration P p Γ S →
        (∀ (l : M) (j : ℕ) (i : M) (j' : ℕ), A l j i j' ∈ S.V (Pi.single l (j + 1 : ℤ) + Pi.single i (j' : ℤ)) 3) ∧
        ∀ e ≤ e₀, ∀ (l : M) (j : ℕ) a b, W e l j a b ∈ S.V (Pi.single l (j + 1 : ℤ)) 3

def RestrictedHankelGrowthBound : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ (𝓑 : IntegralBasisData k K) (ι M : Type) [DecidableEq ι] [Fintype M] [DecidableEq M] (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι))
    (p : M ↪ ι), ∃ Γ : Finset P.L, ∀ η > (0 : ℝ), ∃ D₀ : ℕ, ∀ e ≤ Fintype.card 𝓑.Index2, ∀ D : ℕ, D₀ ≤ D →
      ∀ S, AdmissibleCurveFiltration P p Γ S → S.Poly (fun i => Pi.single i 1)
        (segmentPoint (fun i => coordinateValue P (.inr (p i))) (taylorHankelDet P e D)) 0 (η * D ^ 2)

def TraceToDifferentialBasis : Prop := TraceDualCriterion → DifferentialBasisProperties
def IntegralBasisToRegularDualBasis : Prop := TwoChartIntegralBasisExistence → TraceDualCriterion → RegularDualBasisExistence
def RegularBasisToPrimitiveModel : Prop := RegularDualBasisExistence → DifferentialBasisProperties → ∃ n, Constructions3 n
def BaseChangeToIndependentCopies : Prop := CurveBaseChangeWithDerivations → IndependentCurveCopiesExistence
def HankelRigidityReduction : Prop := RationalityOfHankelVanishing → TensorValuationExtension.AlgebraicLogDerivativeControl → DifferentialBasisProperties → IndependentEvaluationDetNonzero → TaylorHomAndHankelProperties → HankelCommonZeroRigidity
def TaylorRepresentationReduction : Prop := CurveBaseChangeWithDerivations → DifferentialBasisProperties → IndependentEvaluationDetNonzero → TaylorHomAndHankelProperties → DeterminantDerivativeFormula → FilteredTaylorSeriesRepresentation
def RestrictedHankelGrowthReduction : Prop :=
  FilteredTaylorSeriesRepresentation → TaylorHomAndHankelProperties → FilteredDeterminantBound → WeightedFiltrationPolynomialExtension → PowerSeriesFiltrationExistence → FilteredSeriesApproximation → HankelBoundOfApproximation → RestrictedHankelGrowthBound
def IntegralBasisCorollariesReduction : Prop := TwoChartIntegralBasisExistence → TraceDualCriterion → DifferentialBasisProperties → HyperellipticGenusFormula ∧ PoleSpaceDimensionFormula

end ArithmeticResults.Curves2
