/- Reading edition
Defines size bounds for rational representations of normalized sections and reduced basis
families, proves monotonicity, and formulates a uniform implication with threshold Γ.
-/

module
public import P.Arithmetic.S.ScaledHeightSizesAndPolynomialLifts
public import P.Arithmetic.B.BoundedDatumFamiliesAndReindexing

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration
open NumberField Polynomial coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

def HasBoundedRationalExpression2 (F : Type) [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] (J : ℝ) (x y : K)
    (n : ℕ) (w : K) : Prop :=
  ∃ P Q : F[X][Y], (scaledHeightSize F J).bivariatePolySize.size P ≤ n ∧ (scaledHeightSize F J).bivariatePolySize.size Q ≤ n ∧
    aevalAeval x y Q ≠ 0 ∧ w * aevalAeval x y Q = aevalAeval x y P

structure Datum3.BoundedSectionRepresentation {g d c : ℕ} (X : Datum3 g d) (J : ℝ) (e : Fin (gridDimension g d) → X.K)
    (la : Fin 3 → Fin (gridDimension g d) → Fin (c + 1)) (k n : ℕ) (t : X.K) : Prop where
  mem : t ∈ X.indexedComponent k
  small : HasBoundedRationalExpression2 X.F J (chartX (evalLinearTriple e la)) (chartY (evalLinearTriple e la)) n
    (t / derivativeWrt X.F X.x (chartX (evalLinearTriple e la)) ^ k)

variable {s : WeightedBasisSetup} {d : ℕ} {Ω Ω' : Type}

structure BoundedDatumFamily.PolynomialSizeBound (V : BoundedDatumFamily s d Ω) (n : ℕ) : Prop where
  poly : ∀ o, (scaledHeightSize (V.X o).F (V.J o)).doubleCoverPoly.size (V.C o).π ≤ n
  value : ∀ o a, (scaledHeightSize (V.X o).F (V.J o)).size ((V.C o).a a) ≤ n

structure ReducedBasisFamily.PolynomialSizeBound {hT : ChartTreeHypotheses} (V : ReducedBasisFamily hT s d Ω) (n : ℕ) : Prop where
  towerData3 : V.toBoundedDatumFamily.PolynomialSizeBound n
  basis : ∀ o a, (V.X o).BoundedSectionRepresentation (V.J o) (V.e o) (V.exists_bounded_coeffs_det_ne_zero s.σ.baseChart) a.1.1 n (V.f o a)
  transferCost : V.transferCost ≤ n
  patchState : V.patchState ≤ n

variable {m n : ℕ}

theorem HasBoundedRationalExpression2.mono {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ}
    {x y w : K} (h : HasBoundedRationalExpression2 F J x y m w) (hm : m ≤ n) : HasBoundedRationalExpression2 F J x y n w :=
  let ⟨P, Q, hP, hQ, h⟩ := h
  ⟨P, Q, hP.trans hm, hQ.trans hm, h⟩

theorem Datum3.BoundedSectionRepresentation.mono {g c k : ℕ} {X : Datum3 g d} {J : ℝ} {e : Fin (gridDimension g d) → X.K}
    {la : Fin 3 → Fin (gridDimension g d) → Fin (c + 1)} {t : X.K} (h : X.BoundedSectionRepresentation J e la k m t) (hm : m ≤ n) :
    X.BoundedSectionRepresentation J e la k n t :=
  ⟨h.mem, h.small.mono hm⟩

theorem BoundedDatumFamily.PolynomialSizeBound.mono {V : BoundedDatumFamily s d Ω} (h : V.PolynomialSizeBound m) (hm : m ≤ n) : V.PolynomialSizeBound n :=
  ⟨fun o => (h.poly o).trans hm, fun o a => (h.value o a).trans hm⟩

theorem ReducedBasisFamily.PolynomialSizeBound.mono {hT : ChartTreeHypotheses} {V : ReducedBasisFamily hT s d Ω} (h : V.PolynomialSizeBound m) (hm : m ≤ n) :
    V.PolynomialSizeBound n :=
  ⟨h.towerData3.mono hm, fun o a => (h.basis o a).mono hm, h.transferCost.trans hm, h.patchState.trans (Nat.cast_le.2 hm)⟩

def UniformDatumThreshold (Γ : ℕ → ℕ) : Prop :=
  ∀ g d m b : ℕ, 2 ≤ g → 0 < m → g ≤ b → d ≤ b → m ≤ b → ∀ X : Datum3 g d, X.hasNoSmallResidueChars (gridCoefficientBound g) →
    ∀ (J : ℝ) (e : Fin (gridDimension g d) → X.K), X.IsIntegralSpanningBasis J e → Γ b * X.size ≤ J → X.hasControlledLatticePair (J / m)

end ArithmeticCore.FrobeniusProjectiveFiltration
