/- Reading edition
Defines componentwise size bounds for generator changes, equation and trace tables, branch
data, and combined arithmetic tables, and proves monotonicity in the bound.
-/

module
public import P.Arithmetic.S.SparsePolynomialSizeFunction
public import P.Arithmetic.L.LineClassChartData
public import P.Arithmetic.C.ChartPairArithmeticTables

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {R : Type} [CommRing R] (ν : RingSize2 R) {s : WeightedBasisSetup} {ψ φ : Type}

structure PlaneCoordinateData.PolynomialSizeBound {κ : Type} (L : PlaneCoordinateData κ R) (n : ℕ) : Prop where
  equation2 : ν.bivariatePolySize.size L.G ≤ n
  poly : ν.doubleCoverPoly.size L.π ≤ n
  centre : ν.size L.b ≤ n
  radius : ν.size L.ρ ≤ n
  inverseOffset : ν.size L.leadingCoeff2 ≤ n
  denom : ν.doubleCoverPoly.size L.D ≤ n
  num : ∀ c, ν.bivariatePolySize.size (L.num c) ≤ n
  weight : ∀ c, L.wt c ≤ n

structure EquationTraceTable.PolynomialSizeBound {κ : Type} {N : ℕ} (t : EquationTraceTable κ N R) (n : ℕ) : Prop where
  eqn : ∀ c, ν.bivariatePolySize.size (t.χ c) ≤ n
  trace : ∀ γ, ν.doubleCoverPoly.size (t.τ γ) ≤ n

structure ChartBranchData.PolynomialSizeBound (t : ChartBranchData s R) (n : ℕ) : Prop where
  core : ∀ l, ν.size (t.core l) ≤ n
  branch : ∀ l, ν.size (t.branch l) ≤ n
  left : ∀ k a c, ν.size (t.left k a c) ≤ n
  U : ν.size t.U ≤ n
  invU : ν.size t.invU ≤ n
  q : ν.size t.q ≤ n
  scale33 : ν.size t.scale33 ≤ n
  numer3 : ∀ η, ν.bivariatePolySize.size (t.numer3 η) ≤ n
  denom : ∀ η, ν.doubleCoverPoly.size (t.denom η) ≤ n
  numerator4 : ∀ η, ν.doubleCoverPoly.size (t.numerator4 η) ≤ n
  degree12 : ∀ η, t.degree12 η ≤ n

structure ScaledChartTables.PolynomialSizeBound (t : ScaledChartTables s φ R) (n : ℕ) : Prop where
  scale : ∀ f c, ν.size (t.scale f c) ≤ n
  table : ∀ f η, (t.table f η).PolynomialSizeBound ν n

structure RationalEquationData.PolynomialSizeBound (P : RationalEquationData R) (n : ℕ) : Prop where
  num : ν.bivariatePolySize.size P.num ≤ n
  den : ν.bivariatePolySize.size P.den ≤ n
  leftPoly3 : ν.bivariatePolySize.size P.leftPoly3 ≤ n
  rightPoly3 : ν.bivariatePolySize.size P.rightPoly3 ≤ n
  poly : ν.doubleCoverPoly.size P.n ≤ n
  poly8 : ν.doubleCoverPoly.size P.poly8 ≤ n
  degree12 : P.degree12 ≤ n
  inverse : ν.doubleCoverPoly.size P.a ≤ n
  eqn : ν.bivariatePolySize.size P.χ ≤ n
  lcInv : ν.size P.lcInv ≤ n

structure LineClassChart.PolynomialSizeBound (t : LineClassChart s φ R) (n : ℕ) : Prop where
  base : t.base.PolynomialSizeBound ν n
  classes : t.classes.PolynomialSizeBound ν n
  quotient : ∀ f a, ν.size (t.θ f a) ≤ n
  matrix : ∀ f a, ν.size (t.M f a) ≤ n

structure ChartPairTables.PolynomialSizeBound (t : ChartPairTables s ψ φ R) (n : ℕ) : Prop where
  base : t.base.PolynomialSizeBound ν n
  classes : t.classes.PolynomialSizeBound ν n
  pair : ∀ f, (t.pair f).PolynomialSizeBound ν n
  part : ∀ f k l, ν.size (t.part f k l) ≤ n
  complement2 : ∀ f k l, ν.size (t.complement2 f k l) ≤ n

variable {ν} {m n : ℕ}

theorem PlaneCoordinateData.PolynomialSizeBound.mono {κ : Type} {L : PlaneCoordinateData κ R} (h : L.PolynomialSizeBound ν m) (hm : m ≤ n) : L.PolynomialSizeBound ν n :=
  ⟨h.equation2.trans hm, h.poly.trans hm, h.centre.trans hm, h.radius.trans hm, h.inverseOffset.trans hm,
    h.denom.trans hm, fun c => (h.num c).trans hm, fun c => (h.weight c).trans hm⟩

theorem EquationTraceTable.PolynomialSizeBound.mono {κ : Type} {N : ℕ} {t : EquationTraceTable κ N R} (h : t.PolynomialSizeBound ν m) (hm : m ≤ n) :
    t.PolynomialSizeBound ν n :=
  ⟨fun c => (h.eqn c).trans hm, fun γ => (h.trace γ).trans hm⟩

theorem ChartBranchData.PolynomialSizeBound.mono {t : ChartBranchData s R} (h : t.PolynomialSizeBound ν m) (hm : m ≤ n) : t.PolynomialSizeBound ν n :=
  ⟨fun l => (h.core l).trans hm, fun l => (h.branch l).trans hm, fun k a c => (h.left k a c).trans hm,
    h.U.trans hm, h.invU.trans hm, h.q.trans hm, h.scale33.trans hm, fun η => (h.numer3 η).trans hm,
    fun η => (h.denom η).trans hm, fun η => (h.numerator4 η).trans hm, fun η => (h.degree12 η).trans hm⟩

theorem ScaledChartTables.PolynomialSizeBound.mono {t : ScaledChartTables s φ R} (h : t.PolynomialSizeBound ν m) (hm : m ≤ n) : t.PolynomialSizeBound ν n :=
  ⟨fun f c => (h.scale f c).trans hm, fun f η => (h.table f η).mono hm⟩

theorem RationalEquationData.PolynomialSizeBound.mono {P : RationalEquationData R} (h : P.PolynomialSizeBound ν m) (hm : m ≤ n) : P.PolynomialSizeBound ν n :=
  ⟨h.num.trans hm, h.den.trans hm, h.leftPoly3.trans hm, h.rightPoly3.trans hm, h.poly.trans hm,
    h.poly8.trans hm, h.degree12.trans hm, h.inverse.trans hm, h.eqn.trans hm, h.lcInv.trans hm⟩

theorem LineClassChart.PolynomialSizeBound.mono {t : LineClassChart s φ R} (h : t.PolynomialSizeBound ν m) (hm : m ≤ n) : t.PolynomialSizeBound ν n :=
  ⟨h.base.mono hm, h.classes.mono hm, fun f a => (h.quotient f a).trans hm, fun f a => (h.matrix f a).trans hm⟩

theorem ChartPairTables.PolynomialSizeBound.mono {t : ChartPairTables s ψ φ R} (h : t.PolynomialSizeBound ν m) (hm : m ≤ n) : t.PolynomialSizeBound ν n :=
  ⟨h.base.mono hm, h.classes.mono hm, fun f => (h.pair f).mono hm, fun f k l => (h.part f k l).trans hm,
    fun f k l => (h.complement2 f k l).trans hm⟩

end ArithmeticCore.FrobeniusProjectiveFiltration
