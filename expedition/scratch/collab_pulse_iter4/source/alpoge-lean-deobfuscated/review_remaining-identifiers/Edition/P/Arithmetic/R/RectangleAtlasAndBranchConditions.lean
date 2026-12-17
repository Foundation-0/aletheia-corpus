/- Reading edition
Defines weighted section evaluations, chart coordinates, atlas compatibility, and local
conditions on branch values, ramification orders, and poles at infinity.
-/

module
public import P.Arithmetic.W.WeightedChartAndBranchEquations

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def normalizedEval (x y : K) (G : k[X][Y]) (n w : ℕ) (u : k[X][Y]) : K :=
  aevalAeval x y u / aevalAeval x y (derivative G) ^ (w * n)

namespace RectangleRepresentation

variable (σ : RectangleRepresentation) (ξ υ : K) (G : σ.Γ → k[X][Y]) (N : σ.coefficientSpace → k[X][Y])

abbrev baseSectionEval (w : ℕ) (u : k[X][Y]) : K := normalizedEval ξ υ (G σ.baseChart) σ.chartDegree2 w u

abbrev sectionValue3 (s : σ.coefficientSpace) : K := σ.baseSectionEval ξ υ G (σ.wt s) (N s)

def chartTriple (c : σ.Γ) (j : Fin 3) : K := σ.baseSectionEval ξ υ G 4 (N (σ.s c j))

abbrev chartX3 (c : σ.Γ) : K := chartX (σ.chartTriple ξ υ G N c)

abbrev chartY3 (c : σ.Γ) : K := chartY (σ.chartTriple ξ υ G N c)

def chartSectionEval (c : σ.Γ) (w : ℕ) (u : k[X][Y]) : K :=
  normalizedEval (σ.chartX3 ξ υ G N c) (σ.chartY3 ξ υ G N c) (G c) σ.chartDegree2 w u *
    derivativeWrt k ξ (σ.chartX3 ξ υ G N c) ^ w

abbrev chartGoodAt (c : σ.Γ) (P : Place2 k K) : Prop := IsRegularChartAt (σ.chartX3 ξ υ G N c) (σ.chartY3 ξ υ G N c) (G c) P

structure PlaneChartConditions : Prop where
  monic : ∀ c, (G c).Monic
  natDegree_eq : ∀ c, (G c).natDegree = σ.chartDegree2
  isDeg : ∀ c, TotalDegreeLE σ.chartDegree2 (G c)
  ne_zero : ∀ c, σ.chartTriple ξ υ G N c 0 ≠ 0
  isPlaneModel : ∀ c, IsPlaneModel (σ.chartX3 ξ υ G N c) (σ.chartY3 ξ υ G N c) (G c)
  is_separating_parameter2 : ∀ c, IsSeparatingElement k (σ.chartX3 ξ υ G N c)
  xEq : σ.chartX3 ξ υ G N σ.baseChart = ξ
  yEq : σ.chartY3 ξ υ G N σ.baseChart = υ

variable [IsAlgClosed k] [hasGraphSizeBound k K]

structure IsPlaneAtlas : Prop where
  genusEq : genus2 k K = σ.g
  natDegree_eq : ∀ c, (G c).natDegree = σ.chartDegree2
  chart2 : ∀ c, IsSeparatingPlaneChart (((4 : ℕ) : ℤ) • differentialDivisor k ξ) (σ.chartTriple ξ υ G N c) (G c)
  xEq : σ.chartX3 ξ υ G N σ.baseChart = ξ
  yEq : σ.chartY3 ξ υ G N σ.baseChart = υ
  mem : ∀ s, σ.sectionValue3 ξ υ G N s ∈ pluricanonicalSpace k ξ (σ.wt s)
  cover : ∀ P, σ.chartGoodAt ξ υ G N (σ.base 0) P ∨ σ.chartGoodAt ξ υ G N (σ.base 1) P
  degreeEq2 : ∀ P : Place2 k K, -1 ≤ P.ord2 ξ

variable {σ}

structure RealizesPlaneAtlas (x : σ.ChartParameterIndex → k) (ξ υ : K) : Prop extends σ.IsPlaneAtlas ξ υ (equation2 x) (baseNumerator x) where
  value : ∀ c s, σ.sectionValue3 ξ υ (equation2 x) (baseNumerator x) s =
    σ.chartSectionEval ξ υ (equation2 x) (baseNumerator x) c (σ.wt s) (chartNumerator x c s)

end RectangleRepresentation

variable [IsAlgClosed k] [hasGraphSizeBound k K]

structure BranchSetup.BranchConditions {σ : RectangleRepresentation} (β : BranchSetup σ) (ξ : K) (h : σ.coefficientSpace → K) (π : k[X])
    (a : Fin β.r → k) : Prop where
  injective : Function.Injective a
  is_separating_parameter2 : IsSeparatingElement k (aeval ξ π)
  degreeEq2 : ∀ P : Place2 k K, P.1 ξ ≤ 1 → (∀ i, ¬P.1 (aeval ξ π - algebraMap k K (a i)) < 1) →
    differentialOrder k (aeval ξ π) P = 0
  nearRoot : ∀ (P : Place2 k K) (i : Fin β.r), P.1 (aeval ξ π - algebraMap k K (a i)) < 1 →
    ∃ e : Fin (σ.chartDegree2 * β.d), P.ord2 (aeval ξ π - algebraMap k K (a i)) = e.val + 1 ∧
      differentialOrder k (aeval ξ π) P = e.val ∧ h β.eta ≠ 0 ∧ P.ord2 (h β.eta) + σ.wt β.eta * differentialDivisor k ξ P = 1 ∧
      AttainsDivisorBound ((σ.wt (β.top i e) : ℤ) • differentialDivisor k ξ) (h (β.top i e)) P ∧
      AttainsDivisorBound ((σ.wt (β.bot i e) : ℤ) • differentialDivisor k ξ) (h (β.bot i e)) P
  infinity : ∀ P : Place2 k K, ¬P.1 ξ ≤ 1 → P.ord2 ξ = -1 ∧ P.ord2 (aeval ξ π) = -β.d

end ArithmeticCore.FrobeniusProjectiveFiltration
