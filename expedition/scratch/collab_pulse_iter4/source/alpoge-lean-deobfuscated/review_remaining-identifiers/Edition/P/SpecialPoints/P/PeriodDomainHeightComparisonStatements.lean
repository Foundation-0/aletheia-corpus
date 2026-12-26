/- Reading edition
Defines quantitative hypotheses and conclusions for period domain charts, analytic lifts,
nilpotent monodromy, weighted norm estimates, and counting bounds.
-/

import P.SpecialPoints.A.AnalyticChartAndGrowthStatements
import P.SpecialPoints.A.AutomorphicReductionInputs
import P.PureShimura.V.VectorFieldJetsAndConjugationAxioms
import P.PureShimura.Z.ZilberPinkReductionStatementsPart2
import P.AdditionalResults.T.TowerZeroBoundsForFunctionExtensions

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.HeightSizeComparisons
open PureShimura2 PureShimura2.Datum2 Matrix MvPolynomial Complex Filter Topology
open scoped Real

def HasBoundedGraphParametrization {a : ℕ} {ι : Type} (g : V a → ι → ℂ) (b : ℕ) : Prop := ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
  (L : List (PfaffianCounting.hasGraphSizeBound J)) (K : PfaffianCounting.SchemeClass 14) (z : (J → ℝ) → V a), Fintype.card J ≤ b ∧
  (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : J ↪ κ) (S : ℕ), b ≤ S → Fintype.card κ ≤ S → K.ok S (L.map (PfaffianCounting.pull e))) ∧
  Continuous z ∧ Function.Injective z ∧ Set.range z = BoundedWittIndex a ∧ ∀ i, GrowthBounds.ComplexDegreeBound L b fun t => g (z t) i
def FrameGraphParametrization : Prop := ∀ s (ζ : V s) R a n q m (f : V a → V m) (G : V a → scaleFactor7 n q) G' T (κ : weights5 n), ScaleAtLeast65536 R → m ≤ R → bigN R (isChartPlace 1000 a) f →
  (∀ i, IsRelated2 ζ R (isChartPlace 1000 a) (f · i)) → AsympMonotone R G G' T → Scheme2 R (fun z => Fin.append (f (hIdem4 z)) (hIdem4 z)) G → κ.det ≠ 0 →
  (∀ i k, Place2 R (shiftedUpperHalfSpace (3 / 4) a) (fun z => f (hIdem4 z)) fun z => ((G z)ᵀ * κ * G z : weights5 q) i k) →
  HasBoundedGraphParametrization (fun z => Sum.elim (f (hIdem4 z)) fun p : Fin n × Fin q => G z p.1 p.2) (A 3 R)

def scale2 (b : ℕ) (x : ℝ) : ℝ := (b * (1 + x)) ^ b
section
variable (D : Datum2)
def supportFiltration (y : Vec2 D.n ℝ) (e : Vec2 D.n ℂ) : ℝ := (star e ⬝ᵥ (D.twistedKillingForm y).map ofReal *ᵥ e).re
structure ActionDatum (b : ℕ) : Prop where
  scaleChain : ScaleAtLeast65536 b ∧ Small2 D.L b
  exists_scalar_of_commute : ∀ (β : ℂ → Vec2 D.n ℝ) z (ρ : ℝ), Set.MapsTo β (Metric.ball z ρ) D.X →
    AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (Metric.ball z ρ) → ∀ t ∈ Metric.ball z ρ, H.Eqv D ((ρ / (ρ - ‖t - z‖)) ^ b) (β z) (β t)
  exists_supported_translate_relation : ∀ y ∈ D.X, ∀ y₁ ∈ D.X, ∀ e, supportFiltration D y₁ (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e) ≤ b * supportFiltration D y (D.pm y *ᵥ e)
structure hgLe2 (K : scaleFactor5.LocalAlgebraicChart D) (b : ℕ) : Prop where
  sz : ‖D.y₀‖ ≤ b ∧ ∀ i p, ‖K.A p i‖ ≤ b ∧ ‖K.B i p‖ ≤ b
  shiftedVertexProduct : ∀ y ∈ D.X, ‖K.cd y‖ ≤ b ∧ ∀ v ∈ Metric.closedBall (K.cd y) (scale2 b ‖y‖)⁻¹, v ∈ K.Ω ∧ ‖K.pt v - y‖ ≤ 1
  mid : ∃ e Ψ : SquareMatrix D.n ℂ, e * e = e ∧ (∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) ∧ e * D.complexAdjoint D.y₀ = 0 ∧
    Ψ * ((killingMatrix2 D.L ℂ)⁻¹ * (Matrix.of fun i j => (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ * ad D.L ℂ (Pi.single j 1)).trace) +
      e - (2 : ℂ)⁻¹ • (D.pm D.y₀ + D.bracket2 D.y₀)) = 1 ∧ ∀ i j, ‖e i j‖ ≤ b ∧ ‖Ψ i j‖ ≤ b
def TriBits {q : ℕ} (S₀ : weights5 q) (S₁ : scaleFactor7 q D.n) (y : Vec2 D.n ℝ) (G : scaleFactor7 D.n q) : Prop := S₁ * D.bracket2 D.y₀ = S₁ ∧
  (∀ v, D.bracket2 y *ᵥ v = v ↔ ∃ u, (G * S₁) *ᵥ u = v) ∧ ∀ v, D.pm y *ᵥ v = 0 ↔ ∃ u, (G * S₀) *ᵥ u = v
structure IsBoundedArithmeticChart (M : ℕ) {κ : Type} (θ : Vec2 D.n ℝ → κ → ℂ) {s : ℕ} (ζ : V s) (b : ℕ) {r : ℕ} (O : Set (Vec2 D.n ℝ))
    (ψ : Vec2 D.n ℝ → V r) : Prop where
  op : r ≤ b ∧ ∀ y ∈ O, y ∈ D.X ∧ O ∈ 𝓝[D.X] y ∧ ∀ i, scaleFactor5.isChartAnalyticAt D (ψ · i) y
  inv : ∀ γ ∈ D.level2 M, ∀ y ∈ O, act2 γ y ∈ O ∧ ψ (act2 γ y) = ψ y
  exceptionRateNNReal : ∃ ι : κ → Fin r, ∀ y ∈ O, ∃ c : ℂ, c ≠ 0 ∧ ∀ i, θ y i = c * ψ y (ι i)
  im : ∀ y ∈ O, ∀ p, (∀ Q, isDefinable ζ b Q → (eval (ψ y) Q = 0 ↔ eval p Q = 0)) → p ∈ ψ '' O
  controlled_approx_of_same_point : ∀ y ∈ O, ∃ γ ∈ D.level2 M, ‖act2 γ y‖ ≤ scale2 b ‖ψ y‖
structure Frame2 (M b : ℕ) {r q : ℕ} (O : Set (Vec2 D.n ℝ)) (ψ : Vec2 D.n ℝ → V r) (G : Vec2 D.n ℝ → scaleFactor7 D.n q) (G' : Vec2 D.n ℝ → scaleFactor7 q D.n)
    (S₀ : weights5 q) (S₁ : scaleFactor7 q D.n) : Prop where
  holomorphic : q ≤ b ∧ ∀ y ∈ O, ∀ i k, scaleFactor5.isChartAnalyticAt D (G · i k) y ∧ scaleFactor5.isChartAnalyticAt D (G' · k i) y
  inv : ∀ γ ∈ D.level2 M, (EntrywiseAnalyticAt.domainActionMatrix D γ - 1) ^ 3 = 0 → ∀ y ∈ O, G (act2 γ y) = EntrywiseAnalyticAt.domainActionMatrix D γ * G y ∧ G' (act2 γ y) * EntrywiseAnalyticAt.domainActionMatrix D γ = G' y
  fl : ∀ y ∈ O, G y * G' y = 1 ∧ TriBits D S₀ S₁ y (G y)
  shiftDerivation : ∃ Ω : Fin r → SquareMatrix q (MvPolynomial (Fin r) ℂ), (∀ l i k, (Ω l i k).totalDegree ≤ b) ∧ ∀ β : ℂ → Vec2 D.n ℝ,
    (∀ᶠ u in 𝓝 0, β u ∈ O) → AnalyticAt ℂ (fun u => D.co D.y₀ (β u)) 0 → ∀ i k, deriv (fun u => G (β u) i k) 0 =
      (G (β 0) * ∑ l, deriv (fun u => ψ (β u) l) 0 • (Ω l).map (eval (ψ (β 0))) : scaleFactor7 D.n q) i k
  hgZero2 : ∃ Γ : SquareMatrix q (MvPolynomial (Fin r) ℂ), (∀ i k, (Γ i k).totalDegree ≤ b) ∧
    ∀ y ∈ O, (G y)ᵀ * killingMatrix2 D.L ℂ * G y = Γ.map (eval (ψ y))
  inducedMap : ∀ y ∈ O, ∀ i k, ‖G y i k‖ ≤ scale2 b (‖y‖ + ‖ψ y‖) ∧ ‖G' y k i‖ ≤ scale2 b (‖y‖ + ‖ψ y‖)
def HasBoundedFrameCover (M : ℕ) {κ : Type} (θ : Vec2 D.n ℝ → κ → ℂ) {s : ℕ} (ζ : V s) (b : ℕ) : Prop := ∃ 𝒪 : Finset (Set (Vec2 D.n ℝ)), 𝒪.card ≤ b ∧
  (∀ y ∈ D.X, ∃ O ∈ 𝒪, y ∈ O) ∧ ∀ O ∈ 𝒪, ∃ (r q : ℕ) (ψ : Vec2 D.n ℝ → V r) (G : _ → scaleFactor7 D.n q), ∃ G' S₀ S₁,
    IsBoundedArithmeticChart D M θ ζ b O ψ ∧ Frame2 D M b O ψ G G' S₀ S₁
variable {D} {a : ℕ}
def PeriodicAnalyticData (M : ℕ) (y : V a → Vec2 D.n ℝ) (T : Fin a → IntGL D.n) : Prop := 3 ∣ M ∧ Set.MapsTo y (shiftedUpperHalfSpace 1 a) D.X ∧
  AnalyticOnNhd ℂ (fun z => D.co D.y₀ (y z)) (shiftedUpperHalfSpace 1 a) ∧
    ∀ j, T j ∈ D.level2 M ∧ (∀ l, Commute (T j) (T l)) ∧ ∀ z ∈ shiftedUpperHalfSpace 1 a, y (z + Pi.single j 1) = act2 (T j) (y z)
def coordVal (N : Fin a → Vec2 D.n ℚ) (z : V a) : Vec2 D.n ℂ := ∑ j, z j • permutationTags (countable_algebraicClosure_rat (N j))
def BoundedNilpotentFamily (R : ℕ) (N : Fin a → Vec2 D.n ℚ) : Prop := a ≤ R ∧ ReducedFourVertexData R (Matrix.of N) ∧
  ∀ i j k, ad D.L ℚ (N i) *ᵥ N j = 0 ∧ ad D.L ℚ (N i) * ad D.L ℚ (N j) * ad D.L ℚ (N k) = 0
def SlotIndex (e : Vec2 D.n ℝ) : Prop := ∀ w : ℂ, 0 ≤ w.im → ∀ x ∈ D.X, ∃ y, D.IsAdjointDomainShift (w • permutationTags e) x y
def IsSplitGadget {K : Type} [Field K] (e h f : Vec2 D.n K) : Prop := ad D.L K e ^ 3 = 0 ∧ ad D.L K e *ᵥ f = h ∧
  ad D.L K h *ᵥ e = (2 : K) • e ∧ ad D.L K h *ᵥ f = -((2 : K) • f)
def HasAdjointWeight (h : Vec2 D.n ℝ) (l : ℤ) (w : Vec2 D.n ℝ) : Prop := ad D.L ℝ h *ᵥ w = (l : ℝ) • w
def HasBoundedKillingFormReduction (R : ℕ) (y : Vec2 D.n ℝ) : Prop := y ∈ D.X ∧ ∃ P : SquareMatrix D.n ℤ, P.det ≠ 0 ∧ (∀ i j, |P i j| ≤ R) ∧
  ∃ χ, Siegel2.LaurentPoly (1 / R) ((Siegel2.intMatrixToReal2 P)ᵀ * D.twistedKillingForm y * Siegel2.intMatrixToReal2 P) χ
end

def AnalyticLiftStatement : Prop := ForAllThetaBases fun D M _ _ θ => ∀ s (ζ : V s) b r O (ψ : _ → V r) a (g : V a → V r), IsBoundedArithmeticChart D M θ ζ b O ψ →
  AnalyticOnNhd ℂ g (isChartPlace 1000 a) → Set.MapsTo g (isChartPlace 1000 a) (ψ '' O) → ∀ y₁ ∈ O, ψ y₁ = g 1 →
    ∃ y T, PeriodicAnalyticData M y T ∧ y 0 = y₁ ∧ ∀ z ∈ shiftedUpperHalfSpace 1 a, y z ∈ O ∧ ψ (y z) = g (hIdem4 z)
def HyperbolicityFromHeightBounds : Prop := ∀ (D : Datum2) M R a (y : V a → Vec2 D.n ℝ) T, ActionDatum D R → a ≤ R → PeriodicAnalyticData M y T → ‖y 0‖ ≤ R → ∃ N, BoundedNilpotentFamily (A 1 R) N ∧
  (∀ j, EntrywiseAnalyticAt.domainActionMatrix D (T j) = D.e2 (permutationTags (countable_algebraicClosure_rat (N j))) ∧ CellAssignment (A 1 R) (T j)) ∧ ∀ z ∈ shiftedUpperHalfSpace (3 / 4) a, ‖y z‖ ≤ A 1 R * (1 + ‖z‖) ^ A 1 R
def GlobalPositivityFromOnePoint : Prop := ∀ (D : Datum2) e, ad D.L ℝ e ^ 3 = 0 → ∀ x ∈ D.X, (∀ w : ℂ, 0 ≤ w.im → ∃ y, D.IsAdjointDomainShift (w • permutationTags e) x y) → SlotIndex e
def PositiveMonodromyDecomposition : Prop := ∀ (D : Datum2) M R R' a q (y : V a → Vec2 D.n ℝ) T N (G : _ → scaleFactor7 D.n q) G' S₀ S₁, ActionDatum D R → PeriodicAnalyticData M y T → ‖y 0‖ ≤ R → BoundedNilpotentFamily R N →
  (∀ j, EntrywiseAnalyticAt.domainActionMatrix D (T j) = D.e2 (permutationTags (countable_algebraicClosure_rat (N j)))) → AsympMonotone R' G G' (fun j => EntrywiseAnalyticAt.domainActionMatrix D (T j)) →
  (∀ z ∈ shiftedUpperHalfSpace (3 / 4) a, TriBits D S₀ S₁ (y z) (G z)) → (∀ j, SlotIndex (countable_algebraicClosure_rat (N j))) ∧ ∀ z : V a,
    (∀ j, |(z j).re| ≤ 1 ∧ 0 ≤ (z j).im) → ∃ x ∈ D.X, ‖x‖ ≤ A 1 R ∧ D.IsAdjointDomainShift (coordVal N fun j => I * (z j).im) x (y z)
def AdjointPairs : Prop := ∀ (D : Datum2) R e, ActionDatum D R → ad D.L ℝ e ^ 3 = 0 → SlotIndex e → ∀ t : ℝ, 0 ≤ t → ∀ x ∈ D.X, ∀ y, D.IsAdjointDomainShift ((I * t) • permutationTags e) x y →
  (∀ v, supportFiltration D y (D.pm y *ᵥ D.e2 ((I * t) • permutationTags e) *ᵥ v) ≤ R * supportFiltration D x v) ∧ t ^ 2 * supportFiltration D y (permutationTags e) ≤ A 1 R
def WeightedSlTwoNormEstimate : Prop := ∀ (D : Datum2) (R : ℕ) (e h f y : Vec2 D.n ℝ) (t : ℝ), ScaleAtLeast65536 R → Small2 D.L R → y ∈ periodPoints2 D.L → IsSplitGadget e h f →
  ‖e‖ ≤ R → ‖h‖ ≤ R → ‖f‖ ≤ R → 0 ≤ t → (∀ v, supportFiltration D y (D.pm y *ᵥ D.e2 ((I * t) • permutationTags e) *ᵥ v) ≤ R * ‖v‖ ^ 2) →
    ∀ l w, HasAdjointWeight h l w → supportFiltration D y (permutationTags w) * (1 + t) ^ l ≤ slotDegree 4 R * ‖w‖ ^ 2
def FinitenessEstimates : Prop := ∀ (D : Datum2) (e h f : Vec2 D.n ℝ), IsSplitGadget e h f → SlotIndex e → ∀ x ∈ D.X, ∃ w₁ w₂, HasAdjointWeight h 1 w₁ ∧ HasAdjointWeight h 2 w₂ ∧
  ∀ u y, HasAdjointWeight h 2 u → D.IsAdjointDomainShift (I • permutationTags u) x y → PureShimura2.N.exceptionRateNNReal D y *ᵥ (h + w₁ + w₂) = -(h + w₁ + w₂)
def CompatibleSlTwoTriples : Prop := ∀ (D : Datum2) R a (N : Fin a → Vec2 D.n ℚ), ScaleAtLeast65536 R → Small2 D.L R → BoundedNilpotentFamily R N → (∀ j, SlotIndex (countable_algebraicClosure_rat (N j))) →
  ∃ (h f : Fin a → Vec2 D.n ℚ) (P : SquareMatrix D.n ℤ) (l : Fin a → Fin D.n → ℤ), ReducedFourVertexData (A 1 R) (Matrix.of h) ∧ ReducedFourVertexData (A 1 R) (Matrix.of f) ∧
    P.det ≠ 0 ∧ (∀ i j, |P i j| ≤ A 1 R) ∧ ∀ k, IsSplitGadget (∑ j ∈ Finset.Iic k, N j) (h k) (f k) ∧
      (∀ j ≤ k, HasAdjointWeight (countable_algebraicClosure_rat (h k)) 2 (countable_algebraicClosure_rat (N j))) ∧ (∀ j, HasAdjointWeight (countable_algebraicClosure_rat (h k)) 0 (countable_algebraicClosure_rat (h j))) ∧
        ∀ i, HasAdjointWeight (countable_algebraicClosure_rat (h k)) (l k i) (countable_algebraicClosure_rat (matrixCentralizer (Pᵀ i))) ∧ ∀ j, 0 < l k i → 0 ≤ l j i
def AdaptedValuationEstimates : Prop := ∀ (D : Datum2) R a (N : Fin a → Vec2 D.n ℚ), ActionDatum D R → BoundedNilpotentFamily R N → (∀ j, SlotIndex (countable_algebraicClosure_rat (N j))) → ∀ t : Fin a → ℝ,
  (∀ j, 0 ≤ t j) → ∀ x ∈ D.X, ‖x‖ ≤ R → ∀ y, D.IsAdjointDomainShift (coordVal N fun j => I * t j) x y → HasBoundedKillingFormReduction (A 3 R) y
def IntegralBasisChangeBound : Prop := ∀ n R (Q : SquareMatrix n ℝ) (U : SquareMatrix n ℤ) χ χ', ScaleAtLeast65536 R → n ≤ R → U.det ≠ 0 → |U.det| ≤ R → Siegel2.LaurentPoly (1 / R) Q χ →
  Siegel2.LaurentPoly (1 / R) ((Siegel2.intMatrixToReal2 U)ᵀ * Q * Siegel2.intMatrixToReal2 U) χ' → ∀ i j, |U i j| ≤ A 1 R
def CountingBoundTransfer : Prop := ForAllThetaBases fun D M _ _ θ => ∀ R 𝔉 c P, ScaleAtLeast65536 R → D.n ≤ R → CellAssignment R P →
  (∀ y ∈ D.X, ∃ γ ∈ D.level2 M, 𝔉 (act2 γ y) ∧ HasBoundedKillingFormReduction R (act2 γ y)) → PureShimuraBounds2.F.countingYieldsCurve D θ 𝔉 c → PureShimuraBounds2.F.countingYieldsCurve D θ (D.IntegralChangeOfBasis P (1 / R)) fun δ e => A 3 R * c δ e
def CountingBoundOnLiftImage : Prop := ∀ (D : Datum2) (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) M b a m q (y : V a → Vec2 D.n ℝ) T (g : V a → V m) (ι : κ → Fin m)
  (G : V a → scaleFactor7 D.n q) S₀ S₁, ScaleAtLeast65536 b → D.n ≤ b → PeriodicAnalyticData M y T → AnalyticOnNhd ℂ g (BoundedWittIndex a) → (∀ i k, AnalyticOnNhd ℂ (G · i k) (BoundedWittIndex a)) →
  (∀ z ∈ BoundedWittIndex a, (∃ c : ℂ, c ≠ 0 ∧ ∀ i, θ (y z) i = c * g z (ι i)) ∧ TriBits D S₀ S₁ (y z) (G z) ∧ ∀ᶠ w in 𝓝[≠] z, y w ≠ y z) →
  HasBoundedGraphParametrization (fun z => Sum.elim (g z) fun p : Fin D.n × Fin q => G z p.1 p.2) b →
  PureShimuraBounds2.F.countingYieldsCurve D θ (· ∈ y '' BoundedWittIndex a) fun δ e => slotDegree (D.n ^ 2 + 40) (δ + e + b)
def uniformFromCore : Prop := ForAllThetaBases fun D M _ _ θ => ∀ s (ζ : V s) F b, AdmissibleGrowthFunction ζ F → ActionDatum D b → HasBoundedFrameCover D M θ ζ b →
  ∀ P, CellAssignment b P → PureShimuraBounds2.F.countingYieldsCurve D θ (D.IntegralChangeOfBasis P (1 / b)) (countingSlotDegree D.n (integerLogHeight (hxPolar F) b))
def AnalyticFrameCoordinates : Prop := ∀ (D : Datum2) (K : scaleFactor5.LocalAlgebraicChart D) M b k r (θ : Vec2 D.n ℝ → V r) (J : Fin (K.N + 1) → Fin r), ScaleAtLeast65536 b → Small2 D.L b → hgLe2 D K b →
  0 < k → k ≤ b → r ≤ b → (∀ i, D.IsAutomorphicForm M k (θ · i)) →
  (∀ j f, D.IsAutomorphicForm M (k * j) f → ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = eval (θ y) P) →
  (∀ y ∈ D.X, ‖θ y‖ ≤ scale2 b ‖y‖ ∧ 1 ≤ scale2 b ‖y‖ * ‖θ y‖) → let W := LinearGroup.chartJetDet K.toThetaCoordinateChange fun i x => θ x (J i)
  D.IsAutomorphicForm M (k * (K.N + 1) + 1) W ∧ ∃ (q : ℕ) (G : _ → scaleFactor7 D.n q), ∃ G' S₀ S₁, Frame2 D M (A 1 b) {y ∈ D.X | θ y (J 0) ≠ 0 ∧ W y ≠ 0}
    (fun y => (Fin.cons (θ y (J 0) ^ (k * (K.N + 1) + 1) / W y ^ k) fun i => θ y i / θ y (J 0) : V (r + 1))) G G' S₀ S₁
def DensePeriodSubspaceIsTop : Prop := ∀ (D : Datum2) M M' b r r' q O O' (ψ : _ → V r) (ψ' : _ → V r') (G : _ → scaleFactor7 D.n q) G' S₀ S₁
  (Q : Fin r → MvPolynomial (Fin r') ℂ), ScaleAtLeast65536 b → M ∣ M' → O' ⊆ O → Frame2 D M b O ψ G G' S₀ S₁ → (∀ l, (Q l).totalDegree ≤ b) →
  (∀ y ∈ O', y ∈ D.X ∧ (∀ i, scaleFactor5.isChartAnalyticAt D (ψ' · i) y) ∧ (∀ l, ψ y l = eval (ψ' y) (Q l)) ∧ ‖ψ y‖ ≤ scale2 b (‖y‖ + ‖ψ' y‖)) →
    ∀ b', A 1 b ≤ b' → Frame2 D M' b' O' ψ' G G' S₀ S₁
def EventualDomainAndChartBounds : Prop := ∀ D : Datum2, ∃ K, ∀ᶠ b in atTop, ActionDatum D b ∧ hgLe2 D K b
def EventualFrameCover : Prop := ForAllThetaBases fun D M _ _ θ => ∃ (s : ℕ) (ζ : V s), ∀ᶠ b in atTop, HasBoundedFrameCover D M θ ζ b
def FinitenessFromComparisonInputs : Prop := uniformFromCore → existsAdmissibleGrowth → EventualDomainAndChartBounds → EventualFrameCover → PureShimura2.AdaptedPolynomialBasis → PureShimura2.QuadraticProjectionBound → eventualGaussianFiltration
def EffectiveDomainAndChartBounds (F : ℕ → ℕ) : Prop := ∀ D R b, isBoundedDatum D R → F R ≤ b → ActionDatum D b ∧ ∃ K : scaleFactor5.LocalAlgebraicChart D, hasBoundedCoords ℂ b K.B ∧ hgLe2 D K b
def EffectiveGeneratorFrameCover (F : ℕ → ℕ) : Prop := forAllGenerators fun D C M R => ∃ ζ : ℂ, flagWeightsSatisfy (F R) ζ ∧ ∀ b, F R ≤ b → HasBoundedFrameCover D M (C.θ M) ![ζ] b

end PureShimuraBounds2.HeightSizeComparisons
