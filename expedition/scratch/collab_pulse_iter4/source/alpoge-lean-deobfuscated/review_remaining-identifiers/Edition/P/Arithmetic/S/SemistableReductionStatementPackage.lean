/- Reading edition
Defines quantifier wrappers over algebraically closed characteristic-zero curves,
valuations containing ℚ and transcendental functions, and states the Prop-valued inputs
for semistable reduction, local rings, integral closures and base-change charts.
-/

import P.Arithmetic.V.ValuationComponentsAndMarkedCurveCharts

noncomputable section
namespace ArithmeticCore.Pipeline
open coordinateData.V IsLocalRing Polynomial IntermediateField Module TensorProduct
open scoped Classical Polynomial.Bivariate

def ForallCurveFields (P : ∀ (K L : Type) [Field K] [Field L] [Algebra K L], Prop) : Prop :=
  ∀ (K L : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [hasGraphSizeBound K L], P K L

def ForallRationalValuation (P : ∀ {K : Type} (L : Type) [Field K] [Field L] [Algebra K L], ValuationSubring K → Prop) : Prop :=
  ForallCurveFields fun K L _ _ _ => ∀ W : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ W) → P L W

def ForallTranscendental (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L], ValuationSubring K → L → Prop) : Prop :=
  ForallRationalValuation fun {K} L _ _ _ W => ∀ f : L, Transcendental K f → P W f

def ForallNodalReduction (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {m : ℕ}
    {Q : Fin m → Place2 K L}, MarkedReductionData W f Q → Prop) : Prop :=
  ForallRationalValuation fun {K} L _ _ _ W => ∀ (f : L) (m : ℕ) (Q : Fin m → Place2 K L) (ν : MarkedReductionData W f Q), P ν

def ResidueAndCompositeValuationProperties : Prop := ForallRationalValuation fun {K} L _ _ _ W => IsAlgClosed (ResidueField W) ∧ CharZero (ResidueField W) ∧
  (∀ V : ResidualTranscendentalValuation L W, hasGraphSizeBound (ResidueField W) V.residueField4 ∧ (∀ x, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a)) ∧
    (∀ x, HasTranscendentalResidue K V.V x ↔ Transcendental (ResidueField W) (V.reduce2 x)) ∧ ∀ x, HasTranscendentalResidue K V.V x → Transcendental K x ∧
      ∀ p : K[X], aeval x p ∈ V.V ↔ ∀ n, p.coeff n ∈ W) ∧
  (∀ b : GoodReductionData L W, LiesOver3 W b.ring ∧ ∀ x, ¬ HasTranscendentalResidue K b.ring x ∧ (x ∈ b.ring ↔ x ∈ b.1.V ∧ b.2.1 (b.1.reduce2 x) ≤ 1) ∧
    (b.ring.valuation x < 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.reduce2 x) < 1)) ∧
  ∀ Q : Place2 K L, LiesOver3 W (compositeValuationSubring W Q) ∧ ∀ x, ¬ HasTranscendentalResidue K (compositeValuationSubring W Q) x ∧ (x ∈ compositeValuationSubring W Q ↔ Q.1 x ≤ 1 ∧ Q.ev x ∈ W) ∧
    ((compositeValuationSubring W Q).valuation x < 1 ↔ Q.1 x ≤ 1 ∧ W.valuation (Q.ev x) < 1)

def IntegralClosureProperties : Prop := ForallTranscendental fun {K L} _ _ _ W f => (residualTranscendenceLocus W f).Finite ∧ (residualTranscendenceLocus W f).Nonempty ∧ residualTranscendenceLocus W f⁻¹ = residualTranscendenceLocus W f ∧
  (∀ x, x ∈ hScaleBound10 (⊤ : Subring K) f ↔ ∀ Q : Place2 K L, Q.1 f ≤ 1 → Q.1 x ≤ 1) ∧
  (∀ x, x ∈ hScaleBound10 W.toSubring f ↔ x ∈ hScaleBound10 (⊤ : Subring K) f ∧ ∀ V ∈ residualTranscendenceLocus W f, x ∈ V.V) ∧
  (∀ x ∈ hScaleBound10 W.toSubring f, ∃ p, HasPolynomialTrace f x p ∧ ∀ n, p.coeff n ∈ W) ∧
  (∀ x, (∀ V ∈ residualTranscendenceLocus W f, x ∈ V.V) → ∃ p : K[X], (∀ V ∈ residualTranscendenceLocus W f, V.V.valuation (aeval f p) = 1) ∧
    aeval f p * x ∈ hScaleBound10 W.toSubring f) ∧
  (∀ V ∈ residualTranscendenceLocus W f, ∀ x ∈ V.V, ∃ s ∈ hScaleBound10 W.toSubring f, V.V.valuation s = 1 ∧ s * x ∈ hScaleBound10 W.toSubring f) ∧
  ∀ y : ∀ V : ResidualTranscendentalValuation L W, V.residueField4, ∃ x, ∀ V ∈ residualTranscendenceLocus W f, x ∈ V.V ∧ V.reduce2 x = y V

def Frame : Prop := ForallTranscendental fun {K L} _ _ _ W f =>
  ∑ᶠ V ∈ residualTranscendenceLocus W f, finrank (ResidueField W)⟮V.reduce2 f⟯ V.residueField4 = finrank K⟮f⟯ L ∧
  (∀ y ∈ hScaleBound10 W.toSubring f, (∀ β ∈ hScaleBound10 W.toSubring f, ∀ p n, HasPolynomialTrace f (y * β) p → W.valuation (p.coeff n) < 1) →
    ∀ V ∈ residualTranscendenceLocus W f, V.V.valuation y < 1) ∧
  ∃ (β : Basis (Fin (finrank K⟮f⟯ L)) K⟮f⟯ L) (p : Matrix _ _ K[X]) (i : ℕ), (∀ a, β a ∈ hScaleBound10 W.toSubring f) ∧
    (∀ a a', HasPolynomialTrace f (β a * β a') (p a a')) ∧ IsSubringUnit W.toSubring (p.det.coeff i) ∧
      ∀ x, (∀ V ∈ residualTranscendenceLocus W f, x ∈ V.V) → ∀ a, ∀ V ∈ residualTranscendenceLocus W f, (β.repr x a : L) ∈ V.V

def AdaptedResidueBasisExistence : Prop := ForallTranscendental fun {K L} _ _ _ W f => ∀ E : Submodule K L, FiniteDimensional K E →
  ∃ e : Fin (finrank K E) → L, LinearIndependent K e ∧ Submodule.span K (Set.range e) = E ∧
    LinearIndependent (ResidueField W) (fun i (V : residualTranscendenceLocus W f) => V.1.reduce2 (e i)) ∧
      ∀ x, InSubringSpan W.toSubring e x ↔ x ∈ E ∧ ∀ V ∈ residualTranscendenceLocus W f, x ∈ V.V

def NormalizedDerivationReduction : Prop := ForallRationalValuation fun {K} L _ _ _ W => ∀ d : Derivation K L L, d ≠ 0 → ∀ (V : ResidualTranscendentalValuation L W) x, HasTranscendentalResidue K V.V x →
  d x ≠ 0 ∧ (∀ v, d v / v / d x ∈ V.V) ∧ ∃ δ : Derivation (ResidueField W) V.residueField4 V.residueField4, δ (V.reduce2 x) = 1 ∧
    ∀ y ∈ V.V, d y / d x ∈ V.V ∧ V.reduce2 (d y / d x) = δ (V.reduce2 y)

def LocalRingStructure : Prop := ForallTranscendental fun {K L} _ _ _ W f => ∀ U : ValuationSubring L, LiesOver3 W U →
  (∀ φ ∈ ({f, f⁻¹} : Set L), φ ∈ U → ∀ x, x ∈ localizedCoordinateSubring W f U ↔ ∃ s ∈ hScaleBound10 W.toSubring φ, U.valuation s = 1 ∧
    s * x ∈ hScaleBound10 W.toSubring φ) ∧ localizedCoordinateSubring W f⁻¹ U = localizedCoordinateSubring W f U ∧ localizedCoordinateSubring W f U ≤ U.toSubring ∧
  (∀ x ∈ localizedCoordinateSubring W f U, U.valuation x = 1 → x⁻¹ ∈ localizedCoordinateSubring W f U) ∧ (∀ x, IsIntegral (localizedCoordinateSubring W f U) x → x ∈ localizedCoordinateSubring W f U) ∧
  (HasTranscendentalResidue K U f → localizedCoordinateSubring W f U = U.toSubring) ∧
  (¬ HasTranscendentalResidue K U f → ∀ x ∈ localizedCoordinateSubring W f U, ∃ a ∈ W, U.valuation (x - algebraMap K L a) < 1) ∧
  (∀ U', LiesOver3 W U' → (localizedCoordinateSubring W f U = localizedCoordinateSubring W f U' ↔ ∀ x ∈ localizedCoordinateSubring W f U, x ∈ U' ∧ (U.valuation x < 1 → U'.valuation x < 1))) ∧
  ∀ f', Transcendental K f' → f' ∈ localizedCoordinateSubring W f U ∨ f'⁻¹ ∈ localizedCoordinateSubring W f U → localizedCoordinateSubring W f' U ≤ localizedCoordinateSubring W f U ∧
    ∀ U', LiesOver3 W U' → localizedCoordinateSubring W f U = localizedCoordinateSubring W f U' → localizedCoordinateSubring W f' U = localizedCoordinateSubring W f' U'

def LocalRingRealization : Prop := ForallTranscendental fun {K L} _ _ _ W f => ∀ U : ValuationSubring L, LiesOver3 W U → ¬ HasTranscendentalResidue K U f →
  (∃ b : GoodReductionData L W, b.1 ∈ residualTranscendenceLocus W f ∧ b.localizedCoordinateSubring f = localizedCoordinateSubring W f U) ∧ (∃ Q, localizedCoordinateSubring W f (compositeValuationSubring W Q) = localizedCoordinateSubring W f U) ∧
  (∀ V ∈ residualTranscendenceLocus W f, localizedCoordinateSubring W f U ≤ V.V.toSubring → ∃ P, GoodReductionData.localizedCoordinateSubring ⟨V, P⟩ f = localizedCoordinateSubring W f U) ∧
    ∀ Q : Place2 K L, (∀ x ∈ localizedCoordinateSubring W f U, Q.1 x ≤ 1) → localizedCoordinateSubring W f (compositeValuationSubring W Q) = localizedCoordinateSubring W f U

def LocalRingIntersection : Prop := ForallTranscendental fun {K L} _ _ _ W f => ∀ U : ValuationSubring L, LiesOver3 W U → ¬ HasTranscendentalResidue K U f → ∀ x,
  (∀ b : GoodReductionData L W, b.1 ∈ residualTranscendenceLocus W f → b.localizedCoordinateSubring f = localizedCoordinateSubring W f U → x ∈ b.1.V) →
  (∀ Q : Place2 K L, localizedCoordinateSubring W f (compositeValuationSubring W Q) = localizedCoordinateSubring W f U → Q.1 x ≤ 1) → x ∈ localizedCoordinateSubring W f U

def ReductionLocusConnected : Prop := ForallTranscendental fun {_ L} _ _ _ W f => ∀ S ⊆ residualTranscendenceLocus W f, S.Nonempty →
  (∀ b b' : GoodReductionData L W, b.1 ∈ S → b'.1 ∈ residualTranscendenceLocus W f → b.localizedCoordinateSubring f = b'.localizedCoordinateSubring f → b'.1 ∈ S) → S = residualTranscendenceLocus W f

def LargeDegreeDimensionAndApproximation : Prop := ForallCurveFields fun K L _ _ _ => (∀ D : Divisor3 K L, 2 * (genus2 K L : ℤ) - 1 ≤ D.degree →
  (divisorSpaceDimension D : ℤ) + genus2 K L = D.degree + 1) ∧ ∀ D E : Divisor3 K L, E ≤ D → 2 * (genus2 K L : ℤ) - 1 ≤ E.degree →
    ∀ α ∈ boundedAdeleSpace D, ∃ x ∈ riemannRochSpace D, (α - fun _ => x) ∈ boundedAdeleSpace E

def DivisorSpecializationProperties : Prop := ForallTranscendental fun {K _} _ _ _ W f => (∀ (c : Preliminaries5 W f), (∀ U, LiesOver3 W U → ¬ HasTranscendentalResidue K U f →
    c.t (localizedCoordinateSubring W f U) ≠ 0) ∧ ∀ x ∈ riemannRochSpace c.D, (∀ V ∈ residualTranscendenceLocus W f, x ∈ V.V) →
  (∀ U, LiesOver3 W U → ¬ HasTranscendentalResidue K U f → x / c.t (localizedCoordinateSubring W f U) ∈ localizedCoordinateSubring W f U) ∧ c.IsCompatibleSection fun V => V.reduce2 x) ∧
  (∃ c : Preliminaries5 W f, (∀ O, c.t O = if f ∈ O then 1 else f) ∧ c.D = (principalDivisorOfFunction K f)⁻ ∧
    ∀ V ∈ residualTranscendenceLocus W f, c.E V = (principalDivisorOfFunction (ResidueField W) (V.reduce2 f))⁻) ∧
  ∀ (c c' : Preliminaries5 W f) (n : ℤ), ∃ c'' : Preliminaries5 W f, (∀ O, c''.t O = c.t O * c'.t O ^ n) ∧ c''.D = c.D + n • c'.D ∧
    ∀ V, c''.E V = c.E V + n • c'.E V

def SpecializationDegreeInequality : Prop := ForallTranscendental fun {K L} _ _ _ W f => ∀ (c : Preliminaries5 W f) (N : Finset (GoodReductionData L W)),
  (∀ b ∈ N, b.1 ∈ residualTranscendenceLocus W f) → c.D.degree + ∑ᶠ V ∈ residualTranscendenceLocus W f, (V.g - 1) + N.card ≤
    ∑ᶠ V ∈ residualTranscendenceLocus W f, (c.E V).degree + ((genus2 K L : ℤ) - 1) + (N.image fun b => b.localizedCoordinateSubring f).card

def ReductionGenusAndBranchIdentities : Prop := ForallNodalReduction fun {K L} _ _ _ {W f _ Q} ν => 2 * (genus2 K L : ℤ) - 2 = ∑ᶠ V ∈ residualTranscendenceLocus W f, (2 * V.g - 2) +
  ν.N.card ∧ (∀ b b' : GoodReductionData L W, b.1 ∈ residualTranscendenceLocus W f → b'.1 ∈ residualTranscendenceLocus W f → b.localizedCoordinateSubring f = b'.localizedCoordinateSubring f → b ≠ b' → b ∈ ν.N ∧
    ∀ b'' : GoodReductionData L W, b''.1 ∈ residualTranscendenceLocus W f → b.localizedCoordinateSubring f = b''.localizedCoordinateSubring f → b'' = b ∨ b'' = b') ∧
  (∀ c : Preliminaries5 W f, c.D.degree = ∑ᶠ V ∈ residualTranscendenceLocus W f, (c.E V).degree) ∧
  ∃ ν' : MarkedReductionData W f⁻¹ Q, ν'.N = ν.N ∧ ν'.points9 = ν.points9

def Lift : Prop := ForallNodalReduction fun {_ L} _ _ _ {W f _ _} ν => ∀ (c : Preliminaries5 W f) (S : Set (ResidualTranscendentalValuation L W)),
  (∀ V ∈ S, V.g = 0 ∧ c.E V = 0) → (∀ b ∈ ν.N, ∀ b' ∈ ν.N, b.1 ∈ S → b'.1 ∈ S → b.localizedCoordinateSubring f = b'.localizedCoordinateSubring f → b = b') →
  (∀ V ∈ residualTranscendenceLocus W f, V ∉ S → 2 * V.g - 1 + ν.componentBranchCount V ≤ (c.E V).degree) →
    ∀ y, c.IsCompatibleSection y → ∃ x ∈ riemannRochSpace c.D, ∀ V ∈ residualTranscendenceLocus W f, x ∈ V.V ∧ V.reduce2 x = y V

def IsAdmissibleEmbedding : Prop := ForallTranscendental fun {_ L} _ _ _ W f => ∃ s : Finset L, ↑s ⊆ (hScaleBound10 W.toSubring f : Set L) ∧
  ∀ x ∈ hScaleBound10 W.toSubring f, x ∈ Submodule.span (gen W.toSubring {f}) (s : Set L)

def ResidueGluingAndSimpleZeroLifting : Prop := ForallNodalReduction fun {K L} _ _ _ {W f _ _} ν => (∀ y : ∀ V : ResidualTranscendentalValuation L W, V.residueField4,
  (∀ b : GoodReductionData L W, b.1 ∈ residualTranscendenceLocus W f → f ∈ b.ring → b.2.1 (y b.1) ≤ 1) → (∀ b ∈ ν.N, ∀ b' ∈ ν.N, f ∈ b.ring →
    b.localizedCoordinateSubring f = b'.localizedCoordinateSubring f → b.2.ev (y b.1) = b'.2.ev (y b'.1)) →
      ∃ x ∈ hScaleBound10 W.toSubring f, ∀ V ∈ residualTranscendenceLocus W f, V.reduce2 x = y V) ∧
  ∀ b : GoodReductionData L W, b.1 ∈ residualTranscendenceLocus W f → b ∉ ν.N → ∀ Q : Place2 K L, localizedCoordinateSubring W f (compositeValuationSubring W Q) = b.localizedCoordinateSubring f →
    (∃ c : Preliminaries5 W f, c.D = point2 Q ∧ c.E b.1 = point2 b.2 ∧ ∀ V ≠ b.1, c.E V = 0) ∧
    ∀ u ∈ b.localizedCoordinateSubring f, b.2.ord2 (b.1.reduce2 u) = 1 → Q.1 u < 1 → Q.ord2 u = 1 ∧
      ∀ Q' : Place2 K L, localizedCoordinateSubring W f (compositeValuationSubring W Q') = b.localizedCoordinateSubring f → Q'.1 u < 1 → Q' = Q

def FiniteUnionOfResidualLoci : Prop := ForallRationalValuation fun {K} L _ _ _ W => ∀ s : Finset L, s.Nonempty → (∀ x ∈ s, Transcendental K x) →
  ∃ f, Transcendental K f ∧ residualTranscendenceLocus W f = ⋃ x ∈ s, residualTranscendenceLocus W x ∧ ∀ U, LiesOver3 W U → ∀ x ∈ s, x ∈ localizedCoordinateSubring W f U ∨ x⁻¹ ∈ localizedCoordinateSubring W f U

def FiberCardinalityBoundWithEventualEquality : Prop := ForallCurveFields fun K L _ _ _ => ∀ x : L, Transcendental K x → ∃ T₀ : Finset K, ∀ (T : Finset K)
  (A : Finset (Place2 K L)), (∀ P, P ∈ A ↔ 1 < P.1 x ∨ P.ev x ∈ T) →
    (finrank K⟮x⟯ L : ℤ) * (T.card - 1) ≤ 2 * (genus2 K L : ℤ) - 2 + A.card ∧
      (T₀ ⊆ T → (finrank K⟮x⟯ L : ℤ) * (T.card - 1) = 2 * (genus2 K L : ℤ) - 2 + A.card)

def MarkedReductionExistence : Prop := ForallRationalValuation fun {K} L _ _ _ W => ∀ (m : ℕ) (Q : Fin m → Place2 K L), Function.Injective Q →
  ∃ f, Nonempty (MarkedReductionData W f Q)

def UnstableReductionContraction : Prop := ForallNodalReduction fun {K L} _ _ _ {W f m Q} ν => 2 < 2 * genus2 K L + m → ¬ ν.IsStable2 →
  ∃ f', Nonempty (MarkedReductionData W f' Q) ∧ (residualTranscendenceLocus W f').ncard < (residualTranscendenceLocus W f).ncard

def PrescribedPoleDegreeReduction : Prop := ForallNodalReduction fun {_ L} _ _ _ {W f _ Q} ν => ∀ c : Preliminaries5 W f,
  (∀ V ∈ residualTranscendenceLocus W f, 2 * V.g + 2 * ν.formally_smooth_special_fiber V + 2 ≤ (c.E V).degree) → ∃ (η f' : L) (ν' : MarkedReductionData W f' Q),
    principalDivisorOfFunction _ η + c.D = (principalDivisorOfFunction _ f')⁻ ∧ residualTranscendenceLocus W f' = residualTranscendenceLocus W f ∧ ν'.N = ν.N ∧ ν'.points9 = ν.points9 ∧ ν'.HasSimpleMarkedFibersAndDivisor ∧
      ∀ V ∈ residualTranscendenceLocus W f, V.V.valuation η = 1 ∧ (principalDivisorOfFunction (ResidueField W) (V.reduce2 f'))⁻.degree = (c.E V).degree

def GaussianRayAgreement.IsChartAtValuation {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} (c : GaussianRayAgreement K L m) (W : ValuationSubring K)
    (U : ValuationSubring L) : Prop := c.z ∈ hScaleBound10 W.toSubring c.φ ∧ hScaleBound10 W.toSubring c.φ ≤ c.ring W.toSubring ∧
  c.ring W.toSubring ≤ U.toSubring

def MonicGeneratingModelAtPlace : Prop := ForallNodalReduction fun {K L} _ _ _ {W f m _} ν => ∀ b : GoodReductionData L W, b.1 ∈ residualTranscendenceLocus W f → f ∈ b.ring →
  (∀ b' ∈ ν.N, b'.localizedCoordinateSubring f = b.localizedCoordinateSubring f → ∃ a ∈ W, b'.2.ord2 (b'.1.reduce2 (f - algebraMap K L a)) = 1) →
  ∃ c : GaussianRayAgreement K L m, c.φ = f ∧ c.IsChartAtValuation W b.ring ∧ c.G.Monic ∧ c.G.natDegree = finrank K⟮f⟯ L ∧ c.val c.G = 0 ∧
    K⟮f, c.z⟯ = ⊤ ∧ (∀ i j, (c.G.coeff i).coeff j ∈ W ∧ (c.h.coeff i).coeff j ∈ W) ∧ c.val c.h ≠ 0

def IsNormalizedDifferentialPower {K L : Type} [Field K] [Field L] [Algebra K L] (W : ValuationSubring K) (d : Derivation K L L) (k : ℕ)
    (D : Divisor3 K L) (φ η : L) : Prop := (∀ V ∈ residualTranscendenceLocus W φ, V.V.valuation (η / d φ ^ k) = 1) ∧
  ∀ P : Place2 K L, P.1 φ ≤ 1 → P.ord2 η = -(k • D) P

def DerivationDivisorSpecializationAndCharts : Prop := ForallNodalReduction fun {K L} _ _ _ {W f m Q} ν => ν.HasSimpleMarkedFibersAndDivisor → ∀ (d : Derivation K L L) C, d ≠ 0 → IsDerivationDivisor d C →
  (∃ ν' : MarkedReductionData W f⁻¹ Q, ν'.N = ν.N ∧ ν'.points9 = ν.points9 ∧ ν'.HasSimpleMarkedFibersAndDivisor) ∧ (∃ c : Preliminaries5 W f,
    c.D = C + ∑ j, point2 (Q j) + principalDivisorOfFunction K (d f) ∧ ∀ V ∈ residualTranscendenceLocus W f, (c.E V).degree = 2 * V.g - 2 + ν.formally_smooth_special_fiber V) ∧
  ∀ k η, IsNormalizedDifferentialPower W d k (C + ∑ j, point2 (Q j)) f η → ∀ U, LiesOver3 W U → ¬ HasTranscendentalResidue K U f → f ∈ U → ∃ c : GaussianRayAgreement K L m,
    c.φ = f ∧ c.IsChartAtValuation W U ∧ c.Good W.toSubring Q ∧ IsSubringUnit (c.ring W.toSubring) (η / c.chartRatio Q d ^ k)

def NormalizedDifferentialChartExistence : Prop := ForallNodalReduction fun {K L} _ _ _ {W f m Q} ν => ν.HasSimpleMarkedFibersAndDivisor → ∀ (d : Derivation K L L) C, d ≠ 0 → IsDerivationDivisor d C →
  ∀ k η, IsNormalizedDifferentialPower W d k (C + ∑ j, point2 (Q j)) f η → ∃ (c : GaussianRayAgreement K L m) (p : K[X]), c.φ = f ∧ p.Monic ∧
    c.h = Polynomial.C p ∧ c.IsChartAtValuation W ⊤ ∧ c.Good W.toSubring Q ∧ IsSubringUnit (c.ring W.toSubring) (η / c.chartRatio Q d ^ k)

def IntegralClosureGeneratedByBoundedPoles : Prop := ForallNodalReduction fun {K _} _ _ _ {W f _ _} ν =>
  (∀ V ∈ residualTranscendenceLocus W f, 2 * V.g - 1 + ν.componentBranchCount V ≤ (principalDivisorOfFunction (ResidueField W) (V.reduce2 f))⁻.degree) →
    hScaleBound10 W.toSubring f ≤ gen W.toSubring {x | x ∈ riemannRochSpace (2 • (principalDivisorOfFunction K f)⁻) ∧ ∀ V ∈ residualTranscendenceLocus W f, x ∈ V.V}

def MarkedChartFamilyExistence : Prop := ForallRationalValuation fun {K} L _ _ _ W => ∀ (m : ℕ) (Q : Fin m → Place2 K L) (d : Derivation K L L),
  Function.Injective Q → 2 < 2 * genus2 K L + m → d ≠ 0 → ∃ Δ : ChartFamily K L m, Δ.Good W.toSubring Q d 16

def PlaneModelStructure : Prop := ForallCurveFields fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → Place2 K L) (R : Subring K) (c : GaussianRayAgreement K L m),
  c.Good R Q → (∀ p, c.val p = 0 ↔ c.G ∣ p) ∧ c.val (derivative c.G) ≠ 0 ∧
    (∀ y, y ∈ gen R {c.φ, c.z} ↔ ∃ p : K[X][Y], p.degree < c.G.degree ∧ (∀ i j, (p.coeff i).coeff j ∈ R) ∧ c.val p = y) ∧
    (∀ y, y ∈ c.ring R ↔ ∃ n : ℕ, c.val c.h ^ n * y ∈ gen R {c.φ, c.z}) ∧ ∀ R', R ≤ R' →
      ∀ [Algebra R R'], (∀ a : R, (algebraMap R R' a : K) = a) → ∃ e : R' ⊗[R] c.ring R ≃+* c.ring R',
        ∀ a y, (e (a ⊗ₜ y) : L) = algebraMap K L a * y

def IsFinitelyDetermined {K : Type} [Field K] (P : Subring K → Prop) : Prop :=
  ∀ R, P R → ∃ s : Finset K, ↑s ⊆ (R : Set K) ∧ ∀ R' : Subring K, ↑s ⊆ (R' : Set K) → P R'

def GeneratedRingDescentAndBaseChange : Prop := ForallCurveFields fun K L _ _ _ => (∀ (s : Set L) y, IsFinitelyDetermined fun R : Subring K => y ∈ gen R s) ∧ ∀ (m : ℕ)
  (Q : Fin m → Place2 K L) d k (Δ : ChartFamily K L m), (IsFinitelyDetermined fun R => Δ.Good R Q d k) ∧ ∀ R R', Δ.Good R Q d k → R ≤ R' →
    ∀ [Algebra R R'], (∀ a : R, (algebraMap R R' a : K) = a) → ∀ s ∈ ({Set.range fun i => Δ.e i / Δ.u false,
      Set.range fun i => Δ.e i / Δ.u true, Set.range fun x : _ × _ => Δ.e x.1 / Δ.u x.2} : Set (Set L)),
        ∃ e : R' ⊗[R] gen R s ≃+* gen R' s, ∀ a y, (e (a ⊗ₜ y) : L) = algebraMap K L a * y

def IntegralClosureAndSpanCriterion : Prop := ForallRationalValuation fun {K} L _ _ _ W => ∀ (m : ℕ) (Q : Fin m → Place2 K L) d k (Δ : ChartFamily K L m), d ≠ 0 →
  Δ.Good W.toSubring Q d k → (∀ b, Δ.ring W.toSubring b = hScaleBound10 W.toSubring (Δ.φ b)) ∧ ∀ y, InSubringSpan W.toSubring Δ.e y ↔
    y ∈ Submodule.span K (Set.range Δ.e) ∧ ∀ (V : ResidualTranscendentalValuation L W) x, HasTranscendentalResidue K V.V x → y / d x ^ k ∈ V.V

def ValuationExtensionAndCompactness : Prop := ∀ (K : Type) [Field K], (∀ (R : Subring K) (Ω : Type) [Field Ω] [IsAlgClosed Ω] (ψ : R →+* Ω),
  ∃ (W : ValuationSubring K) (h : R ≤ W.toSubring) (ψ' : W →+* Ω), (∀ a : R, ψ' ⟨a, h a.2⟩ = ψ a) ∧
    ∀ a : W, ψ' a = 0 ↔ W.valuation (a : K) < 1) ∧ ∀ (A : Set K) (s : ValuationSubring K → Finset K),
  (∀ W : ValuationSubring K, A ⊆ W → ↑(s W) ⊆ (W : Set K)) → ∃ T : Finset (ValuationSubring K),
    (∀ W ∈ T, A ⊆ W) ∧ ∀ W' : ValuationSubring K, A ⊆ W' → ∃ W ∈ T, ↑(s W) ⊆ (W' : Set K)

def ConnectedGluedFibers : Prop := ForallCurveFields fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → Place2 K L) d k (Δ : ChartFamily K L m) (R : Subring K),
  d ≠ 0 → (∀ q : ℚ, (q : K) ∈ R) → Δ.Good R Q d k → ∀ (Ω : Type) [Field Ω] [Algebra R Ω]
    (h : ∀ b, Δ.ring R b ≤ gen R (Set.range fun x : _ × _ => Δ.e x.1 / Δ.u x.2)), Nontrivial (Ω ⊗[R] Δ.ring R false) ∧
    ∀ ε : ∀ b, Ω ⊗[R] Δ.ring R b, (∀ b, IsIdempotentElem (ε b)) →
      Algebra.TensorProduct.map (AlgHom.id R Ω) (genInclusion (h false)) (ε false) =
        Algebra.TensorProduct.map (AlgHom.id R Ω) (genInclusion (h true)) (ε true) → (∀ b, ε b = 0) ∨ ∀ b, ε b = 1

def RationalCoverRefinement : Prop := ∀ (K L ι : Type) [Field K] [CharZero K] [Field L] [Algebra K L] [Fintype ι] (s : ι → Finset K)
  (n : ι → ℕ) (e : ∀ i, Fin (n i) → L), (∀ i, LinearIndependent K (e i)) →
  (∀ W : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ W) → (∃ i, ↑(s i) ⊆ (W : Set K)) ∧ ∀ i i', ↑(s i) ⊆ (W : Set K) →
    ↑(s i') ⊆ (W : Set K) → ∀ a, InSubringSpan W.toSubring (e i) (e i' a)) → ∃ (N : ℕ) (ρ r : Fin N → K) (J : Finset (Fin N))
    (τ : Fin N → ι), (∀ i, ∃ j ∈ J, τ j = i) ∧ (∀ j ∈ J, ρ j ≠ 0 ∧ r j ≠ 0 ∧ ↑(s (τ j)) ⊆ (wittForm ρ j : Set K)) ∧
    (∀ W : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ W) → ∃ j ∈ J, wittForm ρ j ≤ W.toSubring) ∧ ∀ j ∈ J, ∀ j' ∈ J,
      r j' / r j ∈ wittForm ρ j ∧ ∀ a, InSubringSpan (wittForm ρ j) (e (τ j)) ((r j' / r j) • e (τ j') a)

def AtlasExtensionWithFiniteScalars : Prop := ForallCurveFields fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → Place2 K L) (d : Derivation K L L) (Δ : ChartFamily K L m)
  (s : Finset K), Function.Injective Q → 2 < 2 * genus2 K L + m → d ≠ 0 → Δ.Good ⊤ Q d 16 →
    ∃ A : FiniteChartCover Q d 16, ∃ j ∈ A.J, A.Δ j = Δ ∧ ↑s ⊆ (wittForm A.ρ j : Set K)

end ArithmeticCore.Pipeline
