/- Reading edition
Defines expansions, recursive systems, ultraproduct and height hypotheses about function
fields and assembles them into a nested chain of structures, each adding one named
hypothesis toward a final compatibility statement.
-/

import P.Curves.P.PairHeightBoundStatements
import P.Arithmetic.H.HeightComparisonHypothesisLadder

noncomputable section
namespace ArithmeticCore.Pipeline.CurveHeightHypotheses
open coordinateData.V IsLocalRing Module IntermediateField Filter Height NumberField Polynomial WithZero
open SmoothCurveData SmoothCurveData.WeightedCopyFamily SmoothCurveData.MainAssembly Localization5 MilnorWood2
open scoped Classical LaurentSeries

section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

def IsCompatibleExpansion (x : Place2 K L) (u : L) (J : L →ₐ[K] K⸨X⸩) : Prop := J u = HahnSeries.single 1 1 ∧ ∀ z, (J z).order = x.ord2 z

def IsQuadraticRecursion {A : Type} [CommRing A] [Algebra K A] {n : ℕ} (u : A) (c : Fin n → K) (q : Fin n → Fin n → Fin n → K)
    (w : Fin n → A) : Prop := ∀ i, w i = algebraMap K A (c i) + u * ∑ a, ∑ a', q i a a' • (w a * w a')

variable (K L) in
structure QuadraticRecursion : Type where
  n : ℕ
  u : L
  w : Fin n → L
  q : Fin n → Fin n → Fin n → K
  z : ℕ → L

structure QuadraticRecursion.Good (Δ : QuadraticRecursion K L) (g : ℕ) (x : Place2 K L) : Prop where
  ord : x.ord2 Δ.u = 1
  reg : ∀ i, x.1 (Δ.w i) ≤ 1
  sys : IsQuadraticRecursion Δ.u (fun i => x.ev (Δ.w i)) Δ.q Δ.w
  pole : ∀ k ∈ Set.Icc (2 * g) (4 * g + 1), Δ.z k ∈ riemannRochSpace (k • point2 x) ∧ Δ.z k * Δ.u ^ k ∈ Set.range Δ.w ∧
    x.ev (Δ.z k * Δ.u ^ k) = 1

def QuadraticRecursion.SupportedIn (Δ : QuadraticRecursion K L) (g : ℕ) (x : Place2 K L) (y : Fin m → Place2 K L) (b : Set K) : Prop :=
  (∀ i, x.ev (Δ.w i) ∈ b) ∧ (∀ i a a', Δ.q i a a' ∈ b) ∧ ∀ k ∈ Set.Icc (2 * g) (4 * g + 1), ∀ j, (y j).ev (Δ.z k) ∈ b

def IsDistinctPoints (x : Place2 K L) (y : Fin m → Place2 K L) : Prop := x ∉ Set.range y ∧ Function.Injective y

def hasScaledPoleExpansions (g : ℕ) (x : Place2 K L) (y : Fin m → Place2 K L) (t : L) (z : ℕ → L) (b : Set K) : Prop := ∀ J, IsCompatibleExpansion x t J →
  ∀ k ∈ Set.Icc (2 * g) (4 * g), z k ∈ riemannRochSpace (k • point2 x) ∧ (J (z k)).coeff (-k) = 1 ∧ (∀ n, (J (z k)).coeff n ∈ b) ∧
    ∀ j, (y j).ev (z k) ∈ b

section
variable {Φ : WeilFamily2} {d : Derivation K L L} (S : DifferentialWeilData Φ d)

def IsRatioIntegral (U : Set L) (κ : L) : Prop := ∃ i, S.A i ≠ 0 ∧ ∀ j, κ ^ Φ.k * S.B j / S.A i ∈ U

def IsRatioIntegralEverywhere (y : Fin m → Place2 K L) : Prop := (∀ (P : Place2 K L) v, P.1 v ≤ 1 → IsRatioIntegral S {z | P.1 z ≤ 1} (d v)) ∧
  ∀ j v, IsRatioIntegral S {z | (y j).1 z ≤ 1} (d v / v)

def ScaledPowerBound (x : Place2 K L) (u : L) (b : Set K) : Prop := IsRatioIntegral S {z | x.1 z ≤ 1 ∧ x.ev z ∈ b} (d u)

end

section
variable {W : ValuationSubring K} {f : L} {Q : Fin m → Place2 K L} (ν : MarkedReductionData W f Q) (i : Fin m)

abbrev markedSubring : Subring L := (ν.points9 i).localizedCoordinateSubring f

abbrev isAboveMarked (P : Place2 K L) : Prop := localizedCoordinateSubring W f (compositeValuationSubring W P) = markedSubring ν i

end

abbrev centerAt (P : Place2 K L) (f : L) : L := f - algebraMap K L (P.ev f)

def hasSmallHeightValues (g : ℕ) (x : Place2 K L) (y : Fin m → Place2 K L) (τ : L) (T : Finset (QuadraticRecursion K L)) (N : ℕ) (h : ℝ) : Prop :=
  ∃ s : Finset K, ∀ (E : Type) [Field E] [NumberField E] (σ : E →+* K), ↑s ⊆ Set.range σ →
    ∃ (μ : InfinitePlace E → E) (μ' : FinitePlace E → E), (∀ v, ∃ Δ ∈ T, σ (μ v) = x.ev (τ / Δ.u) ∧ ∃ χ : K →+* ℂ,
      (∀ a, ‖χ (σ a)‖ = v a) ∧ Δ.SupportedIn g x y {a | ‖χ a‖ ≤ N}) ∧ (∀ v, ∃ Δ ∈ T, σ (μ' v) = x.ev (τ / Δ.u) ∧
        ∃ W : ValuationSubring K, (∀ a, σ a ∈ W ↔ v a ≤ 1) ∧ Δ.SupportedIn g x y {a | (N : K) * a ∈ W}) ∧
      -(∑ v : InfinitePlace E, v.mult * Real.log (v (μ v)) + ∑ᶠ v : FinitePlace E, Real.log (v (μ' v))) ≤
        finrank ℚ E * h

variable {F : Type} [Field F] [Algebra F K]

structure IsLaurentParametrization (A : Subalgebra F F⸨X⸩) (ψ : A →+* L) (x : Place2 K L) (τ : L) : Prop where
  const : ∀ c, ψ (algebraMap F A c) = algebraMap K L (algebraMap F K c)
  finite : Algebra.FiniteType F A
  param : x.ord2 τ = 1
  lead : ∀ a, x.ord2 (ψ a) = a.1.order ∧ x.ev (ψ a / τ ^ a.1.order) = algebraMap F K a.1.leadingCoeff
  reg : ∀ a, ∀ P ≠ x, P.1 (ψ a) ≤ 1
  span : ∀ k : ℕ, riemannRochSpace (k • point2 x) ≤ Submodule.span K (Set.range ψ)

structure IsPairEmbedding (P : Pair F) (ι : P.C.field →+* L) (x : Place2 K L) (y : Fin m → Place2 K L) : Prop where
  const : ∀ c, ι (algebraMap F _ c) = algebraMap K L (algebraMap F K c)
  top : adjoin K (Set.range ι) = ⊤
  genus2 : coordinateData.V.genus2 K L = P.C.genus2
  degree : m = P.degree3
  pairwise_first_rows_independent : IsDistinctPoints x y
  point : ∀ f, x.1 (ι f) ≤ 1 ↔ f ∈ localRing2 P.x.centre2
  divisor : ∀ f, (∀ z ∈ P.Δ, VanishesAt2 z f) → ∀ j, (y j).1 (ι f) < 1

end

section
variable (𝒰 : Ultrafilter ℕ) {E L : ℕ → Type} [∀ k, Field (E k)] [∀ k, Field (L k)] [∀ k, Algebra (E k) (L k)]
  {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (e : (∀ k, E k) →+* K) (ℓ : (∀ k, L k) →+* Ω)
  (M : IntermediateField K Ω)

variable (E) in
structure IsUltraproductSubfield : Prop where
  fn : hasGraphSizeBound K M
  closed : ∀ z, IsAlgebraic M z → z ∈ M
  bounded : ∀ (n : ℕ) (w : ∀ k, L k), (∀ᶠ k in 𝒰, (principalDivisorOfFunction (E k) (w k))⁻.degree ≤ n) → ℓ w ∈ M

structure IsUltraproductPointMap (π : (∀ k, Place2 (E k) (L k)) → Place2 K M) : Prop where
  surj : Function.Surjective π
  inj : ∀ P P', π P = π P' ↔ ∀ᶠ k in 𝒰, P k = P' k
  val : ∀ P (z : M) w (n : ℤ), z = ℓ w → ((π P).1 z ≤ exp n ↔ ∀ᶠ k in 𝒰, (P k).1 (w k) ≤ exp n)
  ev : ∀ P (z : M) w, z = ℓ w → (π P).ev z = e fun k => (P k).ev (w k)
  pole : ∀ P (z : M) w (n : ℕ), z = ℓ w → (z ∈ riemannRochSpace (n • point2 (π P)) ↔ ∀ᶠ k in 𝒰, w k ∈ riemannRochSpace (n • point2 (P k)))

end

def forallKernelExpansion (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L], Place2 K L → L → (L →ₐ[K] K⸨X⸩) → Prop) : Prop :=
  ForallCurveFields fun K L _ _ _ => ∀ (x : Place2 K L) u J, IsCompatibleExpansion x u J → P x u J

def forallNodalMarked (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {m : ℕ}
    {Q : Fin m → Place2 K L}, MarkedReductionData W f Q → Fin m → Prop) : Prop := ForallNodalReduction fun ν => ν.HasSimpleMarkedFibersAndDivisor → ∀ i, P ν i

def ForCurves2 (P : ∀ (_ : Ultrafilter ℕ) {E L : ℕ → Type} [∀ k, Field (E k)] [∀ k, Field (L k)]
    [∀ k, Algebra (E k) (L k)] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω], ((∀ k, E k) →+* K) →
    ((∀ k, L k) →+* Ω) → ℕ → Prop) : Prop := ForallUltraproductFields fun 𝒰 {E L} _ _ _ {K _} _ _ _ e ℓ =>
  ∀ [∀ k, IsAlgClosed (E k)] [∀ k, CharZero (E k)] [∀ k, hasGraphSizeBound (E k) (L k)] [IsAlgClosed K] (g : ℕ),
    (∀ k, genus2 (E k) (L k) = g) → P 𝒰 e ℓ g

def forallNumberFieldBase (P : ∀ (F K L : Type) [Field F] [NumberField F] [Field K] [Field L] [Algebra F K] [Algebra K L], Prop) :
    Prop := ForallCurveFields fun K L _ _ _ => ∀ (F : Type) [Field F] [NumberField F] [Algebra F K] [Algebra.IsAlgebraic F K], P F K L

def laurentExpansionLaw : Prop := ForallCurveFields fun K L _ _ _ => ∀ (x : Place2 K L) (u : L), (x.ord2 u = 1 ↔ ∃ J, IsCompatibleExpansion x u J) ∧
  ∀ J, IsCompatibleExpansion x u J → ∀ z, (∀ n : ℤ, x.1 z ≤ exp n ↔ ∀ l < -n, (J z).coeff l = 0) ∧
    (∀ n : ℤ, x.1 z ≤ exp n → (J z).coeff (-n) = x.ev (z * u ^ n)) ∧
      ∀ n l : ℤ, (J (z * u ^ n)).coeff (l + n) = (J z).coeff l

def Reduction2 : Prop := forallKernelExpansion fun {K L} _ _ _ x u J => ∀ (d : Derivation K L L) C, d ≠ 0 → IsDerivationDivisor d C → ∀ φ,
  (∀ P ≠ x, P.1 φ ≤ exp (C P)) → (J (φ / d u)).coeff (-1) = 0

def LaurentCoeffSurjectivity : Prop := forallKernelExpansion fun {K L} _ _ _ x u J => ∀ (d : Derivation K L L) C, d ≠ 0 → IsDerivationDivisor d C → ∀ (k : ℕ)
  (a : Fin k → K), (∀ φ ∈ riemannRochSpace C, ∑ i, a i * (J (φ / d u)).coeff i = 0) →
    ∃ z ∈ riemannRochSpace (k • point2 x), ∀ i : Fin k, (J z).coeff (-i - 1) = a i

def ExtensionProperty : Prop := ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (W : ValuationSubring K) (n : ℕ)
  (l : Dual K V) (l' : Fin n → Dual K V), (∀ v, l v = 0 ∨ ∃ i, W.valuation (l v) ≤ W.valuation (l' i v)) →
    ∃ a : Fin n → K, (∀ i, a i ∈ W) ∧ l = ∑ i, a i • l' i

def quadraticRecursionBounds : Prop := ∀ (K : Type) [Field K] [CharZero K] (n N : ℕ) (ρ : K) (c : Fin n → K)
  (q : Fin n → Fin n → Fin n → K) (w : Fin n → K⸨X⸩), 0 < N →
  IsQuadraticRecursion (HahnSeries.single 1 ρ) c q w → (∀ i, ∀ l < 0, (w i).coeff l = 0) →
  (∀ R : Subring K, ρ = N ^ 3 → (∀ i, N * c i ∈ R) → (∀ i a a', N * q i a a' ∈ R) → ∀ i, ∀ l ≠ 0, (w i).coeff l ∈ R) ∧
    ∀ χ : K →+* ℂ, ρ = (8 * N ^ 5 : K)⁻¹ → n ≤ N → (∀ i, ‖χ (c i)‖ ≤ N) → (∀ i a a', ‖χ (q i a a')‖ ≤ N) →
      ∀ i, ∀ l ≠ 0, ‖χ ((w i).coeff l)‖ ≤ 1

def System : Prop := ForallTranscendental fun {K L} _ _ _ W f => ∀ (x : Place2 K L) (u : L), u ≠ 0 →
  (∀ z ∈ localizedCoordinateSubring W f (compositeValuationSubring W x), centerAt x z / u ∈ localizedCoordinateSubring W f (compositeValuationSubring W x)) → ∀ s : Finset L, (∀ z ∈ s, z ∈ localizedCoordinateSubring W f (compositeValuationSubring W x)) →
    ∃ (n : ℕ) (w : Fin n → L) (q : Fin n → Fin n → Fin n → K), ↑s ⊆ Set.range w ∧ (∀ i, w i ∈ localizedCoordinateSubring W f (compositeValuationSubring W x)) ∧
      (∀ i a a', q i a a' ∈ W) ∧ IsQuadraticRecursion u (fun i => x.ev (w i)) q w

def Estimates15 : Prop := forallKernelExpansion fun {K _} _ _ _ _ _ J => ∀ z, ∃ s : Finset K,
  ∀ n, (J z).coeff n ∈ Subfield.closure (s : Set K)

def markedLocalData : Prop := forallNodalMarked fun {K L} _ _ _ {W f _ Q} ν i => ((Q i).ord2 (centerAt (Q i) f) = 1 ∧
  centerAt (Q i) f ∈ markedSubring ν i ∧ (ν.points9 i).2.ord2 ((ν.points9 i).1.reduce2 (centerAt (Q i) f)) = 1) ∧
  (∀ b : GoodReductionData L W, b.1 ∈ residualTranscendenceLocus W f → b.localizedCoordinateSubring f = markedSubring ν i → b = ν.points9 i) ∧
  (∀ z, z ∈ markedSubring ν i ↔ z ∈ (ν.points9 i).1.V ∧ ∀ P : Place2 K L, isAboveMarked ν i P → P.1 z ≤ 1) ∧
  (∀ P, isAboveMarked ν i P → P.ord2 (centerAt P f) = 1 ∧ (P ≠ Q i → P.1 (centerAt (Q i) f) = 1 ∧ P ∉ Set.range Q)) ∧
  ∀ z ∈ markedSubring ν i, (Q i).ev z ∈ W ∧ centerAt (Q i) z / centerAt (Q i) f ∈ markedSubring ν i ∧
    (ν.points9 i).2.1 ((ν.points9 i).1.reduce2 z) ≤ 1 ∧ (W.valuation ((Q i).ev z) < 1 ↔ (ν.points9 i).2.1 ((ν.points9 i).1.reduce2 z) < 1)

def ResidueDegreeBound : Prop := forallNodalMarked fun {K L} _ _ _ {_ _ _ _} ν i => ∀ (D : Divisor3 K L), ∀ z ∈ riemannRochSpace D, (ν.points9 i).1.V.valuation z = 1 →
  (∀ P, isAboveMarked ν i P → D P = 0) → (ν.points9 i).2.ord2 ((ν.points9 i).1.reduce2 z) ≤ D.degree

def markedExpansionValuation : Prop := forallNodalMarked fun {_ _} _ _ _ {W f _ Q} ν i => ∀ J, IsCompatibleExpansion (Q i) (centerAt (Q i) f) J → ∀ z ∈ markedSubring ν i,
  (∀ l, (J z).coeff l ∈ W) ∧ ∀ n : ℕ, (∀ l < (n : ℤ), W.valuation ((J z).coeff l) < 1) ↔
    (ν.points9 i).2.1 ((ν.points9 i).1.reduce2 z) ≤ exp (-n : ℤ)

def LocalGermData : Prop := forallNodalMarked fun {K L} _ _ _ {W f _ Q} _ i => ∀ J, IsCompatibleExpansion (Q i) (centerAt (Q i) f) J → ∀ k : ℕ,
  2 * genus2 K L ≤ k → ∃ z ∈ riemannRochSpace (k • point2 (Q i)), (J z).coeff (-k) = 1 ∧ ∀ l ≤ 0, (J z).coeff l ∈ W

def IsogenyLiftStatement : Prop := forallNodalMarked fun {_ _} _ _ _ {W f _ Q} ν i => ∀ J, IsCompatibleExpansion (Q i) (centerAt (Q i) f) J → ∀ k : ℕ,
  ∀ z ∈ riemannRochSpace (k • point2 (Q i)), (∀ l ≤ 0, (J z).coeff l ∈ W) → z * centerAt (Q i) f ^ k ∈ markedSubring ν i ∧ ∀ j, (Q j).ev z ∈ W

def ResidueValueExists : Prop := ForallNodalReduction fun {_ L} _ _ _ {W f _ _} ν => ∀ (c : Preliminaries5 W f) (b : GoodReductionData L W), b.1 ∈ residualTranscendenceLocus W f → b ∉ ν.N →
  (∀ V ∈ residualTranscendenceLocus W f, V ≠ b.1 → 2 * V.g - 1 + ν.componentBranchCount V ≤ (c.E V).degree) →
  2 * b.1.g + ν.componentBranchCount b.1 ≤ (c.E b.1).degree ∨ b.1.g = 0 ∧ (c.E b.1).degree = 0 ∧
    (∀ a ∈ ν.N, ∀ a' ∈ ν.N, a.1 = b.1 → a'.1 = b.1 → a.localizedCoordinateSubring f = a'.localizedCoordinateSubring f → a = a') →
  ∃ z ∈ riemannRochSpace c.D, (∀ V ∈ residualTranscendenceLocus W f, z ∈ V.V) ∧ b.2.1 (b.1.reduce2 z) = exp (c.E b.1 b.2)

def ExistsIntegralDerivativeForm : Prop := forallNodalMarked fun {K L} _ _ _ {W f m Q} ν i => ν.IsStable2 → 3 < 2 * genus2 K L + m →
  ∀ (d : Derivation K L L) C, d ≠ 0 → IsDerivationDivisor d C → ∃ η ∈ riemannRochSpace (16 • (C + ∑ j, point2 (Q j) - point2 (Q i))),
    (∀ V ∈ residualTranscendenceLocus W f, η / d f ^ 16 ∈ V.V) ∧ IsSubringUnit (markedSubring ν i) (η / d f ^ 16)

def DerivativeQuotientIntegrality : Prop := ForallNodalReduction fun {K L} _ _ _ {W f _ Q} ν => ν.HasSimpleMarkedFibersAndDivisor → ν.IsStable2 → ∀ (d : Derivation K L L) C, d ≠ 0 →
  IsDerivationDivisor d C → ∀ η ∈ riemannRochSpace (16 • (C + ∑ j, point2 (Q j))), (∀ V ∈ residualTranscendenceLocus W f, η / d f ^ 16 ∈ V.V) →
    ∀ (V : ResidualTranscendentalValuation L W) t, HasTranscendentalResidue K V.V t → η / d t ^ 16 ∈ V.V

def MainBounds : Prop := ForallRationalValuation fun {K} L _ _ _ W => ∀ (m : ℕ) (x : Place2 K L) (y : Fin m → Place2 K L) (d : Derivation K L L) C,
  IsDistinctPoints x y → 2 < 2 * genus2 K L + m → d ≠ 0 → IsDerivationDivisor d C → ∃ Δ : QuadraticRecursion K L, Δ.Good (genus2 K L) x ∧
    Δ.SupportedIn (genus2 K L) x y W ∧ ∃ η ∈ riemannRochSpace (16 • (C + ∑ j, point2 (y j))), (compositeValuationSubring W x).valuation (η / d Δ.u ^ 16) = 1 ∧
      ∀ (V : ResidualTranscendentalValuation L W) t, HasTranscendentalResidue K V.V t → η / d t ^ 16 ∈ V.V

def sizeCriterion : Prop := ForallDerivationSystems fun {_ L} _ _ _ {_ _} S => ∀ (U : ValuationSubring L) γ κ, S.IsAdmissibleLogWidth U γ →
  (IsRatioIntegral S U κ ↔ U.valuation κ ≤ U.valuation γ)

def ExistsGrowthSystem : Prop := ForallRationalValuation fun {K} L _ _ _ W => ∀ (Φ : WeilFamily2) (d : Derivation K L L) (S : DifferentialWeilData Φ d) (m : ℕ)
  (x : Place2 K L) (y : Fin m → Place2 K L), IsDistinctPoints x y → 2 < 2 * genus2 K L + m → IsRatioIntegralEverywhere S y →
    ∃ Δ : QuadraticRecursion K L, Δ.Good (genus2 K L) x ∧ Δ.SupportedIn (genus2 K L) x y W ∧ ScaledPowerBound S x Δ.u W

def FiniteGrowthFamilyExists : Prop := ForallCurveFields fun K L _ _ _ => ∀ (Φ : WeilFamily2) (d : Derivation K L L) (S : DifferentialWeilData Φ d) (m : ℕ)
  (x : Place2 K L) (y : Fin m → Place2 K L), IsDistinctPoints x y → 2 < 2 * genus2 K L + m → IsRatioIntegralEverywhere S y → ∃ T : Finset (QuadraticRecursion K L),
    (∀ Δ ∈ T, Δ.Good (genus2 K L) x) ∧ ∀ W : ValuationSubring K, ContainsRationals W →
      ∃ Δ ∈ T, Δ.SupportedIn (genus2 K L) x y W ∧ ScaledPowerBound S x Δ.u W

def Core : Prop := ForCurves2 fun 𝒰 {E _} _ _ _ {K Ω} _ _ _ _ ℓ _ => ∃ M : IntermediateField K Ω, IsUltraproductSubfield 𝒰 E ℓ M

def FieldProperties : Prop := ForCurves2 fun 𝒰 {E _} _ _ _ {K Ω} _ _ _ e ℓ _ => ∀ M : IntermediateField K Ω, IsUltraproductSubfield 𝒰 E ℓ M →
  ∃ π, IsUltraproductPointMap 𝒰 e ℓ M π

def ultraproductGenus : Prop := ForCurves2 fun 𝒰 {E _} _ _ _ {K Ω} _ _ _ e ℓ g => ∀ (M : IntermediateField K Ω) π,
  IsUltraproductSubfield 𝒰 E ℓ M → IsUltraproductPointMap 𝒰 e ℓ M π → genus2 K M = g

def ultraproductSystemLift : Prop := ForCurves2 fun 𝒰 {E L} _ _ _ {K Ω} _ _ _ e ℓ g => ∀ (M : IntermediateField K Ω) π x
  (Δ : QuadraticRecursion K M), IsUltraproductSubfield 𝒰 E ℓ M → IsUltraproductPointMap 𝒰 e ℓ M π → Δ.Good g (π x) → ∃ Δ' : ∀ k, QuadraticRecursion (E k) (L k),
    (∀ k, (Δ' k).n = Δ.n) ∧ (Δ.u = ℓ fun k => (Δ' k).u) ∧ (∀ᶠ k in 𝒰, (Δ' k).Good g (x k)) ∧ ∀ (m : ℕ)
      (y : ∀ k, Fin m → Place2 (E k) (L k)) (b : Set K) (b' : ∀ k, Set (E k)), (∀ a, e a ∈ b → ∀ᶠ k in 𝒰, a k ∈ b' k) →
      Δ.SupportedIn g (π x) (fun j => π fun k => y k j) b → ∀ᶠ k in 𝒰, (Δ' k).SupportedIn g (x k) (y k) (b' k)

def ultraproductDerivationTransfer : Prop := ForCurves2 fun 𝒰 {E L} _ _ _ {K Ω} _ _ _ _ ℓ _ => ∀ (M : IntermediateField K Ω)
  (Φ : WeilFamily2) (d : ∀ k, Derivation (E k) (L k) (L k)) (S : ∀ k, DifferentialWeilData Φ (d k)), IsUltraproductSubfield 𝒰 E ℓ M →
  (∀ k, adjoin (E k) (values6 (S k).q) = ⊤) → ∃ (δ : Derivation K M M) (R : DifferentialWeilData Φ δ), ∀ i,
    (R.A i ≠ 0 ↔ ∀ᶠ k in 𝒰, (S k).A i ≠ 0) ∧ ∀ j (v c : M) v' c', v = ℓ v' → c = ℓ c' →
      ((δ v / c) ^ Φ.k * R.B j / R.A i : M) = ℓ fun k => (d k (v' k) / c' k) ^ Φ.k * (S k).B j / (S k).A i

def Bounded2 : Prop := ∀ (Φ : WeilFamily2) (g m : ℕ), 2 < 2 * g + m → ∃ N : ℕ+, ForallCurveFields fun K L _ _ _ =>
  ∀ (d : Derivation K L L) (S : DifferentialWeilData Φ d) (x : Place2 K L) (y : Fin m → Place2 K L), genus2 K L = g →
  adjoin K (values6 S.q) = ⊤ → IsDistinctPoints x y → IsRatioIntegralEverywhere S y → ∃ T : Finset (QuadraticRecursion K L), (∀ Δ ∈ T, Δ.Good g x ∧ Δ.n ≤ N) ∧
    ∀ β, IsHomogeneousGauge β → ∃ Δ ∈ T, Δ.SupportedIn g x y (β N) ∧ ScaledPowerBound S x Δ.u (β N)

def heightRelationTransfer : Prop := ForallCurveFields fun K L _ _ _ => ∀ (Φ : WeilFamily2) (d : Derivation K L L) (S : DifferentialWeilData Φ d) (x : Place2 K L) (τ : L)
  a b, x.ord2 τ = 1 → S.IsAdmissibleLogWidth x.1.valuationSubring (d τ) → GoodReductionCriterion2 x.1.valuationSubring S.A a →
  GoodReductionCriterion2 x.1.valuationSubring S.B b → ∃ l ≠ 0, ∀ u β, x.ord2 u = 1 → ScaledPowerBound S x u β →
    ∃ i, ∀ j, ∃ G ∈ β, l * b j = G * a i * x.ev (τ / u) ^ Φ.k

def heightBoundFromRelations : Prop := forallNumberFieldBase fun F K L _ _ _ _ _ _ => ∀ (g m n n' k : ℕ) (N : ℕ+) (x : Place2 K L) (y : Fin m → Place2 K L) (τ : L)
  (T : Finset (QuadraticRecursion K L)) (a : Fin n → F) (b : Fin n' → F) (l : K), 0 < k → a ≠ 0 → b ≠ 0 → l ≠ 0 →
  (∀ β, IsHomogeneousGauge β → ∃ Δ ∈ T, Δ.SupportedIn g x y (β N) ∧ ∃ i, ∀ j, ∃ G ∈ β N,
    l * algebraMap F K (b j) = G * algebraMap F K (a i) * x.ev (τ / Δ.u) ^ k) →
    hasSmallHeightValues g x y τ T N ((logHeight a - logHeight b) / (k * finrank ℚ F) + 2 * Real.log N)

def InfiniteDepthScaling : Prop := ForallCurveFields fun K L _ _ _ => ∀ (g m N : ℕ) (x : Place2 K L) (y : Fin m → Place2 K L) (Δ : QuadraticRecursion K L) (ρ : K),
  0 < g → 0 < N → IsDistinctPoints x y → Δ.Good g x → (∀ R : Subring K, ρ = N ^ 3 → Δ.SupportedIn g x y {a | (N : K) * a ∈ R} →
    hasScaledPoleExpansions g x y (ρ⁻¹ • Δ.u) (fun k => ρ ^ k • Δ.z k) R) ∧ ∀ χ : K →+* ℂ, ρ = (8 * N ^ 5 : K)⁻¹ → Δ.n ≤ N →
      Δ.SupportedIn g x y {a | ‖χ a‖ ≤ N} → hasScaledPoleExpansions g x y (ρ⁻¹ • Δ.u) (fun k => ρ ^ k • Δ.z k) {a | ‖χ a‖ ≤ 1}

def PointBounds2 : Prop := forallNumberFieldBase fun F K L _ _ _ _ _ _ => ∀ (A : Subalgebra F F⸨X⸩) (ψ : A →+* L) (m : ℕ) (x : Place2 K L)
  (y : Fin m → Place2 K L) τ, IsLaurentParametrization A ψ x τ → IsDistinctPoints x y → ∃ s : Finset K, ∀ (E : Type) [Field E] [Algebra F E]
    (σ : E →ₐ[F] K), ↑s ⊆ Set.range σ → ∃ χ : Fin m → A →ₐ[F] E, Function.Injective χ ∧
      ∀ j a, σ (χ j a) = (y j).ev (ψ a)

def twistedDiskExistence : Prop := forallNumberFieldBase fun F K L _ _ _ _ _ _ => ∀ (A : Subalgebra F F⸨X⸩) (ψ : A →+* L) (g m : ℕ) (x : Place2 K L)
  (y : Fin m → Place2 K L) τ t z, IsLaurentParametrization A ψ x τ → IsDistinctPoints x y → x.ord2 t = 1 → ∃ s : Finset K, ∀ (E : Type) [Field E]
    [Algebra F E] (σ : E →ₐ[F] K) (χ : Fin m → A →ₐ[F] E) (v : AbsoluteValue E ℝ) (μ : E) (b : Set K),
    ↑s ⊆ Set.range σ → (∀ j a, σ (χ j a) = (y j).ev (ψ a)) → σ μ = x.ev (τ / t) → (∀ a, σ a ∈ b → v a ≤ 1) →
      hasScaledPoleExpansions g x y t z b → ∃ ι, IsTwistedSmoothFormDisk g χ v ι μ

def IsAdapted4 : Prop := ∀ N : ℕ, 0 < N → ∃ c : ℝ, forallNumberFieldBase fun F K L _ _ _ _ _ _ => ∀ (A : Subalgebra F F⸨X⸩) (I : Ideal A)
  (ψ : A →+* L) (g m : ℕ) (x : Place2 K L) (y : Fin m → Place2 K L) τ T h, 0 < g → m = finrank F (A ⧸ I) → IsLaurentParametrization A ψ x τ →
  IsDistinctPoints x y → (∀ a ∈ I, ∀ j, (y j).1 (ψ a) < 1) → (∀ Δ ∈ T, Δ.Good g x ∧ Δ.n ≤ N) → hasSmallHeightValues g x y τ T N h →
    DivisorHeightLe2 g I (finrank ℚ F * (h + c))

def HeightBound2 : Prop := ∀ N : ℕ, 0 < N → ∃ c : ℝ, forallNumberFieldBase fun F K L _ _ _ _ _ _ => ∀ (m n : ℕ) (x : Place2 K L)
  (y : Fin m → Place2 K L) (t : L) T h (α : Fin n → F), t ∈ riemannRochSpace (point2 x) → x.ord2 t = -1 → IsDistinctPoints x y → (∃ i i', α i ≠ α i') →
  (∀ i, ∃ j, algebraMap F K (α i) = (y j).ev t) → (∀ Δ ∈ T, Δ.Good 0 x) → hasSmallHeightValues 0 x y t⁻¹ T N h →
    diffHeight2 α ≤ finrank ℚ F * (h + c)

def regularSubalgebraData : Prop := forallNumberFieldBase fun F K L _ _ _ _ _ _ => ∀ (P : Pair F) ι (m : ℕ) (x : Place2 K L) (y : Fin m → Place2 K L) j I,
  IsPairEmbedding P ι x y → IsExpansion2 P.x j → P.IsIdeal2 j I → ∃ ψ τ, IsLaurentParametrization (regularOff2 j) ψ x τ ∧
    m = finrank F (regularOff2 j ⧸ I) ∧ ∀ a ∈ I, ∀ i, (y i).1 (ψ a) < 1

def GenusZeroModelProperty : Prop := forallNumberFieldBase fun F K L _ _ _ _ _ _ => ∀ (P : Pair F) ι (m : ℕ) (x : Place2 K L) (y : Fin m → Place2 K L) u f,
  IsPairEmbedding P ι x y → P.IsPolynomial2 u f → P.C.genus2 = 0 ∧ ι u ∈ riemannRochSpace (point2 x) ∧ x.ord2 (ι u) = -1 ∧
    (Function.Injective fun j => (y j).ev (ι u)) ∧ ∀ a : K, aeval a f = 0 ↔ ∃ j, a = (y j).ev (ι u)

def ModelExistence : Prop := ∀ (Φ : WeilFamily2) (m : ℕ) (F K : Type) [Field F] [NumberField F] [Field K] [IsAlgClosed K]
  [Algebra F K] [Algebra.IsAlgebraic F K] (P : Pair F) (w : ℝ), Φ.HasHeight2 Φ.s Φ.r Φ.k m P w → ∃ (L : Type)
    (_ : Field L) (_ : Algebra K L) (_ : hasGraphSizeBound K L) (ι : P.C.field →+* L) (x : Place2 K L) (y : Fin m → Place2 K L)
    (d : Derivation K L L) (S : DifferentialWeilData Φ d) (E : Type) (_ : Field E) (_ : NumberField E) (σ : E →+* K) (a : Fin Φ.ν → E)
    (b : Fin Φ.ν' → E), IsPairEmbedding P ι x y ∧ adjoin K (values6 S.q) = ⊤ ∧ IsRatioIntegralEverywhere S y ∧
      (∀ τ, x.ord2 τ = 1 → S.IsAdmissibleLogWidth x.1.valuationSubring (d τ)) ∧ GoodReductionCriterion2 x.1.valuationSubring S.A (σ ∘ a) ∧
      GoodReductionCriterion2 x.1.valuationSubring S.B (σ ∘ b) ∧ w = (logHeight a - logHeight b) / (Φ.k * finrank ℚ E)

def DiscsHypothesis : Prop := DiscsOfWeil2

structure BaseHypotheses2 : Prop extends Localization5.FullHypotheses2

structure WithExpansionLaw : Prop extends toBaseLaws : CurveHeightHypotheses.BaseHypotheses2 where
  hLaw2 : CurveHeightHypotheses.laurentExpansionLaw

structure WithResidueVanishing : Prop extends toLawData : CurveHeightHypotheses.WithExpansionLaw where
  hReduction28 : CurveHeightHypotheses.Reduction2

structure WithPoleRealization : Prop extends toReductionData3 : CurveHeightHypotheses.WithResidueVanishing where
  hTraceBounds : CurveHeightHypotheses.LaurentCoeffSurjectivity

structure WithLinearRelation : Prop extends toTraceData : CurveHeightHypotheses.WithPoleRealization where
  hLinearRelation2 : CurveHeightHypotheses.ExtensionProperty

structure WithRecursionBounds : Prop extends toRelationData2 : CurveHeightHypotheses.WithLinearRelation where
  hCharacterBound : CurveHeightHypotheses.quadraticRecursionBounds

structure WithSystem : Prop extends toCharacterData : CurveHeightHypotheses.WithRecursionBounds where
  hSystem2 : CurveHeightHypotheses.System

structure WithFiniteGeneration : Prop extends toSystemData : CurveHeightHypotheses.WithSystem where
  hExistsSet2 : CurveHeightHypotheses.Estimates15

structure WithMarkedLocalData : Prop extends toSetData : CurveHeightHypotheses.WithFiniteGeneration where
  hExistsPoint : CurveHeightHypotheses.markedLocalData

structure WithPointCount : Prop extends toPointData : CurveHeightHypotheses.WithMarkedLocalData where
  hPointEstimate4 : CurveHeightHypotheses.ResidueDegreeBound

structure WithExpansionValuation : Prop extends toPointEstimates : CurveHeightHypotheses.WithPointCount where
  hPairBounds2 : CurveHeightHypotheses.markedExpansionValuation

structure WithPoleWitness : Prop extends toPairBounds : CurveHeightHypotheses.WithExpansionValuation where
  hExistsWitness3 : CurveHeightHypotheses.LocalGermData

structure WithPoleScaling : Prop extends toWitnessData : CurveHeightHypotheses.WithPoleWitness where
  hWitnessBound4 : CurveHeightHypotheses.IsogenyLiftStatement

structure WithGridBoundary : Prop extends toWitnessBounds : CurveHeightHypotheses.WithPoleScaling where
  gridBoundary : CurveHeightHypotheses.ResidueValueExists

structure WithCoordDual : Prop extends toGridBoundaryAxioms : CurveHeightHypotheses.WithGridBoundary where
  coordDual : CurveHeightHypotheses.ExistsIntegralDerivativeForm

structure WithEveryAtom : Prop extends toCoordDualAxioms : CurveHeightHypotheses.WithCoordDual where
  everyAtom2 : CurveHeightHypotheses.DerivativeQuotientIntegrality

structure WithMainBounds : Prop extends toEveryAtomAxioms : CurveHeightHypotheses.WithEveryAtom where
  mainBounds : CurveHeightHypotheses.MainBounds

structure WithSizeCriterion : Prop extends toMainBoundsAxioms : CurveHeightHypotheses.WithMainBounds where
  finalBound3 : CurveHeightHypotheses.sizeCriterion

structure WithHeightBoundAtDim : Prop extends toFinalBoundAxioms : CurveHeightHypotheses.WithSizeCriterion where
  heightBoundAtDim2 : CurveHeightHypotheses.ExistsGrowthSystem

structure WithPeriodRepresentation : Prop extends toHeightBoundAxioms : CurveHeightHypotheses.WithHeightBoundAtDim where
  periodRepresentation : CurveHeightHypotheses.FiniteGrowthFamilyExists

structure WithUltraproductCore : Prop extends toPeriodReprAxioms : CurveHeightHypotheses.WithPeriodRepresentation where
  core5 : CurveHeightHypotheses.Core

structure WithKernelLocalData : Prop extends toCoreAxioms : CurveHeightHypotheses.WithUltraproductCore where
  kernelLocalData2 : CurveHeightHypotheses.FieldProperties

structure WithUltraproductGenus : Prop extends toKernelDataAxioms : CurveHeightHypotheses.WithKernelLocalData where
  kernelSpec : CurveHeightHypotheses.ultraproductGenus

structure WithSystemLift : Prop extends toKernelSpecAxioms : CurveHeightHypotheses.WithUltraproductGenus where
  widthBound2 : CurveHeightHypotheses.ultraproductSystemLift

structure WithDerivationTransfer : Prop extends toWidthBoundAxioms : CurveHeightHypotheses.WithSystemLift where
  existsRadius : CurveHeightHypotheses.ultraproductDerivationTransfer

structure WithUniformBound : Prop extends toRadiusAxioms : CurveHeightHypotheses.WithDerivationTransfer where
  bounded6 : CurveHeightHypotheses.Bounded2

structure WithHeightRelation : Prop extends toBoundedAxioms : CurveHeightHypotheses.WithUniformBound where
  massBound4 : CurveHeightHypotheses.heightRelationTransfer

structure WithHeightTransfer : Prop extends toMassBoundAxioms : CurveHeightHypotheses.WithHeightRelation where
  transferMono : CurveHeightHypotheses.heightBoundFromRelations

structure WithScaling : Prop extends toTransferAxioms : CurveHeightHypotheses.WithHeightTransfer where
  infiniteDepthScaling : CurveHeightHypotheses.InfiniteDepthScaling

structure WithPointBounds : Prop extends toScalingAxioms : CurveHeightHypotheses.WithScaling where
  pointBounds2 : CurveHeightHypotheses.PointBounds2

structure WithTwistedDisks : Prop extends toPointBoundsAxioms : CurveHeightHypotheses.WithPointBounds where
  matrixBounds : CurveHeightHypotheses.twistedDiskExistence

structure WithDivisorHeight : Prop extends toMatrixBoundsAxioms : CurveHeightHypotheses.WithTwistedDisks where
  pencilEstimates : CurveHeightHypotheses.IsAdapted4

structure WithLineFamily : Prop extends toPencilAxioms : CurveHeightHypotheses.WithDivisorHeight where
  lineFamilyEstimates2 : CurveHeightHypotheses.HeightBound2

structure WithRegularSubalgebra : Prop extends toLineFamilyAxioms : CurveHeightHypotheses.WithLineFamily where
  coefficientVanishing : CurveHeightHypotheses.regularSubalgebraData

structure WithCombinedConsequences : Prop extends toVanishingAxioms : CurveHeightHypotheses.WithRegularSubalgebra where
  rootExistence : CurveHeightHypotheses.GenusZeroModelProperty

structure FullHypotheses2 : Prop extends toRootAxioms : CurveHeightHypotheses.WithCombinedConsequences where
  productCompatibility : CurveHeightHypotheses.ModelExistence

end ArithmeticCore.Pipeline.CurveHeightHypotheses
