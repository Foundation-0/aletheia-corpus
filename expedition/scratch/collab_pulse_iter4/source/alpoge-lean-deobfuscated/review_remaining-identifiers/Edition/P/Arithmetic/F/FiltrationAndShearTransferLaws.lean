/- Reading edition
Defines numerical and representation requirements for frame reduction, together with
filtration bounds, shear invariance, contraction laws, and local value inequalities.
-/

import P.Arithmetic.V.ValueContextAndTransvectionHypotheses

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

def FrameReductionEstimates : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), FrameReduction S b C J t Q →
  4000 ≤ t ∧ t ^ 20 ≤ (S.lam : ℝ) ∧ (S.lam : ℝ) * t ^ 29 ≤ J ^ (1 / 10 : ℝ) ∧ t ^ (b + 30) ≤ J ^ (1 / 10 : ℝ) ∧
    Real.exp (-t) ≤ J⁻¹
def frameNumericalBounds : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), FrameReduction S b C J t Q → (frameValueContext S b J t Q).Admissible6
def frameBoundedRepresentationExistence : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), FrameReduction S b C J t Q → (frameValueContext S b J t Q).hasBoundedWittRepresentatives
def framePrimePowerTransvectionControl : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), FrameReduction S b C J t Q → (frameValueContext S b J t Q).hasPrimePowerTransvectionControl
def frameShiftedTransvectionBound : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), FrameReduction S b C J t Q → (frameValueContext S b J t Q).hasShiftedTransvectionBound

structure BoundedFiltrationLaws {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (K : ValueContext d n) : Prop where
  low : ∀ c y, K.HasScaledBounds c y → c ≤ K.Q ^ 60 → K.S.ActiveKeysBounded y
  mid : ∀ c y, K.HasScaledBounds c y → c ≤ K.Q ^ 10 → K.TowerSandwichBounds y
  regular7 : ∀ y, K.TowerSandwichBounds y → K.S.ActiveKeysBounded y
  mono : ∀ c c' y, K.HasScaledBounds c y → c ≤ c' → K.HasScaledBounds c' y
  mv : ∀ (g : finiteRenamingGroup) y, A.isFiniteBasic y → d.D (g • y) = d.D y ∧ norm2 (g • y).centerByFirstMoment = norm2 y.centerByFirstMoment ∧ (∀ c, K.HasScaledBounds c y → K.HasScaledBounds c (g • y)) ∧
    (K.UniformlyBounded y → K.UniformlyBounded (g • y)) ∧ (K.TowerSandwichBounds y → K.TowerSandwichBounds (g • y))
  box : ∀ c c' y y', K.HasScaledBounds c y → K.HasScaledBounds c' y' → c + c' ≤ K.Q ^ 60 → K.HasScaledBounds (c + c' + 1) (y ⊞₂ y')
  smul : ∀ (N : ℕ) c y, K.HasScaledBounds c y → K.HasScaledBounds (N * c) ((N : ℝ≥0) • y)
  hCardBound4 : ∀ y, A.isFiniteBasic y → K.UniformlyBounded y → K.HasScaledBounds 1 ((K.k : ℝ≥0) • y)
  step : ∀ c y (l : ℤ), K.HasScaledBounds c y → A.Generated (y.step l) ∧ -d.deg (y.step l) ≤ c * K.D₀
  ind : ∀ (N : ℕ) T x, A.Generated T → -d.deg T ≤ (K.Q : ℝ) ^ 9 * K.D₀ → N ≤ K.ρ → K.HasScaledBounds 1 x →
    K.TowerSandwichBounds ((N : ℝ≥0) • Filtration2.indicator2 T) ∧ K.TowerSandwichBounds (x ⊞₂ (N : ℝ≥0) • Filtration2.indicator2 T)
  zero : K.HasScaledBounds 0 0
def UniversalFiltrationBounds : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (K : ValueContext d n), K.Admissible6 → BoundedFiltrationLaws K

structure LocalFactorNetworkLaws {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (K : ValueContext d n) (σ : Type) [Fintype σ] [DecidableEq σ] : Prop where
  mono : ∀ (Z : σ → IntegerObservable) a y e e' i i' c c', K.WittRepresentable Z a y e i c → e ≤ e' → i' ≤ i → c ≤ c' → K.WittRepresentable Z a y e' i' c'
  mv : ∀ (Z : σ → IntegerObservable) a y e i c (g : finiteRenamingGroup), (∀ α, Loc (Z α)) → K.WittRepresentable Z a y e i c → K.WittRepresentable (renameFamily2 g Z) a (g • y) e i c
  off : ∀ (Z Z' : σ → IntegerObservable) a y e i c, IsAdapted Z Z' K.π → K.WittRepresentable Z a y e (i + 1) c → K.WittRepresentable Z' a y e i c
  box : ∀ (Z : σ → IntegerObservable) a b y y' e e' i c c', K.WittRepresentable Z a y e i c → K.WittRepresentable Z b y' e' i c' → c + c' ≤ K.Q ^ 60 →
    K.WittRepresentable Z (a + b) (y ⊞₂ y') (e + e' + 1) i (c + c' + 1)
  smul : ∀ (Z : σ → IntegerObservable) a y e i c (N : ℕ), K.WittRepresentable Z a y e i c → K.WittRepresentable Z ((N : ℝ≥0) • a) ((N : ℝ≥0) • y) (N * e) i ((N + 1) * c)
  hCardBound4 : ∀ (Z : σ → IntegerObservable) a y e i, K.UniformlyBounded y → K.WittRepresentable Z a y e i 1 → K.WittRepresentable Z ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * e) i 1
  zero : ∀ (Z : σ → IntegerObservable) i, K.WittRepresentable Z 0 0 0 i 0
  ext : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] (f : τ → σ) (Z : σ → IntegerObservable) (a : σ × Fin n → ℝ≥0) b y e i c,
    Function.Injective f → (∀ β j, a (f β, j) = b (β, j)) → (∀ x, x.1 ∉ Set.range f → a x = 0) →
    K.WittRepresentable (Z ∘ f) b y e i c → K.WittRepresentable Z a y e i c
  shift16 : ∀ (Z : σ → IntegerObservable) a y e i c, K.WittRepresentable Z a y e i c → HasBoundedFibers.HasModApproxInvariantApprox K.S Z y e (i * K.π) (c * K.μ)
def UniversalLocalFactorNetworkLaws : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (K : ValueContext d n), K.Admissible6 → ∀ (σ : Type) [Fintype σ] [DecidableEq σ], LocalFactorNetworkLaws K σ

def gradedFamilyOfGeodesicProfile : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (K : ValueContext d n), K.Admissible6 → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z Z' : σ → IntegerObservable) (z : σ → ℝ) (g : finiteRenamingGroup),
  JointLawApproximation Z z 0 → (∀ α, K.hXAux ≤ z α) → Fintype.card σ ≤ K.Q ^ 15 →
  StructuralData K.S Z K.π 0 ∧ StructuralData K.S Z (10 * K.π) 0 ∧ (IsAdapted (renameFamily2 g Z) Z' K.π → StructuralData K.S Z' (10 * K.π) 0)
def representationMetricEstimates : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (K : ValueContext d n), K.Admissible6 → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntegerObservable) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' : ℝ)
  (i i' c c' : ℕ), StructuralData K.S Z (10 * K.π) 0 → K.WittRepresentable Z a y e i c → K.WittRepresentable Z b y' e' i' c' → 10 ≤ i → 10 ≤ i' → c + c' ≤ K.Q ^ 59 →
  |dist y y' - hRelation3 K.S a b| ≤ e + e' + 1 ∧
  |pairing2 y.centerByFirstMoment y'.centerByFirstMoment - blockMinGramForm K.S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤ e * hRelation3 K.S b 0 + e' * (hRelation3 K.S a 0 + 2 * e) + 1 ∧
  |norm2 y.centerByFirstMoment - hRelation3 K.S a 0| ≤ e ∧ |y.firstMoment| ≤ e ∧ hRelation3 K.S a a = 0

def coordinateShearRenamingExistence : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (K : ValueContext d n), K.Admissible6 → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B] (top bot : B → σ) (c : B → ℤ)
  (Z : σ → IntegerObservable) (z : σ → ℝ), SeparatedByPoints top bot → Fintype.card B ≤ K.Q → JointLawApproximation Z z 0 →
  (∀ β, |(c β : ℝ)| * Real.exp (z (bot β) + K.hXAux) ≤ Real.exp (z (top β))) →
  ∃ g : finiteRenamingGroup, IsAdapted (renameFamily2 g Z) (map_mem2 (coordinateShear2 top bot c) Z) (K.π / 4)
def coordinateShearInvariance : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (K : ValueContext d n) {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B] (top bot : B → σ)
  (c : B → ℤ) (Z : σ → IntegerObservable) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i m : ℕ), SeparatedByPoints top bot →
  (∀ β, c β = 0 ∨ ∀ l, tailWeight (fun j => a (top β, j)) l ≤ tailWeight (fun j => a (bot β, j)) l) →
  (K.WittRepresentable (map_mem2 (coordinateShear2 top bot c) Z) a y e i m ↔ K.WittRepresentable Z a y e i m)
def pairedWeightShearInvariance : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (K : ValueContext d n) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (F : IsPlaneNorm dep → IntegerObservable)
  (z : ι → ℤ) (s t : SignedDigitExpansion dep → ℝ≥0) (ξ : ℝ≥0) (y : A.M.F) (e : ℝ) (i m : ℕ), (∀ β, s β ≤ t β ∨ z (G.SignedDigitExpansion.slot β) = 0) →
  (K.WittRepresentable (G.survives dep z F) (ξ • G.wt dep s t) y e i m ↔ K.WittRepresentable F (ξ • G.wt dep s t) y e i m)
def singleStepContractionLaws : Prop := ∀ {A : ArithmeticModel} {q : Nat.Primes} {σ : Type} [Fintype σ] (Z : σ → IntegerObservable) (pt : A.X q), (∀ α, Loc (Z α)) →
  HasAdaptedRenamingWithSmallDisplacement Z pt id 0 0 ∧ (∀ φ p δ p' δ', HasAdaptedRenamingWithSmallDisplacement Z pt φ p δ → p ≤ p' → δ ≤ δ' → HasAdaptedRenamingWithSmallDisplacement Z pt φ p' δ') ∧
  (∀ φ φ' p δ p' δ', HasAdaptedRenamingWithSmallDisplacement Z pt φ p δ → HasAdaptedRenamingWithSmallDisplacement Z pt φ' p' δ' → HasAdaptedRenamingWithSmallDisplacement Z pt (φ' ∘ φ) (p + p') (δ + δ')) ∧
  ∀ φ p δ (otherPt2 : A.X q), HasAdaptedRenamingWithSmallDisplacement Z pt φ p δ → HasAdaptedRenamingWithSmallDisplacement Z otherPt2 φ p (δ + 2 * dist pt otherPt2)
def IntegralRepresentation : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (K : ValueContext d n), K.Std → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntegerObservable) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0) (y : A.M.F),
  K.TransvectionHypotheses Z z α γ a y → K.S.ForMostGoodPrimes K.μ fun q => ∀ m : ℕ, m * Real.log (q : ℕ) + z γ + K.hXAux ≤ z α →
    m * Real.log (q : ℕ) ≤ K.J → HasAdaptedRenamingWithSmallDisplacement (A := A) (q := q) Z ((A.pl q).centeredLift ((m : ℝ≥0) • y))
      (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ)) (K.π / (K.Q : ℝ) ^ 20) (m * K.invLogPow 59)

def upperLengthBound : Prop := ∀ {A : ArithmeticModel} (d : DegreeTheory A) (C J δ X Y : ℝ) (q : Nat.Primes) (Λ p : A.X q) (x : A.M.F)
  (T : A.M.Sub Unit) (R k : ℕ), d.BoxDefectLowerBound C → 1 ≤ R → k ≤ R → A.isFiniteBasic x → LocalModels.IsIntegerStep x R → A.Generated T → (A.pl q).relativeVolume Λ = 0 →
  (A.pl q).relativeVolume p = 0 → 0 ≤ J → 0 ≤ δ → Real.log (q : ℕ) * dist p Λ ≤ J * (norm2 x.centerByFirstMoment + δ) →
  Real.log (q : ℕ) * (A.pl q).b x Λ + J * pairing2 x.centerByFirstMoment x.centerByFirstMoment - δ * J * norm2 x.centerByFirstMoment ≤ Real.log (q : ℕ) * (A.pl q).b x p →
  -localFiltrationValue d q Λ (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T) ≤ X → localFiltrationValue d q Λ x ≤ Y →
  k * constrainedValue d q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * pairing2 (Filtration2.indicator2 T).centerByFirstMoment x.centerByFirstMoment + (k : ℝ) ^ 2 / 2 + δ * (2 * norm2 x.centerByFirstMoment + k))
def localLiouvilleInequality : Prop := ∀ {A : ArithmeticModel} (d : DegreeTheory A) (J c slack10 eL eg : ℝ) (q : Nat.Primes) (Λ p : A.X q) (g : finiteRenamingGroup)
  (x x' : A.M.F) (S K : A.M.Sub Unit), A.Generated S → A.Generated K → (A.pl q).relativeVolume p = 0 → 0 ≤ J →
  (S ⊔ K) ⊓ x.step c ≤ K → S ≤ x'.step 0 →
  (∀ T, T = S ⊔ K ∨ T = S ⊓ K → constrainedValue d q p T ≤ J * pairing2 (Filtration2.indicator2 T).centerByFirstMoment x.centerByFirstMoment + slack10) →
  (∀ T, constrainedValue d q Λ T + J * pairing2 (Filtration2.indicator2 T).centerByFirstMoment x.centerByFirstMoment - eL ≤ constrainedValue d q p T) → Real.log (q : ℕ) * dist (g • p) p ≤ eg →
  joinDefectAwayFrom A q S K ≤ J * c * ValuedLattice.rel S K - constrainedValue d q (g • Λ) S - constrainedValue d q Λ K + 4 + 2 * slack10 + 2 * eL + eg +
    J * (dist (g • x) x + 2 * dist x x')

end ArithmeticCore.E.InfiniteDepthScaling
