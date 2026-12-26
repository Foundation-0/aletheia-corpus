/- Reading edition
Defines bounded filtration and local factor network laws, including shear contractions,
duplication with fixed coordinates, metric estimates and local arithmetic inequalities.
-/

import P.NumberFields.V.ValueContextsAndLayeredPrimeFrames

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2 coordinateShear2 SeparatedByPoints)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

structure FiltrationBoundLaws {A : LocalExpansionData} {n : ℕ} (K : ValueContext A n) : Prop where
  low : ∀ c y, K.HasScaledBounds c y → c ≤ K.Q ^ 200 → K.S.ActiveKeysBounded y
  mid : ∀ c y, K.HasScaledBounds c y → c ≤ K.Q ^ 10 → K.TowerSandwichBounds y
  regular7 : ∀ y, K.TowerSandwichBounds y → K.S.ActiveKeysBounded y
  mono : ∀ c c' y, K.HasScaledBounds c y → c ≤ c' → K.HasScaledBounds c' y
  mv : ∀ (g : finiteRenamingGroup) y, A.isFiniteBasic y → A.D (g • y) = A.D y ∧ norm2 (g • y).centerByFirstMoment = norm2 y.centerByFirstMoment ∧ (∀ c, K.HasScaledBounds c y → K.HasScaledBounds c (g • y)) ∧
    (K.UniformlyBounded y → K.UniformlyBounded (g • y)) ∧ (K.TowerSandwichBounds y → K.TowerSandwichBounds (g • y))
  box : ∀ c c' y y', K.HasScaledBounds c y → K.HasScaledBounds c' y' → c + c' ≤ K.Q ^ 60 → K.HasScaledBounds (c + c' + 1) (y ⊞₂ y')
  smul : ∀ (N : ℕ) c y, K.HasScaledBounds c y → K.HasScaledBounds (N * c) ((N : ℝ≥0) • y)
  hCardBound4 : ∀ y, K.UniformlyBounded y → K.HasScaledBounds 1 ((K.k : ℝ≥0) • y)
  step : ∀ c y (l : ℤ), K.HasScaledBounds c y → A.Generated (y.step l) ∧ -A.indexWeight (y.step l) ≤ c * K.D₀
  ind : ∀ (N : ℕ) T x, A.Generated T → -A.indexWeight T ≤ (K.Q : ℝ) ^ 9 * K.D₀ → N ≤ K.ρ → K.HasScaledBounds 1 x →
    K.TowerSandwichBounds ((N : ℝ≥0) • Filtration2.indicator2 T) ∧ K.TowerSandwichBounds (x ⊞₂ (N : ℝ≥0) • Filtration2.indicator2 T)
  zero : K.HasScaledBounds 0 0
def UniversalFiltrationBounds : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (K : ValueContext A n), K.Admissible6 → FiltrationBoundLaws K

structure LocalFactorNetworkLaws {A : LocalExpansionData} {n : ℕ} (K : ValueContext A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
    (Z : 𝒜 → IntegerObservable) (w : σ → 𝒜 → A.CoordPolynomial) : Prop where
  mono : ∀ a y e e' i i' c c', K.WittRepresentable Z w a y e i c → e ≤ e' → i' ≤ i → c ≤ c' → K.WittRepresentable Z w a y e' i' c'
  carry : ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (Z' : 𝒜' → IntegerObservable) φ (w' : σ → 𝒜' → A.CoordPolynomial) (g : finiteRenamingGroup) a y e (i i' : ℕ) c,
    (∀ α, Loc (Z α)) → IsAdapted (renameFamily2 g Z) (map_mem2 φ Z') (i' * K.π) → IsRowFormPullback φ w w' → K.WittRepresentable Z w a y e (i + i') c →
    K.WittRepresentable Z' w' a (g • y) e i c
  back : ∀ φ ψ (w' : σ → 𝒜 → A.CoordPolynomial) (g : finiteRenamingGroup) a y e i c, (∀ α, Loc (Z α)) → IsAdapted (renameFamily2 g Z) (map_mem2 φ Z) K.π →
    (∀ v, ψ (φ v) = v) → IsRowFormPullback ψ w w' → K.WittRepresentable Z w a y e (i + 1) c → K.WittRepresentable Z w' a (g⁻¹ • y) e i c
  box : ∀ a b y y' e e' i c c', K.WittRepresentable Z w a y e i c → K.WittRepresentable Z w b y' e' i c' → c + c' ≤ K.Q ^ 60 →
    K.WittRepresentable Z w (a + b) (y ⊞₂ y') (e + e' + 1) i (c + c' + 1)
  smul : ∀ a y e i c (N : ℕ), K.WittRepresentable Z w a y e i c → K.WittRepresentable Z w ((N : ℝ≥0) • a) ((N : ℝ≥0) • y) (N * e) i ((N + 1) * c)
  hCardBound4 : ∀ a y e i, K.UniformlyBounded y → K.WittRepresentable Z w a y e i 1 → K.WittRepresentable Z w ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * e) i 1
  zero : ∀ i, (∀ P, IsFrameAtPrime P w) → K.WittRepresentable Z w 0 0 0 i 0
  shearMatrix : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → A.CoordPolynomial) (a : σ × Fin n → ℝ≥0) y e i m, SeparatedByPoints top bot →
    (∀ β, c β = 0 ∨ ∀ l, tailWeight (fun j => a (top β, j)) l ≤ tailWeight (fun j => a (bot β, j)) l) →
    (K.WittRepresentable Z (addRowsWithCoefficients top bot c w) a y e i m ↔ K.WittRepresentable Z w a y e i m)
  shift_compat : ∀ a y e i c, K.WittRepresentable Z w a y e i c → K.S.HasModApproxInvariantApprox Z y e (i * K.π) (c * K.μ)
def UniversalLocalFactorNetworkLaws : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (K : ValueContext A n), K.Admissible6 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (Z : 𝒜 → IntegerObservable) (w : σ → 𝒜 → A.CoordPolynomial), LocalFactorNetworkLaws K Z w
structure FrameRowFormCompatibility {A : LocalExpansionData} {n : ℕ} (K : ValueContext A n) (σ : Type) [Fintype σ] [DecidableEq σ] [IndexIntegrality σ] : Prop where
  frame : ∀ P, IsFrameAtPrime P (K.indexedBlockRow σ)
  comp : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] [IndexIntegrality τ] (f : τ → σ), Function.Injective f →
    (∀ β, IndexIntegrality.int (f β) = IndexIntegrality.int β) → IsRowFormPullback (fun v => v ∘ Prod.map f id) (K.indexedBlockRow τ) (K.indexedBlockRow σ ∘ f)
  add : ∀ (α γ : σ) (u : ℤ), α ≠ γ → IndexIntegrality.int γ = true →
    IsRowFormPullback (mapEmptyColumn (singleCoordinateShear α γ u)) (K.indexedBlockRow σ) (addRowsWithCoefficients (fun _ : Unit => α) (fun _ => γ) (fun _ => (u : A.CoordPolynomial)) (K.indexedBlockRow σ))
  shearMatrix : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → K.C → ℤ), SeparatedByPoints top bot →
    (∀ v, emptyComponentShear top bot (-c) (emptyComponentShear top bot c v) = v) ∧ IsRightInvertible (emptyComponentShear top bot c) ∧
    ((∀ β, IndexIntegrality.int (top β) = false ∧ IndexIntegrality.int (bot β) = true) → ∀ e : B → A.CoordPolynomial,
      IsRowFormPullback (emptyComponentShear top bot c) (addRowsWithCoefficients top bot e (K.indexedBlockRow σ)) (addRowsWithCoefficients top bot (fun β => e β + K.val (c β)) (K.indexedBlockRow σ)))
def ShearFrameLaws : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (K : ValueContext A n), (∀ (σ : Type) [Fintype σ] [DecidableEq σ] [IndexIntegrality σ], FrameRowFormCompatibility K σ) ∧
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (z z' : ι → K.C → ℤ), shearedCoordinateRows K dep 0 = K.indexedBlockRow (IsPlaneNorm dep) ∧
    pairedCoordinateShear K dep 0 = id ∧ (∀ v, pairedCoordinateShear K dep (-z) (pairedCoordinateShear K dep z v) = v) ∧ IsRowFormPullback (pairedCoordinateShear K dep z) (shearedCoordinateRows K dep z') (shearedCoordinateRows K dep (z' + z)) ∧
    (∀ P, IsFrameAtPrime P (shearedCoordinateRows K dep z)) ∧ shearedCoordinateRows K dep z =
      addRowsWithCoefficients (fun β : SignedDigitExpansion dep => ((β, false) : IsPlaneNorm dep)) (fun β => (β, true)) (fun β => K.val (z (G.SignedDigitExpansion.slot β))) (K.indexedBlockRow (IsPlaneNorm dep))
def LocalFactorNetworkZeroExtension : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (K : ValueContext A n), K.Admissible6 → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [IndexIntegrality σ] {τ : Type} [Fintype τ] [DecidableEq τ] [IndexIntegrality τ] (f : τ → σ)
  (Z : σ × K.C → IntegerObservable) (a : σ × Fin n → ℝ≥0) (b : τ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i c : ℕ), (∀ α, Loc (Z α)) →
  Function.Injective f → (∀ β, IndexIntegrality.int (f β) = IndexIntegrality.int β) → (∀ β j, a (f β, j) = b (β, j)) →
  (∀ x, x.1 ∉ Set.range f → a x = 0) → K.WittRepresentable (Z ∘ Prod.map f id) (K.indexedBlockRow τ) b y e i c → K.WittRepresentable Z (K.indexedBlockRow σ) a y e i c
def pairedWeightShearInvariance : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (K : ValueContext A n), K.Admissible6 → ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (F : IsPlaneNorm dep × K.C → IntegerObservable)
  (z z' : ι → K.C → ℤ) (s t : SignedDigitExpansion dep → ℝ≥0) (ξ : ℝ≥0) (y : A.M.F) (e : ℝ) (i m : ℕ),
  (∀ β, s β ≤ t β ∨ z (G.SignedDigitExpansion.slot β) = z' (G.SignedDigitExpansion.slot β)) →
  K.WittRepresentable F (shearedCoordinateRows K dep z) (ξ • G.wt dep s t) y e i m → K.WittRepresentable F (shearedCoordinateRows K dep z') (ξ • G.wt dep s t) y e i m
def ProfileRenaming : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (K : ValueContext A n), K.Admissible6 → (∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → IntegerObservable) (z : 𝒜 → ℝ) (i : ℕ), JointLawApproximation Z z 0 →
    (∀ α, K.hXAux ≤ z α) → Fintype.card 𝒜 ≤ K.Q ^ 60 * 2 ^ K.r → 1 ≤ i → K.S.StructuralData Z (i * K.π) ∧ K.S.StructuralData Z (K.π / 4)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ × K.C → IntegerObservable) (z : σ → ℝ), JointLawApproximation Z (K.flipFirstBlock z) 0 → Fintype.card σ ≤ K.Q ^ 15 →
    ((∀ α, K.hXAux ≤ z α) → ∀ i : ℕ, 1 ≤ i → K.S.StructuralData Z (i * K.π)) ∧
    (∀ (α γ : σ) (u : ℤ), α ≠ γ → K.hXAux ≤ z γ → |(u : ℝ)| * Real.exp (z γ + K.hXAux) ≤ Real.exp (z α) →
      ∃ g : finiteRenamingGroup, IsAdapted (renameFamily2 g Z) (map_mem2 (mapEmptyColumn (singleCoordinateShear α γ u)) Z) (K.π / (K.Q : ℝ) ^ 20)) ∧
    ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → K.C → ℤ), SeparatedByPoints top bot → (∀ β, K.hXAux ≤ z (bot β)) →
      (∀ β I, |(c β I : ℝ)| * Real.exp (z (bot β) + K.hXAux) ≤ Real.exp (z (top β) - K.agreeOff I)) →
      ∃ g : finiteRenamingGroup, IsAdapted (renameFamily2 g Z) (map_mem2 (emptyComponentShear top bot c) Z) (K.π / 4)
def representationMetricEstimates : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (K : ValueContext A n), K.Admissible6 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z : 𝒜 → IntegerObservable)
  (w : σ → 𝒜 → A.CoordPolynomial) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' : ℝ) (i i' c c' : ℕ), K.S.StructuralData Z ((10 : ℕ) * K.π) →
  K.WittRepresentable Z w a y e i c → K.WittRepresentable Z w b y' e' i' c' → 10 ≤ i → 10 ≤ i' → c + c' ≤ K.Q ^ 59 → |dist y y' - hRelation3 K.S a b| ≤ e + e' + 1 ∧
  |pairing2 y.centerByFirstMoment y'.centerByFirstMoment - blockMinGramForm K.S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤ e * hRelation3 K.S b 0 + e' * (hRelation3 K.S a 0 + 2 * e) + 1 ∧
  |norm2 y.centerByFirstMoment - hRelation3 K.S a 0| ≤ e ∧ |y.firstMoment| ≤ e ∧ hRelation3 K.S a a = 0
def singleStepContractionLaws : Prop := ∀ {X : Type} [MetricSpace X] [MulAction finiteRenamingGroup X] [IsIsometricSMul finiteRenamingGroup X] {σ : Type} [Fintype σ] (Z : σ → IntegerObservable)
  (pt : X), (∀ α, Loc (Z α)) → HasAdaptedRenamingWithSmallDisplacement Z pt id 0 0 ∧ (∀ φ p δ p' δ', HasAdaptedRenamingWithSmallDisplacement Z pt φ p δ → p ≤ p' → δ ≤ δ' → HasAdaptedRenamingWithSmallDisplacement Z pt φ p' δ') ∧
  (∀ φ φ' p δ p' δ', HasAdaptedRenamingWithSmallDisplacement Z pt φ p δ → HasAdaptedRenamingWithSmallDisplacement Z pt φ' p' δ' → HasAdaptedRenamingWithSmallDisplacement Z pt (φ' ∘ φ) (p + p') (δ + δ')) ∧
  ∀ φ p δ (newPoint : X), HasAdaptedRenamingWithSmallDisplacement Z pt φ p δ → HasAdaptedRenamingWithSmallDisplacement Z newPoint φ p (δ + 2 * dist pt newPoint)
def hasBoundedWittRepresentatives : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (K : ValueContext A n), K.Std → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [IndexIntegrality σ] (Z : σ × K.C → IntegerObservable) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0),
  JointLawApproximation Z (K.flipFirstBlock z) 0 → (∀ α, K.Size2 (IndexIntegrality.int α) (z α)) → Fintype.card σ ≤ K.Q ^ 15 → ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28 →
  ∃ y, K.UniformlyBounded y ∧ K.WittRepresentable Z (K.indexedBlockRow σ) a y (K.invLogPow 60) 100 1 ∧ A.D y ≤ K.affineHeight2 z a + K.invLogPow 60 * K.lam * K.J
def GenericFiberShearLocalFactorNetwork : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (K : ValueContext A n), K.Admissible6 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z : 𝒜 → IntegerObservable)
  (w w' : σ → 𝒜 → A.CoordPolynomial) (α γ : σ) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (N : Fin K.k → ℤ) (g : Fin K.k → finiteRenamingGroup)
  (φ : Fin K.k → (𝒜 → ℤ) → 𝒜 → ℤ), (∀ l, Loc (Z l)) → α ≠ γ → InterlacingTails (fun j => a (α, j)) (fun j => a (γ, j)) →
  Function.Injective N → (∀ v, |N v| ≤ K.k) → K.UniformlyBounded y → K.WittRepresentable Z w a y (K.invLogPow 60) 100 1 → (∀ P, IsFrameAtPrime P w') →
  (∀ v, IsAdapted (renameFamily2 (g v) Z) (map_mem2 (φ v) Z) K.π ∧
    IsRowFormPullback (φ v) w (addRowsWithCoefficients (fun _ : Unit => α) (fun _ => γ) (fun _ => (N v : A.CoordPolynomial)) w')) →
  ∃ C : A.SaturatedFiltration K.k K.ρ₀ K.k N fun v => g v • y, ∑ v, A.D (g v • y) = K.k * A.D y ∧ ∀ s : A.CoordPolynomial, logHouse s ≤ 3 * K.J →
    (∀ v, s ≠ N v) → K.WittRepresentable Z (addRowsWithCoefficients (fun _ : Unit => α) (fun _ => γ) (fun _ => s) w') ((K.k : ℝ≥0) • a) (C.eval2 s)
      (K.k * (2 * K.invLogPow 60)) 99 2
def IntegralRepresentation : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (K : ValueContext A n), K.Admissible6 → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [IndexIntegrality σ] (Z : σ × K.C → IntegerObservable) (z : σ → ℝ) (α γ : σ)
  (a : σ × Fin n → ℝ≥0) (y : A.M.F), JointLawApproximation Z (K.flipFirstBlock z) 0 → (∀ δ, K.hXAux ≤ z δ) → Fintype.card σ ≤ K.Q ^ 15 → α ≠ γ →
  IndexIntegrality.int γ = true → z γ + 2 * K.hXAux ≤ z α → K.UniformlyBounded y → K.WittRepresentable Z (K.indexedBlockRow σ) a y (K.invLogPow 60) 100 1 →
  InterlacingTails (fun j => a (α, j)) (fun j => a (γ, j)) → K.S.ForMostGoodPrimes K.μ fun P => ∀ m : ℕ,
    m * Real.log (P.1 : ℕ) + z γ + K.hXAux ≤ z α → m * Real.log (P.1 : ℕ) ≤ K.J →
    HasAdaptedRenamingWithSmallDisplacement (X := A.X P.1) Z ((A.bracket2 P.1).centeredLift ((m : ℝ≥0) • y)) (mapEmptyColumn (singleCoordinateShear α γ (((P.1 : ℕ) : ℤ) ^ m))) (K.π / (K.Q : ℝ) ^ 20)
      (m * K.invLogPow 59)
def DisjointScaleTransfer : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (K : ValueContext A n), K.Admissible6 → ∀ {𝒮 𝒜 σ : Type} [Fintype 𝒮] [DecidableEq 𝒮] [Fintype 𝒜]
  [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z₀ : 𝒮 → IntegerObservable) (Z : 𝒜 → IntegerObservable) (z₀ : 𝒮 → ℝ) (z : 𝒜 → ℝ) (I₀ I : Finset CoordSlot)
  (w : σ → 𝒮 ⊕ 𝒜 → A.CoordPolynomial) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i c : ℕ), JointLawApproximation (Sum.elim Z₀ Z) (Sum.elim z₀ z) 0 →
  Disjoint I₀ I → (∀ s, DependsOn (Z₀ s) (I₀ : Set CoordSlot)) → (∀ α, DependsOn (Z α) (I : Set CoordSlot)) →
  (∀ P, IsFrameAtPrime P fun α => w α ∘ Sum.inr) → K.WittRepresentable (Sum.elim Z₀ Z) w a y e i c → 2 * c ≤ K.Q ^ 60 →
  ∃ (h : finiteRenamingGroup) (Z' : 𝒜 → IntegerObservable) (I' : Finset CoordSlot), CancelsOnSteps I₀ h ∧ Disjoint I₀ I' ∧
    (∀ α, DependsOn (Sum.elim Z Z' α) (I' : Set CoordSlot)) ∧ (∀ P, IsFrameAtPrime P fun α => splitDoubledWeights w α ∘ Sum.inr) ∧
    JointLawApproximation (Sum.elim Z₀ (Sum.elim Z Z')) (Sum.elim z₀ (Sum.elim z z)) 0 ∧
    K.WittRepresentable (Sum.elim Z₀ (Sum.elim Z Z')) (splitDoubledWeights w) (sumWeightVector a a) (y ⊞₂ h • y) (2 * e + 1) i (2 * c + 1) ∧
    hRelation3 K.S (sumWeightVector a a) 0 = √2 * hRelation3 K.S a 0
def DisjointCopySystem : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (K : ValueContext A n), K.Admissible6 → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [IndexIntegrality σ]
  (Z : σ × K.C → IntegerObservable) (z : σ → ℝ) (I₀ I : Finset CoordSlot) (a : σ × Fin n → ℝ≥0) (y : A.M.F), JointLawApproximation Z (K.flipFirstBlock z) 0 →
  Fintype.card σ ≤ K.Q ^ 15 → Disjoint I₀ I → (∀ α c, c ≠ ∅ → DependsOn (Z (α, c)) (I₀ : Set CoordSlot)) →
  (∀ α, DependsOn (Z (α, ∅)) (I : Set CoordSlot)) → K.WittRepresentable Z (K.indexedBlockRow σ) a y (K.invLogPow 60) 100 1 →
  ∃ (U : ℕ → A.M.F) (h : ℕ → finiteRenamingGroup), (∀ l, CancelsOnSteps I₀ (h l)) ∧ U 0 = y ∧ (∀ l, U (l + 1) = U l ⊞₂ h l • U l) ∧
    ∀ l ≤ K.j₀, K.HasScaledBounds (K.Q ^ 43) (U l) ∧ norm2 (U l).centerByFirstMoment ≤ √2 ^ l * hRelation3 K.S a 0 + 2 ^ l * (2 * K.invLogPow 60)

def upperLengthBound : Prop := ∀ {A : LocalExpansionData} (C J δ X Y : ℝ) (q : Nat.Primes) (Λ p : A.X q) (x : A.M.F)
  (T : A.M.Sub Unit) (R k : ℕ), LocalFiltrationValueLaws A C → 1 ≤ R → k ≤ R → A.isFiniteBasic x → LocalModels.IsIntegerStep x R → A.Generated T → (A.bracket2 q).relativeVolume Λ = 0 →
  (A.bracket2 q).relativeVolume p = 0 → 0 ≤ J → 0 ≤ δ → Real.log (q : ℕ) * dist p Λ ≤ J * (norm2 x.centerByFirstMoment + δ) →
  Real.log (q : ℕ) * (A.bracket2 q).b x Λ + J * pairing2 x.centerByFirstMoment x.centerByFirstMoment - δ * J * norm2 x.centerByFirstMoment ≤ Real.log (q : ℕ) * (A.bracket2 q).b x p →
  -A.localFiltrationValue q Λ (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T) ≤ X → A.localFiltrationValue q Λ x ≤ Y →
  k * A.constrainedValue q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * pairing2 (Filtration2.indicator2 T).centerByFirstMoment x.centerByFirstMoment + (k : ℝ) ^ 2 / 2 + δ * (2 * norm2 x.centerByFirstMoment + k))
def localLiouvilleInequality : Prop := ∀ {A : LocalExpansionData} (C J c errorTerm21 eL eg : ℝ) (q : Nat.Primes) (Λ p : A.X q) (g : finiteRenamingGroup)
  (x x' : A.M.F) (S K : A.M.Sub Unit), LocalFiltrationValueLaws A C → A.Generated S → A.Generated K → (A.bracket2 q).relativeVolume p = 0 → 0 ≤ J →
  (S ⊔ K) ⊓ x.step c ≤ K → S ≤ x'.step 0 →
  (∀ T, T = S ⊔ K ∨ T = S ⊓ K → A.constrainedValue q p T ≤ J * pairing2 (Filtration2.indicator2 T).centerByFirstMoment x.centerByFirstMoment + errorTerm21) →
  (∀ T, A.constrainedValue q Λ T + J * pairing2 (Filtration2.indicator2 T).centerByFirstMoment x.centerByFirstMoment - eL ≤ A.constrainedValue q p T) → Real.log (q : ℕ) * dist (g • p) p ≤ eg →
  A.B.joinDefectAwayFrom q S K ≤ J * c * ValuedLattice.rel S K - A.constrainedValue q (g • Λ) S - A.constrainedValue q Λ K + 4 + 2 * errorTerm21 + 2 * eL + eg +
    J * (dist (g • x) x + 2 * dist x x')

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
