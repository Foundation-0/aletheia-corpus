/- Reading edition
Defines estimates for good primes, frame approximations, filtration geometry, and the
transfer of Witt representations under row shears, sums, and renamings.
-/

import P.NumberFields.I.IntervalDimensionModelSetup

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2 coordinateShear2 SeparatedByPoints)

structure ForMostGoodPrimesLaws {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n) : Prop where
  mono : ∀ {m m' q q'}, S.ForMostGoodPrimes m q → m ≤ m' → (∀ P ∈ S.W, q P → q' P) → S.ForMostGoodPrimes m' q'
  and : ∀ {m m' q q'}, S.ForMostGoodPrimes m q → S.ForMostGoodPrimes m' q' → S.ForMostGoodPrimes (m + m') fun P => q P ∧ q' P
  all : ∀ {ι : Type} (s : Finset ι) (m : ℝ) (r : ι → A.pairConsistencyIndicator → Prop), (∀ i ∈ s, S.ForMostGoodPrimes m (r i)) →
    S.ForMostGoodPrimes (s.card * m) fun P => ∀ i ∈ s, r i P
  exists_of_lt_card : ∀ {m q}, S.ForMostGoodPrimes m q → m < S.card → ∃ P ∈ S.W, q P
  of_forall : ∀ {q}, (∀ P ∈ S.W, q P) → S.ForMostGoodPrimes 0 q
  bound_of_rel : ∀ {f g} {X ε : ℝ}, A.ImportedBelow f g → logWeightedSumBound g X → 0 < ε →
      S.ForMostGoodPrimes (2 * X / ε) fun P => f P ≤ ε
  of_prime : ∀ {g} {X ε : ℝ}, logWeightedSumBound g X → 0 < ε → S.ForMostGoodPrimes (2 * X / ε) fun P => g P.1 ≤ ε
  unit : ∀ (u : A.CoordPolynomial) (X : ℝ), u ≠ 0 → logNorm2 u ≤ X → S.ForMostGoodPrimes (2 * X) fun P => IsUnit (P.2 u)
  ne : ∀ q : Nat.Primes, S.ForMostGoodPrimes 1 fun P => P.1 ≠ q
  depth : ∀ (M : A.CoordPolynomial) (X : ℝ), M ≠ 0 → logNorm2 M ≤ X → S.ForMostGoodPrimes (2 * X) fun P =>
    ∀ (u : A.CoordPolynomial) (G : ℕ), u ∣ M → logNorm2 (u ^ G) = G * logNorm2 u ∧ G * (logNorm2 u - S.logP2) ≤
        logNormAwayFrom P.1 (u ^ G)
def ForMostGoodPrimesLawsHold : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n), ForMostGoodPrimesLaws S
def LogNormAndHouseBounds : Prop := ∀ {F : Type} [Field F] [NumberField F] (x y : 𝓞 F), 0 ≤ logNorm2 x ∧
    logNorm2 x ≤ logHouse x ∧
  logHouse (x * y) ≤ logHouse x + logHouse y ∧ logHouse (x + y) ≤ logHouse x + logHouse y + 1 ∧ logHouse (-x) = logHouse x ∧
           (y ≠ 0 → x ∣ y → logNorm2 x ≤ logNorm2 y) ∧
  (∀ (N : ℤ) (X : ℝ), 0 ≤ X → |(N : ℝ)| ≤ Real.exp X → logHouse (N : 𝓞 F) ≤ X) ∧ 0 ≤ degreeErrorConstant F ∧
  ∀ {ι : Type} [Fintype ι] (f : ι → 𝓞 F) (X : ℝ), 0 ≤ X → (∀ i, logHouse (f i) ≤ X) →
    logHouse (∑ i, f i) ≤ X + Real.log (Fintype.card ι + 1) ∧ logHouse (∏ i, f i) ≤ Fintype.card ι * X
def HeightTransfer2 : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n) (y y' : A.M.F), S.ActiveKeysBounded y → S.ActiveKeysBounded y' →
  A.D (y ⊞₂ y') ≤ A.D y + A.D y' + S.sizeLogCost ∧ 0 ≤ S.levelBounds3 ∧ S.ForMostGoodPrimes S.levelBounds3 fun P =>
      A.B.mapVector P.1 y y' ≤ S.η ∧
    dist (A.reduceFiltration P (y ⊞₂ y')) (A.reduceFiltration P y ⊞₂ A.reduceFiltration P y') ≤ S.translateWitt ∧
    dist y y' ≤ dist (A.reduceFiltration P y) (A.reduceFiltration P y') + S.translateWitt ∧ pairing2 (A.reduceFiltration P y) (A.reduceFiltration P y') ≤
        pairing2 y y' + S.translateWitt ^ 2 / 2
def WeightedBoundEstimates : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] (a b : σ × Fin n → ℝ≥0),
  weightDist S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 ∧ weightDist S a 0 ≤
      √(n * S.κ) * ∑ x, (a x : ℝ) ∧ weightDist S a a = 0
structure PointToModelLaws {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n) (P : A.pairConsistencyIndicator) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ]
    [DecidableEq σ] (w : σ → 𝒜 → A.CoordPolynomial) (E : PrimePowerApproximation A n P 𝒜) : Prop where
  metric : ∀ a b, dist (S.point2 w a P E) (S.point2 w b P E) = weightDist S a b ∧ norm2 (S.point2 w a P E) = weightDist S a 0 ∧
      (S.point2 w a P E).firstMoment = 0 ∧
    pairing2 (S.point2 w a P E) (S.point2 w b P E) = blockMinGramForm S (fun x => (a x : ℝ)) fun x => (b x : ℝ)
  fix : ∀ a (h : finiteRenamingGroup), (∀ α, rename2 h (E α) = E α) → h • S.point2 w a P E = S.point2 w a P E
  sub : ∀ {τ : Type} [Fintype τ] (f : τ → σ) (a : σ × Fin n → ℝ≥0) b, Function.Injective f →
      (∀ β j, a (f β, j) = b (β, j)) →
    (∀ x, x.1 ∉ Set.range f → a x = 0) → IsFrameAtPrime P (w ∘ f) ∧ S.point2 w a P E = S.point2 (w ∘ f) b P E
  shearMatrix : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → A.CoordPolynomial), SeparatedByPoints top bot →
      IsFrameAtPrime P (addRowsWithCoefficients top bot c w) ∧
    ∀ a : σ × Fin n → ℝ≥0, (∀ β, c β = 0 ∨ ∀ l, tailWeight (fun j => a (top β, j)) l ≤
        tailWeight (fun j => a (bot β, j)) l) →
      S.point2 (addRowsWithCoefficients top bot c w) a P E = S.point2 w a P E
  clip : ∀ a (x : ℝ≥0), 0 < x → dist ((S.point2 w a P E).truncate2 x) (S.point2 w a P E) ≤ 2 * weightDist S a 0 ^ 2 / x
def ModelPointGeometry : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n) (P : A.pairConsistencyIndicator) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (w : σ → 𝒜 → A.CoordPolynomial) (E : PrimePowerApproximation A n P 𝒜), P ∈ S.W → IsFrameAtPrime P w → Uniform2 (fun ω α => E α ω) →
      PointToModelLaws S P w E
structure FrameApproximationAtPrimeLaws {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n) (P : A.pairConsistencyIndicator) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ]
    [DecidableEq σ] (Z : 𝒜 → IntegerObservable) (w : σ → 𝒜 → A.CoordPolynomial) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) :
        Prop where
  controlled_approx_of_same_point : ∀ y' e' p', dist y' y + e ≤ e' → p' ≤ p → S.IsFrameApproximationAtPrime P Z w a y' e' p'
  smul : ∀ x : ℝ≥0, S.IsFrameApproximationAtPrime P Z w (x • a) (x • y) (x * e) p
  box : ∀ b y' e' t, S.IsFrameApproximationAtPrime P Z w b y' e' p →
      dist (A.reduceFiltration P (y ⊞₂ y')) (A.reduceFiltration P y ⊞₂ A.reduceFiltration P y') ≤ t →
    S.IsFrameApproximationAtPrime P Z w (a + b) (y ⊞₂ y') (e + e' + t) p
  carry : ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (Z' : 𝒜' → IntegerObservable) (φ : (𝒜' → ℤ) → 𝒜 → ℤ)
      (w' : σ → 𝒜' → A.CoordPolynomial) (g : finiteRenamingGroup)
    (p' : ℝ), (∀ α, Loc (Z α)) → IsAdapted (renameFamily2 g Z) (map_mem2 φ Z') p' → IsRowFormPullback φ w w' →
        S.IsFrameApproximationAtPrime P Z' w' a (g • y) e (p - p')
  reset : ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (Z' : 𝒜' → IntegerObservable) (φ : (𝒜 → ℤ) → 𝒜' → ℤ)
      (w' : σ → 𝒜' → A.CoordPolynomial) (g : finiteRenamingGroup)
    (p' p'' : ℝ), (∀ α, Loc (Z α)) → (∃ E : PrimePowerApproximation A n P 𝒜, ModApprox ((P.1 : ℕ) ^ n) Z E p) →
        IsAdapted (renameFamily2 g (map_mem2 φ Z)) Z' p' →
    IsRowFormPullback φ w' w → p + p' + p'' ≤ 1 / 2 →
    S.IsFrameApproximationAtPrime P Z' w' a (g • y) (e + (∑ x, (a x : ℝ)) * Fintype.card 𝒜' * S.entropyErrorBound (p + p' + p'')) p''
def FrameApproximationLawsHold : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n) (P : A.pairConsistencyIndicator) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (Z : 𝒜 → IntegerObservable) (w : σ → 𝒜 → A.CoordPolynomial) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ), P ∈ S.W →
      S.IsFrameApproximationAtPrime P Z w a y e p →
  FrameApproximationAtPrimeLaws S P Z w a y e p
def CoordinateShiftProfileEstimates : Prop := ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → IntegerObservable) (z : 𝒜 → ℝ) (x : ℝ),
    JointLawApproximation Z z 0 →
  (∀ {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n), (∀ α, x ≤ z α) →
      S.StructuralData Z (2 * Fintype.card 𝒜 * Real.exp (n * S.logP2 - x))) ∧
  ∀ (s : Set 𝒜) (f : (𝒜 → ℤ) → 𝒜 → ℤ), (∀ α, DependsOn (fun v => f v α) sᶜ) →
      (∀ v, ∀ α ∉ s, f v α = 0) →
    (∀ v : 𝒜 → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) → ∀ α, |(f v α : ℝ)| ≤ Real.exp (z α - x)) →
    ∃ g : finiteRenamingGroup, IsAdapted (renameFamily2 g Z) (map_mem2 (fun v => v + f v) Z) (2 * Fintype.card 𝒜 * Real.exp (-x))
def ScaledSumProfileEstimates : Prop := ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 ⊕ 𝒜 → IntegerObservable) (z z₁ : 𝒜 → ℝ)
    (u : ℕ) (x : ℝ), 0 < u →
  0 ≤ x → JointLawApproximation Z (Sum.elim z₁ fun α => z α - Real.log u) 0 →
      (∀ α, Real.log u + x ≤ z₁ α ∧ z₁ α + x ≤ z α) →
  JointLawApproximation (map_mem2 (fun v α => v (.inl α) + u * v (.inr α)) Z) z (20 * Fintype.card 𝒜 * Real.exp (-x))
def WeightedPairingAndNormEstimates : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (Z : 𝒜 → IntegerObservable) (w : σ → 𝒜 → A.CoordPolynomial) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' : ℝ),
      S.StructuralData Z p → S.ActiveKeysBounded y → S.ActiveKeysBounded y' →
  S.IsWittRepresentation Z w a y e p m → S.IsWittRepresentation Z w b y' e' p m' → m + m' + S.levelBounds3 < S.card →
  |dist y y' - weightDist S a b| ≤ e + e' + S.translateWitt ∧ |pairing2 y.centerByFirstMoment y'.centerByFirstMoment - blockMinGramForm S (fun x => (a x : ℝ)) fun x =>
      (b x : ℝ)| ≤
    e * weightDist S b 0 + e' * (weightDist S a 0 + 2 * e) + S.translateWitt ^ 2 / 2 ∧ |norm2 y.centerByFirstMoment - weightDist S a 0| ≤
        e ∧ |norm2 y - weightDist S a 0| ≤ e ∧ |y.firstMoment| ≤ e
def RepresentationDistanceTransfer : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] [DecidableEq σ] {ι : Type} [Fintype ι]
  (Z : 𝒜 → IntegerObservable) (w : σ → 𝒜 → A.CoordPolynomial) (a : ι → σ × Fin n → ℝ≥0) (y : ι → A.M.F) (R : ℕ) (D e : ι → ℝ)
  (p m : ℝ),
  (∀ i, A.AdmissibleData R (D i) (y i)) → Fintype.card ι * R ≤ S.depth5 → ∑ i, (D i + S.sizeLogCost) ≤ S.Db →
  S.ForMostGoodPrimes m (fun P => IsFrameAtPrime P w ∧ ∀ i, S.IsFrameApproximationAtPrime P Z w (a i) (y i) (e i) p) →
  ∃ x, A.AdmissibleData (Fintype.card ι * R) (∑ i, (D i + S.sizeLogCost)) x ∧
    S.IsWittRepresentation Z w (∑ i, a i) x (∑ i, (e i + S.translateWitt)) p (m + Fintype.card ι * S.levelBounds3)
def GenericFiberReductionEstimate : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n) {k R H : ℕ} {N : Fin k → ℤ}
    {z : Fin k → A.M.F} (C : A.SaturatedFiltration k R H N z)
  (s : A.CoordPolynomial) (X T : ℝ), (∀ v, s ≠ N v) → 2 * H < S.pmin → ∑ v, A.D (z v) + boxErrorTerm S.c₀ k R H ≤
      X → logHouse s + H + 1 ≤ T →
  S.ForMostGoodPrimes (4 * (k * R) * X / S.η + 2 * k * T) fun P =>
      Function.Injective (fun v => (N v : ZMod P.1)) ∧
    (∀ v, IsUnit (P.2 s - (N v : ResidueClosureWittVectors P.1))) ∧ dist (A.reduceFiltration P (C.eval2 s))
      (perfectFieldFiltration P.1 (fun v => residueProjectivePoint (N v : ZMod P.1)) (fun v => A.reduceFiltration P (z v)) (wittResiduePoint (P.2 s))) ≤
               √(4 * (k * R) * S.η)
def RowShearEstimates : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
  (Z : 𝒜 → IntegerObservable) (w : σ → 𝒜 → A.CoordPolynomial) (a : σ × Fin n → ℝ≥0) (top bot : B → σ) {k R H : ℕ}
  {N : Fin k → ℤ} {z : Fin k → A.M.F}
  (C : A.SaturatedFiltration k R H N z) (s : A.CoordPolynomial) (e p m X T μ : ℝ), Function.Injective (Sum.elim top bot) →
  (∀ β, InterlacingTails (fun j => a (top β, j)) fun j => a (bot β, j)) →
  ∑ β, (weightedLevelMass n S.κ (fun j => a (top β, j)) - weightedLevelMass n S.κ fun j => a (bot β, j)) ≤ μ →
      (∀ v, s ≠ N v) → 2 * H < S.pmin →
  ∑ v, A.D (z v) + boxErrorTerm S.c₀ k R H ≤ X → logHouse s + H + 1 ≤ T →
  S.ForMostGoodPrimes m (fun P => IsFrameAtPrime P w ∧ ∀ v, S.IsFrameApproximationAtPrime P Z (addRowsWithCoefficients top bot (fun _ => N v) w) a (z v) e p) →
  S.IsWittRepresentation Z (addRowsWithCoefficients top bot (fun _ => s) w) ((k : ℝ≥0) • a) (C.eval2 s)
      (k * e + √(4 * (k * R) * S.η) + √(2 * k * μ)) p
    (m + (4 * (k * R) * X / S.η + 2 * k * T))

structure NearFixedApproxLaws {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    (F : 𝒜 → IntegerObservable) : Prop where
  rep : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (w : σ → 𝒜 → A.CoordPolynomial) a y e p m,
      S.IsWittRepresentation F w a y e p m → S.HasModApproxInvariantApprox F y e p m
  mono : ∀ y e p m e' p' m', S.HasModApproxInvariantApprox F y e p m → e ≤ e' → p' ≤ p → m ≤ m' → S.HasModApproxInvariantApprox F y e' p' m'
  box : ∀ y y' e e' p m m', S.HasModApproxInvariantApprox F y e p m → S.HasModApproxInvariantApprox F y' e' p m' → S.ActiveKeysBounded y → S.ActiveKeysBounded y' →
    S.HasModApproxInvariantApprox F (y ⊞₂ y') (e + e' + S.translateWitt) p (m + m' + S.levelBounds3)
  comp : ∀ y e p m (φ : ℝ → ℝ) (hφ : Filtration2.MonotoneWithLinearGrowth φ), LipschitzWith 1 φ → S.HasModApproxInvariantApprox F y e p m →
      S.HasModApproxInvariantApprox F (Filtration2.comp φ hφ y) e p m
  move : ∀ (φ ψ : (𝒜 → ℤ) → 𝒜 → ℤ) (g : finiteRenamingGroup) y e p p' m, (∀ α, Loc (F α)) →
      IsAdapted (renameFamily2 g F) (map_mem2 φ F) p' → IsRightInvertible ψ →
    (∀ v, ψ (φ v) = v) → S.HasModApproxInvariantApprox F y e (p + p') m → S.HasModApproxInvariantApprox F (g⁻¹ • y) e p m
  sym : ∀ I (g : finiteRenamingGroup) y e p m m', S.HasModApproxInvariantApprox F y e p m → S.GridBoundary I F g p m' →
      S.HasIndependentInvariantApprox I (g • y) (2 * (norm2 y.centerByFirstMoment + e)) e (m + m')
def NearFixedApproxLawsHold : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    (F : 𝒜 → IntegerObservable), NearFixedApproxLaws S F
def EquivariantRenamingTransfer : Prop := ∀ {K : Type} [Field K] (W : EquivariantModel K) {Γ : Type} (E : SampleDomain → Γ)
    (x : W.M.F) (δ : ℝ), Loc E →
  (∀ h : finiteRenamingGroup, rename2 h E = E → h • x = x) → (∀ g : finiteRenamingGroup, Indep (rename2 g E) E → dist x (g • x) ≤ δ) →
  (∀ h : finiteRenamingGroup, dist x (h • x) ≤ 2 * δ) ∧ ∀ g g' : finiteRenamingGroup, Indep (rename2 g E) E →
    Indep (rename2 g' (PrimeCoordinates.pair2 (rename2 g E) E)) (PrimeCoordinates.pair2 (rename2 g E) E) →
        dist (x ⊞₂ g • x) (g' • (x ⊞₂ g • x)) ≤ √2 * δ
def LevelStepLifting2 : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n) (I : Finset CoordSlot) (y : A.M.F)
    (δ e m : ℝ), S.ActiveKeysBounded y → S.HasIndependentInvariantApprox I y δ e m →
  (∃ g : finiteRenamingGroup, E.HasBoundedFibers.IsRenamingAwayFrom I g ∧ S.HasIndependentInvariantApprox I (y ⊞₂ g • y) (√2 * δ) (2 * e + S.translateWitt) (m + S.levelBounds3)) ∧
  (m + S.levelBounds3 < S.card → ∀ h : finiteRenamingGroup, dist y (h • y) ≤ 2 * δ + 2 * e + S.translateWitt)
def IteratedLevelLifting : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n) (I : Finset CoordSlot) (Φ : A.M.F → ℝ)
    {j₀ : ℕ} (h : Fin j₀ → finiteRenamingGroup) (a₀ a₁ a' μ : ℝ),
  S.FunctionalBounds I Φ h a₀ a₁ a' μ → 0 ≤ a₀ → 0 ≤ a₁ → 0 ≤ a' → 0 ≤ μ →
      ∀ (j : ℕ) (y : A.M.F) (ρ : ℕ) (D δ e m : ℝ), A.AdmissibleData ρ D y →
  2 ^ j * ρ ≤ S.depth5 → 2 ^ j * (D + S.sizeLogCost) ≤ S.Db → S.HasIndependentInvariantApprox I y δ e m → 0 ≤ δ → 0 ≤ e →
      m + (j + 1) * S.levelBounds3 < S.card →
  Φ y ≤ (a₀ + j * a') * norm2 y.centerByFirstMoment + a₁ * (2 * δ / √2 ^ j + 2 * (e + S.translateWitt)) + μ
def BusemannDistance : Prop := ∀ {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : FiltrationPlace 𝔏) (x x' T : Filtration2 𝔏) (c : ℝ),
  v.b x' (v.centeredLift x) - pairing2 x.centerByFirstMoment x'.centerByFirstMoment ≤ c → v.b x (v.centeredLift x') - pairing2 x'.centerByFirstMoment x.centerByFirstMoment ≤ c →
  (v.b T (v.centeredLift x) + v.b T (v.centeredLift x')) / 2 - norm2 T.centerByFirstMoment * √(2 * c + norm2 x.centerByFirstMoment * √c) ≤
      v.b T (v.centeredLift ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x')))

end ArithmeticCore.NumberFields.SlopeEstimates
