/- Reading edition
Defines scale-dependent rational lift conditions, coordinate support restrictions,
approximate invariance under box renamings, and a linear bound for lifting box laws.
-/

module
public import P.PrimeCoordinates.H.HeightTransferPushforwardsAndBoxEstimates
public import P.Arithmetic.E.ExplicitScaleRegimeBounds
public import P.PrimeCoordinates.S.ScaleRegimePrimeApproximation
public import P.PrimeCoordinates.R.RationalLiftAndBoxApproximationConditions

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
variable [ArithmeticCore.Scales.logT]
open MetricCone
variable {A : ArithmeticModel} (d : DegreeTheory A) (n C₀ : ℕ)
def _root_.ArithmeticCore.Scales.HasBoundedInputLifts (j a c : ℕ) : Prop := ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ (𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s) (V : SampleDomain → ℤ), HasUniformPrimePowerApproximations s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.budget n C₀ (ex n j)) →
  ∃ y, IsRat d y ((ArithmeticCore.Scales.tOfScale s) + 1) (s.lam ^ c) ∧ ArithmeticCore.Scales.GoodApprox 𝒮 ((ArithmeticCore.Scales.invLogPow s) a) ((ArithmeticCore.Scales.invLogPow s) a) y (fun p => (𝒮 p).T.G j) V
variable {n C₀}
structure _root_.ArithmeticCore.Scales.OffCoordinateLift {s : Sc} (𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s) {j : ℕ} (B : BudgetBox s n C₀ j) (G : A.M.F) (ε D : ℝ) : Prop where
  rat : IsRat d G ((ArithmeticCore.Scales.tOfScale s) + 1) D
  lift : ArithmeticCore.Scales.GoodApprox 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (lift2 B.Y)
  off : ∃ I, SupportedOn I G ∧ digitIndex (s.budget n C₀ (ex n j + 1)) B.firstIndex ∉ I
structure _root_.ArithmeticCore.Scales.SumProductState {s : Sc} (𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s) {j : ℕ} (B : BudgetBox s n C₀ j) (y : A.M.F) (R D ε : ℝ) : Prop where
  rat : IsRat d y R D
  hDistLeInvLamSq : dist y (stabilizerProj B.X y) ≤ s.invLambdaPow 2
  shadow : ForMostGoodPrimes ε fun p => ∃ yo, TowerApproxBounds (𝒮 p).T j (ε * s.lam) yo ∧ IsBoundedBy (yo B.X) R ∧
    dist (A.reduceFiltration p.1 y) ((𝒮 p).pushforward (yo B.X)) ≤ ε * s.lam
def _root_.ArithmeticCore.Scales.HasLabelSymmetry {s : Sc} {j : ℕ} (B : BudgetBox s n C₀ j) (y G : A.M.F) (ς e : ℝ) : Prop :=
  ForMostGoodPrimes ς fun p : PrimeInDyadicInterval C₀ s.J => dist (B.g p.1 • (A.reduceFiltration p.1 y ⊞₂ upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam • A.reduceFiltration p.1 G))
    (A.reduceFiltration p.1 y ⊞₂ upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam • A.reduceFiltration p.1 G) ≤ e
variable (n C₀)
def _root_.ArithmeticCore.Scales.ExplicitAbc (j a c : ℕ) : Prop := ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ 𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 3) (s.lam ^ c) ∧ ForMostGoodPrimes ((ArithmeticCore.Scales.invLogPow s) a) fun p => ∃ yo, TowerApproxBounds (𝒮 p).T j ((ArithmeticCore.Scales.invLogPow s) a * s.lam) yo ∧
    ApproxPrimeShift (𝒮 p).T s j ((ArithmeticCore.Scales.invLogPow s) a * s.lam) (s.budget n C₀ (ex n j)) yo ∧
    dist (A.reduceFiltration p.1 y) ((𝒮 p).pushforward (yo (coord2 (s.budget n C₀ (ex n j + 1)) l))) ≤ (ArithmeticCore.Scales.invLogPow s) a * s.lam
def _root_.ArithmeticCore.Scales.HasUniformCoordinateApproximation (j a c : ℕ) : Prop := ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ 𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 4) (s.lam ^ c) ∧ ForMostGoodPrimes ((ArithmeticCore.Scales.invLogPow s) a) fun p => ∃ yh, TowerSandwichBounds (𝒮 p).T j ((ArithmeticCore.Scales.invLogPow s) a * s.lam) yh ∧
    ∀ E, PrimePowerApproximation s E (lift2 (coord2 (s.budget n C₀ (ex n (j + 1) + 1)) l)) →
      dist (A.reduceFiltration p.1 y) ((𝒮 p).pushforward (yh E)) ≤ (ArithmeticCore.Scales.invLogPow s) a * s.lam
def _root_.ArithmeticCore.Scales.FourPointHypotheses (j a c : ℕ) : Prop := ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ 𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 5) (s.lam ^ c) ∧
    ArithmeticCore.Scales.GoodApprox 𝒮 ((ArithmeticCore.Scales.invLogPow s) a) ((ArithmeticCore.Scales.invLogPow s) a * s.lam) y (fun p => (𝒮 p).T.q j) (lift2 (coord2 (s.budget n C₀ (ex n (j + 1) + 1)) l))
variable {n C₀}
def _root_.ArithmeticCore.Scales.HasBoxLawLifts {s : Sc} (𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s) (x : ∀ p : PrimeInDyadicInterval C₀ s.J, (SampleDomain → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F)
    (z ε D : ℝ) : Prop :=
  ∀ L, BoxLaw s.J z L → ∃ y, IsRat d y ((ArithmeticCore.Scales.tOfScale s) + 1) D ∧ ArithmeticCore.Scales.GoodApprox 𝒮 ε ε y x L
def _root_.ArithmeticCore.Scales.residueRatio (s : Sc) : ℝ := (1 + 3 / √(ArithmeticCore.Scales.tOfScale s)) * lo (ArithmeticCore.Scales.etaOfScale s) s.lam * windowLogWidth (ArithmeticCore.Scales.etaOfScale s)
variable (n C₀)
def _root_.ArithmeticCore.Scales.HasLinearBoxLiftBound (C₁ : ℝ) (j a c : ℕ) : Prop := ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ (𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s) (z : ℝ), 10 * s.logSizeBound n C₀ ≤ z →
  z ≤ C₁ * s.J → ArithmeticCore.Scales.HasBoxLawLifts d 𝒮 (fun p => (𝒮 p).T.G j) z ((ArithmeticCore.Scales.invLogPow s) a) ((ArithmeticCore.Scales.residueRatio s) * j * z + s.lam ^ c)
end AuxiliaryTheory.PrimeCoordinates
