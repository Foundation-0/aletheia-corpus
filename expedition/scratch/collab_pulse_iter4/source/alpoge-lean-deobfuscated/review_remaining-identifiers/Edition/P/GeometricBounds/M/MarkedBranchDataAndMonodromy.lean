/- Reading edition
Defines extended branch data incorporating marked points and formulates compatibility,
local degeneration, and monodromy conditions for families of marked plane presentations.
-/

import P.GeometricBounds.M.MilnorWoodStepStatements
import P.GeometricBounds.M.MarkedPlaneFamiliesAndLogGrowth
import P.GeometricBounds.M.MonodromyStepInterface

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace ArithmeticCore.MilnorWood2.StepBounds
open Order Monodromy RootMonodromy Complex

variable {k d n : ℕ}

def markedPolynomialCoeff (D : ℕ) (u : MarkedPlanePresentation k d n) (i : Fin D) : ℂ := (monicPolyOfCoeffs u.1.2 * ∏ i, (X - C (u.2 i).1)).coeff i

abbrev AdmissibleParameters2 (k d n : ℕ) : Type := {u : MarkedPlanePresentation k d n // u.Good}

def AdmissibleParameters2.toRootMonodromyGood (u : AdmissibleParameters2 k d n) : RootMonodromy.Good k d := ⟨u.1.1, u.2.1⟩

def IsRightLimitSheet (S : Frame k d) (u : WeightedPlaneAndMonicCoefficients k d) (z : ℂ × ℂ) (v : Fin k) : Prop :=
  Tendsto (fun b => S.Y v (u, b, z.1.im)) (𝓝[>] z.1.re) (𝓝 z.2)

def CombinedPolynomialProperties : Prop := ∀ k d n D : ℕ, 0 < k → D = d + n → AnalyticOnNhd ℂ (markedPolynomialCoeff D : MarkedPlanePresentation k d n → _) univ ∧
  ∀ u : MarkedPlanePresentation k d n, monicPolyOfCoeffs (markedPolynomialCoeff D u) = monicPolyOfCoeffs u.1.2 * ∏ i, (X - C (u.2 i).1) ∧ (u.Good → (monicPolyOfCoeffs (markedPolynomialCoeff D u)).Separable) ∧
    ∀ (κ : ℂ) (y : Fin D → ℂ), monicPolyOfCoeffs (markedPolynomialCoeff D u) = ∏ i, (X - C (y i)) →
      monicPolyOfCoeffs (markedPolynomialCoeff D (u.scale_transfer_props κ)) = ∏ i, (X - C (κ ^ k * y i))

def MarkedScalingProperties : Prop := ∀ k d n : ℕ, AnalyticOnNhd ℂ (fun w : ℂ × MarkedPlanePresentation k d n => w.2.scale_transfer_props w.1) univ ∧
  ∀ (u : MarkedPlanePresentation k d n) (κ : ℂ), u.scale_transfer_props 1 = u ∧ (∀ κ', u.scale_transfer_props (κ' * κ) = (u.scale_transfer_props κ).scale_transfer_props κ') ∧
    (κ ≠ 0 → ((u.scale_transfer_props κ).MatchedGenerated ↔ u.MatchedGenerated) ∧ ((u.scale_transfer_props κ).Good ↔ u.Good) ∧ ((u.scale_transfer_props κ).ImportedGeneralCase ↔ u.ImportedGeneralCase)) ∧
    (‖κ‖ = 1 → ∀ v : ℂ → MarkedPlanePresentation k d n, MarkedPlanePresentation.HasSeparatedExceptionalFiber (fun s => (v s).scale_transfer_props κ) → MarkedPlanePresentation.HasSeparatedExceptionalFiber v)

def RightLimitSheetStability : Prop := ∀ (k d : ℕ) (S : Frame k d) (u : WeightedPlaneAndMonicCoefficients k d), 0 < k → ∀ z ∈ u.separableRootLocus univ,
  (∃! v, IsRightLimitSheet S u z v) ∧ ∀ v, IsRightLimitSheet S u z v → ∀ᶠ b in 𝓝[>] z.1.re, ∀ᶠ w in 𝓝 (u, z), w.2 ∈ w.1.separableRootLocus univ →
    ∀ v', IsRightLimitSheet S w.1 w.2 v' → ∀ᶠ b' in 𝓝[>] w.2.1.re, IsSeparableRectangle w.1 b' b w.2.1.im ∧ S.M w.1 b' b w.2.1.im v' = v

structure MarkedBranchData (k d n : ℕ) extends GaloisBasis k (d + 2) where
  R' : RootTrackingData (d + n + 2)
  all : AdmissibleParameters2 k (d + 2) n → SeparableCoeffs (d + n + 2)
  all_eq : ∀ u, (all u).1 = markedPolynomialCoeff _ u.1
  j : AdmissibleParameters2 k (d + 2) n → Fin (d + 2) ↪o Fin (d + n + 2)
  m : AdmissibleParameters2 k (d + 2) n → Fin n → Fin (d + n + 2)
  ε' : AdmissibleParameters2 k (d + 2) n → Fin (d + n + 2) → Sym2 (Fin k)
  branch : ∀ u i, R'.y (all u) (j u i) = R.y u.toRootMonodromyGood.degreeSteps i
  point : ∀ u i, R'.y (all u) (m u i) = (u.1.2 i).1 ∧ ∃ v, IsRightLimitSheet S u.1.1 (u.1.2 i) v ∧ ε' u (m u i) = s(v, v)
  cover : ∀ u p, p ∉ range (j u) ↔ p ∈ range (m u)
  extend : ∀ u, IsDiagonalExtension (j u) (ε u.toRootMonodromyGood) (ε' u)

def MarkedBranchDataExistence : Prop := ∀ k d n : ℕ, 0 < k → k ≤ d + 2 → Nonempty (MarkedBranchData k d n)

open Classical in
def MarkedBranchTransportProperties : Prop := ∀ (k d n : ℕ) (Q : MarkedBranchData k d n), Continuous Q.all ∧ ∀ u, IsFullPowerTransitive (Q.ε' u) ∧
  (∀ v, ¬IsPeriodic2 (Q.ε u.toRootMonodromyGood) .univ v ∧ ¬IsPeriodic2 (Q.ε' u) .univ v) ∧ ∀ a b h v, IsSeparableRectangle u.1.1 a b h → Q.S.M u.1.1 a b h v =
    walkEndpoint (Q.ε' u) v (subsetWord {p | (Q.R'.y (Q.all u) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all u) p).im < h})

def MarkedBranchCompatibility : Prop := ∀ (k d n : ℕ) (Q : MarkedBranchData k d n),
  (∀ u, ∀ᶠ u' in 𝓝 u, IsLabelingIsomorphism (Q.R'.K (Q.all u) (Q.all u')) (Q.ε' u) (Q.ε' u')) ∧ ∀ (x : ℝ → AdmissibleParameters2 k (d + 2) n) φ,
    Continuous x → IsRegularAlong Q.R'.K (Q.all ∘ x) φ → IsLabelingIsomorphism φ (Q.ε' (x 0)) (Q.ε' (x (2 * Real.pi)))

def MarkedBranchData.MonodromyControl (Q : MarkedBranchData k d n) (A : TowerConstants2 (AdmissibleParameters2 k (d + 2) n)) (Ω : Set (AdmissibleParameters2 k (d + 2) n)) (v : Fin k) : Prop :=
  IsClopen Ω ∧ ∀ (x : ℝ → AdmissibleParameters2 k (d + 2) n) φ g, Continuous x → x 0 ∈ Ω → IsRegularAlong Q.R'.K (Q.all ∘ x) φ → hasLiftWithMonodromy A x g →
    (g = 1 ↔ FixesLifts φ (Q.ε' (x 0))) ∧ ∀ w (l : ℤ), NotInPowerOrbit (Q.ε' (x 0)) .univ v w →
      φ w = (subsetWord .univ ^ (k * l))⁻¹ * w * subsetWord .univ ^ (k * l) → ∃ b, ∀ t, A.c t (g • b) = A.c t b - l

def LocalMonodromyTowerExistence : Prop := ∀ (k d n : ℕ) (Q : MarkedBranchData k d n) u v, ∃ A Ω, u ∈ Ω ∧ Q.MonodromyControl A Ω v

def SplitDataWithMarkedPoints (u : MarkedPlanePresentation k d n) (L : ℕ) (a : ℕ → ℝ) (β : ℕ → ℂ) : Prop := IsExceptionalStripPartition u.1 L a β ∧ ∀ i, ∃ t < L, (u.2 i).1 = β t

def RotatedMarkedCutExistence : Prop := ∀ (k d n : ℕ) (u : MarkedPlanePresentation k d n), 0 < k → ∃ (η : ℝ) (L : ℕ) (a : ℕ → ℝ) (β : ℕ → ℂ),
  SplitDataWithMarkedPoints (u.scale_transfer_props (exp (η * I))) L a β

def IsColumnAssignment (y : Fin d → ℂ) (L : ℕ) (a : ℕ → ℝ) (col : Fin d → ℕ) : Prop :=
  Monotone col ∧ ∀ i, col i < L ∧ (y i).re ∈ Ioo (a (col i)) (a (col i + 1))

def ColumnProductMonodromyInvariance : Prop := ∀ (d : ℕ) (R : RootTrackingData d) (x : ℝ → SeparableCoeffs d) L (a : ℕ → ℝ) col φ, StrictMono a → Continuous x →
  (∀ θ, ∃ col', IsColumnAssignment (R.y (x θ)) L a col') → IsColumnAssignment (R.y (x 0)) L a col → IsRegularAlong R.K x φ → ∀ t,
    φ (subsetWord {i | col i ≤ t}) = subsetWord {i | col i ≤ t} ∧ φ (subsetWord {i | col i = t}) = subsetWord {i | col i = t}

def LocallyAtSplitParameters (P : ∀ {k d n : ℕ}, MarkedBranchData k d n → MarkedPlanePresentation k (d + 2) n → ℕ → (ℕ → ℝ) → (ℕ → ℂ) → AdmissibleParameters2 k (d + 2) n → Prop) :
    Prop := ∀ (k d n : ℕ) (Q : MarkedBranchData k d n) u₀ L a β, SplitDataWithMarkedPoints u₀ L a β → ∃ O ∈ 𝓝 u₀, ∀ u, u.1 ∈ O → P Q u₀ L a β u

def NearbyMarkedColumnProperties : Prop := LocallyAtSplitParameters fun Q u₀ L a β u => (∃ col, IsColumnAssignment (Q.R'.y (Q.all u)) L a col) ∧
  ∀ col, IsColumnAssignment (Q.R'.y (Q.all u)) L a col → IsMonotoneRootStripAssignment Q.R u.toRootMonodromyGood L a (col ∘ Q.j u) ∧
    (∀ i, β (col (Q.m u i)) = (u₀.2 i).1) ∧
    ∀ t < L, (u₀.1.HasTotalMultiplicity (β t) ↔ ∀ v, IsPeriodic2 (Q.ε u.toRootMonodromyGood) {i | col (Q.j u i) = t} v)

def SameOrbitForcesMarkedPointEquality : Prop := LocallyAtSplitParameters fun Q u₀ L a _ u => ∀ col t i i', IsColumnAssignment (Q.R'.y (Q.all u)) L a col → col (Q.m u i) = t →
  col (Q.m u i') = t → ∀ v ∈ Q.ε' u (Q.m u i), ∀ g ∈ sub2 {p | col p = t}, walkEndpoint (Q.ε' u) v g ∈ Q.ε' u (Q.m u i') →
    u₀.2 i = u₀.2 i'

def EqualSimplePointsGiveEqualLabels : Prop := LocallyAtSplitParameters fun Q u₀ _ _ _ u => ∀ i i', (u₀.1.F (u₀.2 i).1).Separable → u₀.2 i = u₀.2 i' →
  Q.ε' u (Q.m u i) = Q.ε' u (Q.m u i')

def ColumnClosureCriterion : Prop := LocallyAtSplitParameters fun Q u₀ L a _ u => ∀ col, IsColumnAssignment (Q.R'.y (Q.all u)) L a col →
  (u₀.MatchedGenerated → ∀ p v, IsPeriodic2 (Q.ε' u) (colorClass col p) v) ∧ (u₀.ImportedGeneralCase → (∀ p v, IsPeriodic2 (Q.ε' u) (colorClass col p) v) → u₀.MatchedGenerated)

def AdaptedColumnPrefixExistence : Prop := ∀ (k d n : ℕ) (Q : MarkedBranchData k d n) (u : ℂ → MarkedPlanePresentation k (d + 2) n) L a β v, ContinuousAt u 0 →
  SplitDataWithMarkedPoints (u 0) L a β → ¬MarkedPlanePresentation.HasSeparatedExceptionalFiber u → ∀ᶠ s in 𝓝 (0 : ℂ), ∀ w col, w.1 = u s → IsColumnAssignment (Q.R'.y (Q.all w)) L a col →
    ∃ l t : ℕ, NotInPowerOrbit (Q.ε' w) .univ v (subsetWord .univ ^ l * subsetWord {p | col p ≤ t})

def ForAllLocalMonodromyTowers (P : ∀ {k d n : ℕ}, TowerConstants2 (AdmissibleParameters2 k d n) → Set (AdmissibleParameters2 k d n) → Prop) : Prop :=
  ∀ (k d n : ℕ) (Q : MarkedBranchData k d n) A Ω v, Q.MonodromyControl A Ω v → P A Ω

def LocalTrivialMonodromy : Prop := ForAllLocalMonodromyTowers fun {k d n} A Ω => ∀ u₀ : MarkedPlanePresentation k d n, u₀.MatchedGenerated → ∃ O ∈ 𝓝 u₀,
  ∀ x g, x 0 ∈ Ω → (∀ θ, (x θ).1 ∈ O) → hasLiftWithMonodromy A x g → g = 1

def MonodromyHomotopyTransfer : Prop := ForAllLocalMonodromyTowers fun {k d n} A Ω => ∀ (H : ℝ × ℂ → MarkedPlanePresentation k d n) x x' g, Continuous H →
  (∀ w, (H w).MatchedGenerated) → (∀ l, H (2 * Real.pi, l) = H (0, l)) →
  (∀ θ, {l | ¬(H (θ, l)).Good}.Finite ∧ (x θ).1 = H (θ, 0) ∧ (x' θ).1 = H (θ, 1)) → x 0 ∈ Ω → hasLiftWithMonodromy A x g →
    x' 0 ∈ Ω ∧ hasLiftWithMonodromy A x' g

def ScaledCircleMonodromyShift : Prop := ForAllLocalMonodromyTowers fun {k d n} A Ω => ∀ (u : ℂ → MarkedPlanePresentation k d n) (e : ℤ), AnalyticAt ℂ u 0 →
  ¬MarkedPlanePresentation.HasSeparatedExceptionalFiber u → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x g, x 0 ∈ Ω →
    (∀ θ, (x θ).1 = (u (circleMap 0 r θ)).scale_transfer_props (circleMap 0 r θ ^ e)) → hasLiftWithMonodromy A x g → ∃ b, ∀ t, A.c t (g • b) = A.c t b - e

def DegenerationNontrivialMonodromy : Prop := ForAllLocalMonodromyTowers fun {k d n} A Ω => ∀ u : ℂ → MarkedPlanePresentation k d n, AnalyticAt ℂ u 0 → (u 0).ImportedGeneralCase →
  ¬(u 0).MatchedGenerated → (∀ᶠ s in 𝓝[≠] (0 : ℂ), (u s).Good) → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x g, x 0 ∈ Ω →
    (∀ θ, (x θ).1 = u (circleMap 0 r θ)) → hasLiftWithMonodromy A x g → g ≠ 1

def MarkedModelMonodromyCriterion : Prop := ForAllLocalMonodromyTowers fun {k d n} A Ω => ∀ (y : ℂ → AdmissibleParameters2 k d n) N e u,
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt y s ∧ y s ∈ Ω) → MarkedPlanePresentation.importedIsModel (fun s => (y s).1) N e u →
    A.EventuallyMonodromySatisfies y (A.IsPowerTranslation (-(e / N))) ∧ A.EventuallyMonodromySatisfies y fun g => g = 1 ↔ e = 0 ∧ (u 0).MatchedGenerated

end ArithmeticCore.MilnorWood2.StepBounds
