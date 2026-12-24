/- Reading edition
Defines lifting predicates for loops in a tower, edge labellings of generic presentations,
split data and column decompositions, and states as propositions the expected monodromy,
homotopy invariance and rotation properties of local maps.
-/

import P.GeometricBounds.R.RootBraidingFramesAndTransport

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace ArithmeticCore.MilnorWood2.RootMonodromy
open Order Monodromy Complex

def hasLiftWithMonodromy {B : Type} [TopologicalSpace B] (A : TowerConstants2 B) (x : ℝ → B) (g : A.G) : Prop :=
  ∃ γ : ℝ → A.Z, Continuous γ ∧ (∀ θ, A.π (γ θ) = x θ) ∧ γ (2 * Real.pi) = g • γ 0

def liftMonodromyProperties : Prop := ∀ (B : Type) [TopologicalSpace B] (A : TowerConstants2 B) (g : A.G),
  (∀ x : ℝ → B, Continuous x → (∀ γ : ℝ → A.Z, ContinuousOn γ (Icc 0 (2 * Real.pi)) →
      (∀ θ ∈ Icc 0 (2 * Real.pi), A.π (γ θ) = x θ) → γ (2 * Real.pi) = g • γ 0 → hasLiftWithMonodromy A x g) ∧
    (Function.Periodic x (2 * Real.pi) → hasLiftWithMonodromy A x g → ∀ (ω : ℝ) (n : ℕ), hasLiftWithMonodromy A (fun θ => x (ω + n * θ)) (g ^ n))) ∧
  ∀ x : ℝ × ℝ → B, Continuous x → (∀ t, x (2 * Real.pi, t) = x (0, t)) → hasLiftWithMonodromy A (fun θ => x (θ, 0)) g →
    hasLiftWithMonodromy A (fun θ => x (θ, 1)) g

def towerPullbackProperty : Prop := ∀ (B X : Type) [TopologicalSpace B] [TopologicalSpace X] (A : TowerConstants2 B) (y : X → B),
  Continuous y → ∃ A' : TowerConstants2 X, ∀ σ, (∀ m, A.EventuallyMonodromySatisfies (y ∘ σ) (A.IsPowerTranslation m) → A'.EventuallyMonodromySatisfies σ (A'.IsPowerTranslation m)) ∧
    ∀ p : Prop, (A.EventuallyMonodromySatisfies (y ∘ σ) fun g => g = 1 ↔ p) → A'.EventuallyMonodromySatisfies σ fun g => g = 1 ↔ p

abbrev Good (k d : ℕ) : Type := {u : WeightedPlaneAndMonicCoefficients k d // u.Good}

variable {k d : ℕ}

def Good.degreeSteps (u : Good k d) : SeparableCoeffs d := ⟨u.1.2, u.2.2⟩

open Classical in
def RootTrackingData.at (R : RootTrackingData d) (u : Good k d) (O : Set ℂ) : Finset (Fin d) := {i | R.y u.degreeSteps i ∈ O}

def hasCompatibleEdges (R : RootTrackingData d) (S : Frame k d) (u : Good k d) (ε : Fin d → Sym2 (Fin k)) : Prop := isTransitiveLoopless ε ∧
  (∀ i, ¬(u.1.F (R.y u.degreeSteps i)).Separable) ∧ ∀ a b h v, IsSeparableRectangle u.1 a b h →
    S.M u.1 a b h v = walkEndpoint ε v (subsetWord (R.at u {T | T.re ∈ Ioo a b ∧ T.im < h}))

def edgeLabelingExists : Prop := ∀ (k d : ℕ) (R : RootTrackingData (d + 2)) (S : Frame k (d + 2)) (u : Good k (d + 2)), 0 < k →
  ∃ ε, hasCompatibleEdges R S u ε

structure GaloisBasis (k d : ℕ) where
  R : RootTrackingData d
  S : Frame k d
  ε : Good k d → Fin d → Sym2 (Fin k)
  edges : ∀ u, hasCompatibleEdges R S u (ε u)
  pos : 0 < k
  genus2 : k ≤ d

def edgeLabelingLocallyCompatible : Prop := ∀ (k d : ℕ) (Q : GaloisBasis k (d + 2)),
  (∀ u, ∀ᶠ u' in 𝓝 u, IsLabelingIsomorphism (Q.R.K u.degreeSteps u'.degreeSteps) (Q.ε u) (Q.ε u')) ∧ ∀ (x : ℝ → Good k (d + 2)) φ,
    Continuous x → IsRegularAlong Q.R.K (fun θ => (x θ).degreeSteps) φ → IsLabelingIsomorphism φ (Q.ε (x 0)) (Q.ε (x (2 * Real.pi)))

def GaloisBasis.MonodromyControl (Q : GaloisBasis k d) (A : TowerConstants2 (Good k d)) (Ω : Set (Good k d)) (v : Fin k) : Prop := IsClopen Ω ∧
  ∀ (x : ℝ → Good k d) φ g, Continuous x → x 0 ∈ Ω → IsRegularAlong Q.R.K (fun θ => (x θ).degreeSteps) φ → hasLiftWithMonodromy A x g →
    (g = 1 ↔ FixesLifts φ (Q.ε (x 0))) ∧ ∀ w (n : ℤ), NotInPowerOrbit (Q.ε (x 0)) .univ v w →
      φ w = (subsetWord .univ ^ (k * n))⁻¹ * w * subsetWord .univ ^ (k * n) → ∃ b, ∀ t, A.c t (g • b) = A.c t b - n

def localMapExists : Prop := ∀ (k d : ℕ) (Q : GaloisBasis k (d + 2)) (u : Good k (d + 2)) (v : Fin k),
  ∃ A Ω, u ∈ Ω ∧ Q.MonodromyControl A Ω v

def IsExceptionalStripPartition (u : WeightedPlaneAndMonicCoefficients k d) (L : ℕ) (a : ℕ → ℝ) (β : ℕ → ℂ) : Prop := StrictMono a ∧
  (∀ t < L, (β t).re ∈ Ioo (a t) (a (t + 1))) ∧ ∀ T, ¬(u.F T).Separable ∨ (monicPolyOfCoeffs u.2).IsRoot T → ∃ t < L, T = β t

def rotatedSplitDataExists : Prop := ∀ (k d : ℕ) (u : WeightedPlaneAndMonicCoefficients k d), 0 < k → ∃ (η : ℝ) (L : ℕ) (a : ℕ → ℝ) (β : ℕ → ℂ),
  IsExceptionalStripPartition (WeightedPlaneAndMonicCoefficients.scale_transfer_props (exp (η * I)) u) L a β

def IsMonotoneRootStripAssignment (R : RootTrackingData d) (u : Good k d) (L : ℕ) (a : ℕ → ℝ) (col : Fin d → ℕ) : Prop :=
  Monotone col ∧ ∀ i, col i < L ∧ (R.y u.degreeSteps i).re ∈ Ioo (a (col i)) (a (col i + 1))

def columnDecompositionProperty : Prop := ∀ (k d : ℕ) (Q : GaloisBasis k (d + 2)) (u₀ : WeightedPlaneAndMonicCoefficients k (d + 2)) L a β, IsExceptionalStripPartition u₀ L a β →
  (∀ T, (∀ t < L, T ≠ β t) → u₀.HasTotalMultiplicity T) ∧ ∃ O ∈ 𝓝 u₀, ∀ u : Good k (d + 2), u.1 ∈ O → ∃ col, IsMonotoneRootStripAssignment Q.R u L a col ∧
    ∀ t < L, Finset.card {i | col i = t} = (monicPolyOfCoeffs u₀.2).rootMultiplicity (β t) ∧
      u₀.HasLocalBranchCount (β t) (coxeterCycleCount (Q.ε u) {i | col i = t}) ∧ (u₀.HasTotalMultiplicity (β t) ↔ ∀ v, IsPeriodic2 (Q.ε u) {i | col i = t} v)

def columnMonodromyPreservesBlocks : Prop := ∀ (k d : ℕ) (R : RootTrackingData d) (x : ℝ → Good k d) L (a : ℕ → ℝ) col φ, StrictMono a →
  Continuous x → (∀ θ, ∃ col', IsMonotoneRootStripAssignment R (x θ) L a col') → IsMonotoneRootStripAssignment R (x 0) L a col →
  IsRegularAlong R.K (fun θ => (x θ).degreeSteps) φ → ∀ t,
    φ (subsetWord {i | col i ≤ t}) = subsetWord {i | col i ≤ t} ∧ φ (subsetWord {i | col i = t}) = subsetWord {i | col i = t}

def HolomorphicFrameExpansion : Prop := ∀ (k d : ℕ) (u : WeightedPlaneAndMonicCoefficients k d) (O : Set ℂ) (b : ℂ × ℂ → Fin k → ℂ) (e : ℂ × ℂ → ℂ) (c M : ℝ),
  0 < k → IsOpen O → 0 < c → u.Good →
  (∀ z ∈ u.separableRootLocus O, AnalyticAt ℂ b z ∧ ‖b z‖ ≤ M ∧ ‖e z‖ ≤ M ∧ ∀ᶠ z' in 𝓝[u.separableRootLocus univ] z, e z' = e z) →
  (∀ T ∈ O, (u.F T).Separable → c * ‖(monicPolyOfCoeffs u.2).eval T‖ ≤
    ‖(Matrix.of fun a a' => ((u.F T).roots.map fun Y => b (T, Y) a * b (T, Y) a').sum).det‖) →
    ∃ f : ℂ → Fin k → ℂ, DifferentiableOn ℂ f O ∧ ∀ z ∈ u.separableRootLocus O, e z = ∑ a, f z.1 a * b z a

def LocalFrameComponentSeparation : Prop := ∀ (k d : ℕ) (Q : GaloisBasis k (d + 2)) (u : ℂ → WeightedPlaneAndMonicCoefficients k (d + 2)) L a β t b, ContinuousAt u 0 →
  IsExceptionalStripPartition (u 0) L a β → t < L → WeightedPlaneAndMonicCoefficients.IsFrame2 u (β t) b → (∃ᶠ s in 𝓝 (0 : ℂ), ∃ (w : Good k (d + 2)) (col : _), w.1 = u s ∧
    IsMonotoneRootStripAssignment Q.R w L a col ∧ ∀ v, ∀ g ∈ sub2 {i | col i = t}, ∃ n : ℕ,
      walkEndpoint (Q.ε w) v g = walkEndpoint (Q.ε w) v (subsetWord {i | col i = t} ^ n)) →
  ∃ c > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ (u 0).separableRootLocus (ball (β t) r \ {β t}),
    ∀ z' ∈ (u 0).separableRootLocus (ball (β t) r \ {β t}), z'.1 = z.1 →
      z' ∉ connectedComponentIn ((u 0).separableRootLocus (ball (β t) r \ {β t})) z → c ≤ ‖b (0, z') - b (0, z)‖

def nondegenerateFamilyEdgeProperty : Prop := ∀ (k d : ℕ) (Q : GaloisBasis k (d + 2)) (u : ℂ → WeightedPlaneAndMonicCoefficients k (d + 2)) L a β v, ContinuousAt u 0 →
  IsExceptionalStripPartition (u 0) L a β → ¬WeightedPlaneAndMonicCoefficients.HasSeparatedExceptionalFiber u → ∀ᶠ s in 𝓝 (0 : ℂ), ∀ (w : Good k (d + 2)) col, w.1 = u s →
    IsMonotoneRootStripAssignment Q.R w L a col → ∃ n t : ℕ, NotInPowerOrbit (Q.ε w) .univ v (subsetWord .univ ^ n * subsetWord {j | col j ≤ t})

def holdsForLocalMaps (P : ∀ {k d : ℕ}, TowerConstants2 (Good k d) → Set (Good k d) → Prop) : Prop :=
  ∀ (k d : ℕ) (Q : GaloisBasis k (d + 2)) A Ω v, Q.MonodromyControl A Ω v → P A Ω

def localMapTrivialNearMatched : Prop := holdsForLocalMaps fun {k d} A Ω => ∀ u₀ : WeightedPlaneAndMonicCoefficients k d, u₀.MatchedGenerated → ∃ O ∈ 𝓝 u₀,
  ∀ x g, x 0 ∈ Ω → (∀ θ, (x θ).1 ∈ O) → hasLiftWithMonodromy A x g → g = 1

def localMapHomotopyInvariant : Prop := holdsForLocalMaps fun {k d} A Ω => ∀ (H : ℝ × ℂ → WeightedPlaneAndMonicCoefficients k d) x x' g, Continuous H → (∀ w, (H w).MatchedGenerated) →
  (∀ l, H (2 * Real.pi, l) = H (0, l)) → (∀ θ, {l | ¬(H (θ, l)).Good}.Finite ∧ (x θ).1 = H (θ, 0) ∧ (x' θ).1 = H (θ, 1)) →
    x 0 ∈ Ω → hasLiftWithMonodromy A x g → x' 0 ∈ Ω ∧ hasLiftWithMonodromy A x' g

def localMapRotationShift : Prop := holdsForLocalMaps fun {k d} A Ω => ∀ (u : ℂ → WeightedPlaneAndMonicCoefficients k d) (e : ℤ), AnalyticAt ℂ u 0 → ¬WeightedPlaneAndMonicCoefficients.HasSeparatedExceptionalFiber u →
  ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x g, x 0 ∈ Ω → (∀ θ, (x θ).1 = WeightedPlaneAndMonicCoefficients.scale_transfer_props (circleMap 0 r θ ^ e) (u (circleMap 0 r θ))) →
    hasLiftWithMonodromy A x g → ∃ b, ∀ t, A.c t (g • b) = A.c t b - e

def localMapNontrivialAtDegeneration : Prop := holdsForLocalMaps fun {k d} A Ω => ∀ u : ℂ → WeightedPlaneAndMonicCoefficients k d, AnalyticAt ℂ u 0 → ¬(u 0).MatchedGenerated →
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), (u s).Good) → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x g, x 0 ∈ Ω → (∀ θ, (x θ).1 = u (circleMap 0 r θ)) →
    hasLiftWithMonodromy A x g → g ≠ 1

def localMapPuiseuxMonodromy : Prop := holdsForLocalMaps fun {k d} A Ω => ∀ (y : ℂ → Good k d) N e u,
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt y s ∧ y s ∈ Ω) → WeightedPlaneAndMonicCoefficients.importedIsModel (fun s => (y s).1) N e u → ¬WeightedPlaneAndMonicCoefficients.HasSeparatedExceptionalFiber u →
    A.EventuallyMonodromySatisfies y (A.IsPowerTranslation (-(e / N))) ∧ A.EventuallyMonodromySatisfies y fun g => g = 1 ↔ e = 0 ∧ (u 0).MatchedGenerated

end ArithmeticCore.MilnorWood2.RootMonodromy
