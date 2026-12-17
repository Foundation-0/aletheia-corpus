/- Reading edition
Defines locally transported cocycle paths, root charts of separable polynomials and root
frames along horizontal lines, and states expected properties such as Puiseux
parametrization, circle monodromy factorization and local cycle structure.
-/

import P.GeometricBounds.P.PlaneCurveBranchCountsAndDegeneration
import P.GeometricBounds.M.MonodromyAndLiftingHypotheses
import P.GeometricBounds.M.MonodromyImplicationAssembly

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace ArithmeticCore.MilnorWood2.RootMonodromy
open Order Monodromy Complex

def isLocallyTransported {P B G : Type} [TopologicalSpace P] [Group G] (K : B → B → G) (x : P → B) (f : P → G) : Prop :=
  ∀ p, ∀ᶠ p' in 𝓝 p, f p' = K (x p) (x p') * f p

def IsRegularAlong {B G : Type} [Group G] (K : B → B → G) (x : ℝ → B) (g : G) : Prop :=
  ∃ f, isLocallyTransported K x f ∧ f 0 = 1 ∧ f (2 * Real.pi) = g

def transportMonodromyProperties : Prop := ∀ (B G : Type) [TopologicalSpace B] [Group G] (K : B → B → G), HasWeightedTransitions K →
  (∀ x : ℝ → B, Continuous x → (∃! g, IsRegularAlong K x g) ∧ ∀ g, Function.Periodic x (2 * Real.pi) → IsRegularAlong K x g →
    ∀ n : ℤ, IsRegularAlong K (fun θ => x (n * θ)) (g ^ n)) ∧ ∀ (x : ℝ × ℝ → B) g g', Continuous x →
  Function.Periodic x (2 * Real.pi, 0) → Function.Periodic x (0, 2 * Real.pi) → IsRegularAlong K (fun θ => x (θ, 0)) g →
    IsRegularAlong K (fun θ => x (0, θ)) g' → Commute g g' ∧ IsRegularAlong K (fun θ => x (θ, θ)) (g' * g)

abbrev SeparableCoeffs (d : ℕ) : Type := {b : Fin d → ℂ // (monicPolyOfCoeffs b).Separable}

structure RootTrackingData (d : ℕ) where
  y : SeparableCoeffs d → Fin d → ℂ
  π : SeparableCoeffs d → SeparableCoeffs d → Perm (Fin d)
  K : SeparableCoeffs d → SeparableCoeffs d → MulAut (Order.InvolutionGroup d)
  prod : ∀ b, monicPolyOfCoeffs b.1 = ∏ i, (X - C (y b i))
  sorted : ∀ b, StrictMono fun i => toLex ((y b i).re, (y b i).im)
  hLocalCompat2 : ∀ b p, Tendsto (fun b' => y b' (π b b' p)) (𝓝 b) (𝓝 (y b p))
  cocycle : HasWeightedTransitions K
  lift : ∀ b b', IsPermutationLift (π b b') (K b b')
  low : ∀ b b' (P : Finset (Fin d)), (∀ p ∈ P, ∀ q ∉ P, q < p → π b b' q < π b b' p) →
    K b b' (subsetWord P) = subsetWord (P.map (π b b').toEmbedding)

def PermutationLiftExists : Prop := ∀ d : ℕ, ∃ lift : Perm (Fin d) → MulAut (Order.InvolutionGroup d), (∀ π, IsPermutationLift π (lift π)) ∧
  (∀ π π', PreservesInversions π π' → lift (π' * π) = lift π' * lift π) ∧ ∀ (π : Perm (Fin d)) (P : Finset (Fin d)),
    (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) → lift π (subsetWord P) = subsetWord (P.map π.toEmbedding)

def monicPolynomialRootFacts : Prop := ∀ (d : ℕ) (b : Fin d → ℂ), (monicPolyOfCoeffs b).Monic ∧ (monicPolyOfCoeffs b).natDegree = d ∧
  (∃ v : (Fin d → ℂ) → Fin d → ℂ, AnalyticOnNhd ℂ v univ ∧ ∀ y, monicPolyOfCoeffs (v y) = ∏ i, (X - C (y i))) ∧
  (∀ b', monicPolyOfCoeffs b' = monicPolyOfCoeffs b → b' = b) ∧ ∀ y : Fin d → ℂ, monicPolyOfCoeffs b = ∏ i, (X - C (y i)) → ∀ δ > (0 : ℝ),
    ∀ᶠ b' in 𝓝 b, ∃ y' : Fin d → ℂ, monicPolyOfCoeffs b' = ∏ i, (X - C (y' i)) ∧ ‖y' - y‖ < δ

def rootChartExists : Prop := ∀ d : ℕ, Nonempty (RootTrackingData d)

def MonodromyFixesSplits : Prop := ∀ (d : ℕ) (R : RootTrackingData d) (x : ℝ → SeparableCoeffs d) (a : ℝ) g, Continuous x →
  (∀ θ i, (R.y (x θ) i).re ≠ a) → IsRegularAlong R.K x g → g (subsetWord .univ) = subsetWord .univ ∧
    g (subsetWord {i | (R.y (x 0) i).re < a}) = subsetWord {i | (R.y (x 0) i).re < a}

def columnRotationMonodromy : Prop := ∀ (d : ℕ) (R : RootTrackingData d) (x : ℝ → SeparableCoeffs d) (col : Fin d → ℕ) (c : Fin d → ℂ) (m : ℕ) g,
  Continuous x → Monotone col → (∀ i j, col i = col j → c i = c j) → (∀ i j, col i < col j →
    (c i).re + ‖R.y (x 0) i - c i‖ < (c j).re - ‖R.y (x 0) j - c j‖) →
  (∀ θ : ℝ, monicPolyOfCoeffs (x θ).1 = ∏ i, (X - C (c i + exp (m * θ * I) * (R.y (x 0) i - c i)))) → IsRegularAlong R.K x g → isColorTwist col m g

def puiseuxRootParametrization : Prop := ∀ (d : ℕ) (b : ℂ → Fin d → ℂ), AnalyticAt ℂ b 0 → (∀ᶠ s in 𝓝[≠] (0 : ℂ), (monicPolyOfCoeffs (b s)).Separable) →
  ∃ (N : ℕ) (y : ℂ → Fin d → ℂ), 0 < N ∧ AnalyticAt ℂ y 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), monicPolyOfCoeffs (b (s ^ N)) = ∏ i, (X - C (y s i))

def circleMonodromyFactorization : Prop := ∀ (d : ℕ) (R : RootTrackingData d) (y : ℂ → Fin d → ℂ), AnalyticAt ℂ y 0 →
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Injective (y s)) → (∀ i j, (y 0 i).re = (y 0 j).re → y 0 i = y 0 j) →
  ∃ ω : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (m : ℕ) (x : ℝ → SeparableCoeffs d) g,
    (∀ θ, monicPolyOfCoeffs (x θ).1 = ∏ i, (X - C (y (circleMap 0 r (ω + m * θ)) i))) → IsRegularAlong R.K x g →
      ∃ (col : Fin d → ℕ) (φ : MulAut (Order.InvolutionGroup d)) (l : List (MulAut (Order.InvolutionGroup d))), g = l.prod * φ ∧ Monotone col ∧
        isColorTwist col m φ ∧ (∀ ψ ∈ l, ∃ col', Monotone col' ∧ isColorTwist col' m ψ) ∧ ∀ p q i j,
          R.y (x 0) p = y (circleMap 0 r ω) i → R.y (x 0) q = y (circleMap 0 r ω) j → (col p = col q ↔ y 0 i = y 0 j)

variable {k d : ℕ}

def IsSeparableAt (u : WeightedPlaneAndMonicCoefficients k d) (a h : ℝ) : Prop := (u.F ⟨a, h⟩).Separable

def IsSeparableRectangle (u : WeightedPlaneAndMonicCoefficients k d) (a b h : ℝ) : Prop := a ≤ b ∧ (∀ t, IsSeparableAt u a t ∧ IsSeparableAt u b t) ∧ ∀ x ∈ Icc a b, IsSeparableAt u x h

def RootCoveringProps : Prop := ∀ k d : ℕ, 0 < k →
  IsCoveringMapOn (fun z : {z : (WeightedPlaneAndMonicCoefficients k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1)
    {w | (w.1.F w.2).Separable} ∧ IsOpen {w : WeightedPlaneAndMonicCoefficients k d × ℂ | (w.1.F w.2).Separable} ∧ ∀ u : WeightedPlaneAndMonicCoefficients k d,
  (∀ T, (u.F T).Monic ∧ (u.F T).natDegree = k) ∧ {T | ¬(u.F T).Separable}.Finite ∧
  (∃ ρ : ℝ, ∀ᶠ u' in 𝓝 u, ∀ T, ρ < ‖T‖ → (u'.F T).Separable) ∧ (∀ β, (u.F β).Separable → u.HasLocalBranchCount β k) ∧
  ∀ (O : Set ℂ) (Y : ℂ → ℂ), IsOpen O → ContinuousOn Y O → (∀ T ∈ O, (T, Y T) ∈ u.separableRootLocus O) → DifferentiableOn ℂ Y O

def largeRootUniformization : Prop := ∀ k d : ℕ, 0 < k → ∃ (ρ : WeightedPlaneAndMonicCoefficients k d → ℝ) (W : WeightedPlaneAndMonicCoefficients k d × ℂ → ℂ), Continuous ρ ∧
  ContinuousOn W {w | ρ w.1 < ‖w.2‖} ∧ ∀ u t, ρ u < ‖t‖ → t ≠ 0 ∧ (u.F (t ^ k)).Separable ∧
    BijOn (fun t' => W (u, t')) {t' | t' ^ k = t ^ k} ((u.F (t ^ k)).rootSet ℂ)

structure Frame (k d : ℕ) where
  Y : Fin k → WeightedPlaneAndMonicCoefficients k d × ℝ × ℝ → ℂ
  M : WeightedPlaneAndMonicCoefficients k d → ℝ → ℝ → ℝ → Perm (Fin k)
  line : ∀ u a h, (∀ t, IsSeparableAt u a t) → BijOn (fun j => Y j (u, a, h)) univ ((u.F ⟨a, h⟩).rootSet ℂ) ∧
    (∀ j, ContinuousAt (Y j) (u, a, h)) ∧ ∀ᶠ w in 𝓝 (u, a), ∀ t, IsSeparableAt w.1 w.2 t
  cross : ∀ u a b h j, IsSeparableRectangle u a b h → ∃ η : ℝ → ℂ, ContinuousOn η (Icc a b) ∧
    (∀ x ∈ Icc a b, (u.F ⟨x, h⟩).IsRoot (η x)) ∧ η a = Y j (u, a, h) ∧ η b = Y (M u a b h j) (u, b, h)
  low : ∀ u, ∀ᶠ h in atBot, ∀ a b, IsSeparableRectangle u a b h → M u a b h = 1
  top : ∀ u, ∀ᶠ a in atTop, IsSeparableRectangle u (-a) a a ∧ ∀ j j', (M u (-a) a a).SameCycle j j'

def FramesExist : Prop := ∀ k d : ℕ, 0 < k → Nonempty (Frame k d)

def FrameMonodromyProps : Prop := ∀ (k d : ℕ) (S : Frame k d) (u : WeightedPlaneAndMonicCoefficients k d) (a b h : ℝ), 0 < k → IsSeparableRectangle u a b h →
  (∀ c, IsSeparableRectangle u b c h → S.M u a c h = S.M u b c h * S.M u a b h) ∧
  (∀ h', h ≤ h' → (∀ x ∈ Icc a b, ∀ t ∈ Icc h h', IsSeparableAt u x t) → S.M u a b h' = S.M u a b h) ∧
  ∀ᶠ u' in 𝓝 u, IsSeparableRectangle u' a b h ∧ S.M u' a b h = S.M u a b h

def frameLocalCycleStructure : Prop := ∀ (k d : ℕ) (S : Frame k d) (u : WeightedPlaneAndMonicCoefficients k d) (a b h h' : ℝ) (β : ℂ), 0 < k → β.re ∈ Ioo a b →
  β.im ∈ Ioo h h' → (∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → IsSeparableAt u x t) →
  u.HasLocalBranchCount β (Nat.card (Quot fun v w => (S.M u a b h' * (S.M u a b h)⁻¹) v = w)) ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
    ∀ x t j j', (⟨x, t⟩ : ℂ) ∈ ball β r → x ≠ β.re →
      (if x < β.re then (S.M u a b h)⁻¹ * S.M u a b h' else S.M u a b h' * (S.M u a b h)⁻¹).SameCycle j j' →
        (⟨x, t⟩, S.Y j' (u, x, t)) ∈ connectedComponentIn (u.separableRootLocus (ball β r \ {β})) (⟨x, t⟩, S.Y j (u, x, t))

def frameLocallyConstantExtension : Prop := ∀ (k d : ℕ) (S : Frame k d) (u : WeightedPlaneAndMonicCoefficients k d) (a b : ℝ) (l : Fin k → ℂ), 0 < k →
  (∀ a' b' h j, a < a' → b' < b → IsSeparableRectangle u a' b' h → l (S.M u a' b' h j) = l j) → ∃ e : ℂ × ℂ → ℂ,
    (∀ z ∈ u.separableRootLocus {T | T.re ∈ Ioo a b}, e z ∈ range l ∧ ∀ᶠ z' in 𝓝[u.separableRootLocus univ] z, e z' = e z) ∧
    ∀ x ∈ Ioo a b, (∀ t, IsSeparableAt u x t) → ∀ t j, e (⟨x, t⟩, S.Y j (u, x, t)) = l j

def ScaleActionProps : Prop := ∀ k d : ℕ, AnalyticOnNhd ℂ (fun w : ℂ × WeightedPlaneAndMonicCoefficients k d => WeightedPlaneAndMonicCoefficients.scale_transfer_props w.1 w.2) univ ∧
  ∀ (u : WeightedPlaneAndMonicCoefficients k d) (κ : ℂ), WeightedPlaneAndMonicCoefficients.scale_transfer_props 1 u = u ∧ (∀ κ', WeightedPlaneAndMonicCoefficients.scale_transfer_props (κ' * κ) u = WeightedPlaneAndMonicCoefficients.scale_transfer_props κ' (WeightedPlaneAndMonicCoefficients.scale_transfer_props κ u)) ∧
    (∀ y : Fin d → ℂ, monicPolyOfCoeffs u.2 = ∏ i, (X - C (y i)) → monicPolyOfCoeffs (WeightedPlaneAndMonicCoefficients.scale_transfer_props κ u).2 = ∏ i, (X - C (κ ^ k * y i))) ∧
    (κ ≠ 0 → (∀ T, ((WeightedPlaneAndMonicCoefficients.scale_transfer_props κ u).F (κ ^ k * T)).Separable ↔ (u.F T).Separable) ∧
      ((WeightedPlaneAndMonicCoefficients.scale_transfer_props κ u).MatchedGenerated ↔ u.MatchedGenerated) ∧ ((WeightedPlaneAndMonicCoefficients.scale_transfer_props κ u).Good ↔ u.Good)) ∧
    (‖κ‖ = 1 → ∀ v : ℂ → WeightedPlaneAndMonicCoefficients k d, WeightedPlaneAndMonicCoefficients.HasSeparatedExceptionalFiber (fun s => WeightedPlaneAndMonicCoefficients.scale_transfer_props κ (v s)) → WeightedPlaneAndMonicCoefficients.HasSeparatedExceptionalFiber v)

end ArithmeticCore.MilnorWood2.RootMonodromy
