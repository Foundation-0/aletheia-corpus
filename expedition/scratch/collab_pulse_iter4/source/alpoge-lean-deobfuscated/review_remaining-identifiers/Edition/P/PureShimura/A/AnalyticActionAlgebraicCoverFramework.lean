/- Reading edition
Sets up a group acting analytically on an open set of complex points with matrix data, and
states reduction steps for algebraic covers, lifts, frames and implicit descriptions as
named implications between propositions.
-/

import P.Siegel.A.AlgebraicLocusUniformizationBranch
import P.MixedShimura.L.LiftGrowthAndSubharmonicConstancy
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FunctionalTranscendence
open Matrix Complex Filter Topology Metric Siegel2.AnalyticUniformization MixedShimura2.AnalyticUniformization

structure ActionDatum where
  κ : Type
  n : Type
  Γ : Type
  [instFintype10 : Fintype κ]
  [hDegreeNegSum : DecidableEq κ]
  [fn : Fintype n]
  [down2 : DecidableEq n]
  [inducedMap : Group Γ]
  X : Set (κ → ℂ)
  a : Γ → (κ → ℂ) → κ → ℂ
  ρ : Γ →* Matrix n n ℤ
  WeightControlled : Matrix n n (MvPolynomial κ ℂ)
  AdmissibleSubspaceSequence : Matrix n n (MvPolynomial κ ℂ)
  E : Matrix n n ℂ
  op : IsOpen X
  law : ∀ v ∈ X, a 1 v = v ∧ ∀ γ, a γ v ∈ X ∧ AnalyticAt ℂ (a γ) v ∧ ∀ δ, a (δ * γ) v = a δ (a γ v)
  inv : AdmissibleSubspaceSequence * WeightControlled = 1 ∧ E * E = E
attribute [instance] ActionDatum.instFintype10 ActionDatum.hDegreeNegSum ActionDatum.fn ActionDatum.down2 ActionDatum.inducedMap
abbrev archimedeanSum (g : ActionDatum) := g.κ
abbrev hNLeMul3 (g : ActionDatum) := g.n
abbrev SubFamily (g : ActionDatum) := g.Γ
abbrev Point3 (g : ActionDatum) := archimedeanSum g → ℂ
abbrev MatrixFamily (g : ActionDatum) (R : Type) := Matrix (hNLeMul3 g) (hNLeMul3 g) R
variable {g : ActionDatum}
open Classical in
def act5 (γ : SubFamily g) (v : Point3 g) : Point3 g := if v ∈ g.X then g.a γ v else v
theorem act_of_mem (γ : SubFamily g) {v : Point3 g} (h : v ∈ g.X) : act5 γ v = g.a γ v := if_pos h
def InDomain (_ : SubFamily g) (v : Point3 g) : Prop := v ∈ g.X
def repMatrix (R : Type) [CommRing R] (γ : SubFamily g) : MatrixFamily g R := (g.ρ γ).map (Int.cast : ℤ → R)
def conjAction3 (R : Type) [CommRing R] (γ : SubFamily g) (b : MatrixFamily g R) : MatrixFamily g R := repMatrix R γ * b * repMatrix R γ⁻¹
def IsInvariantPoint (v : Point3 g) (y : MatrixFamily g ℂ) : Prop := (1 - g.E) * g.AdmissibleSubspaceSequence.map (MvPolynomial.eval v) * y * g.E = 0
def ev (v : Point3 g) (a : MatrixFamily g ℂ) : MatrixFamily g ℂ :=
  (1 - g.E) * g.AdmissibleSubspaceSequence.map (MvPolynomial.eval v) * a * g.WeightControlled.map (MvPolynomial.eval v) * g.E
def ActionCocycleIdentities : Prop := ∀ (g : ActionDatum) (v : Point3 g), act5 1 v = v ∧ ∀ γ : SubFamily g, InDomain γ v → AnalyticAt ℂ (act5 γ) v ∧ True ∧ True ∧
  ∀ γ' : SubFamily g, InDomain γ' (act5 γ v) ∧ act5 (γ' * γ) v = act5 γ' (act5 γ v)
theorem action_identities_hold : ActionCocycleIdentities := fun g v => ⟨by
  by_cases h : v ∈ g.X
  exacts [(act_of_mem 1 h).trans (g.law v h).1, if_neg h], fun γ h => by
  obtain ⟨h1, h2, h3⟩ := (g.law v h).2 γ
  exact ⟨h2.congr ((g.op.eventually_mem h).mono fun _ hy => (act_of_mem γ hy).symm), trivial, trivial,
    fun δ => by rw [act_of_mem γ h, act_of_mem _ h, act_of_mem δ h1]; exact ⟨h1, h3 δ⟩⟩⟩
structure Uniform2 (g : ActionDatum) (m : Type) [Fintype m] where
  Γ : Subgroup (SubFamily g)
  Ω : Set (Point3 g)
  x : Point3 g → m → ℂ
  isOpen : IsOpen Ω
  boundary_condition_of_approx : ∀ γ ∈ Γ, ∀ v ∈ Ω, InDomain γ v
  exists_stabilize_of_monotone : ∀ γ ∈ Γ, ∀ v ∈ Ω, act5 γ v ∈ Ω ∧ x (act5 γ v) = x v
  hAnalytic2 : AnalyticOnNhd ℂ x Ω
  theta_tangent_eq_zero_of_proportional : ∀ v ∈ Ω, ∃ f : archimedeanSum g → m, Function.Injective (fderiv ℂ (fun y p => x y (f p)) v)
  proper : ∀ K : Set (m → ℂ), IsCompact K → ∃ K' ⊆ Ω, IsCompact K' ∧
    ∀ v ∈ Ω, x v ∈ K → ∃ γ ∈ Γ, act5 γ v ∈ K'
structure LocalChartModel {m : Type} [Fintype m] (U : Uniform2 g m) (v1 : Point3 g) where
  baseForm : Point3 g → MatrixFamily g ℂ
  μ : Point3 g → ℂ
  f : archimedeanSum g → m
  W : Set (Point3 g)
  B : archimedeanSum g → Point3 g → MatrixFamily g ℂ
  entryAnalytic : matrixAnalyticOn ℂ baseForm U.Ω
  stab : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∃ κ : ℂ, κ ≠ 0 ∧ baseForm (act5 γ v) = κ • (repMatrix ℂ γ * baseForm v)
  flag : ∀ v ∈ U.Ω, IsInvariantPoint v (baseForm v)
  isOpen : IsOpen W
  mem : v1 ∈ W
  sub : W ⊆ U.Ω
  chart2 : ∀ v ∈ W, Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v)
  analytic2 : AnalyticOnNhd ℂ μ W
  ne : ∀ v ∈ W, μ v ≠ 0 ∧ (baseForm v).det ≠ 0
  regularB : ∀ k, matrixAnalyticOn ℂ (B k) W
  conn : ∀ v ∈ W, ∀ w, hNoPrimeFactor ℂ (fun y => (μ y)⁻¹ • baseForm y) v w =
    ((μ v)⁻¹ • baseForm v) * ∑ k, fderiv ℂ (fun y => U.x y (f k)) v w • B k v
  exists_poly_eval_ne_zero : ∀ j, isAlgebraicOver W (fun v p => U.x v (f p)) (fun v => U.x v j)
  algDomain : ∀ k i j, isAlgebraicOver W (fun v p => U.x v (f p)) (fun v => B k v i j)
abbrev StepFiber (g : ActionDatum) (e : Type) := Point3 g × (e → ℂ)
abbrev ParameterFiberPair (g : ActionDatum) (d e : Type) := (d → ℂ) × StepFiber g e
def actFiber {e : Type} (γ : SubFamily g) (q : StepFiber g e) : StepFiber g e := (act5 γ q.1, q.2)
section
variable {G : ActionDatum} {m d e : Type} [Fintype m] [Fintype d] [Fintype e]
def MatchedBasic (U : Uniform2 g m) (Q : DefiningMatrices d (m ⊕ e)) (w : d → ℂ) (q : StepFiber g e) : Prop :=
  MvPolynomial.eval w Q.h ≠ 0 ∧ q.1 ∈ U.Ω ∧ ∀ j, polyEvalAt (Q.P j) w (Sum.elim (U.x q.1) q.2 j) = 0
def exists_two_coordinate_family (U : Uniform2 g m) (Q : DefiningMatrices d (m ⊕ e)) : Set (ParameterFiberPair g d e) :=
  {p | ∃ σ : (d → ℂ) → StepFiber g e, AnalyticAt ℂ σ p.1 ∧ σ p.1 = p.2 ∧ ∀ᶠ w in 𝓝 p.1, MatchedBasic U Q w (σ w)}
structure IsEquivariantSheetCover (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair g d e)) (Γ : Subgroup (SubFamily g)) : Prop where
  ne : h ≠ 0
  mem : ∀ p ∈ S, MvPolynomial.eval p.1 h ≠ 0 ∧ ∀ γ ∈ Γ, InDomain γ p.2.1
  exists_stabilize_of_monotone : ∀ γ ∈ Γ, ∀ p ∈ S, (p.1, actFiber γ p.2) ∈ S
  loc : ∀ w0, MvPolynomial.eval w0 h ≠ 0 → ∃ r > 0, ∃ 𝓑 : Set ((d → ℂ) → StepFiber g e), 𝓑.Finite ∧
    (∀ σ ∈ 𝓑, AnalyticOnNhd ℂ σ (Metric.ball w0 r) ∧ ∀ w ∈ Metric.ball w0 r, (w, σ w) ∈ S) ∧
    ∀ p ∈ S, p.1 ∈ Metric.ball w0 r → ∃ γ ∈ Γ, ∃ σ ∈ 𝓑, p.2 = actFiber γ (σ p.1)
  inj : ∀ p ∈ S, ∃ W ∈ 𝓝 p, Set.InjOn Prod.fst (S ∩ W)
def IsAdmissibleCurve2 (U : Uniform2 G m) (β : ℂ → Point3 G) : Prop := AnalyticOnNhd ℂ β upperHalf ∧ Set.MapsTo β upperHalf U.Ω ∧
  ∃ C : ℝ, ∀ u ∈ upperHalf, ‖U.x (β u)‖ ≤ C * Real.exp (C * u.im)
def ShiftChainCondition (U : Uniform2 G m) (φ : Point3 G → ℂ) : Prop := ∀ β, IsAdmissibleCurve2 U β → ExpGrowthBounded fun u => φ (β u)
def IsDefiningPrime (U : Uniform2 G m) (P : Ideal (MvPolynomial m ℂ)) : Prop := P.IsPrime ∧ MvPolynomial.zeroLocus ℂ P = U.x '' U.Ω
def SeparatedByPoints (U : Uniform2 G m) : Prop := ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → ∃ γ ∈ U.Γ, v' = act5 γ v
end
structure Lift {G : ActionDatum} {d e : Type} [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair G d e))
    (β : ℂ → ParameterFiberPair G d e) : Prop where
  hAnalytic2 : AnalyticOnNhd ℂ β upperHalf
  mem : ∀ u ∈ upperHalf, β u ∈ S
  pairModel_property : ∃ C : ℝ, ∀ u ∈ upperHalf, ‖(β u).1‖ ≤ C * Real.exp (C * u.im) ∧
    ‖MvPolynomial.eval (β u).1 h‖⁻¹ ≤ C * Real.exp (C * u.im)
section
variable {m d1 d2 : Type} [Fintype m] [Fintype d1] [Fintype d2] {U : Uniform2 g m} {v1 : Point3 g}
def LocalChartModel.G (C : LocalChartModel U v1) (v : Point3 g) : MatrixFamily g ℂ := (C.μ v)⁻¹ • C.baseForm v
structure FrameReduction (C : LocalChartModel U v1) (α : ℂ → Point3 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) : Prop where
  pos : 0 < ρ
  analytic : AnalyticOnNhd ℂ α (ball 0 ρ)
  mem : Set.MapsTo α (ball 0 ρ) C.W
  analyticOnNhd_of_differentiableOn : AnalyticOnNhd ℂ a (ball 0 ρ)
  ind : isZariskiDenseOn (ball 0 ρ) a
  ne : Nonempty d1
  coordAnalytic : ∀ p, isAlgebraicOver (ball 0 ρ) (fun u i => a u (.inl i)) (fun u => α u p)
  exists_poly_eval_ne_zero : ∀ j, isAlgebraicOver (ball 0 ρ) (fun u i => a u (.inl i)) (fun u => U.x (α u) j)
  analytic_entries : ∀ i j, isAlgebraicOver (ball 0 ρ) a (fun u => C.G (α u) i j)
structure LocalChartData3 (C : LocalChartModel U v1) (α : ℂ → Point3 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) where
  Δ : Set ℂ
  D : Set (d1 ⊕ d2 → ℂ)
  Q : DefiningMatrices (d1 ⊕ d2) (m ⊕ hNLeMul3 g × hNLeMul3 g)
  σ : (d1 ⊕ d2 → ℂ) → Point3 g
  ξ : (d1 ⊕ d2 → ℂ) → m → ℂ
  hgZero2 : (d1 ⊕ d2 → ℂ) → MatrixFamily g ℂ
  arithmetic_action_preserves_curve : GenericArcInDomain a Δ D
  sub : Δ ⊆ ball 0 ρ
  sigma_equivariant : ∀ u ∈ Δ, ∃ i, deriv (fun t => a t (.inl i)) u ≠ 0
  hAnalyticLeft : AnalyticOnNhd ℂ σ D
  hAnalyticMiddle : AnalyticOnNhd ℂ ξ D
  coeff_mem6 : matrixAnalyticOn ℂ hgZero2 D
  hPolynomialLeft : ∀ p, isAlgebraicFunction D fun w => σ w p
  frameEquations : ∀ w ∈ D, MvPolynomial.eval w Q.h ≠ 0 ∧
    ∀ j, polyEvalAt (Q.P j) w (Sum.elim (ξ w) (fun e : hNLeMul3 g × hNLeMul3 g => hgZero2 w e.1 e.2) j) = 0
  val : ∀ u ∈ Δ, σ (a u) = α u ∧ ξ (a u) = U.x (α u) ∧ hgZero2 (a u) = C.G (α u)
structure GaussianRayAgreement (C : LocalChartModel U v1) (α : ℂ → Point3 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) extends LocalChartData3 C α ρ a where
  s : (d1 ⊕ d2 → ℂ) → Point3 g
  analytic3 : AnalyticOnNhd ℂ s D
  mem_props : ∀ w ∈ D, s w ∈ C.W ∧ (hgZero2 w).det ≠ 0 ∧ ∀ p, U.x (s w) (C.f p) = ξ w (C.f p)
  extensionCandidates : ∀ u ∈ Δ, s (a u) = α u
def GaussianRayAgreement.c {C : LocalChartModel U v1} {α : ℂ → Point3 g} {ρ : ℝ} {a : ℂ → d1 ⊕ d2 → ℂ} (X : GaussianRayAgreement C α ρ a)
    (w : d1 ⊕ d2 → ℂ) : MatrixFamily g ℂ := X.hgZero2 w * (C.G (X.s w))⁻¹
end
def PointMapInjective : Prop := ∀ (g : ActionDatum) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : Uniform2 g m)
  (Q : DefiningMatrices d (m ⊕ e)) (w0 : d → ℂ) (q0 : StepFiber g e), MatchedBasic U Q w0 q0 → ∃ σ : (d → ℂ) → StepFiber g e,
    AnalyticAt ℂ σ w0 ∧ σ w0 = q0 ∧ ∀ᶠ p in 𝓝 (w0, q0), MatchedBasic U Q p.1 p.2 → p.2 = σ p.1
def LocalSolutionFromImplicit : Prop := ArithmeticComputability → InverseFunctionTheorem2 → PointMapInjective
def CompactFundamentalSet : Prop := ∀ (g : ActionDatum) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : Uniform2 g m)
  (Q : DefiningMatrices d (m ⊕ e)) (w0 : d → ℂ), MvPolynomial.eval w0 Q.h ≠ 0 → ∃ K : Set (StepFiber g e), IsCompact K ∧
    (∀ q ∈ K, q.1 ∈ U.Ω) ∧ ∀ᶠ w in 𝓝 w0, ∀ q, MatchedBasic U Q w q → ∃ γ ∈ U.Γ, actFiber γ q ∈ K
def FiniteLocalSectionCover : Prop := ∀ (g : ActionDatum) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : Uniform2 g m)
  (Q : DefiningMatrices d (m ⊕ e)) (w0 : d → ℂ), MvPolynomial.eval w0 Q.h ≠ 0 → ∃ r > 0,
    ∃ 𝓑 : Set (((d → ℂ) → StepFiber g e) × Set (StepFiber g e)), 𝓑.Finite ∧
      (∀ w ∈ ball w0 r, MvPolynomial.eval w Q.h ≠ 0) ∧
      (∀ b ∈ 𝓑, AnalyticOnNhd ℂ b.1 (ball w0 r) ∧ IsOpen b.2 ∧
        ∀ w ∈ ball w0 r, (b.1 w).1 ∈ U.Ω ∧ ∀ q ∈ b.2, MatchedBasic U Q w q → q = b.1 w) ∧
      ∀ w ∈ ball w0 r, ∀ q, MatchedBasic U Q w q → ∃ γ ∈ U.Γ, ∃ b ∈ 𝓑, actFiber γ q ∈ b.2
def SectionCoverFromInputs : Prop := PointMapInjective → CompactFundamentalSet → FiniteLocalSectionCover
def PointMorphisms : Prop := ∀ (g : ActionDatum) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : Uniform2 g m)
  (Q : DefiningMatrices d (m ⊕ e)), IsEquivariantSheetCover Q.h (exists_two_coordinate_family U Q) U.Γ
def SolutionCoverFromInputs : Prop := ActionCocycleIdentities → PointMapInjective → FiniteLocalSectionCover → PointMorphisms
def LevelFourPeriodicVectorsFixed : Prop := ∀ (g : ActionDatum) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (ParameterFiberPair g d e)) (Γ : Subgroup (SubFamily g)), IsEquivariantSheetCover h S Γ → ∀ p ∈ S,
    ∃ hNonzero8 ≤ Γ, IsEquivariantSheetCover h (connectedComponentIn S p) hNonzero8
def ComponentCoverFromAction : Prop := ActionCocycleIdentities → LevelFourPeriodicVectorsFixed
def recursive_bound_spec : Prop := ∀ (g : ActionDatum) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (ParameterFiberPair g d e)) (Γ : Subgroup (SubFamily g)), IsEquivariantSheetCover h S Γ → S.Nonempty →
    ∀ w, MvPolynomial.eval w h ≠ 0 → ∃ q, (w, q) ∈ S
def CoverSurjectiveFromConnected : Prop := PolynomialComplementConnected → recursive_bound_spec
def IdentityPrincipleOnCover : Prop := ∀ (g : ActionDatum) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (ParameterFiberPair g d e)) (Γ : Subgroup (SubFamily g)), IsEquivariantSheetCover h S Γ → IsPreconnected S → ∀ F : ParameterFiberPair g d e → ℂ,
    (∀ p ∈ S, AnalyticAt ℝ F p) →
    (∃ w0 σ, ContinuousAt σ w0 ∧ ∀ᶠ w in 𝓝 w0, (w, σ w) ∈ S ∧ F (w, σ w) = 0) → ∀ p ∈ S, F p = 0
def IdentityPrincipleFromAction : Prop := ActionCocycleIdentities → IdentityPrincipleOnCover
def CoverIsCoveringMap : Prop := ∀ (g : ActionDatum) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (ParameterFiberPair g d e)) (Γ : Subgroup (SubFamily g)), IsEquivariantSheetCover h S Γ →
    IsCoveringMapOn (fun p : S => p.1.1) {w | MvPolynomial.eval w h ≠ 0}
def CoveringMapFromAction : Prop := ActionCocycleIdentities → CoverIsCoveringMap
def AnalyticLiftingUpperHalfPlane : Prop := ∀ (g : ActionDatum) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (ParameterFiberPair g d e)) (Γ : Subgroup (SubFamily g)), IsEquivariantSheetCover h S Γ → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f upperHalf →
    (∀ u ∈ upperHalf, MvPolynomial.eval (f u) h ≠ 0) → ∀ u0 ∈ upperHalf, ∀ q, (f u0, q) ∈ S →
      ∃ β : ℂ → StepFiber g e, AnalyticOnNhd ℂ β upperHalf ∧ β u0 = q ∧ ∀ u ∈ upperHalf, (f u, β u) ∈ S
def LiftingFromCoveringMap : Prop := ActionCocycleIdentities → CoverIsCoveringMap → AnalyticLiftingUpperHalfPlane
def ZeroProductOnConnectedCover : Prop := ∀ (g : ActionDatum) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (ParameterFiberPair g d e)) (Γ : Subgroup (SubFamily g)), IsEquivariantSheetCover h S Γ → IsPreconnected S → ∀ F F' : ParameterFiberPair g d e → ℂ,
    (∀ p ∈ S, AnalyticAt ℂ F p ∧ AnalyticAt ℂ F' p ∧ F p * F' p = 0) → (∀ p ∈ S, F p = 0) ∨ ∀ p ∈ S, F' p = 0
def ZeroProductFromIdentityPrinciple : Prop := IdentityPrincipleOnCover → ZeroProductOnConnectedCover
def IntegralScalingHeightBound : Prop := ∀ (g : ActionDatum) (m d : Type) [Fintype m] [Fintype d] (U : Uniform2 g m) (Q : DefiningMatrices d (m ⊕ Empty))
  (Z : Set (m → ℂ)) (i : d → m), IsClosed Z → Z ⊆ U.x '' U.Ω →
    (∀ z ∈ Z, ∀ j, polyEvalAt (Q.P (.inl j)) (z ∘ i) (z j) = 0) →
    (∀ w, MvPolynomial.eval w Q.h ≠ 0 → ∃ z ∈ Z, z ∘ i = w) →
    ∃ (w0 : d → ℂ) (σ : (d → ℂ) → StepFiber g Empty), AnalyticAt ℂ σ w0 ∧
      ∀ᶠ w in 𝓝 w0, MatchedBasic U Q w (σ w) ∧ U.x (σ w).1 ∈ Z ∧ U.x (σ w).1 ∘ i = w
def LocalSectionFromInputs : Prop := PolynomialComplementConnected → FiniteLocalSectionCover → IntegralScalingHeightBound
def ZeroLocusRealization : Prop := ∀ (g : ActionDatum) (m : Type) [Fintype m] (U : Uniform2 g m) (n : ℕ) (P : Ideal (MvPolynomial m ℂ))
  (i : Fin n → m) (h : MvPolynomial (Fin n) ℂ) (S : Set (ParameterFiberPair g (Fin n) Empty)) (Γ : Subgroup (SubFamily g)), P.IsPrime →
    isZariskiDenseOn (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) →
    (∀ j, isAlgebraicOver (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j) → Γ ≤ U.Γ → IsEquivariantSheetCover h S Γ → S.Nonempty →
    (∀ p ∈ S, p.2.1 ∈ U.Ω ∧ U.x p.2.1 ∈ MvPolynomial.zeroLocus ℂ P ∧ U.x p.2.1 ∘ i = p.1) →
    ∀ z ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval (z ∘ i) h ≠ 0 → ∃ p ∈ S, U.x p.2.1 = z
def FiberSurjectivityFromInputs : Prop := Siegel2.AlgebraicLocusFromLocalCharts → BinaryField → ZeroLocusRealization
def ConnectedPrimeLocusLift : Prop := ∀ (G : ActionDatum) (m : Type) [Fintype m] (U : Uniform2 G m) (P : Ideal (MvPolynomial m ℂ)), P.IsPrime →
  MvPolynomial.zeroLocus ℂ P ⊆ U.x '' U.Ω → ∃ (n : ℕ) (i : Fin n → m) (Q : DefiningMatrices (Fin n) (m ⊕ Empty))
    (S : Set (ParameterFiberPair G (Fin n) Empty)) (Γ : Subgroup (SubFamily G)), Γ ≤ U.Γ ∧ IsEquivariantSheetCover Q.h S Γ ∧ IsConnected S ∧
      (∀ p ∈ S, MatchedBasic U Q p.1 p.2 ∧ U.x p.2.1 ∈ MvPolynomial.zeroLocus ℂ P ∧ U.x p.2.1 ∘ i = p.1) ∧
      ∀ z ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval (z ∘ i) Q.h ≠ 0 → ∃ p ∈ S, U.x p.2.1 = z
def PrimeLocusLiftReduction : Prop := existsTranscendenceBasis → existsSeparableSystem → PointMorphisms → LevelFourPeriodicVectorsFixed → IdentityPrincipleOnCover → pairedRowProduct → IntegralScalingHeightBound → ZeroLocusRealization → ConnectedPrimeLocusLift
def NormalizedEvaluationBound : Prop := ∀ (g : ActionDatum) (m : Type) [Fintype m] (U : Uniform2 g m) (α : ℂ → Point3 g) (C : LocalChartModel U (α 0)),
  AnalyticAt ℂ α 0 → ¬ (∀ᶠ u in 𝓝 (0 : ℂ), α u = α 0) →
    ∃ (s : Finset (archimedeanSum g ⊕ archimedeanSum g)) (t : Finset (hNLeMul3 g × hNLeMul3 g)) (ρ : ℝ) (a : ℂ → s ⊕ t → ℂ), FrameReduction C α ρ a ∧
      isAlgIndependentGerm 0 fun u (i : s) => Sum.elim (α u) (fun p => U.x (α u) (C.f p)) i.1
def EvaluationBoundFromTransfer : Prop := hNPos4 → algebraicRelationRestricts → algebraicityFromRelation → existsTranscendenceBasis → NormalizedEvaluationBound
def ImplicitDataFromFrame : Prop := ∀ (g : ActionDatum) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : Uniform2 g m) (v1 : Point3 g)
  (C : LocalChartModel U v1) (α : ℂ → Point3 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), FrameReduction C α ρ a → Nonempty (LocalChartData3 C α ρ a)
def ImplicitDataFromInputs : Prop := ArithmeticComputability → hNPos4 → existsSeparableSystem → ImplicitDataFromFrame
def SectionDataFromImplicit : Prop := ∀ (g : ActionDatum) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : Uniform2 g m) (v1 : Point3 g)
  (C : LocalChartModel U v1) (α : ℂ → Point3 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), FrameReduction C α ρ a → LocalChartData3 C α ρ a → Nonempty (GaussianRayAgreement C α ρ a)
def SectionDataFromInputs : Prop := hNeg → InverseFunctionTheorem2 → SectionDataFromImplicit
def SectionDataProperties : Prop := ∀ (g : ActionDatum) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : Uniform2 g m) (v1 : Point3 g)
  (C : LocalChartModel U v1) (α : ℂ → Point3 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), FrameReduction C α ρ a → ∀ X : GaussianRayAgreement C α ρ a, ∀ w ∈ X.D,
    U.x (X.s w) = X.ξ w ∧ IsInvariantPoint (X.σ w) (X.hgZero2 w) ∧
    ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → fderiv ℂ X.σ w z = 0 ∧ fderiv ℂ X.s w z = 0
def SectionDataPropertiesFromInputs : Prop := hPos13 → hNPos4 → algebraicRelationRestricts → algebraicityFromRelation → hSmulUnit → SectionDataProperties
def BlockDerivativeFormula : Prop := ∀ (g : ActionDatum) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1] [DecidableEq d2]
  (U : Uniform2 g m) (v1 : Point3 g) (C : LocalChartModel U v1) (α : ℂ → Point3 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) (X : GaussianRayAgreement C α ρ a),
    matrixAnalyticOn ℂ X.c X.D ∧ (∀ w ∈ X.D, (X.c w).det ≠ 0) ∧ (∀ u ∈ X.Δ, X.c (a u) = 1) ∧
    (∀ i p q, isAlgebraicFunction X.D fun w => logDeriv2 X.c i w p q) ∧ ∀ w ∈ X.D, ∀ i, fderiv ℂ X.s w (Pi.single i 1) = 0 →
      logDeriv2 X.c i w = hNoPrimeFactor ℂ X.hgZero2 w (Pi.single i 1) * (X.hgZero2 w)⁻¹
def TransitionMatrixFromInputs : Prop := hNeg → MatrixInvDetDerivative → hPos13 → algebraicRelationRestricts → algebraicityFromRelation → hSmulUnit → BlockDerivativeFormula
def truncationTailBound : Prop := ∀ (g : ActionDatum) (d : Type) [Fintype d] (hgZero2 : (d → ℂ) → MatrixFamily g ℂ) (σ : (d → ℂ) → Point3 g) (w z : d → ℂ),
  matrixAnalyticOn ℂ hgZero2 {w} → AnalyticAt ℂ σ w → (∀ᶠ y in 𝓝 w, IsInvariantPoint (σ y) (hgZero2 y)) →
    (hgZero2 w).det ≠ 0 → fderiv ℂ σ w z = 0 → ev (σ w) (hNoPrimeFactor ℂ hgZero2 w z * (hgZero2 w)⁻¹) = 0
def FlagDerivativeVanishingFromInputs : Prop := hNeg → truncationTailBound
def normSliceDecomposition : Prop := ∀ (g : ActionDatum) (d1 d2 : Type) [Fintype d1] [Fintype d2] (τ : Point3 g) (ω : d1 ⊕ d2 → MatrixFamily g ℂ)
  (t : d1 ⊕ d2 → ℂ), (∀ i, ev τ (ω (.inr i)) = 0) → ∑ i, t i • ω i = 0 → (∃ i, t (.inl i) ≠ 0) →
    ∃ E : Submodule ℂ (MatrixFamily g ℂ), Module.finrank ℂ E + 1 ≤ Fintype.card d1 ∧
      ∀ b ∈ Submodule.span ℂ (Set.range ω), ev τ b ∈ E
def HeightSizeComparisons : Prop := ∀ (g : ActionDatum) (m d : Type) [Fintype m] [Fintype d] (U : Uniform2 g m) (v1 : Point3 g) (C : LocalChartModel U v1)
  (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair g d (hNLeMul3 g × hNLeMul3 g))) (Γ : Subgroup (SubFamily g)) (𝔥 : Submodule ℂ (MatrixFamily g ℂ))
  (s : (d → ℂ) → Point3 g) (hgZero2 : (d → ℂ) → MatrixFamily g ℂ) (w0 : d → ℂ), IsEquivariantSheetCover h S Γ → IsPreconnected S → Γ ≤ U.Γ →
    (∀ p ∈ S, p.2.1 ∈ U.Ω) → ContinuousAt s w0 → matrixAnalyticOn ℂ hgZero2 {w0} → hgZero2 w0 = C.G (s w0) →
    (∀ᶠ w in 𝓝 w0, (w, s w, fun e : hNLeMul3 g × hNLeMul3 g => hgZero2 w e.1 e.2) ∈ S ∧ s w ∈ C.W ∧ hgZero2 w * (C.G (s w))⁻¹ ∈ HeightAtMost2 𝔥) →
    ∀ γ ∈ Γ, isInertConjugate 𝔥 (conjAction3 ℂ γ)
def CoverInertConjugateImplication : Prop := hNeg → IdentityPrincipleOnCover → HeightSizeComparisons
def uniformLevelBound : Prop := ∀ (g : ActionDatum) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1]
  [DecidableEq d2] (U : Uniform2 g m) (v1 : Point3 g) (C : LocalChartModel U v1) (α : ℂ → Point3 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ),
    FrameReduction C α ρ a → ∀ X : GaussianRayAgreement C α ρ a, ∃ hLeMul3 ∈ X.Δ, ∃ (S : Set (ParameterFiberPair g (d1 ⊕ d2) (hNLeMul3 g × hNLeMul3 g)))
      (Γ : Subgroup (SubFamily g)) (𝔥 : Submodule ℂ (MatrixFamily g ℂ)) (E : Submodule ℂ (MatrixFamily g ℂ)),
      Γ ≤ U.Γ ∧ IsEquivariantSheetCover X.Q.h S Γ ∧ IsConnected S ∧ (∀ p ∈ S, p.2.1 ∈ U.Ω) ∧
      (∀ w ∈ X.D, (w, X.s w, fun e : hNLeMul3 g × hNLeMul3 g => X.hgZero2 w e.1 e.2) ∈ S ∧ ∀ j, logDeriv2 X.c j w ∈ 𝔥) ∧
      𝔥 = Submodule.span ℂ (Set.range fun i => logDeriv2 X.c i (a hLeMul3)) ∧ isLieSubalgebra 𝔥 ∧ (∀ γ ∈ Γ, isInertConjugate 𝔥 (conjAction3 ℂ γ)) ∧
      Module.finrank ℂ E + 1 ≤ Fintype.card d1 ∧ ∀ b ∈ 𝔥, ev (α hLeMul3) b ∈ E
def levelBoundFromInputs : Prop := PointMorphisms → LevelFourPeriodicVectorsFixed → SectionDataProperties → BlockDerivativeFormula → hBOne → hMonoParams → truncationTailBound → normSliceDecomposition → HeightSizeComparisons → uniformLevelBound
def FiniteLiftFamily : Prop := ∀ (G : ActionDatum) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair G d e))
  (Γ : Subgroup (SubFamily G)), IsEquivariantSheetCover h S Γ → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f upperHalf →
    (∀ u ∈ upperHalf, MvPolynomial.eval (f u) h ≠ 0) → ∃ 𝓑 : Set (ℂ → StepFiber G e), 𝓑.Finite ∧
      (∀ β ∈ 𝓑, AnalyticOnNhd ℂ β upperHalf ∧ ∀ u ∈ upperHalf, (f u, β u) ∈ S) ∧
      ∀ u ∈ upperHalf, ∀ q, (f u, q) ∈ S → ∃ γ ∈ Γ, ∃ β ∈ 𝓑, q = actFiber γ (β u)
def FiniteLiftFamilyFromInputs : Prop := ActionCocycleIdentities → AnalyticLiftingUpperHalfPlane → FiniteLiftFamily
def SubharmonicConstancy2 : Prop := ∀ (G : ActionDatum) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair G d e))
  (Γ : Subgroup (SubFamily G)), IsEquivariantSheetCover h S Γ → IsPreconnected S → ∀ φ : ParameterFiberPair G d e → ℝ, (∀ p ∈ S, AnalyticAt ℝ φ p) →
    (∀ γ ∈ Γ, ∀ p ∈ S, φ (p.1, actFiber γ p.2) = φ p) →
    (∀ (β : ℂ → ParameterFiberPair G d e) (u : ℂ), AnalyticAt ℂ β u → (∀ᶠ t in 𝓝 u, β t ∈ S) → 0 ≤ laplacian2 (fun t => φ (β t)) u) →
    (∀ β, Lift h S β → IsSublinearGrowth fun u => φ (β u)) → ∀ p ∈ S, ∀ q ∈ S, φ p = φ q
def SubharmonicConstancyFromInputs : Prop := recursive_bound_spec → IdentityPrincipleOnCover → OperatorAnticommutators → FiniteLiftFamily → SubharmonicConstancy2
def mainStatement : Prop := ∀ (G : ActionDatum) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair G d e))
  (Γ : Subgroup (SubFamily G)), IsEquivariantSheetCover h S Γ → IsPreconnected S → ∀ φ : ParameterFiberPair G d e → ℝ, (∀ p ∈ S, AnalyticAt ℝ φ p) →
    (∀ β : ℂ → ParameterFiberPair G d e, AnalyticAt ℂ β 0 → (∀ᶠ t in 𝓝 0, β t ∈ S) → fderiv ℝ (fun t => φ (β t)) 0 1 = 0) →
    ∀ p ∈ S, ∀ q ∈ S, φ p = φ q
def ConstancyFromCoverInputs : Prop := IdentityPrincipleOnCover → mainStatement
def TranscendenceStatement : Prop := ∀ (G : ActionDatum) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : Uniform2 G m) (Q : DefiningMatrices d (m ⊕ e))
  (S : Set (ParameterFiberPair G d e)) β, (∀ p ∈ S, MatchedBasic U Q p.1 p.2) → Lift Q.h S β →
    IsAdmissibleCurve2 U (fun u => (β u).2.1) ∧ ∀ j, ExpGrowthBounded fun u => (β u).2.2 j

end PureShimura2.FunctionalTranscendence
