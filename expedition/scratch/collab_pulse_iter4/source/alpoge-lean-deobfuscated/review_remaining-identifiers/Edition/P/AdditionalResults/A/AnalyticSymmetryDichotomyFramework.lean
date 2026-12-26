/- Reading edition
Sets up boxes of contracting analytic branches with natural measures, weighted matrix
presentations and frame data, then assembles stated input hypotheses into a dichotomy
between boundary structure and nontrivial symmetry.
-/

import P.AdditionalResults.I.InvarianceRigidityForSkewProducts

set_option autoImplicit false
noncomputable section
namespace Bound2
open MeasureTheory Filter Topology Metric Set

abbrev E (k : ℕ) := Fin k → ℂ
def B (N : ℕ) : Set (E N) := ball 0 1
def IsAnalyticMapToBall {k N : ℕ} (O : Set (E k)) (ψ : E k → E N) : Prop := IsOpen O ∧ AnalyticOnNhd ℂ ψ O ∧ MapsTo ψ O (B N)
def IsInjectiveAnalyticImmersion {k n : ℕ} (O : Set (E k)) (ψ : E k → E n) : Prop :=
  IsOpen O ∧ AnalyticOnNhd ℂ ψ O ∧ InjOn ψ O ∧ ∀ t ∈ O, Function.Injective (fderiv ℂ ψ t)

structure AnalyticMeasureFamily (N : ℕ) where
  T : ∀ {k : ℕ}, Set (E k) → (E k → E N) → Measure (E k)
  loc : ∀ {k} (O O' : Set (E k)) ψ ψ', IsAnalyticMapToBall O ψ → IsOpen O' → O' ⊆ O → EqOn ψ ψ' O' → T O' ψ' = (T O ψ).restrict O'
  pull : ∀ {k} (O O' : Set (E k)) ψ γ, IsAnalyticMapToBall O ψ → IsInjectiveAnalyticImmersion O' γ → MapsTo γ O' O →
    ∀ A ⊆ O', MeasurableSet A → T O' (ψ ∘ γ) A = T O ψ (γ '' A)
  up : ∀ {k} (O K : Set (E k)), IsCompact K → K ⊆ O → ∃ C : NNReal, ∀ ψ, IsAnalyticMapToBall O ψ → T O ψ K ≤ C
  cont : ∀ {k} (O : Set (E k)) (ψ : ℕ → E k → E N) ψ', (∀ l, IsAnalyticMapToBall O (ψ l)) → IsAnalyticMapToBall O ψ' → TendstoLocallyUniformlyOn ψ ψ' atTop O →
    ∀ χ : E k → ℝ, Continuous χ → HasCompactSupport χ → tsupport χ ⊆ O → Tendsto (fun l => ∫ t, χ t ∂T O (ψ l)) atTop (𝓝 (∫ t, χ t ∂T O ψ'))
  null : ∀ {k} (O : Set (E k)) ψ (h : E k → ℂ), IsAnalyticMapToBall O ψ → IsPreconnected O → AnalyticOnNhd ℂ h O → (∃ t ∈ O, h t ≠ 0) → T O ψ {t | h t = 0} = 0

structure Box (N s κ : ℕ) where
  I : Type
  [instCountable : Countable I]
  β : I → E N → E N
  n : I → ℕ
  d : NNReal
  C : ℝ
  V : Set (E N)
  X : AnalyticMeasureFamily N
  M : AnalyticMeasureFamily N
  q : E N → E s
  l : E s → E κ
  hOpenSub : IsOpen V ∧ V ⊆ ball 0 (1 / 8)
  emb : ∀ i, IsInjectiveAnalyticImmersion (B N) (β i) ∧ MapsTo (β i) (B N) (ball 0 (1 / 4)) ∧ MapsTo (β i) V V ∧ LipschitzOnWith (1 / 2) (β i) (B N)
  anti : ∀ i, ∀ x ∈ B N, ∀ v, ‖v‖ ≤ Real.exp (C * n i) * ‖fderiv ℂ (β i) x v‖
  disjoint4 : Pairwise fun i j => Disjoint (β i '' V) (β j '' V)
  hd : 1 < d ∧ ∀ i, 0 < n i
  sum : HasSum (fun i => ((d : ℝ) ^ (N * n i))⁻¹) 1 ∧ Summable fun i => n i * ((d : ℝ) ^ (N * n i))⁻¹
  scale : ∀ i k (O : Set (E k)) ψ, IsAnalyticMapToBall O ψ →
    X.T O ψ = (d ^ (k * n i)) • X.T O (β i ∘ ψ) ∧ M.T O ψ = (d ^ (k * n i)) • M.T O (β i ∘ ψ)
  pos : X.T V id V ≠ 0
  sub : AnalyticOnNhd ℂ q (B N) ∧ AnalyticOnNhd ℂ l (q '' B N) ∧
    ∀ x ∈ B N, Function.Surjective (fderiv ℂ q x) ∧ Function.Surjective (fderiv ℂ (l ∘ q) x)
  analyticDescent : ∀ i, ∃ γ : E s → E s, AnalyticOnNhd ℂ γ (q '' B N) ∧ EqOn (q ∘ β i) (γ ∘ q) (B N)
  Mq : ∀ k (O : Set (E k)) ψ ψ', IsAnalyticMapToBall O ψ → IsAnalyticMapToBall O ψ' → EqOn (q ∘ ψ) (q ∘ ψ') O → M.T O ψ = M.T O ψ'
  expanding : ∃ e : Fin κ → ℂ, (∀ j, 1 < ‖e j‖) ∧ ∀ i, ∃ (c : E κ) (a : Fin κ → Fin κ → ℂ), (∀ j k, a j k ≠ 0 → ‖e k‖ < ‖e j‖) ∧
    ∀ x ∈ B N, ∀ j, l (q x) j = e j ^ n i * l (q (β i x)) j + ∑ k, a j k * l (q (β i x)) k + c j

variable {N s κ : ℕ}
def Box.μ (X : Box N s κ) : Measure (E N) := (X.X.T X.V id X.V)⁻¹ • X.X.T X.V id
def VanishesToOrderAbove {k : ℕ} (b : ℕ) (h : E k → ℂ) (t : E k) : Prop := h =O[𝓝 t] fun u => ‖u - t‖ ^ (b + 1)
abbrev BoundedMultiIndex2 (N b : ℕ) := Fin N → Fin (b + 1)
def evalBoundedPolynomial {b : ℕ} (c : BoundedMultiIndex2 N b → ℂ) (z : E N) : ℂ := ∑ m, c m * ∏ i, z i ^ (m i : ℕ)
def HasRankAndSlicingProperties (X : Box N s κ) (r' j : ℕ) (O : Set (E (r' + j))) (ψ : E (r' + j) → E N) : Prop :=
  (∀ᵐ t ∂X.X.T O ψ, j ≤ Module.finrank ℂ (LinearMap.range (fderiv ℂ (X.q ∘ ψ) t).toLinearMap)) ∧
  (∃ L : Submodule ℂ (E κ), Module.finrank ℂ L + s ≤ κ + j ∧ ∀ t ∈ O, ∀ t' ∈ O, X.l (X.q (ψ t)) - X.l (X.q (ψ t')) ∈ L) ∧
  ∀ (O₁ : Set (E r')) (O₂ : Set (E j)) (γ : E (r' + j) → E (r' + j)) (a₀ : E r'), IsOpen O₁ → IsOpen O₂ → a₀ ∈ O₁ →
    IsInjectiveAnalyticImmersion (image2 Fin.append O₁ O₂) γ → MapsTo γ (image2 Fin.append O₁ O₂) O →
    (∀ a ∈ O₁, ∀ t ∈ O₂, X.q (ψ (γ (Fin.append a t))) = X.q (ψ (γ (Fin.append a₀ t)))) →
    ∀ S, MeasurableSet S → (X.X.T (image2 Fin.append O₁ O₂) (ψ ∘ γ) S = 0 ↔
      ∀ᵐ t ∂X.M.T O₂ (fun t => ψ (γ (Fin.append a₀ t))), X.X.T O₁ (fun a => ψ (γ (Fin.append a t))) {a | Fin.append a t ∈ S} = 0)

structure MeasuredDynamicalSystem (X : Box N s κ) (r : ℕ) (admissible5 : (E r → E N) → Prop) where
  Y : Type
  [instMeasY : MeasurableSpace Y]
  [sY : StandardBorelSpace Y]
  P : Measure Y
  [isPolynomial_pullback : IsProbabilityMeasure P]
  T : Y ≃ᵐ Y
  inv : MeasurePreserving T P P
  a : Y → X.I
  x : Y → E N
  J : ∀ b, Y → Submodule ℂ (BoundedMultiIndex2 N b → ℂ)
  measurable3 : (∀ i, MeasurableSet {y | a y = i}) ∧ Measurable x ∧ ∀ b c, Measurable fun y => infDist c (J b y : Set (BoundedMultiIndex2 N b → ℂ))
  law : P.map x = X.μ
  step : ∀ᵐ y ∂P, x y = X.β (a y) (x (T y)) ∧ ∀ b c c', VanishesToOrderAbove b (evalBoundedPolynomial c ∘ X.β (a y) - evalBoundedPolynomial c') (x (T y)) → (c ∈ J b y ↔ c' ∈ J b (T y))
  approx8 : ∀ η > (0 : ENNReal), ∃ (ν : Measure ℝ) (ψ : ℝ → E r → E N) (π : ℝ × E r → Y) (K : ProbabilityTheory.Kernel ℝ (E r)),
    IsFiniteMeasure ν ∧ ProbabilityTheory.IsFiniteKernel K ∧ Measurable (Function.uncurry ψ) ∧ Measurable π ∧
    (ν.compProd K).map π ≤ P ∧ 1 ≤ ν.compProd K univ + η ∧
    ∀ g, admissible5 (ψ g) ∧ IsInjectiveAnalyticImmersion (B r) (ψ g) ∧ MapsTo (ψ g) (B r) (B N) ∧
      (∃ O ⊆ B r, IsOpen O ∧ MapsTo (ψ g) O X.V ∧ K g = X.X.T O (ψ g)) ∧ ∀ᵐ t ∂K g,
      x (π (g, t)) = ψ g t ∧ (∀ b c, c ∈ J b (π (g, t)) ↔ VanishesToOrderAbove b (evalBoundedPolynomial c ∘ ψ g) t) ∧
      ∀ᵐ t' ∂K g, ∀ k, a (T.symm^[k + 1] (π (g, t))) = a (T.symm^[k + 1] (π (g, t')))

end Bound2


namespace Bound2
open MeasureTheory ProbabilityTheory Filter Topology Metric Set G
open scoped Matrix.Norms.Elementwise
attribute [instance] Box.instCountable MeasuredDynamicalSystem.instMeasY MeasuredDynamicalSystem.sY MeasuredDynamicalSystem.isPolynomial_pullback

structure WeightSystem2 (N : ℕ) where
  lam : Fin N → ℝ
  b : ℕ
  top : ℝ
  pos : ∀ i, 0 < lam i ∧ lam i ≤ top ∧ top < (b + 1) * lam i
variable {N R s κ : ℕ} (Λ : WeightSystem2 N)
def WeightSystem2.wt (m : BoundedMultiIndex2 N (Λ.b + 1)) : ℝ := ∑ i, (m i : ℕ) * Λ.lam i
def WeightSystem2.ι : Type := {i : BoundedMultiIndex2 N (Λ.b + 1) × Bool // Λ.wt i.1 ≤ Λ.top ∧ (i.1 = 0 → i.2 = true)}
instance : Fintype Λ.ι := by classical exact inferInstanceAs (Fintype (Subtype _))
instance : DecidableEq Λ.ι := Classical.decEq _
def WeightSystem2.coordinateWeight8 (i : Λ.ι) : ℝ := Λ.wt i.1.1
def WeightSystem2.monomialCoordinate (z : E N) (i : Λ.ι) : ℝ := (if i.1.2 then Complex.re else Complex.im) (∏ j, z j ^ (i.1.1 j : ℕ))
def WeightSystem2.act2 (g : RealSquareMatrix Λ.ι) (z : E N) (j : Fin N) : ℂ :=
  ∑ i : Λ.ι, if i.1.1 = Pi.single j 1 then (if i.1.2 then 1 else Complex.I) * (g.mulVec (Λ.monomialCoordinate z) i : ℝ) else 0
def WeightSystem2.IsGradedAutomorphism (g : RealSquareMatrix Λ.ι) : Prop := IsUnit g ∧ (∀ i j, g i j ≠ 0 → Λ.coordinateWeight8 j ≤ Λ.coordinateWeight8 i) ∧ Differentiable ℂ (Λ.act2 g) ∧ ∀ z, g.mulVec (Λ.monomialCoordinate z) = Λ.monomialCoordinate (Λ.act2 g z)
def WeightSystem2.IsAsymptoticallyIdentity (φ : E N → E N) : Prop := AnalyticAt ℂ φ 0 ∧ ∀ z, Tendsto (fun t => Λ.act2 (weightFlow Λ.coordinateWeight8 t) (φ (Λ.act2 (weightFlow Λ.coordinateWeight8 (-t)) z))) atTop (𝓝 z)
def WeightSystem2.eval2 (Λ : WeightSystem2 (R + s)) : WeightSystem2 R := ⟨fun i => Λ.lam (Fin.castAdd s i), Λ.b, Λ.top, fun _ => Λ.pos _⟩
instance (X : Box N s κ) : MeasurableSpace X.I := ⊤
def Box.p (X : Box N s κ) : Measure X.I := Measure.sum fun i => ((X.d ^ (N * X.n i))⁻¹ : NNReal) • Measure.dirac i
def Box.τ (X : Box N s κ) : Measure (ℕ → X.I) := Measure.infinitePi fun _ => X.p

structure GradedCoordinateSystem (X : Box (R + s) s κ) where
  Λ : WeightSystem2 (R + s)
  z : (ℕ → X.I) × E (R + s) → E (R + s) → E (R + s)
  A : E (R + s) → RealSquareMatrix Λ.ι
  F : E (R + s) → E (R + s)
  a : E (R + s) → X.I
  measurable3 : Measurable (Function.uncurry z) ∧ Measurable F ∧ Measurable a ∧ Measurable A ∧ ∀ i, ∀ x ∈ X.V, F (X.β i x) = x ∧ a (X.β i x) = i
  hLift4 : HasSubexponentialNormalizedCocycleGrowth (X.τ.prod X.μ) (fun y => (prepend (a y.2) y.1, F y.2)) Λ.coordinateWeight8 fun y => A y.2
  emb : ∀ᵐ y ∂X.τ.prod X.μ, IsInjectiveAnalyticImmersion (B _) (z y) ∧ z y y.2 = 0 ∧
    (∃ ζ : E s → E s, AnalyticOnNhd ℂ ζ (X.q '' B _) ∧ ∀ u ∈ B _, ∀ j, z y u (Fin.natAdd R j) = ζ (X.q u) j) ∧
    (∀ i, Λ.IsGradedAutomorphism (A (X.β i y.2)) ∧ EqOn (z (prepend i y.1, y.2)) (Λ.act2 (A (X.β i y.2)) ∘ z (y.1, X.β i y.2) ∘ X.β i) (B _)) ∧
    (∀ᵐ x ∂X.μ, ∃ g, Λ.IsGradedAutomorphism g ∧ EqOn (z (y.1, x)) (Λ.act2 g ∘ z y) (B _)) ∧
    ∀ᵐ α ∂X.τ, ∃ γ, Λ.IsAsymptoticallyIdentity γ ∧ z y =ᶠ[𝓝 y.2] γ ∘ z (α, y.2)
  two : ∃ G : Set ((ℕ → X.I) × E (R + s)), (∀ᵐ y ∂X.τ.prod X.μ, y ∈ G) ∧ ∀ y ∈ G, ∀ y' ∈ G,
    (y.1 = y'.1 → ∃ g, Λ.IsGradedAutomorphism g ∧ EqOn (z y') (Λ.act2 g ∘ z y) (B _)) ∧ (y.2 = y'.2 → ∃ γ, Λ.IsAsymptoticallyIdentity γ ∧ z y =ᶠ[𝓝 y.2] γ ∘ z y')
def HeightElimination : Prop := ∀ (R s κ : ℕ) (X : Box (R + s) s κ), Nonempty (GradedCoordinateSystem X)

def GridBoundary {X : Box N s κ} {r : ℕ} {admissible5} (S : MeasuredDynamicalSystem X r admissible5) : Prop :=
  (∀ i (c : ℕ → (b : ℕ) × (BoundedMultiIndex2 N b → ℂ)) (D : Set (E N × (ℕ → ℝ))), MeasurableSet D →
    S.P {y | S.a (S.T.symm y) = i ∧ (S.x y, fun k => infDist (c k).2 (S.J (c k).1 y : Set _)) ∈ D} =
      X.p {i} * S.P {y | (S.x y, fun k => infDist (c k).2 (S.J (c k).1 y : Set _)) ∈ D}) ∧
  ∃ (z : E N → E N) (D k : ℕ), r + k = N ∧ IsInjectiveAnalyticImmersion (B N) z ∧ ∀ᵐ y ∂S.P, ∃ (c : Fin k → BoundedMultiIndex2 N D → ℂ) (ψ : E r → E N),
    Function.Surjective (fderiv ℂ (fun u i => evalBoundedPolynomial (c i) (z u)) (S.x y)) ∧ AnalyticAt ℂ ψ 0 ∧ ψ 0 = S.x y ∧ Function.Injective (fderiv ℂ ψ 0) ∧
    (∀ᶠ t in 𝓝 0, ∀ i, evalBoundedPolynomial (c i) (z (ψ t)) = 0) ∧ ∀ b c', c' ∈ S.J b y ↔ VanishesToOrderAbove b (evalBoundedPolynomial c' ∘ ψ) 0
def hasNontrivialSymmetryAlgebra {X : Box (R + s) s κ} (Z : GradedCoordinateSystem X) : Prop := ∀ᵐ y ∂X.τ.prod X.μ, let Λ := Z.Λ.eval2
  ∃ (k g : Submodule ℝ (RealSquareMatrix Λ.ι)) (G₁ : Submonoid (RealSquareMatrix Λ.ι)), IsAlgebraicallyClosedUnderAction Λ.coordinateWeight8 k ∧ (∀ u ∈ expImage k, Λ.IsGradedAutomorphism u) ∧ (∃ v ∈ k, Λ.act2 v 0 ≠ 0) ∧
    (∀ a ∈ G₁, Λ.IsGradedAutomorphism a ∧ IsWeightPreservingUnit Λ.coordinateWeight8 a ∧ a⁻¹ ∈ G₁ ∧ conjugateSubspace2 a k = k ∧ conjugateSubspace2 a g = g) ∧ Matrix.diagonal Λ.coordinateWeight8 ∉ g ∧
    (∀ v ∈ g, (∀ t : ℝ, NormedSpace.exp (t • v) ∈ G₁) ∧ ∀ v' ∈ g, v * v' - v' * v ∈ g) ∧
    (∀ (c : ℝ → RealSquareMatrix Λ.ι) v, HasDerivAt c v 0 → c 0 = 1 → (∀ᶠ t in 𝓝 0, c t ∈ G₁) → v ∈ g) ∧
    ∀ᵐ α ∂X.τ, ∃ γ, Λ.IsAsymptoticallyIdentity γ ∧
      (∀ᶠ u in 𝓝 y.2, X.q u = X.q y.2 → γ (fun i => Z.z (α, y.2) u (Fin.castAdd s i)) = fun i => Z.z y u (Fin.castAdd s i)) ∧
      ∀ᶠ u in 𝓝[expImage k] 1, ∃ u' ∈ expImage k, ∃ a ∈ G₁, Λ.IsAsymptoticallyIdentity (Λ.act2 (u' * a)⁻¹ ∘ γ ∘ Λ.act2 u)
def tailProjection (z : E (R + s)) : E s := fun j => z (Fin.natAdd R j)
structure GradedLinearModel {X : Box (R + s) s κ} {r : ℕ} {admissible5} (S : MeasuredDynamicalSystem X r admissible5) (Z : GradedCoordinateSystem X) where
  L : WeightedSkewProduct Z.Λ.coordinateWeight8
  ok : L.IsAdmissibleSkewProduct
  e : L.I ≃ X.I
  al : L.Ξ → ℕ → X.I
  cod : (ℕ → L.I) → E (R + s)
  c : (ℕ → X.I) → E (R + s) → E (R + s)
  b : L.CoordinateFamily → RealSquareMatrix Z.Λ.ι
  a : L.Ξ → RealSquareMatrix Z.Λ.ι
  f : L.Ξ → (Fin r ↪ Fin (R + s))
  chart5 : L.Ξ → E r → E (R + s)
  pr : S.Y → L.CoordinateFamily
  ρ : Measure ((ℕ → L.I) × ℝ)
  Θ : (ℕ → X.I) × (ℕ → L.I) × ℝ → L.CoordinateFamily
  mp : L.p.map e = X.p ∧ MeasurePreserving al L.τ X.τ ∧ MeasurePreserving cod L.μ X.μ ∧ MeasurePreserving pr S.P L.P ∧
    IsProbabilityMeasure ρ ∧ MeasurePreserving Θ (X.τ.prod ρ) L.P
  measurable3 : Measurable (Function.uncurry c) ∧ Measurable b ∧ Measurable a ∧ ∀ φ, MeasurableSet {ξ | f ξ = φ}
  code : (∀ x, cod x ∈ closure X.V ∧ cod x = X.β (e (x 0)) (cod fun k => x (k + 1))) ∧ (∀ z, al (L.S z) = prepend (e z.2) (al z.1)) ∧
    (∀ ξ t, chart5 ξ t = Z.Λ.act2 (a ξ) (Function.extend (f ξ) t 0)) ∧ (∀ y, IsWeightPreservingUnit Z.Λ.coordinateWeight8 (b y)) ∧ (∀ z, al (Θ z).1 = z.1 ∧ (Θ z).2 = z.2.1) ∧
    ∀ ξ other3 x, al ξ = al other3 → L.s (ξ, x) = L.s (other3, x) ∧ b (ξ, x) = b (other3, x)
  fr : ∀ᵐ y ∂L.P, Z.Λ.IsGradedAutomorphism (L.s y) ∧ Z.Λ.IsGradedAutomorphism (b y) ∧ Z.Λ.IsGradedAutomorphism (L.u (y.1, y.2 0)) ∧ Z.Λ.IsGradedAutomorphism (a y.1) ∧ IsWeightPreservingUnit Z.Λ.coordinateWeight8 (a y.1) ∧
    EqOn (c (al y.1)) (Z.Λ.act2 (L.s y * b y) ∘ Z.z (al y.1, cod y.2)) (B _) ∧ (∀ g ∈ [L.s y, b y, L.a y], ∀ z z', tailProjection z = tailProjection z' ↔ tailProjection (Z.Λ.act2 g z) = tailProjection (Z.Λ.act2 g z')) ∧
    (b (L.T y))⁻¹ * L.a y * b y = Z.A (cod y.2) ∧ range (chart5 (L.T y).1) = Z.Λ.act2 (L.a y) '' range (chart5 y.1)
  inj : ∃ G, (∀ᵐ ξ ∂L.τ, ξ ∈ G) ∧ InjOn (fun ξ => (al ξ, range (chart5 ξ))) G
  hEquivariant13 : ∀ᵐ y ∂S.P, pr (S.T y) = L.T (pr y) ∧ cod (pr y).2 = S.x y ∧ (∀ k, al (pr y).1 k = S.a (S.T.symm^[k + 1] y)) ∧
    ∃ ψ : E r → E (R + s), AnalyticAt ℂ ψ 0 ∧ ψ 0 = S.x y ∧ c (al (pr y).1) ∘ ψ =ᶠ[𝓝 0] Z.Λ.act2 (L.s (pr y)) ∘ chart5 (pr y).1 ∧
      ∀ k c', c' ∈ S.J k y ↔ VanishesToOrderAbove k (evalBoundedPolynomial c' ∘ ψ) 0
  fn : ∀ v, L.IsEquivariantLieSubspaceFamily v → ∃ v' : L.Ξ → Submodule ℝ (RealSquareMatrix Z.Λ.ι), IsMeasurableSubspaceFamily v' ∧ ∀ᵐ y ∂L.P, v y = v' y.1
  all : ∀ v, L.IsEquivariantLieSubspaceFamily v → ∀ᵐ z ∂(X.τ.prod X.τ).prod ρ, conjugateSubspace2 (b (Θ (z.1.1, z.2)))⁻¹ (v (Θ (z.1.1, z.2))) = conjugateSubspace2 (b (Θ (z.1.2, z.2)))⁻¹ (v (Θ (z.1.2, z.2))) ∧
    Z.Λ.act2 (b (Θ (z.1.1, z.2)))⁻¹ '' range (chart5 (Θ (z.1.1, z.2)).1) = Z.Λ.act2 (b (Θ (z.1.2, z.2)))⁻¹ '' range (chart5 (Θ (z.1.2, z.2)).1)
  shift : ∃ F : (ℕ → L.I) × ℝ → (ℕ → L.I) × ℝ, MeasurePreserving (fun z => (prepend (e (z.2.1 0)) z.1, F z.2)) (X.τ.prod ρ) (X.τ.prod ρ) ∧
    ∀ᵐ z ∂X.τ.prod ρ, L.T (Θ z) = Θ (prepend (e (z.2.1 0)) z.1, F z.2)
section
variable {r' j : ℕ} {X : Box (R + s) s κ} {admissible5 : (E (r' + j) → E (R + s)) → Prop} {S : MeasuredDynamicalSystem X (r' + j) admissible5} {Z : GradedCoordinateSystem X} (Y : GradedLinearModel S Z)
def GradedLinearModel.hermitianDomain2 (ξ : Y.L.Ξ) (g : RealSquareMatrix Z.Λ.ι) : Set (E (r' + j)) := (Z.Λ.act2 g ∘ Y.chart5 ξ) ⁻¹' (Y.c (Y.al ξ) '' B _)
def GradedLinearModel.conjugatedChart (ξ : Y.L.Ξ) (g : RealSquareMatrix Z.Λ.ι) : E (r' + j) → E (R + s) := Function.invFunOn (Y.c (Y.al ξ)) (B _) ∘ Z.Λ.act2 g ∘ Y.chart5 ξ
def GradedLinearModel.IsCompatibleFrameReduction (P : Preperiodic Y.L) : Prop := (∀ i, P.e i = X.d ^ ((r' + j) * X.n (Y.e i))) ∧ (∀ ξ other3, Y.al ξ = Y.al other3 → P.m ξ = P.m other3) ∧ ∀ᵐ ξ ∂Y.L.τ,
  (∀ g ∈ expImage (P.m ξ), Z.Λ.IsGradedAutomorphism g ∧ (∀ z z', tailProjection z = tailProjection z' → tailProjection (Z.Λ.act2 g z) = tailProjection (Z.Λ.act2 g z')) ∧
    (g ∈ expImage (P.n ξ) ↔ range (tailProjection ∘ Z.Λ.act2 g ∘ Y.chart5 ξ) = range (tailProjection ∘ Y.chart5 ξ))) ∧
  (∀ g ∈ expImage (P.l ξ), range (Z.Λ.act2 g ∘ Y.chart5 ξ) = range (Y.chart5 ξ)) ∧ ∀ g, (ξ, g) ∈ P.IsPrimrecBoundedIndex → Z.Λ.IsGradedAutomorphism g ∧ HasRankAndSlicingProperties X r' j (Y.hermitianDomain2 ξ g ∩ Y.conjugatedChart ξ g ⁻¹' X.V) (Y.conjugatedChart ξ g) ∧
    (P.t (ξ, g)).map Y.cod = ((X.X.T (Y.hermitianDomain2 ξ g) (Y.conjugatedChart ξ g)).map (Y.conjugatedChart ξ g)).restrict X.V ∧
    ∀ᵐ x ∂P.t (ξ, g), (∀ k, Y.cod (fun n => x (n + k)) ∈ X.V) ∧ Z.Λ.act2 (Y.L.s (ξ, x)) 0 = Y.c (Y.al ξ) (Y.cod x)
def GradedLinearModel.IsCompatiblePairCoupling {H : LeafKernelData Y.L} (W : PairedData H) : Prop := W.b = Y.b ∧ (∀ ξ other3, W.pa ξ = W.pa other3 ↔ Y.al ξ = Y.al other3) ∧
  W.Q = ((X.τ.prod X.τ).prod Y.ρ).map (fun z => (Y.Θ (z.1.1, z.2), Y.Θ (z.1.2, z.2))) ∧ ∀ᵐ z ∂W.Q, ∃ (γ : E (R + s) → E (R + s)) (d : RealSquareMatrix Z.Λ.ι → RealSquareMatrix Z.Λ.ι),
    Z.Λ.IsAsymptoticallyIdentity γ ∧ Z.z (Y.al z.1.1, Y.cod z.1.2) =ᶠ[𝓝 (Y.cod z.1.2)] γ ∘ Z.z (Y.al z.2.1, Y.cod z.1.2) ∧ AnalyticAt ℝ d 1 ∧
    ∀ᶠ g in 𝓝[expImage (conjugateSubspace2 (Y.b z.1)⁻¹ (H.m z.1.1))] 1, Z.Λ.IsGradedAutomorphism (d g) ∧ IsWeightPreservingUnit Z.Λ.coordinateWeight8 (d g) ∧ Z.Λ.IsAsymptoticallyIdentity (Z.Λ.act2 (W.Γ z g * d g)⁻¹ ∘ γ ∘ Z.Λ.act2 g)
def GradedLinearModel.HasGradedKernelDecomposition (H K : LeafKernelData Y.L) : Prop := ∀ᵐ ξ ∂Y.L.τ, ∃ k : Submodule ℝ (RealSquareMatrix Z.Λ.ι), IsAlgebraicallyClosedUnderAction Z.Λ.coordinateWeight8 k ∧
  (∀ v, v ∈ k ↔ v ∈ K.l ξ ∧ tailProjection (Z.Λ.act2 v 0) = 0) ∧ k ⊔ H.l ξ = K.l ξ ∧ (∀ v ∈ k, (∀ z, tailProjection z = 0 → Z.Λ.act2 v z = 0) → v ∈ H.l ξ) ∧
  (K.l ξ ≠ H.l ξ → ∃ v ∈ k, Z.Λ.act2 v 0 ≠ 0)
def GradedLinearModel.IsCompatibleFrameExtension (P : Preperiodic Y.L) (H : LeafKernelData Y.L) : Prop := H.l = P.l ∧ H.n = P.n ∧ H.m = P.m ∧ (∀ z, H.e z = P.e z.2) ∧
  ∀ᵐ y ∂Y.L.P, (∀ᵐ g ∂H.lam y.1, (y.1, g) ∈ P.IsPrimrecBoundedIndex) ∧ ∀ g,
    (H.κ (y.1, g)).restrict (ball (Y.L.s y) (P.r y)) = ((P.t (y.1, g)).map fun x => Y.L.s (y.1, x)).restrict (ball (Y.L.s y) (P.r y))
end
def ForAllAdmissibleModels (p : ∀ {R s κ r' j : ℕ} {X : Box (R + s) s κ} {admissible5 : (E (r' + j) → E (R + s)) → Prop} {S : MeasuredDynamicalSystem X (r' + j) admissible5} {Z : GradedCoordinateSystem X}, GradedLinearModel S Z → Prop) : Prop :=
  ∀ (R s κ r' j : ℕ) (X : Box (R + s) s κ) (admissible5 : (E (r' + j) → E (R + s)) → Prop) (S : MeasuredDynamicalSystem X (r' + j) admissible5) (Z : GradedCoordinateSystem X) (Y : GradedLinearModel S Z),
    (∀ ψ, admissible5 ψ → HasRankAndSlicingProperties X r' j (B _) ψ) → p Y
def GradedLinearModelExists : Prop := ∀ (R s κ r : ℕ) (X : Box (R + s) s κ) (admissible5 : (E r → E (R + s)) → Prop) (S : MeasuredDynamicalSystem X r admissible5) (Z : GradedCoordinateSystem X), Nonempty (GradedLinearModel S Z)
def frameReductionExists : Prop := ForAllAdmissibleModels fun Y => ∃ P, Y.IsCompatibleFrameReduction P
def CompatiblePairCouplingExists : Prop := ForAllAdmissibleModels fun Y => ∀ P H, Y.IsCompatibleFrameReduction P → Y.IsCompatibleFrameExtension P H → ∃ W : PairedData H, Y.IsCompatiblePairCoupling W
def GradedKernelDecompositionPrinciple : Prop := ForAllAdmissibleModels fun Y => ∀ P H K, Y.IsCompatibleFrameReduction P → Y.IsCompatibleFrameExtension P H → K.Over H → Y.HasGradedKernelDecomposition H K
def GenericCompatibilityCriterion : Prop := ForAllAdmissibleModels fun {_ _ _ _ _ _ _ S _} Y => ∀ P (H K : LeafKernelData Y.L) (W : PairedData H), Y.IsCompatibleFrameReduction P → Y.IsCompatibleFrameExtension P H → K.Over H → K.IsInvarianceSaturated → Y.IsCompatiblePairCoupling W →
  (∀ᵐ ξ ∂Y.L.τ, K.l ξ = H.l ξ) → GridBoundary S
def SymmetryOfStrictInvariantExtension : Prop := ForAllAdmissibleModels fun {_ _ _ _ _ _ _ _ Z} Y => ∀ P H K (W : PairedData H), Y.IsCompatibleFrameReduction P → Y.IsCompatibleFrameExtension P H → K.Over H → K.IsInvarianceSaturated → Y.IsCompatiblePairCoupling W → Y.HasGradedKernelDecomposition H K →
  ¬ (∀ᵐ ξ ∂Y.L.τ, K.l ξ = H.l ξ) → hasNontrivialSymmetryAlgebra Z
def BoundaryOrNontrivialSymmetry : Prop := ∀ (R s κ r' j : ℕ) (X : Box (R + s) s κ) (admissible5 : (E (r' + j) → E (R + s)) → Prop) (S : MeasuredDynamicalSystem X (r' + j) admissible5) (Z : GradedCoordinateSystem X),
  (∀ ψ, admissible5 ψ → HasRankAndSlicingProperties X r' j (B _) ψ) → GridBoundary S ∨ hasNontrivialSymmetryAlgebra Z
theorem boundary_or_symmetry_of_reduction (h1 : GradedLinearModelExists) (h2 : frameReductionExists) (h3 : ExistsLeafKernelDataOfLocalKernels) (h4 : uniformFromCore) (h5 : CompatiblePairCouplingExists) (hScaledBasis2 : GradedKernelDecompositionPrinciple) (h7 : GenericCompatibilityCriterion) (hPeriodBound6 : SymmetryOfStrictInvariantExtension) : BoundaryOrNontrivialSymmetry := by
  intro R s κ r' j X admissible5 S Z h
  obtain ⟨Y⟩ := h1 R s κ _ X admissible5 S Z
  obtain ⟨P, hP⟩ := h2 R s κ r' j X admissible5 S Z Y h
  obtain ⟨H, hH⟩ := h3 _ _ Y.L P Y.ok
  obtain ⟨K, hK, hM⟩ := h4 _ _ Y.L H Y.ok
  obtain ⟨W, hW⟩ := h5 R s κ r' j X admissible5 S Z Y h P H hP hH
  by_cases hc : ∀ᵐ ξ ∂Y.L.τ, K.l ξ = H.l ξ
  · exact .inl (h7 R s κ r' j X admissible5 S Z Y h P H K W hP hH hK hM hW hc)
  · exact .inr (hPeriodBound6 R s κ r' j X admissible5 S Z Y h P H K W hP hH hK hM hW (hScaledBasis2 R s κ r' j X admissible5 S Z Y h P H K hP hH hK) hc)

end Bound2
