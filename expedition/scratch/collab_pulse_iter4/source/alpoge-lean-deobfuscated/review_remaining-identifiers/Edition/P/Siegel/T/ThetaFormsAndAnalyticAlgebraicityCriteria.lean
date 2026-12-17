/- Reading edition
Defines bounded homogeneous holomorphic theta forms and formulates analytic chart,
interpolation, vanishing and algebraicity criteria for their weighted cones.
-/

import P.Siegel.R.ReducedSiegelGeometryAndProjectionBounds

set_option autoImplicit false
noncomputable section
namespace Siegel2
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def IsHolomorphicOnSiegel (u : CoordinateFamily g → ℂ) : Prop :=
  DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => u (Matrix.of τ)) {τ | Matrix.of τ ∈ siegelProof g}
structure IsBoundedThetaForm (M b : ℕ) (u : CoordinateFamily g → ℂ) : Prop where
  holomorphic : IsHolomorphicOnSiegel u
  inv : ∀ τ ∈ siegelProof g, ∀ τ' ∈ siegelProof g, ∀ s : ℂ, thetaConstantAtLevel M τ' = s • thetaConstantAtLevel M τ → u τ' = s ^ b * u τ
  bdd : ∃ C : ℝ, ∀ τ ∈ siegelProof g, ‖u τ‖ ≤ C * ‖thetaConstantAtLevel M τ‖ ^ b
def ratIndicator (M : ℕ) (T : Finset (LayeredIndex g M)) (τ : CoordinateFamily g) : ℂ := ∏ i ∈ T, thetaConstantAtLevel M τ i
def PairingBoxLowerBound (g : ℕ) (c c' η : ℝ) : Prop := ∀ (U : Submodule ℝ (MatrixFamily g ℝ)) (J₀ : MatrixFamily g ℝ), ∃ R : ℝ,
  ∀ τ : CoordinateFamily g, IsReduced3 c τ → hcLe2 τ - J₀ ∈ U → R ≤ imaginaryTrace τ → ∃ S : Matrix (Fin g) (Fin g) ℝ,
    empty2 S ∈ U ∧ η * imaginaryTrace τ ≤ S.trace ∧ ∀ z : ℂ, -η ≤ z.im → ∃ B : Matrix (Fin g) (Fin g) ℤ,
      B.IsSymm ∧ IsReduced3 c' (τ + z • S.map ofReal + B.map (Int.cast : ℤ → ℂ))
def GradingRep (g M : ℕ) (𝒯 : Finset (Finset (LayeredIndex g M))) : Prop := 0 < M ∧ 4 ∣ M ∧ ∃ c c' η : ℝ,
  0 < c' ∧ c' ≤ c ∧ 0 < η ∧ (∀ τ ∈ siegelProof g, ∃ γ : SubFamily g, IsReduced3 c (act2 γ.1 τ)) ∧ PairingBoxLowerBound g c c' η ∧ Base g M c' 𝒯
def FrobeniusGradingExists : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∃ 𝒯, GradingRep g M 𝒯
structure GaussianRayAgreement (X : Set (CoordinateFamily g)) (τ₀ : CoordinateFamily g) (m : ℕ) (D : Set (Fin m → ℂ)) (Φ : (Fin m → ℂ) → CoordinateFamily g) : Prop where
  op : IsOpen D
  conv : Convex ℝ D
  zero : (0 : Fin m → ℂ) ∈ D
  val : Φ 0 = τ₀
  holomorphic : DifferentiableOn ℂ (fun w i j => Φ w i j) D
  commutant_bound_of_pow_sub : Φ '' D = X
  inv : ∃ Ψ : CoordinateFamily g → Fin m → ℂ, ContinuousOn Ψ (siegelProof g) ∧ ∀ w ∈ D, Ψ (Φ w) = w
  theta_tangent_eq_zero_of_proportional : Function.Injective (fderiv ℂ (fun w i j => Φ w i j) 0)
def cone2 {κ : Type} (b : κ → ℕ) (u : κ → CoordinateFamily g → ℂ) (X : Set (CoordinateFamily g)) : Set (κ → ℂ) :=
  {x | ∃ s : ℂ, s ≠ 0 ∧ ∃ τ ∈ X, ∀ i, x i = s ^ b i * u i τ}

def HolomorphicImpliesContDiffOne : Prop := ∀ (n : ℕ) (κ : Type) [Fintype κ] (f : (Fin n → ℂ) → κ → ℂ) (D : Set (Fin n → ℂ)),
  IsOpen D → DifferentiableOn ℂ f D → ContDiffOn ℂ 1 f D
def AlgebraicLocusFromHolomorphicRegularity : Prop := HolomorphicImpliesContDiffOne → AlgebraicLocusFromLocalCharts
def FirstAuxIndex : Prop := ∀ g (c : ℝ), 0 < c → ∃ c' η : ℝ, 0 < c' ∧ c' ≤ c ∧ 0 < η ∧ PairingBoxLowerBound g c c' η
def ThetaLevelExistenceFromReduction : Prop := ThetaBaseExistence → AdaptedPolynomialBasis → FirstAuxIndex → FrobeniusGradingExists
def SecondAuxIndex : Prop := ∀ g M 𝒯, GradingRep g M 𝒯 →
  (∀ γ : SubFamily g, γ ∈ diagonal_equalizer_stable g M ↔ ∀ τ ∈ siegelProof g, NonzeroScalarProportional (thetaConstantAtLevel M τ) (thetaConstantAtLevel M (act2 γ.1 τ))) ∧
  (diagonal_equalizer_stable g M).Normal ∧ (diagonal_equalizer_stable g M).FiniteIndex ∧ (∀ τ ∈ siegelProof g, thetaConstantAtLevel M τ ≠ 0) ∧
  (∀ (γ : SubFamily g) W, Closed2 (thetaForms M) W → Closed2 (thetaForms M) (act2 γ.1 '' W)) ∧
  (∀ W, Closed2 (thetaForms M) W → orbitSet (diagonal_equalizer_stable g M) W = W) ∧
  (∀ (γ : SubFamily g), ∀ τ ∈ siegelProof g, ‖thetaConstantAtLevel M (act2 γ.1 τ)‖ ^ 2 = ‖(den γ.1 τ).det‖ * ‖thetaConstantAtLevel M τ‖ ^ 2) ∧
  ∀ k (P : MvPolynomial (LayeredIndex g M) ℂ), P.IsHomogeneous k → IsBoundedThetaForm M k fun τ => eval (thetaConstantAtLevel M τ) P
def hHost : Prop := ∀ g (𝔩 : Lie g) τ₀, TorsionMatrixCompatibility 𝔩 τ₀ → ∃ D Φ, GaussianRayAgreement (lieLocus 𝔩 τ₀) τ₀ (hFinMod 𝔩 τ₀) D Φ
def hFamily7 : Prop := ∀ (m : ℕ) (D : Set (Fin m → ℂ)) (f : (Fin m → ℂ) → ℂ), IsOpen D → Convex ℝ D →
  DifferentiableOn ℂ f D → (∀ w ∈ D, (∀ᶠ w' in nhds w, f w' = 0) → ∀ w' ∈ D, f w' = 0) ∧
  ∀ f', DifferentiableOn ℂ f' D → (∀ w ∈ D, f w * f' w = 0) → (∀ w ∈ D, f w = 0) ∨ ∀ w ∈ D, f' w = 0
def hFamilyBound2 : Prop := ∀ g M 𝒯, GradingRep g M 𝒯 → ∀ (𝔩 : Lie g) τ₀, TorsionMatrixCompatibility 𝔩 τ₀ → ∀ T ∈ 𝒯, ∃ K ⊆ lieLocus 𝔩 τ₀, IsCompact K ∧
  ∀ (k : ℕ) (u : CoordinateFamily g → ℂ) (s : ℝ), IsBoundedThetaForm M k u → 0 ≤ s →
    (∀ τ ∈ lieLocus 𝔩 τ₀, ‖ratIndicator M T τ ^ (k + 1) * u τ‖ ≤ s * ‖thetaConstantAtLevel M τ‖ ^ (4 ^ g * (k + 1) + k)) →
    ∀ τ ∈ lieLocus 𝔩 τ₀, τ ∈ orbitSet (diagonal_equalizer_stable g M) K ∨
      ‖ratIndicator M T τ ^ (k + 1) * u τ‖ ≤ s / 2 * ‖thetaConstantAtLevel M τ‖ ^ (4 ^ g * (k + 1) + k)
def HolomorphicCircleSamplingBound : Prop := ∀ (f : ℂ → ℂ) (L : ℕ) (ρ s ε : ℝ), 0 < L → 0 < ρ → ρ ≤ 1 / 2 →
  DifferentiableOn ℂ f (Metric.ball 0 2) → (∀ z ∈ Metric.ball (0 : ℂ) 2, ‖f z‖ ≤ s) →
  (∀ l : Fin L, ‖f (ρ * ex ((l : ℕ) / L))‖ ≤ ε) → ∀ z : ℂ, ‖z‖ ≤ ρ → ‖f z‖ ≤ 5 * L * ε + 4 * ρ ^ L * s
def AnalyticRigidity : Prop := ∀ (m : ℕ) (D K : Set (Fin m → ℂ)) (w : (Fin m → ℂ) → ℝ), IsOpen D → IsCompact K → K ⊆ D →
  ContinuousOn w D → (∀ x ∈ D, 0 < w x) → ∃ C : ℕ, ∀ n : ℕ, ∃ E : Finset (Fin m → ℂ), ↑E ⊆ D ∧
    E.card ≤ C * (n + 1) ^ m ∧ ∀ (f : (Fin m → ℂ) → ℂ) (s : ℝ), DifferentiableOn ℂ f D → (∀ x ∈ E, f x = 0) →
      (∀ x ∈ D, ‖f x‖ ≤ s * w x ^ n) → ∀ x ∈ K, ‖f x‖ ≤ s / 2 * w x ^ n
def coordinateDependenceTransfer : Prop := ∀ g M 𝒯, GradingRep g M 𝒯 → ∀ (𝔩 : Lie g) τ₀, TorsionMatrixCompatibility 𝔩 τ₀ → ∃ C : ℕ, ∀ k : ℕ,
  ∃ E : Finset (CoordinateFamily g), ↑E ⊆ lieLocus 𝔩 τ₀ ∧ E.card ≤ C * (k + 1) ^ hFinMod 𝔩 τ₀ ∧
    ∀ u, IsBoundedThetaForm M k u → (∀ τ ∈ E, u τ = 0) → ∀ τ ∈ lieLocus 𝔩 τ₀, u τ = 0
def ConeVanishingIdealPrimeDependence : Prop := ∀ g M 𝒯, GradingRep g M 𝒯 → ∀ (𝔩 : Lie g) τ₀, TorsionMatrixCompatibility 𝔩 τ₀ → ∀ (κ : Type) [Fintype κ] (b : κ → ℕ)
  (u : κ → CoordinateFamily g → ℂ), (∀ i, IsBoundedThetaForm M (b i) (u i)) → (vanishingIdeal ℂ (cone2 b u (lieLocus 𝔩 τ₀))).IsPrime ∧
    ∀ q : Fin (hFinMod 𝔩 τ₀ + 1 + 1) → MvPolynomial κ ℂ, ∃ R : MvPolynomial (Fin (hFinMod 𝔩 τ₀ + 1 + 1)) ℂ,
      R ≠ 0 ∧ aeval q R ∈ vanishingIdeal ℂ (cone2 b u (lieLocus 𝔩 τ₀))
def LocalLogApproximationAndSeparation : Prop := ∀ g M 𝒯, GradingRep g M 𝒯 → ∀ ε : ℝ, 0 < ε → ∃ K ⊆ siegelProof g, IsCompact K ∧
  ∀ T ∈ 𝒯, ∀ τ ∈ siegelProof g, ε * ‖thetaConstantAtLevel M τ‖ ^ 4 ^ g ≤ ‖ratIndicator M T τ‖ → τ ∈ orbitSet (diagonal_equalizer_stable g M) K
def ChartPullbackAndThetaConeImmersion : Prop := ∀ g M 𝒯, GradingRep g M 𝒯 → ∀ (X : Set (CoordinateFamily g)) τ₀ m D Φ, X ⊆ siegelProof g → GaussianRayAgreement X τ₀ m D Φ →
  (∀ u, IsHolomorphicOnSiegel u → DifferentiableOn ℂ (fun w => u (Φ w)) D) ∧ ∀ s : ℂ, s ≠ 0 → Function.Injective
    (fderiv ℂ (fun w : Fin (m + 1) → ℂ => (s + w 0) • thetaConstantAtLevel M (Φ (Fin.tail w))) 0)
def ProjectiveThetaImageInvariance : Prop := ∀ g M 𝒯, GradingRep g M 𝒯 → ∀ (𝔩 : Lie g) τ₀, TorsionMatrixCompatibility 𝔩 τ₀ → ∀ (κ : Type) [Fintype κ] (b : κ → ℕ)
  (u : κ → CoordinateFamily g → ℂ), (∀ i, IsBoundedThetaForm M (b i) (u i)) →
  let A := cone2 (Sum.elim (fun _ => 1) b) (Sum.elim (fun i τ => thetaConstantAtLevel M τ i) u) (lieLocus 𝔩 τ₀)
  ∀ x ∈ zeroLocus ℂ (vanishingIdeal ℂ A), (∃ T ∈ 𝒯, ∏ i ∈ T, x (.inl i) ≠ 0) → x ∈ A
def DominatesNineAckIterates : Prop := ∀ (m : ℕ) (κ : Type) [Fintype κ] (f : (Fin m → ℂ) → κ → ℂ) (r : ℝ), 0 < r →
  DifferentiableOn ℂ f (Metric.ball 0 r) → Function.Injective (fderiv ℂ f 0) → ∃ j : Fin m → κ,
    ∀ P : MvPolynomial (Fin m) ℂ, (∀ w ∈ Metric.ball (0 : Fin m → ℂ) r, eval (fun i => f w (j i)) P = 0) → P = 0

end Siegel2
