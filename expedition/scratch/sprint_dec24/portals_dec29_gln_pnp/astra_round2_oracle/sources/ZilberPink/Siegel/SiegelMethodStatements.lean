import ZilberPink.Siegel.SizeStatements

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def HolomorphicOnSiegel (u : Pt g → ℂ) : Prop :=
  DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => u (Matrix.of τ)) {τ | Matrix.of τ ∈ siegel g}
structure IsThetaLikeForm (M b : ℕ) (u : Pt g → ℂ) : Prop where
  hol : HolomorphicOnSiegel u
  inv : ∀ τ ∈ siegel g, ∀ τ' ∈ siegel g, ∀ s : ℂ, thetaNull₂ M τ' = s • thetaNull₂ M τ → u τ' = s ^ b * u τ
  bdd : ∃ C : ℝ, ∀ τ ∈ siegel g, ‖u τ‖ ≤ C * ‖thetaNull₂ M τ‖ ^ b
def chi (M : ℕ) (T : Finset (LevelCharacteristic g M)) (τ : Pt g) : ℂ := ∏ i ∈ T, thetaNull₂ M τ i
def Ray (g : ℕ) (c c' η : ℝ) : Prop := ∀ (U : Submodule ℝ (Mat g ℝ)) (J₀ : Mat g ℝ), ∃ R : ℝ,
  ∀ τ : Pt g, Reduced c τ → cx τ - J₀ ∈ U → R ≤ trIm τ → ∃ S : Matrix (Fin g) (Fin g) ℝ,
    nil S ∈ U ∧ η * trIm τ ≤ S.trace ∧ ∀ z : ℂ, -η ≤ z.im → ∃ B : Matrix (Fin g) (Fin g) ℤ,
      B.IsSymm ∧ Reduced c' (τ + z • S.map ofReal + B.map (Int.cast : ℤ → ℂ))
def Lvl (g M : ℕ) (𝒯 : Finset (Finset (LevelCharacteristic g M))) : Prop := 0 < M ∧ 4 ∣ M ∧ ∃ c c' η : ℝ,
  0 < c' ∧ c' ≤ c ∧ 0 < η ∧ (∀ τ ∈ siegel g, ∃ γ : Sp g, Reduced c (act γ.1 τ)) ∧ Ray g c c' η ∧ Base g M c' 𝒯
def GoodLevelExists : Prop := ∀ g, Lev fun M => ∃ 𝒯, Lvl g M 𝒯
structure Chart (X : Set (Pt g)) (τ₀ : Pt g) (m : ℕ) (D : Set (Fin m → ℂ)) (Φ : (Fin m → ℂ) → Pt g) : Prop where
  op : IsOpen D
  conv : Convex ℝ D
  zero : (0 : Fin m → ℂ) ∈ D
  val : Φ 0 = τ₀
  hol : DifferentiableOn ℂ (fun w i j => Φ w i j) D
  img : Φ '' D = X
  inv : ∃ Ψ : Pt g → Fin m → ℂ, ContinuousOn Ψ (siegel g) ∧ ∀ w ∈ D, Ψ (Φ w) = w
  fderivInjective : Function.Injective (fderiv ℂ (fun w i j => Φ w i j) 0)
def cone {κ : Type} (b : κ → ℕ) (u : κ → Pt g → ℂ) (X : Set (Pt g)) : Set (κ → ℂ) :=
  {x | ∃ s : ℂ, s ≠ 0 ∧ ∃ τ ∈ X, ∀ i, x i = s ^ b i * u i τ}

def HolomorphicCauchyEstimates : Prop := ∀ (n : ℕ) (κ : Type) [Fintype κ] (f : (Fin n → ℂ) → κ → ℂ) (D : Set (Fin n → ℂ)),
  IsOpen D → DifferentiableOn ℂ f D → ContDiffOn ℂ 1 f D
def FillingOfHolomorphy : Prop := HolomorphicCauchyEstimates → ImmersedSubsetFillsVariety
def A1 : Prop := ∀ g (c : ℝ), 0 < c → ∃ c' η : ℝ, 0 < c' ∧ c' ≤ c ∧ 0 < η ∧ Ray g c c' η
def GoodLevelOfParts : Prop := ThetaBaseExists → SiegelReductionExists → A1 → GoodLevelExists
def A2 : Prop := ∀ g M 𝒯, Lvl g M 𝒯 →
  (∀ γ : Sp g, γ ∈ stab g M ↔ ∀ τ ∈ siegel g, Par (thetaNull₂ M τ) (thetaNull₂ M (act γ.1 τ))) ∧
  (stab g M).Normal ∧ (stab g M).FiniteIndex ∧ (∀ τ ∈ siegel g, thetaNull₂ M τ ≠ 0) ∧
  (∀ (γ : Sp g) W, Closed (thForms M) W → Closed (thForms M) (act γ.1 '' W)) ∧
  (∀ W, Closed (thForms M) W → orb (stab g M) W = W) ∧
  (∀ (γ : Sp g), ∀ τ ∈ siegel g, ‖thetaNull₂ M (act γ.1 τ)‖ ^ 2 = ‖(den γ.1 τ).det‖ * ‖thetaNull₂ M τ‖ ^ 2) ∧
  ∀ k (P : MvPolynomial (LevelCharacteristic g M) ℂ), P.IsHomogeneous k → IsThetaLikeForm M k fun τ => eval (thetaNull₂ M τ) P
def A3 : Prop := ∀ g (𝔩 : Lie g) τ₀, Nor 𝔩 τ₀ → ∃ D Φ, Chart (ws 𝔩 τ₀) τ₀ (md 𝔩 τ₀) D Φ
def A4 : Prop := ∀ (m : ℕ) (D : Set (Fin m → ℂ)) (f : (Fin m → ℂ) → ℂ), IsOpen D → Convex ℝ D →
  DifferentiableOn ℂ f D → (∀ w ∈ D, (∀ᶠ w' in nhds w, f w' = 0) → ∀ w' ∈ D, f w' = 0) ∧
  ∀ f', DifferentiableOn ℂ f' D → (∀ w ∈ D, f w * f' w = 0) → (∀ w ∈ D, f w = 0) ∨ ∀ w ∈ D, f' w = 0
def A5 : Prop := ∀ g M 𝒯, Lvl g M 𝒯 → ∀ (𝔩 : Lie g) τ₀, Nor 𝔩 τ₀ → ∀ T ∈ 𝒯, ∃ K ⊆ ws 𝔩 τ₀, IsCompact K ∧
  ∀ (k : ℕ) (u : Pt g → ℂ) (s : ℝ), IsThetaLikeForm M k u → 0 ≤ s →
    (∀ τ ∈ ws 𝔩 τ₀, ‖chi M T τ ^ (k + 1) * u τ‖ ≤ s * ‖thetaNull₂ M τ‖ ^ (4 ^ g * (k + 1) + k)) →
    ∀ τ ∈ ws 𝔩 τ₀, τ ∈ orb (stab g M) K ∨
      ‖chi M T τ ^ (k + 1) * u τ‖ ≤ s / 2 * ‖thetaNull₂ M τ‖ ^ (4 ^ g * (k + 1) + k)
def A6a : Prop := ∀ (f : ℂ → ℂ) (L : ℕ) (ρ s ε : ℝ), 0 < L → 0 < ρ → ρ ≤ 1 / 2 →
  DifferentiableOn ℂ f (Metric.ball 0 2) → (∀ z ∈ Metric.ball (0 : ℂ) 2, ‖f z‖ ≤ s) →
  (∀ l : Fin L, ‖f (ρ * ex ((l : ℕ) / L))‖ ≤ ε) → ∀ z : ℂ, ‖z‖ ≤ ρ → ‖f z‖ ≤ 5 * L * ε + 4 * ρ ^ L * s
def A6 : Prop := ∀ (m : ℕ) (D K : Set (Fin m → ℂ)) (w : (Fin m → ℂ) → ℝ), IsOpen D → IsCompact K → K ⊆ D →
  ContinuousOn w D → (∀ x ∈ D, 0 < w x) → ∃ C : ℕ, ∀ n : ℕ, ∃ E : Finset (Fin m → ℂ), ↑E ⊆ D ∧
    E.card ≤ C * (n + 1) ^ m ∧ ∀ (f : (Fin m → ℂ) → ℂ) (s : ℝ), DifferentiableOn ℂ f D → (∀ x ∈ E, f x = 0) →
      (∀ x ∈ D, ‖f x‖ ≤ s * w x ^ n) → ∀ x ∈ K, ‖f x‖ ≤ s / 2 * w x ^ n
def SiegelUniquenessEstimate : Prop := ∀ g M 𝒯, Lvl g M 𝒯 → ∀ (𝔩 : Lie g) τ₀, Nor 𝔩 τ₀ → ∃ C : ℕ, ∀ k : ℕ,
  ∃ E : Finset (Pt g), ↑E ⊆ ws 𝔩 τ₀ ∧ E.card ≤ C * (k + 1) ^ md 𝔩 τ₀ ∧
    ∀ u, IsThetaLikeForm M k u → (∀ τ ∈ E, u τ = 0) → ∀ τ ∈ ws 𝔩 τ₀, u τ = 0
def A7 : Prop := ∀ g M 𝒯, Lvl g M 𝒯 → ∀ (𝔩 : Lie g) τ₀, Nor 𝔩 τ₀ → ∀ (κ : Type) [Fintype κ] (b : κ → ℕ)
  (u : κ → Pt g → ℂ), (∀ i, IsThetaLikeForm M (b i) (u i)) → (vanishingIdeal ℂ (cone b u (ws 𝔩 τ₀))).IsPrime ∧
    ∀ q : Fin (md 𝔩 τ₀ + 1 + 1) → MvPolynomial κ ℂ, ∃ R : MvPolynomial (Fin (md 𝔩 τ₀ + 1 + 1)) ℂ,
      R ≠ 0 ∧ aeval q R ∈ vanishingIdeal ℂ (cone b u (ws 𝔩 τ₀))
def PropernessOffBoundary : Prop := ∀ g M 𝒯, Lvl g M 𝒯 → ∀ ε : ℝ, 0 < ε → ∃ K ⊆ siegel g, IsCompact K ∧
  ∀ T ∈ 𝒯, ∀ τ ∈ siegel g, ε * ‖thetaNull₂ M τ‖ ^ 4 ^ g ≤ ‖chi M T τ‖ → τ ∈ orb (stab g M) K
def A8 : Prop := ∀ g M 𝒯, Lvl g M 𝒯 → ∀ (X : Set (Pt g)) τ₀ m D Φ, X ⊆ siegel g → Chart X τ₀ m D Φ →
  (∀ u, HolomorphicOnSiegel u → DifferentiableOn ℂ (fun w => u (Φ w)) D) ∧ ∀ s : ℂ, s ≠ 0 → Function.Injective
    (fderiv ℂ (fun w : Fin (m + 1) → ℂ => (s + w 0) • thetaNull₂ M (Φ (Fin.tail w))) 0)
def ConeFillsClosure : Prop := ∀ g M 𝒯, Lvl g M 𝒯 → ∀ (𝔩 : Lie g) τ₀, Nor 𝔩 τ₀ → ∀ (κ : Type) [Fintype κ] (b : κ → ℕ)
  (u : κ → Pt g → ℂ), (∀ i, IsThetaLikeForm M (b i) (u i)) →
  let A := cone (Sum.elim (fun _ => 1) b) (Sum.elim (fun i τ => thetaNull₂ M τ i) u) (ws 𝔩 τ₀)
  ∀ x ∈ zeroLocus ℂ (vanishingIdeal ℂ A), (∃ T ∈ 𝒯, ∏ i ∈ T, x (.inl i) ≠ 0) → x ∈ A
def A9 : Prop := ∀ (m : ℕ) (κ : Type) [Fintype κ] (f : (Fin m → ℂ) → κ → ℂ) (r : ℝ), 0 < r →
  DifferentiableOn ℂ f (Metric.ball 0 r) → Function.Injective (fderiv ℂ f 0) → ∃ j : Fin m → κ,
    ∀ P : MvPolynomial (Fin m) ℂ, (∀ w ∈ Metric.ball (0 : Fin m → ℂ) r, eval (fun i => f w (j i)) P = 0) → P = 0

end SiegelZilberPink
