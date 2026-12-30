import Mathlib
import ZilberPink.ModularCurves.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.A

open Complex Metric

noncomputable section

def TaylorDomination (μ : ℕ) (κ ρ : ℝ) (f : ℂ → ℂ) (ζ : ℂ) : Prop :=
  1 ≤ κ ∧ DifferentiableOn ℂ f (ball ζ (2 * ρ)) ∧
    ∃ l ≤ μ, aC l f ζ ≠ 0 ∧ ∀ t ∈ closedBall ζ ρ, ‖f t‖ ≤ κ * ‖aC l f ζ‖ * ρ ^ l

def theta (μ : ℕ) (κ : ℝ) : ℝ := 1 / (16 * κ * 8 ^ (μ + 1))

def sig (μ : ℕ) : ℝ := ((4 * ((μ : ℝ) + 1)) ^ (3 * (μ + 1) ^ 2))⁻¹ / 2

def Good {I : Type} (b : I → ℝ) (N : I → ℤ) (L s : ℝ) : Prop :=
  ∃ k, ∀ l, l ≠ k → L * b l * Real.exp ((N l : ℝ) * s) ≤ b k * Real.exp ((N k : ℝ) * s)

def polynomialPeriodicSum {N δ : ℕ} (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (u : ℂ) : ℂ :=
  ∑ i : Fin (δ + 1), u ^ (i : ℕ) * ∑ j, w i j * g j (ee u)

def WideHalfStrip : Set ℂ := {u | -1 ≤ u.re ∧ u.re ≤ 2 ∧ 3 / 4 ≤ u.im}

def A0a : Prop :=
  ∀ (f : ℂ → ℂ) (ζ : ℂ) (ρ M : ℝ), 0 < ρ → DiffContOnCl ℂ f (ball ζ ρ) →
    (∀ t ∈ closedBall ζ ρ, ‖f t‖ ≤ M) → ∀ l : ℕ, ‖aC l f ζ‖ * ρ ^ l ≤ M

def A0b : Prop :=
  ∀ (f : ℂ → ℂ) (ζ : ℂ) (ρ M : ℝ), 0 < ρ → DiffContOnCl ℂ f (ball ζ ρ) →
    (∀ t ∈ closedBall ζ ρ, ‖f t‖ ≤ M) → ∀ (n : ℕ) (t : ℂ), ‖t - ζ‖ ≤ ρ / 2 →
      ‖f t - ∑ j ∈ Finset.range n, aC j f ζ * (t - ζ) ^ j‖ ≤ 2 * M * (‖t - ζ‖ / ρ) ^ n

def A0c : Prop :=
  ∀ (μ : ℕ) (κ ρ : ℝ) (f : ℂ → ℂ) (ζ : ℂ), 0 < ρ → TaylorDomination μ κ ρ f ζ → ∀ t : ℂ, ‖t - ζ‖ ≤ ρ / 2 →
    ∃ l ≤ μ, ‖f t - ∑ j ∈ Finset.range (μ + 1), aC j f ζ * (t - ζ) ^ j‖ ≤
      2 * κ * (‖t - ζ‖ / ρ) * (‖aC l f ζ‖ * ‖t - ζ‖ ^ l)

def A0d : Prop :=
  ∀ f : ℂ → ℂ, DifferentiableOn ℂ f UpperHalfPlaneSet₅ → (∃ u ∈ UpperHalfPlaneSet₅, f u ≠ 0) → {u | u ∈ UpperHalfPlaneSet₅ ∧ f u = 0}.Countable

def TaylorDominationCompact : Prop :=
  ∀ (N : ℕ) (g : Fin N → ℂ → ℂ) (Ω K : Set ℂ) (ρ : ℝ), IsOpen Ω → IsConnected Ω →
    (∀ j, DifferentiableOn ℂ (g j) Ω) → IsCompact K → 0 < ρ → ρ ≤ 1 →
    (∀ ζ ∈ K, ball ζ (2 * ρ) ⊆ Ω) →
    ∃ (μ : ℕ) (κ : ℝ), ∀ v : Fin N → ℂ, (∃ u ∈ Ω, ∑ j, v j * g j u ≠ 0) →
      ∀ ζ ∈ K, TaylorDomination μ κ ρ (fun u => ∑ j, v j * g j u) ζ

def A1b : Prop :=
  ∀ (N : ℕ) (g : Fin N → ℂ → ℂ) (Ω K : Set ℂ) (ρ : ℝ), IsOpen Ω → IsConnected Ω →
    (∀ j, DifferentiableOn ℂ (g j) Ω) → IsCompact K → 0 < ρ → ρ ≤ 1 →
    (∀ ζ ∈ K, ball ζ (2 * ρ) ⊆ Ω) → LinearIndependent ℂ (fun j => fun u : Ω => g j u) →
    ∃ (μ : ℕ) (κ : ℝ), ∀ v : Fin N → ℂ, ∀ ζ ∈ K,
      (v ≠ 0 → TaylorDomination μ κ ρ (fun u => ∑ j, v j * g j u) ζ) ∧
        ∃ l ≤ μ, ‖v‖ ≤ κ * ‖aC l (fun u => ∑ j, v j * g j u) ζ‖

def DominanceExceptionalIntervals : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (b : I → ℝ) (N : I → ℤ) (L : ℝ),
    (∀ i, 0 ≤ b i) → Function.Injective N → 1 < L →
    ∃ c : Fin (Fintype.card I ^ 2) → ℝ, ∀ s : ℝ, ¬ Good b N L s → ∃ j, |s - c j| < Real.log L

def CommonDominantScale : Prop :=
  ∀ (J : Type) [Fintype J] (I : J → Type) [∀ j, Fintype (I j)] [∀ j, Nonempty (I j)]
    (b : ∀ j, I j → ℝ) (N : ∀ j, I j → ℤ) (L : ℝ) (P : ℕ) (s0 : ℝ),
    (∀ j i, 0 ≤ b j i) → (∀ j, Function.Injective (N j)) → 1 < L →
    ∑ j, Fintype.card (I j) ^ 2 ≤ P →
    ∃ i : ℕ, i ≤ P ∧ ∀ j, Good (b j) (N j) L (s0 + 3 * (i : ℝ) * Real.log L)

def A3 : Prop :=
  ∀ (μ : ℕ) (κ ρ : ℝ) (f : ℂ → ℂ) (ζ : ℂ), 0 < ρ → TaylorDomination μ κ ρ f ζ →
    {z | z ∈ ball ζ (theta μ κ * ρ) ∧ f z = 0}.encard ≤ μ

def A4 : Prop :=
  ∀ (μ : ℕ) (κ ρ : ℝ) (f : ℂ → ℂ) (t : ℂ) (s : ℝ), 0 < ρ → TaylorDomination μ κ ρ f t → 0 < s →
    s ≤ theta μ κ * ρ → (∀ z ∈ ball t s, f z ≠ 0) →
    ∀ z ∈ ball t (sig μ * s), ‖f z‖ ≤ 2 * ‖f t‖

def A5 : Prop :=
  ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c F : ∀ a, ℂ → J a → ℂ)
    (U : Set ℂ) (ζ : ℂ) (h σ r η : ℝ), 0 < h → 0 < σ → 0 < r → 0 ≤ η → U ⊆ ball ζ (2 * h) →
    (∀ u0 ∈ U, ∀ a, DifferentiableOn ℂ (F a) (ball u0 (σ * h)) ∧ F a u0 ≠ 0 ∧
      ∀ z ∈ ball u0 (σ * h), ‖F a z‖ ≤ 2 * ‖F a u0‖) →
    (∀ u ∈ U, ∀ u0 ∈ U, ∀ a, ∃ lam : ℂ, ‖lam • c a u - F a u‖ ≤ η * ‖F a u0‖) →
    Cov c r η U ((8 / (r * σ) + 2) ^ 2)

def A6 : Prop :=
  ∀ (μ : ℕ) (κ : ℝ) (m p : ℕ), ∃ C : ℝ,
    ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c : ∀ a, ℂ → J a → ℂ)
      (ζ0 : ℂ) (ρ r η : ℝ), Fintype.card ι ≤ p → (∀ a, Fintype.card (J a) ≤ m) → 0 < ρ →
      (∀ a α, (∀ z ∈ ball ζ0 (3 * ρ), c a z α = 0) ∨
        ∀ ζ ∈ ball ζ0 (theta μ κ * ρ), TaylorDomination μ κ ρ (fun z => c a z α) ζ) →
      (∀ a, ∃ α, ∃ z ∈ ball ζ0 (3 * ρ), c a z α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      Cov c r η (ball ζ0 (theta μ κ * ρ / 2)) (C * r⁻¹ ^ 2 * Real.log (1 / η))

def PeriodicCoefficientsVanish : Prop :=
  ∀ (δ : ℕ) (φ : Fin (δ + 1) → ℂ → ℂ), (∀ u ∈ UpperHalfPlaneSet₅, ∑ i : Fin (δ + 1), u ^ (i : ℕ) * φ i (ee u) = 0) →
    ∀ i, ∀ u ∈ UpperHalfPlaneSet₅, φ i (ee u) = 0

def TaylorDominationHalfStrip : Prop :=
  ∀ (N δ : ℕ) (g : Fin N → ℂ → ℂ), (∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) →
    ∃ (μ : ℕ) (κ : ℝ), ∀ w : Fin (δ + 1) → Fin N → ℂ, (∃ u ∈ UpperHalfPlaneSet₅, polynomialPeriodicSum g w u ≠ 0) →
      ∀ ζ ∈ WideHalfStrip, TaylorDomination μ κ (1 / 4) (polynomialPeriodicSum g w) ζ

def DiscCover : Prop :=
  ∀ (N : ℕ) (g : Fin N → ℂ → ℂ) (m p : ℕ), (∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) →
    ∃ C : ℝ, ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)]
      (c : ∀ a, ℂ → J a → ℂ) (w : ∀ a, J a → Fin N → ℂ) (r η : ℝ),
      Fintype.card ι ≤ p → (∀ a, Fintype.card (J a) ≤ m) →
      (∀ a α, ∀ q ∈ ball (0 : ℂ) 1, c a q α = ∑ j, w a α j * g j q) →
      (∀ a, ∃ α, ∃ q ∈ ball (0 : ℂ) 1, c a q α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      Cov c r η (closedBall 0 (1 / 4)) (C * r⁻¹ ^ 2 * Real.log (1 / η))

def HalfStripCover : Prop :=
  ∀ (N δ : ℕ) (g : Fin N → ℂ → ℂ) (m p : ℕ), (∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) →
    ∃ C : ℝ, ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)]
      (c : ∀ a, ℂ → J a → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (r η Y : ℝ),
      Fintype.card ι ≤ p → (∀ a, Fintype.card (J a) ≤ m) →
      (∀ a α, ∀ u ∈ UpperHalfPlaneSet₅, c a u α = polynomialPeriodicSum g (w a α) u) →
      (∀ a, ∃ α, ∃ u ∈ UpperHalfPlaneSet₅, c a u α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 → 2 ≤ Y →
      Cov c r η (R ∩ {u | u.im ≤ Y}) (C * r⁻¹ ^ 2 * Real.log (Y / η) ^ 2)

abbrev HalfStripCoverStatement : Prop := HalfStripCover

theorem taylorDomination_const_one : TaylorDomination 0 1 1 (fun _ => (1 : ℂ)) 0 := by
  refine ⟨le_rfl, differentiableOn_const _, 0, le_rfl, ?_, ?_⟩
  · simp [aC]
  · intro t _
    simp [aC]

theorem not_taylorDomination_zero (μ : ℕ) (κ ρ : ℝ) (ζ : ℂ) : ¬ TaylorDomination μ κ ρ (fun _ => (0 : ℂ)) ζ := by
  rintro ⟨-, -, l, -, hl, -⟩
  apply hl
  simp [aC]

theorem good_unique (b : Unit → ℝ) (N : Unit → ℤ) (L s : ℝ) : Good b N L s :=
  ⟨(), fun l hl => absurd (Subsingleton.elim l ()) hl⟩

theorem not_good_example :
    ¬ Good (fun _ : Bool => (1 : ℝ)) (fun i => if i then 1 else 0) 2 0 := by
  rintro ⟨k, hk⟩
  have h := hk (!k) (by cases k <;> simp)
  norm_num at h

theorem theta_pos (μ : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) : 0 < theta μ κ := by
  unfold theta
  have : 0 < κ := by linarith
  positivity

end

end ZilberPinkModularCurves.A
