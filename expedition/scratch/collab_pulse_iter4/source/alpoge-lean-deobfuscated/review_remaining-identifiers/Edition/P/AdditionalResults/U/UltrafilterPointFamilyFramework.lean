/- Reading edition
Defines sequences of finite point sets indexed along a hyperfilter, exponential-character
parameter data, decay and analytic modelling conditions, and basic subfamily facts such as
the empty family never being large.
-/

import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.F

noncomputable section

open Filter Topology

abbrev PointCountHypotheses : Filter ℕ := (Filter.hyperfilter ℕ : Filter ℕ)

abbrev X (N ℓ : ℕ) : Type := (Fin N → ℂ) × (Fin ℓ → ℂ)

abbrev FinsetSequence (α : Type) : Type := ℕ → Finset α

abbrev SetSequence (N ℓ : ℕ) : Type := FinsetSequence (X N ℓ)

def hIdem4 (w : ℂ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * w)

def BoxInputIndex (T : ℕ → ℝ) (m : ℕ) : ℝ := Real.log (T m) ^ 2

def On2 {α : Type} (S : FinsetSequence α) (P : ℕ → α → Prop) : Prop :=
  ∀ᶠ m in PointCountHypotheses, ∀ x ∈ S m, P m x

def EventuallyPowerLowerBound {α : Type} (T : ℕ → ℝ) (S : FinsetSequence α) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ᶠ m in PointCountHypotheses, T m ^ η ≤ ((S m).card : ℝ)

def boundedSubdatumEmbedding {α : Type} (S' S : FinsetSequence α) : Prop := ∀ m, S' m ⊆ S m

def Base {N ℓ : ℕ} (T : ℕ → ℝ) (S : SetSequence N ℓ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ On2 S (fun m x => ‖x.1‖ ≤ T m ^ (-η))

structure PointFamilyParameters (ℓ : ℕ) where
  r : ℕ
  p : ℕ
  lam : ℕ → Fin r → ℂ
  c : ℕ → Fin p → ℂ
  κ : Fin p → Fin ℓ → ℚ
  neZero3 : ∀ m j, c m j ≠ 0
  tendsto2 : Tendsto lam PointCountHypotheses (𝓝 0)

def PointFamilyParameters.nu2 {ℓ : ℕ} (π : PointFamilyParameters ℓ) (m : ℕ) (E : Fin ℓ → ℂ) : Fin π.p → ℂ :=
  fun j => π.c m j * hIdem4 (∑ i, ((π.κ j i : ℚ) : ℂ) * E i)

abbrev PointFamilyParameters.W {ℓ : ℕ} (π : PointFamilyParameters ℓ) (N : ℕ) : Type :=
  (Fin π.r → ℂ) × (Fin π.p → ℂ) × (Fin N → ℂ)

def PointFamilyParameters.arg {N ℓ : ℕ} (π : PointFamilyParameters ℓ) (m : ℕ) (x : X N ℓ) : π.W N :=
  (π.lam m, π.nu2 m x.2, x.1)

def IsAdmissibleExtension {N ℓ : ℕ} (T : ℕ → ℝ) (π : PointFamilyParameters ℓ) (S : SetSequence N ℓ) : Prop :=
  ∀ C : ℝ, On2 S (fun m x => ‖π.nu2 m x.2‖ ≤ T m ^ (-C))

def AnalyticallyDetermines {ℓ : ℕ} (π' π : PointFamilyParameters ℓ) : Prop :=
  ∃ R : (Fin π'.r → ℂ) × (Fin π'.p → ℂ) → (Fin π.r → ℂ) × (Fin π.p → ℂ),
    AnalyticAt ℂ R 0 ∧ R 0 = 0 ∧
      ∀ᶠ m in PointCountHypotheses, ∀ E : Fin ℓ → ℂ, (π.lam m, π.nu2 m E) = R (π'.lam m, π'.nu2 m E)

def hasAnalyticModel {N ℓ : ℕ} (π : PointFamilyParameters ℓ) (S : SetSequence N ℓ) (Φ : π.W N → ℂ) (f : ℕ → X N ℓ → ℂ) : Prop :=
  AnalyticAt ℂ Φ 0 ∧ ∃ γ : ℕ → ℂ, (∀ m, γ m ≠ 0) ∧
    On2 S (fun m x => f m =ᶠ[𝓝 x] fun y => γ m * Φ (π.arg m y))

def isModelledFunction {N ℓ : ℕ} (T : ℕ → ℝ) (S : SetSequence N ℓ) (f : ℕ → X N ℓ → ℂ) : Prop :=
  ∃ (π : PointFamilyParameters ℓ) (Φ : π.W N → ℂ), IsAdmissibleExtension T π S ∧ hasAnalyticModel π S Φ f

def bounded_specialization_none {N : ℕ} (j : ℕ) (t : Fin N → ℂ) : Fin N → ℂ := fun i => if (i : ℕ) < j then 0 else t i

def basisVec2 (N : ℕ) (j : ℕ) : Fin N → ℂ := fun i => if (i : ℕ) = j then 1 else 0

def CoordinateConstraint {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (j : ℕ)
    (Φ : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ) : Prop :=
  Φ =ᶠ[𝓝 0] fun w => Φ (w.1, w.2.1, A.symm (bounded_specialization_none j (A w.2.2)))

def IsAdmissibleEquationSystem {N ℓ : ℕ} (T : ℕ → ℝ) (S : SetSequence N ℓ) (s : ℕ) (π : PointFamilyParameters ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ) : Prop :=
  s ≤ N ∧ IsAdmissibleExtension T π S ∧ ∀ j : Fin s,
    AnalyticAt ℂ (P j) 0 ∧ CoordinateConstraint A j (P j) ∧
      ¬ ((fun u : ℂ => P j (0, 0, u • A.symm (basisVec2 N j))) =ᶠ[𝓝 0] fun _ => 0) ∧
      On2 S (fun m x => P j (π.arg m x) = 0 ∧
        fderiv ℂ (P j) (π.arg m x) (0, 0, A.symm (basisVec2 N j)) ≠ 0)

def HasAdmissibleEquations {N ℓ : ℕ} (T : ℕ → ℝ) (S : SetSequence N ℓ) (s : ℕ) : Prop :=
  ∃ (π : PointFamilyParameters ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ), IsAdmissibleEquationSystem T S s π A P

def scaledOrbitSet {N ℓ s : ℕ} (π : PointFamilyParameters ℓ) (P : Fin s → π.W N → ℂ) (m : ℕ) : Set (X N ℓ) :=
  {y | ∀ j, P j (π.arg m y) = 0}

def hasConcentratedCharacter {N ℓ : ℕ} (T : ℕ → ℝ) (S : SetSequence N ℓ) : Prop :=
  ∃ κ : Fin ℓ → ℚ, κ ≠ 0 ∧ ∀ᶠ m in PointCountHypotheses, ∃ c : ℝ, ∀ x ∈ S m,
    |(∑ i, ((κ i : ℚ) : ℂ) * x.2 i).im - c| ≤ BoxInputIndex T m

theorem subfamily_refl {α : Type} (S : FinsetSequence α) : boundedSubdatumEmbedding S S := fun _ => subset_rfl

theorem on_mono {α : Type} {S : FinsetSequence α} {P Q : ℕ → α → Prop} (h : On2 S P)
    (hPQ : ∀ m x, P m x → Q m x) : On2 S Q :=
  h.mono fun m hm x hx => hPQ m x (hm x hx)

theorem eventuallyOn_of_subfamily {α : Type} {S S' : FinsetSequence α} {P : ℕ → α → Prop} (h : On2 S P) (hs : boundedSubdatumEmbedding S' S) :
    On2 S' P :=
  h.mono fun m hm x hx => hm x (hs m hx)

theorem not_largeFamily_empty {α : Type} (T : ℕ → ℝ) (hT : Tendsto T PointCountHypotheses atTop) :
    ¬ EventuallyPowerLowerBound T (fun _ => (∅ : Finset α)) := by
  rintro ⟨η, -, h⟩
  have h2 : ∀ᶠ m in PointCountHypotheses, 1 ≤ T m := hT.eventually_ge_atTop 1
  obtain ⟨m, hm, h1⟩ := (h.and h2).exists
  have : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith) η
  simp at hm
  linarith

end

end ModularFiniteness.F
