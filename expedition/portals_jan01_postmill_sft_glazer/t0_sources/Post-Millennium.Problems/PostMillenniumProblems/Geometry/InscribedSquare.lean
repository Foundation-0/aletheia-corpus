/-
Copyright (c) 2026 Stratum Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Charles Mynhardt
-/
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Inscribed Square Problem / Toeplitz' Conjecture (Problem 18)

Formalizes `IsSquare` in `ℝ × ℝ` and `InscribedSquareConjecture` for Jordan curves
(continuous, 1-periodic, injective on `[0, 1)`).
-/

namespace PostMillenniumProblems.Geometry

/-- Four points `p₁, p₂, p₃, p₄ ∈ ℝ²` form a non-degenerate square in cyclic order. -/
def IsSquare (p₁ p₂ p₃ p₄ : ℝ × ℝ) : Prop :=
  let d2 := fun (a b : ℝ × ℝ) => (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2
  0 < d2 p₁ p₂ ∧
  d2 p₁ p₂ = d2 p₂ p₃ ∧
  d2 p₂ p₃ = d2 p₃ p₄ ∧
  d2 p₃ p₄ = d2 p₄ p₁ ∧
  d2 p₁ p₃ = 2 * d2 p₁ p₂ ∧
  d2 p₂ p₄ = 2 * d2 p₁ p₂

/-- **Inscribed Square Problem (Toeplitz' Conjecture):** every Jordan curve in `ℝ²`
contains the four vertices of a square. -/
def InscribedSquareConjecture : Prop :=
  ∀ γ : ℝ → ℝ × ℝ,
    Continuous γ →
    (∀ t : ℝ, γ (t + 1) = γ t) →
    (∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ < 1 → 0 ≤ t₂ → t₂ < 1 → γ t₁ = γ t₂ → t₁ = t₂) →
    ∃ t₁ t₂ t₃ t₄ : ℝ,
      IsSquare (γ t₁) (γ t₂) (γ t₃) (γ t₄)

/-- The unit square `(0,0), (1,0), (1,1), (0,1)` satisfies `IsSquare`. -/
theorem isSquare_unit : IsSquare (0, 0) (1, 0) (1, 1) (0, 1) := by
  unfold IsSquare
  norm_num

/-- Cyclic rotation of vertices preserves `IsSquare`. -/
theorem isSquare_rot90 {p₁ p₂ p₃ p₄ : ℝ × ℝ} (h : IsSquare p₁ p₂ p₃ p₄) :
    IsSquare p₂ p₃ p₄ p₁ := by
  rcases h with ⟨hpos, h12, h23, h34, h13, h24⟩
  refine ⟨by linarith, h23, h34, h12.trans (h23.trans h34) |>.symm, ?_, ?_⟩
  · linarith
  · have : (p₃.1 - p₁.1) ^ 2 + (p₃.2 - p₁.2) ^ 2 =
        (p₁.1 - p₃.1) ^ 2 + (p₁.2 - p₃.2) ^ 2 := by ring
    linarith

/-- Reversing the cyclic order of vertices preserves `IsSquare`. -/
theorem isSquare_rev {p₁ p₂ p₃ p₄ : ℝ × ℝ} (h : IsSquare p₁ p₂ p₃ p₄) :
    IsSquare p₄ p₃ p₂ p₁ := by
  unfold IsSquare at h ⊢
  dsimp only at h ⊢
  rcases h with ⟨hpos, h12, h23, h34, h13, h24⟩
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The unit circle `(cos (2πt), sin (2πt))` contains an inscribed square at
`t = 0, 1/4, 1/2, 3/4`. -/
theorem unitCircle_has_inscribed_square :
    let γ : ℝ → ℝ × ℝ := fun t => (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t))
    ∃ t₁ t₂ t₃ t₄ : ℝ, IsSquare (γ t₁) (γ t₂) (γ t₃) (γ t₄) := by
  refine ⟨0, 1 / 4, 1 / 2, 3 / 4, ?_⟩
  unfold IsSquare
  simp only [mul_zero, Real.cos_zero, Real.sin_zero]
  have h1 : (2 : ℝ) * Real.pi * (1 / 4) = Real.pi / 2 := by ring
  have h2 : (2 : ℝ) * Real.pi * (1 / 2) = Real.pi := by ring
  have h3 : (2 : ℝ) * Real.pi * (3 / 4) = Real.pi + Real.pi / 2 := by ring
  rw [h1, h2, h3, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_pi, Real.sin_pi]
  norm_num

/-- Translation invariance of `IsSquare`. -/
theorem isSquare_translate {p₁ p₂ p₃ p₄ v : ℝ × ℝ} (h : IsSquare p₁ p₂ p₃ p₄) :
    IsSquare (p₁.1 + v.1, p₁.2 + v.2) (p₂.1 + v.1, p₂.2 + v.2)
      (p₃.1 + v.1, p₃.2 + v.2) (p₄.1 + v.1, p₄.2 + v.2) := by
  unfold IsSquare at h ⊢
  simpa only [add_sub_add_right_eq_sub] using h

/-- Positive scaling invariance of `IsSquare`. -/
theorem isSquare_scale {p₁ p₂ p₃ p₄ : ℝ × ℝ} {c : ℝ} (hc : 0 < c)
    (h : IsSquare p₁ p₂ p₃ p₄) :
    IsSquare (c * p₁.1, c * p₁.2) (c * p₂.1, c * p₂.2)
      (c * p₃.1, c * p₃.2) (c * p₄.1, c * p₄.2) := by
  unfold IsSquare at h ⊢
  dsimp only at h ⊢
  have hsq : ∀ a b : ℝ × ℝ,
      (c * a.1 - c * b.1) ^ 2 + (c * a.2 - c * b.2) ^ 2 =
        c ^ 2 * ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) := fun a b => by ring
  simp only [hsq]
  rcases h with ⟨hpos, h12, h23, h34, h13, h24⟩
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  refine ⟨mul_pos hc2 hpos, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h12]
  · rw [h23]
  · rw [h34]
  · rw [h13]; ring
  · rw [h24]; ring

/-- A `C²` Jordan curve in `ℝ²` (1-periodic, injective on `[0, 1)`). -/
def IsSmoothJordanCurve (γ : ℝ → ℝ × ℝ) : Prop :=
  ContDiff ℝ 2 γ ∧
  (∀ t : ℝ, γ (t + 1) = γ t) ∧
  (∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ < 1 → 0 ≤ t₂ → t₂ < 1 → γ t₁ = γ t₂ → t₁ = t₂)

/-- **Šnirel'man's Theorem (1944):** every `C²` Jordan curve in `ℝ²` contains the
four vertices of an inscribed square. -/
def SnirelmanTheorem : Prop :=
  ∀ γ : ℝ → ℝ × ℝ, IsSmoothJordanCurve γ →
    ∃ t₁ t₂ t₃ t₄ : ℝ, IsSquare (γ t₁) (γ t₂) (γ t₃) (γ t₄)

/-- `InscribedSquareConjecture` implies `SnirelmanTheorem`. -/
theorem inscribedSquareConjecture_implies_snirelman (h : InscribedSquareConjecture) :
    SnirelmanTheorem :=
  fun γ hγ => h γ hγ.1.continuous hγ.2.1 hγ.2.2

end PostMillenniumProblems.Geometry
