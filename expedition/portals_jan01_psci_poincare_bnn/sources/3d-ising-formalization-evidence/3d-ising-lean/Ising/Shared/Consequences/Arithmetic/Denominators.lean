import Ising.Shared.Arithmetic.Integrality.DenominatorBounds

/-!
# The denominator table of Theorem HB: statements C61–C66 of `Challenge_full.lean`
-/

namespace Ising3D

/-- The rigorous bootstrap interval for `Δ_ε`: `1.41262528 ± 0.00000029`. -/
def epsBox : Set ℝ := Set.Icc 1.41262499 1.41262557

/-- The rigorous bootstrap interval for `Δ_σ`: `0.518148806 ± 0.000000024`. -/
def sigBox : Set ℝ := Set.Icc 0.518148782 0.518148830

/-- Real-valued form of `den_ge_of_noFracBelow`: if `noFracBelow a b a' b' N` holds, every
rational whose real cast lies in `[a / b, a' / b']` has denominator at least `N`. -/
theorem den_ge_of_noFracBelow_real (a b a' b' N : ℕ) (hb : 0 < b) (hb' : 0 < b')
    (h : noFracBelow a b a' b' N = true) (x : ℚ) (h₁ : (a : ℝ) / b ≤ x)
    (h₂ : (x : ℝ) ≤ (a' : ℝ) / b') : N ≤ x.den := by
  refine den_ge_of_noFracBelow a b a' b' N hb hb' h x ?_ ?_
  · rw [← Rat.cast_le (K := ℝ)]
    push_cast
    exact h₁
  · rw [← Rat.cast_le (K := ℝ)]
    push_cast
    exact h₂

/-- The endpoints of `epsBox` written as fractions. -/
theorem epsBox_bounds {Δ : ℝ} (hΔ : Δ ∈ epsBox) :
    141262499 / 100000000 ≤ Δ ∧ Δ ≤ 141262557 / 100000000 := by
  obtain ⟨h₁, h₂⟩ := hΔ
  norm_num at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- The endpoints of `sigBox` written as fractions. -/
theorem sigBox_bounds {Δ : ℝ} (hΔ : Δ ∈ sigBox) :
    518148782 / 1000000000 ≤ Δ ∧ Δ ≤ 518148830 / 1000000000 := by
  obtain ⟨h₁, h₂⟩ := hΔ
  norm_num at h₁ h₂ ⊢
  exact ⟨h₁, h₂⟩

/-- **C61** (denominator table, row `α = (3 - 2Δ_ε)/(3 - Δ_ε)`): minimal denominator `1844`,
attained by `203/1844`. -/
theorem denominator_alpha :
    (∀ Δ ∈ epsBox, ∀ x : ℚ, (x : ℝ) = (3 - 2 * Δ) / (3 - Δ) → 1844 ≤ x.den) ∧
      ∃ Δ ∈ epsBox, (3 - 2 * Δ) / (3 - Δ) = ((203 / 1844 : ℚ) : ℝ) := by
  refine ⟨fun Δ hΔ x hx ↦ ?_, 4923 / 3485, ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := epsBox_bounds hΔ
    have hpos : (0 : ℝ) < 3 - Δ := by linarith
    refine den_ge_of_noFracBelow_real 5824962 52912481 17475002 158737501 1844 (by norm_num)
      (by norm_num) (by decide +kernel) x ?_ ?_
    · rw [hx, le_div_iff₀ hpos]
      push_cast
      linarith
    · rw [hx, div_le_iff₀ hpos]
      push_cast
      linarith
  · norm_num [epsBox]
  · norm_num

/-- **C62** (denominator table, row `2 - α = 3/(3 - Δ_ε)`): minimal denominator `1844`, attained
by `3485/1844`. -/
theorem denominator_two_sub_alpha :
    (∀ Δ ∈ epsBox, ∀ x : ℚ, (x : ℝ) = 3 / (3 - Δ) → 1844 ≤ x.den) ∧
      ∃ Δ ∈ epsBox, 3 / (3 - Δ) = ((3485 / 1844 : ℚ) : ℝ) := by
  refine ⟨fun Δ hΔ x hx ↦ ?_, 4923 / 3485, ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := epsBox_bounds hΔ
    have hpos : (0 : ℝ) < 3 - Δ := by linarith
    refine den_ge_of_noFracBelow_real 300000000 158737501 100000000 52912481 1844 (by norm_num)
      (by norm_num) (by decide +kernel) x ?_ ?_
    · rw [hx, le_div_iff₀ hpos]
      push_cast
      linarith
    · rw [hx, div_le_iff₀ hpos]
      push_cast
      linarith
  · norm_num [epsBox]
  · norm_num

/-- **C63** (denominator table, row `Δ_ε`): minimal denominator `1299`, attained by
`1835/1299`. -/
theorem denominator_delta_eps :
    (∀ Δ ∈ epsBox, ∀ x : ℚ, (x : ℝ) = Δ → 1299 ≤ x.den) ∧
      ((1835 / 1299 : ℚ) : ℝ) ∈ epsBox := by
  refine ⟨fun Δ hΔ x hx ↦ ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := epsBox_bounds hΔ
    rw [← hx] at h₁ h₂
    refine den_ge_of_mem_box x ?_ ?_
    · rw [← Rat.cast_le (K := ℝ)]
      push_cast
      exact h₁
    · rw [← Rat.cast_le (K := ℝ)]
      push_cast
      exact h₂
  · norm_num [epsBox]

/-- **C64** (denominator table, row `ν = 1/(3 - Δ_ε)`): minimal denominator `2062`, attained by
`1299/2062`. -/
theorem denominator_nu :
    (∀ Δ ∈ epsBox, ∀ x : ℚ, (x : ℝ) = 1 / (3 - Δ) → 2062 ≤ x.den) ∧
      ∃ Δ ∈ epsBox, 1 / (3 - Δ) = ((1299 / 2062 : ℚ) : ℝ) := by
  refine ⟨fun Δ hΔ x hx ↦ ?_, 1835 / 1299, ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := epsBox_bounds hΔ
    have hpos : (0 : ℝ) < 3 - Δ := by linarith
    refine den_ge_of_noFracBelow_real 100000000 158737501 100000000 158737443 2062 (by norm_num)
      (by norm_num) (by decide +kernel) x ?_ ?_
    · rw [hx, le_div_iff₀ hpos]
      push_cast
      linarith
    · rw [hx, div_le_iff₀ hpos]
      push_cast
      linarith
  · norm_num [epsBox]
  · norm_num

/-- **C65** (denominator table, row `α/ν = 3 - 2Δ_ε`): minimal denominator `1196`, attained by
`209/1196`. -/
theorem denominator_alpha_div_nu :
    (∀ Δ ∈ epsBox, ∀ x : ℚ, (x : ℝ) = 3 - 2 * Δ → 1196 ≤ x.den) ∧
      ∃ Δ ∈ epsBox, 3 - 2 * Δ = ((209 / 1196 : ℚ) : ℝ) := by
  refine ⟨fun Δ hΔ x hx ↦ ?_, 3379 / 2392, ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := epsBox_bounds hΔ
    refine den_ge_of_noFracBelow_real 17474886 100000000 17475002 100000000 1196 (by norm_num)
      (by norm_num) (by decide +kernel) x ?_ ?_
    · rw [hx]
      push_cast
      linarith
    · rw [hx]
      push_cast
      linarith
  · norm_num [epsBox]
  · norm_num

/-- **C66** (denominator table, row `γ = (3 - 2Δ_σ)/(3 - Δ_ε)` on the product box): minimal
denominator `1354`, attained by `1675/1354`. -/
theorem denominator_gamma :
    (∀ Δ ∈ epsBox, ∀ Δ' ∈ sigBox, ∀ x : ℚ, (x : ℝ) = (3 - 2 * Δ') / (3 - Δ) → 1354 ≤ x.den) ∧
      ∃ Δ ∈ epsBox, ∃ Δ' ∈ sigBox, (3 - 2 * Δ') / (3 - Δ) = ((1675 / 1354 : ℚ) : ℝ) := by
  refine ⟨fun Δ hΔ Δ' hΔ' x hx ↦ ?_, 28252501 / 20000000, ?_, 1122517567 / 2166400000, ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := epsBox_bounds hΔ
    obtain ⟨h₃, h₄⟩ := sigBox_bounds hΔ'
    have hpos : (0 : ℝ) < 3 - Δ := by linarith
    refine den_ge_of_noFracBelow_real 1963702340 1587375010 1963702436 1587374430 1354
      (by norm_num) (by norm_num) (by decide +kernel) x ?_ ?_
    · rw [hx, le_div_iff₀ hpos]
      push_cast
      linarith
    · rw [hx, div_le_iff₀ hpos]
      push_cast
      linarith
  · norm_num [epsBox]
  · norm_num [sigBox]
  · norm_num

end Ising3D
