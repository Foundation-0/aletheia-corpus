/- Reading edition
Derives a theta modularity statement from an auxiliary hypothesis package by extracting
stabilizer and nonvanishing components and combining them.
-/

import Mathlib
import P.Siegel.T.ThetaUniformizationAssembly
set_option autoImplicit false

namespace Siegel2.AnalyticUniformization

theorem theta_modularity_from_aux : ThetaModularityFromAux := by
  intro hA2 g M 𝒯 hL
  obtain ⟨hstab, -, -, hStabAux, -⟩ := hA2 g M 𝒯 hL
  obtain ⟨hM, -, _, _, _, -, -, -, -, -, hB⟩ := hL
  refine ⟨8 * M ^ 2 * Fintype.card (Equiv.Perm (LayeredIndex g M)),
    Nat.mul_pos (by positivity) Fintype.card_pos, ?_⟩
  intro γ hγ τ hτ i
  obtain ⟨s', hScalarProperty, hs'⟩ := (hstab γ).1 hγ τ hτ
  obtain ⟨π, ζ, hζ, -, hmono⟩ := hB.mono γ
  obtain ⟨s, hs, hπ⟩ := hmono τ hτ
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 (hStabAux τ hτ)
  have step : ∀ j, thetaConstantAtLevel M τ (π j) ^ (8 * M ^ 2) = (s / s') ^ (8 * M ^ 2) * thetaConstantAtLevel M τ j ^ (8 * M ^ 2) := by
    intro j
    have h1 := hπ j
    rw [hs'] at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    have h2 : thetaConstantAtLevel M τ (π j) = s / s' * ζ j * thetaConstantAtLevel M τ j := by
      field_simp
      linear_combination h1
    rw [h2, mul_pow, mul_pow, hζ j, mul_one]
  have iter : ∀ k : ℕ, thetaConstantAtLevel M τ ((π ^ k) i₀) ^ (8 * M ^ 2) =
      ((s / s') ^ (8 * M ^ 2)) ^ k * thetaConstantAtLevel M τ i₀ ^ (8 * M ^ 2) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, step, ih]; ring
  have hr : ((s / s') ^ (8 * M ^ 2)) ^ Fintype.card (Equiv.Perm (LayeredIndex g M)) = 1 := by
    have h := iter (Fintype.card (Equiv.Perm (LayeredIndex g M)))
    rw [pow_card_eq_one, Equiv.Perm.one_apply] at h
    exact mul_right_cancel₀ (pow_ne_zero _ hi₀) (h.symm.trans (one_mul _).symm)
  have hss : s ^ (8 * M ^ 2 * Fintype.card (Equiv.Perm (LayeredIndex g M))) =
      s' ^ (8 * M ^ 2 * Fintype.card (Equiv.Perm (LayeredIndex g M))) := by
    rw [← pow_mul, div_pow] at hr
    exact (div_eq_one_iff_eq (pow_ne_zero _ hScalarProperty)).1 hr
  have hScalarPowEq : s' ^ (2 * (8 * M ^ 2 * Fintype.card (Equiv.Perm (LayeredIndex g M)))) =
      (den γ.1 τ).det ^ (8 * M ^ 2 * Fintype.card (Equiv.Perm (LayeredIndex g M))) := by
    calc s' ^ (2 * (8 * M ^ 2 * Fintype.card (Equiv.Perm (LayeredIndex g M))))
        = (s ^ (8 * M ^ 2 * Fintype.card (Equiv.Perm (LayeredIndex g M)))) ^ 2 := by
          rw [hss, ← pow_mul, mul_comm]
      _ = (s ^ (16 * M ^ 2)) ^ Fintype.card (Equiv.Perm (LayeredIndex g M)) := by
          rw [← pow_mul, ← pow_mul]; ring_nf
      _ = _ := by rw [hs, ← pow_mul]
  rw [hs']
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_pow, hScalarPowEq]

end Siegel2.AnalyticUniformization
