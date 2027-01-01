import Ising.Shared.Foundations.PressureSeries
import Ising.Shared.Analysis.PowerSeries.LogCoeffBound

/-!
# Coefficients of the logarithm of a complex polynomial without zeros in the unit disc
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- If `Q ∈ ℂ[X]` has constant coefficient `1` and no root of modulus `< 1`, then every
coefficient of its formal logarithm has modulus at most `deg Q`. -/
theorem norm_coeff_log_le_of_zero_free (Q : ℂ[X]) (hQ : Q.coeff 0 = 1)
    (hroot : ∀ z : ℂ, ‖z‖ < 1 → Q.eval z ≠ 0) (n : ℕ) :
    ‖PowerSeries.coeff n ((PowerSeries.log ℂ).subst ((Q : ℂ⟦X⟧) - 1))‖ ≤ Q.natDegree := by
  set F : ℂ⟦X⟧ := (PowerSeries.log ℂ).subst ((Q : ℂ⟦X⟧) - 1) with hF
  -- Step 1: `Q' = Q · F'`, from `log'(X) · (1 + X) = 1` and the chain rule.
  have hg0 : PowerSeries.constantCoeff ((Q : ℂ⟦X⟧) - 1) = 0 := by
    rw [map_sub, map_one, Polynomial.constantCoeff_coe, hQ, sub_self]
  have hg : PowerSeries.HasSubst ((Q : ℂ⟦X⟧) - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hg0
  have hinv : (PowerSeries.derivative (PowerSeries.log ℂ)).subst ((Q : ℂ⟦X⟧) - 1) *
      (Q : ℂ⟦X⟧) = 1 := by
    have h := congrArg (PowerSeries.substAlgHom (R := ℂ) hg)
      (PowerSeries.derivative_log_mul_one_add_X (A := ℂ))
    rw [map_mul, map_add, map_one, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_X hg, add_sub_cancel] at h
    exact h
  have hchain : PowerSeries.derivative (Q : ℂ⟦X⟧) =
      (Q : ℂ⟦X⟧) * PowerSeries.derivative F := by
    rw [hF, PowerSeries.derivative_subst hg, map_sub, PowerSeries.derivative_one, sub_zero]
    linear_combination (-PowerSeries.derivative (Q : ℂ⟦X⟧)) * hinv
  -- Step 2: factor `Q` over its roots, all of modulus `≥ 1`.
  have hQne : Q ≠ 0 := fun h ↦ by simp [h] at hQ
  have hroots : ∀ ρ ∈ Q.roots, 1 ≤ ‖ρ‖ := by
    intro ρ hρ
    refine le_of_not_gt fun hlt ↦ ?_
    exact hroot ρ hlt ((Polynomial.mem_roots hQne).mp hρ)
  have hne : ∀ ρ ∈ Q.roots, ρ ≠ 0 := fun ρ hρ h ↦ by
    have := hroots ρ hρ
    rw [h, norm_zero] at this
    linarith
  have hcard : Multiset.card Q.roots = Q.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hsplit : (Q : ℂ⟦X⟧) = PowerSeries.C Q.leadingCoeff *
      (Q.roots.map fun ρ ↦ PowerSeries.X - PowerSeries.C ρ).prod := by
    have h := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (p := Q) IsAlgClosed.card_roots_eq_natDegree
    calc (Q : ℂ⟦X⟧) = Polynomial.coeToPowerSeries.ringHom
          (Polynomial.C Q.leadingCoeff *
            (Q.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod) := by
          rw [h]
          rfl
      _ = _ := by
          rw [map_mul, map_multiset_prod, Multiset.map_map]
          simp [Function.comp_def]
  -- Step 3: `Q · S = X · Q'` for the sum `S` of the geometric series of the roots.
  set S : ℂ⟦X⟧ := (Q.roots.map fun ρ ↦
    PowerSeries.mk fun k ↦ if k = 0 then (0 : ℂ) else -ρ⁻¹ ^ k).sum with hS
  have hQS : (Q : ℂ⟦X⟧) * S = PowerSeries.X * PowerSeries.derivative (Q : ℂ⟦X⟧) := by
    have h := prod_X_sub_C_mul_sum_eq Q.roots hne
    rw [hsplit, Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul]
    linear_combination PowerSeries.C Q.leadingCoeff * h
  -- Step 4: `X · F' = S`, then compare coefficients.
  have hQne' : (Q : ℂ⟦X⟧) ≠ 0 := by
    rwa [Ne, Polynomial.coe_eq_zero_iff]
  have hkey : PowerSeries.X * PowerSeries.derivative F = S := by
    apply mul_left_cancel₀ hQne'
    rw [hQS, hchain]
    ring
  rcases n with _ | m
  · have h0 : PowerSeries.coeff 0 F = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact PowerSeries.constantCoeff_subst_eq_zero hg0 _ PowerSeries.constantCoeff_log
    rw [h0, norm_zero]
    exact Nat.cast_nonneg _
  · have hcoeff := congrArg (PowerSeries.coeff (m + 1)) hkey
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, hS, map_multiset_sum,
      Multiset.map_map] at hcoeff
    simp only [Function.comp_def, PowerSeries.coeff_mk, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ite_false] at hcoeff
    have hbound : ‖(Q.roots.map fun ρ ↦ -ρ⁻¹ ^ (m + 1)).sum‖ ≤ Q.natDegree := by
      refine (norm_multiset_sum_le _).trans ?_
      rw [Multiset.map_map]
      refine (Multiset.sum_le_card_nsmul _ 1 ?_).trans ?_
      · intro x hx
        obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.mp hx
        simp only [Function.comp_apply, norm_neg, norm_pow, norm_inv]
        exact pow_le_one₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_le_one_of_one_le₀ (hroots ρ hρ))
      · rw [Multiset.card_map, hcard, nsmul_eq_mul, mul_one]
    have hm : ‖((m : ℂ) + 1)‖ = (m : ℝ) + 1 := by
      rw [← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
    rw [← hcoeff, norm_mul, hm] at hbound
    have h1 : (1 : ℝ) ≤ m + 1 := le_add_of_nonneg_left (Nat.cast_nonneg m)
    exact (le_mul_of_one_le_right (norm_nonneg _) h1).trans hbound

end Ising3D
