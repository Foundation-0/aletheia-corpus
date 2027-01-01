import Ising.Shared.Analysis.PowerSeries.LogSubstMul

/-!
# Coefficients of the logarithm of a polynomial with a zero-free disc
-/

open scoped Polynomial

namespace Ising3D

/-- `(X - ρ) · ∑_{k ≥ 1} -(ρ⁻¹)ᵏ Xᵏ = X` in `ℂ⟦X⟧` for `ρ ≠ 0`. -/
theorem X_sub_C_mul_mk_inv_pow (ρ : ℂ) (hρ : ρ ≠ 0) :
    (PowerSeries.X - PowerSeries.C ρ) *
        PowerSeries.mk (fun k ↦ if k = 0 then (0 : ℂ) else -ρ⁻¹ ^ k) = PowerSeries.X := by
  ext k
  rcases k with _ | m
  · simp
  · rw [sub_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_X]
    rcases m with _ | j
    · simp [hρ]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, add_eq_right]
      rw [pow_succ, pow_succ, pow_succ]
      linear_combination (ρ⁻¹ ^ j * ρ⁻¹) * mul_inv_cancel₀ hρ

/-- Logarithmic derivative of a product of linear factors: for nonzero `ρ ∈ s`,
`∏ (X - ρ) · ∑ (∑_{k ≥ 1} -(ρ⁻¹)ᵏ Xᵏ) = X · (∏ (X - ρ))'` in `ℂ⟦X⟧`. -/
theorem prod_X_sub_C_mul_sum_eq (s : Multiset ℂ) (hs : ∀ ρ ∈ s, ρ ≠ 0) :
    (s.map fun ρ ↦ PowerSeries.X - PowerSeries.C ρ).prod *
        (s.map fun ρ ↦ PowerSeries.mk fun k ↦ if k = 0 then (0 : ℂ) else -ρ⁻¹ ^ k).sum =
      PowerSeries.X *
        PowerSeries.derivative (s.map fun ρ ↦ PowerSeries.X - PowerSeries.C ρ).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have h1 := X_sub_C_mul_mk_inv_pow a (hs a (Multiset.mem_cons_self a s))
    have h2 := ih fun ρ hρ ↦ hs ρ (Multiset.mem_cons_of_mem hρ)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, Derivation.leibniz,
      map_sub, PowerSeries.derivative_X, PowerSeries.derivative_C, sub_zero, smul_eq_mul]
    linear_combination (s.map fun ρ ↦ PowerSeries.X - PowerSeries.C ρ).prod * h1 +
      (PowerSeries.X - PowerSeries.C a) * h2

/-- If `P ∈ ℤ[X]` has constant coefficient `1` and no complex root of modulus `< r`, then the
`n`-th coefficient of the formal logarithm of `P` is at most `deg P / rⁿ` in absolute value. -/
theorem abs_coeff_log_le_of_zero_free (P : ℤ[X]) (hP : P.coeff 0 = 1) (r : ℝ) (hr : 0 < r)
    (hroot : ∀ z : ℂ, ‖z‖ < r → Polynomial.eval₂ (Int.castRingHom ℂ) z P ≠ 0) (n : ℕ) :
    |((PowerSeries.coeff n ((PowerSeries.log ℚ).subst
        (((P.map (Int.castRingHom ℚ) : ℚ[X]) : PowerSeries ℚ) - 1)) : ℚ) : ℝ)| ≤
      P.natDegree / r ^ n := by
  set φ : ℚ →+* ℂ := Rat.castHom ℂ with hφ
  set Pq : ℚ[X] := P.map (Int.castRingHom ℚ) with hPq
  set Pc : ℂ[X] := P.map (Int.castRingHom ℂ) with hPc
  set F : PowerSeries ℚ := (PowerSeries.log ℚ).subst ((Pq : PowerSeries ℚ) - 1)
  -- Step 1: `Pq' = Pq · F'` over `ℚ`.
  have hPq0 : PowerSeries.constantCoeff (Pq : PowerSeries ℚ) = 1 := by
    rw [Polynomial.constantCoeff_coe, hPq, Polynomial.coeff_map, hP, map_one]
  have hF0 : PowerSeries.constantCoeff F = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero
      (by rw [map_sub, map_one, sub_eq_zero]; exact hPq0) _ PowerSeries.constantCoeff_log
  have hexp : (PowerSeries.exp ℚ).subst F = (Pq : PowerSeries ℚ) :=
    exp_log_subst_eq_self (σ := Unit) hPq0
  have hchain : PowerSeries.derivative (Pq : PowerSeries ℚ) =
      (Pq : PowerSeries ℚ) * PowerSeries.derivative F := by
    rw [← hexp, PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hF0),
      PowerSeries.derivative_exp]
  -- Step 2: map to `ℂ` and factor `Pc`.
  have hmapD : ∀ G : PowerSeries ℚ, PowerSeries.derivative (PowerSeries.map φ G) =
      PowerSeries.map φ (PowerSeries.derivative G) := by
    intro G
    ext k
    simp [PowerSeries.coeff_derivative]
  have hmapP : PowerSeries.map φ (Pq : PowerSeries ℚ) = (Pc : PowerSeries ℂ) := by
    ext k
    simp [Pq, Pc]
  set Fc : PowerSeries ℂ := PowerSeries.map φ F with hFc
  have hchainC : PowerSeries.derivative (Pc : PowerSeries ℂ) =
      (Pc : PowerSeries ℂ) * PowerSeries.derivative Fc := by
    rw [← hmapP, hmapD, hchain, map_mul, hmapD]
  have hPc0 : Pc.coeff 0 = 1 := by simp [Pc, Polynomial.coeff_map, hP]
  have hPcne : Pc ≠ 0 := fun h ↦ by simp [h] at hPc0
  have hroots : ∀ ρ ∈ Pc.roots, r ≤ ‖ρ‖ := by
    intro ρ hρ
    refine le_of_not_gt fun hlt ↦ ?_
    have h := (Polynomial.mem_roots hPcne).mp hρ
    rw [Polynomial.IsRoot, hPc, Polynomial.eval_map] at h
    exact hroot ρ hlt h
  have hne : ∀ ρ ∈ Pc.roots, ρ ≠ 0 := fun ρ hρ h ↦ by
    have := hroots ρ hρ
    rw [h, norm_zero] at this
    linarith
  have hcard : Multiset.card Pc.roots = P.natDegree :=
    IsAlgClosed.card_roots_map_eq_natDegree_of_injective P Int.cast_injective
  have hsplit : (Pc : PowerSeries ℂ) = PowerSeries.C Pc.leadingCoeff *
      (Pc.roots.map fun ρ ↦ PowerSeries.X - PowerSeries.C ρ).prod := by
    have h := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (p := Pc) IsAlgClosed.card_roots_eq_natDegree
    calc (Pc : PowerSeries ℂ) = Polynomial.coeToPowerSeries.ringHom
          (Polynomial.C Pc.leadingCoeff *
            (Pc.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod) := by
          rw [h]
          rfl
      _ = _ := by
          rw [map_mul, map_multiset_prod, Multiset.map_map]
          simp [Function.comp_def]
  -- Step 3: `Pc · Q = X · Pc'`.
  set Q : PowerSeries ℂ := (Pc.roots.map fun ρ ↦
    PowerSeries.mk fun k ↦ if k = 0 then (0 : ℂ) else -ρ⁻¹ ^ k).sum with hQ
  have hPQ : (Pc : PowerSeries ℂ) * Q =
      PowerSeries.X * PowerSeries.derivative (Pc : PowerSeries ℂ) := by
    have h := prod_X_sub_C_mul_sum_eq Pc.roots hne
    rw [hsplit, Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul]
    linear_combination PowerSeries.C Pc.leadingCoeff * h
  -- Step 4: `X · Fc' = Q`, then compare coefficients.
  have hPcne' : (Pc : PowerSeries ℂ) ≠ 0 := by
    rwa [Ne, Polynomial.coe_eq_zero_iff]
  have hkey : PowerSeries.X * PowerSeries.derivative Fc = Q := by
    apply mul_left_cancel₀ hPcne'
    rw [hPQ, hchainC]
    ring
  rcases n with _ | m
  · have h0 : PowerSeries.coeff 0 F = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hF0]
    rw [h0, Rat.cast_zero, abs_zero, pow_zero, div_one]
    exact Nat.cast_nonneg _
  · have hcoeff := congrArg (PowerSeries.coeff (m + 1)) hkey
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, hFc, PowerSeries.coeff_map,
      hQ, map_multiset_sum, Multiset.map_map] at hcoeff
    simp only [Function.comp_def, PowerSeries.coeff_mk, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ite_false] at hcoeff
    have hbound : ‖(Pc.roots.map fun ρ ↦ -ρ⁻¹ ^ (m + 1)).sum‖ ≤
        P.natDegree * r⁻¹ ^ (m + 1) := by
      refine (norm_multiset_sum_le _).trans ?_
      rw [Multiset.map_map]
      refine (Multiset.sum_le_card_nsmul _ (r⁻¹ ^ (m + 1)) ?_).trans ?_
      · intro x hx
        obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.mp hx
        simp only [Function.comp_apply, norm_neg, norm_pow, norm_inv]
        exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_anti₀ hr (hroots ρ hρ)) _
      · rw [Multiset.card_map, hcard, nsmul_eq_mul]
    have hm : ‖((m : ℂ) + 1)‖ = (m : ℝ) + 1 := by
      rw [← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
    rw [← hcoeff, norm_mul, hφ, Rat.coe_castHom, Complex.norm_ratCast, hm] at hbound
    rw [div_eq_mul_inv, ← inv_pow]
    have h1 : (1 : ℝ) ≤ m + 1 := le_add_of_nonneg_left (Nat.cast_nonneg m)
    exact (le_mul_of_one_le_right (abs_nonneg _) h1).trans hbound

end Ising3D
