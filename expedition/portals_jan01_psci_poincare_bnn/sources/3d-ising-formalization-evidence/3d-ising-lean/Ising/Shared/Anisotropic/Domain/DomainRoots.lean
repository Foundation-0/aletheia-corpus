import Ising.Shared.Analysis.PowerSeries.LogCoeffComplex

/-!
# The formal logarithm of a polynomial without zeros in the closed unit disc, summed at `1`

For `Q ∈ ℂ[X]` with `Q(0) = 1`, the coefficients of the formal logarithm `log Q` are
`[sⁿ] log Q = -(1/n) Σ_ρ ρ^{-n}` (sum over the roots of `Q` with multiplicity). If every root
has modulus `> 1`, the coefficients are summable and their sum `Σ_ρ Log (1 - 1/ρ)` is a
logarithm of `Q(1)` (`combD_hasSum_log_poly`). This is the one-variable input of the analytic
realisation in Lemma `aniso:analytic` of the combined manuscript.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- **Coefficients of the formal logarithm of a polynomial.** For `Q(0) = 1`,
`[sⁿ] log Q = Σ_ρ -(ρ^{-n} / n)` over the roots `ρ` of `Q`. -/
theorem combD_coeff_log_eq (Q : ℂ[X]) (hQ : Q.coeff 0 = 1) (n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.log ℂ).subst ((Q : ℂ⟦X⟧) - 1)) =
      (Q.roots.map fun ρ ↦ -(ρ⁻¹ ^ n / (n : ℂ))).sum := by
  set F : ℂ⟦X⟧ := (PowerSeries.log ℂ).subst ((Q : ℂ⟦X⟧) - 1) with hF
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
  have hQne : Q ≠ 0 := fun h ↦ by simp [h] at hQ
  have hne : ∀ ρ ∈ Q.roots, ρ ≠ 0 := fun ρ hρ h ↦ by
    have h1 := (Polynomial.mem_roots hQne).mp hρ
    rw [h, Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero, hQ] at h1
    exact one_ne_zero h1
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
  set S : ℂ⟦X⟧ := (Q.roots.map fun ρ ↦
    PowerSeries.mk fun k ↦ if k = 0 then (0 : ℂ) else -ρ⁻¹ ^ k).sum with hS
  have hQS : (Q : ℂ⟦X⟧) * S = PowerSeries.X * PowerSeries.derivative (Q : ℂ⟦X⟧) := by
    have h := prod_X_sub_C_mul_sum_eq Q.roots hne
    rw [hsplit, Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul]
    linear_combination PowerSeries.C Q.leadingCoeff * h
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
    rw [h0]
    simp
  · have hcoeff := congrArg (PowerSeries.coeff (m + 1)) hkey
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, hS, map_multiset_sum,
      Multiset.map_map] at hcoeff
    simp only [Function.comp_def, PowerSeries.coeff_mk, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ite_false] at hcoeff
    have hm : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    rw [eq_div_of_mul_eq hm hcoeff, div_eq_mul_inv, ← Multiset.sum_map_mul_right]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun ρ _ ↦ ?_)
    push_cast
    ring

/-- Summing a finite family (indexed by a multiset) of convergent series termwise. -/
theorem combD_hasSum_multiset_sum (s : Multiset ℂ) (f : ℂ → ℕ → ℂ) (g : ℂ → ℂ)
    (h : ∀ ρ ∈ s, HasSum (f ρ) (g ρ)) :
    HasSum (fun n ↦ (s.map fun ρ ↦ f ρ n).sum) (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (h a (Multiset.mem_cons_self a s)).add
      (ih fun ρ hρ ↦ h ρ (Multiset.mem_cons_of_mem hρ))

/-- The exponential of a multiset sum is the product of the exponentials. -/
theorem combD_exp_multiset_sum (s : Multiset ℂ) (g : ℂ → ℂ) :
    Complex.exp (s.map g).sum = (s.map fun ρ ↦ Complex.exp (g ρ)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons, Complex.exp_add, ih]

/-- **The formal logarithm of a polynomial, summed at `1`.** If `Q(0) = 1` and every root of
`Q` has modulus `> 1`, the coefficients of `log Q` have the sum `ℓ = Σ_ρ Log (1 - 1/ρ)`, and
`exp ℓ = Q(1)`. -/
theorem combD_hasSum_log_poly (Q : ℂ[X]) (hQ : Q.coeff 0 = 1)
    (hroot : ∀ ρ ∈ Q.roots, 1 < ‖ρ‖) :
    HasSum (fun n ↦ PowerSeries.coeff n ((PowerSeries.log ℂ).subst ((Q : ℂ⟦X⟧) - 1)))
        (Q.roots.map fun ρ ↦ Complex.log (1 - ρ⁻¹)).sum ∧
      Complex.exp (Q.roots.map fun ρ ↦ Complex.log (1 - ρ⁻¹)).sum = Q.eval 1 := by
  have hinv : ∀ ρ ∈ Q.roots, ‖ρ⁻¹‖ < 1 := fun ρ hρ ↦ by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ (hroot ρ hρ)
  have hρ0 : ∀ ρ ∈ Q.roots, ρ ≠ 0 := fun ρ hρ h ↦ by
    have := hroot ρ hρ
    rw [h, norm_zero] at this
    linarith
  refine ⟨?_, ?_⟩
  · simp_rw [combD_coeff_log_eq Q hQ]
    refine combD_hasSum_multiset_sum _ _ _ fun ρ hρ ↦ ?_
    have h := (Complex.hasSum_taylorSeries_neg_log (hinv ρ hρ)).neg
    rwa [neg_neg] at h
  · have hone : ∀ ρ ∈ Q.roots, 1 - ρ⁻¹ ≠ 0 := fun ρ hρ h ↦ by
      have h1 : ρ⁻¹ = 1 := (sub_eq_zero.1 h).symm
      have := hinv ρ hρ
      rw [h1, norm_one] at this
      exact lt_irrefl _ this
    rw [combD_exp_multiset_sum, Multiset.map_congr rfl fun ρ hρ ↦ Complex.exp_log (hone ρ hρ)]
    have hsplit := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (p := Q) IsAlgClosed.card_roots_eq_natDegree
    have hQ0 : Q.eval 0 = 1 := by rw [← Polynomial.coeff_zero_eq_eval_zero, hQ]
    have h0 : Q.leadingCoeff * (Q.roots.map fun ρ ↦ -ρ).prod = 1 := by
      have h := congrArg (Polynomial.eval 0) hsplit
      rw [hQ0, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_multiset_prod, Multiset.map_map] at h
      simpa [Function.comp_def] using h
    have h1 : Q.eval 1 = Q.leadingCoeff * (Q.roots.map fun ρ ↦ 1 - ρ).prod := by
      conv_lhs => rw [← hsplit]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
        Multiset.map_map]
      simp
    have h2 : (Q.roots.map fun ρ ↦ 1 - ρ).prod =
        (Q.roots.map fun ρ ↦ -ρ).prod * (Q.roots.map fun ρ ↦ 1 - ρ⁻¹).prod := by
      rw [← Multiset.prod_map_mul]
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun ρ hρ ↦ ?_)
      field_simp [hρ0 ρ hρ]
      ring
    rw [h1, h2, ← mul_assoc, h0, one_mul]

end Ising3D
