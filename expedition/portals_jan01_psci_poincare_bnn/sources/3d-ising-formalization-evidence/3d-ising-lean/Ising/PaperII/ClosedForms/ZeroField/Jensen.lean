import Ising.PaperII.ClosedForms.ZeroField.Clear
import Ising.PaperII.ClosedForms.ZeroField.Factor
import Ising.PaperII.ClosedForms.ZeroField.AlgCoeff

/-!
# The formal Jensen formula for one angle (stage NoGoB, part B2)

`noGoB_jensen`: for a polynomial `P` in one coupling `t` with Laurent-polynomial coefficients in
ONE angle `z` and `P(0, z) = 1`, the torus mean of `log P` is the logarithm of an algebraic
series,

  `(2π)⁻¹ ∫ log P(t, e^{iθ}) dθ = log b(t)`,  `b ∈ 1 + tℂ⟦t⟧` algebraic over `ℂ(t)`.

Proof. Clear the negative powers: `z^a P = U ∈ ℂ[t][z]` (`noGoB_clear`); modulo `t`, `U ≡ z^a`.
Weierstrass preparation over `ℂ⟦t⟧` factors `U = f · B` in `ℂ⟦t⟧[z]` with `f` monic of degree
`a`, `f ≡ z^a (mod t)` (`noGoB_factor`); `f` carries the `a` roots that vanish at `t = 0`. With
the reversed polynomial `f^{rev}(w) = w^a f(1/w)`,

  `P(t, z) = f^{rev}(t, z⁻¹) · B(t, z)`,

where `f^{rev}(t, 0) = 1`, `f^{rev}(0, w) = 1` and `B(0, z) = 1`. The logarithm of the first
factor is a series in `z⁻¹`, that of the second a series in `z`, so the constant term in `z` of
`log P` is `log f^{rev}(t, 0) + log B(t, 0) = log B(t, 0)` (`noGoB_ct_log_evalAt`). Finally
`b = B(t, 0)` is algebraic, being a coefficient of the cofactor of a monic factor of a polynomial
over `ℂ[t]` (`noGoB_isAlgebraic_coeff_of_monic_mul`).

This is the formal counterpart of Jensen's formula `(2π)⁻¹ ∫ log |g(e^{iθ})| dθ =
log |g(0)| - Σ log |ζ|` (sum over the zeros `ζ` in the unit disc): the zeros of `U(t, ·)` that
tend to `0` with `t` are those of `f`, and `b = U(t, 0) / f(t, 0)` when `f(t, 0) ≠ 0`.

Degenerate cases covered: `a = 0` (no negative powers; `f = 1`), `P` constant in `z`
(`b = P`), and `U` divisible by `z` (`f(t, 0) = 0`; the statement uses `B(t, 0)`, not a
quotient).
-/

set_option autoImplicit false

open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

/-- The logarithm of the constant series `1` is `0`. -/
theorem noGoB_logOf_one : PowerSeries.logOf (1 : ℂ⟦X⟧) = 0 := by
  rw [PowerSeries.logOf_eq, sub_self,
    PowerSeries.subst_zero_of_constantCoeff_zero PowerSeries.constantCoeff_log]

/-- If `f ∈ ℂ⟦t⟧[z]` is monic with all lower coefficients vanishing at `t = 0`, its reversal
`f^{rev}(w) = w^{deg f} f(1/w)` reduces to `1` modulo `t`. -/
theorem noGoB_map_reverse_eq_one (f : Polynomial ℂ⟦X⟧) (hf : f.Monic)
    (hlow : ∀ i < f.natDegree, PowerSeries.constantCoeff (f.coeff i) = 0) :
    f.reverse.map (PowerSeries.constantCoeff (R := ℂ)) = 1 := by
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_reverse, Polynomial.coeff_one]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [Polynomial.revAt_le (Nat.zero_le _), Nat.sub_zero, hf.coeff_natDegree, map_one]
    simp only [↓reduceIte]
  · simp only [hi.ne', ↓reduceIte]
    by_cases hia : i ≤ f.natDegree
    · rw [Polynomial.revAt_le hia, hlow _ (by omega)]
    · rw [Polynomial.revAt_eq_self_of_lt (not_le.mp hia),
        Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hia), map_zero]

/-- **Formal Jensen formula for one angle, in `ℂ[z^{±1}]⟦t⟧`.** Let `g` be a series in `t` with
Laurent-polynomial coefficients in `z`, `g(0, z) = 1`, such that `z^a g = U(t, z)` for some
`U ∈ ℂ[t][z]`. Then the constant term in `z` of `log g` is `log b` for a series `b ∈ 1 + tℂ⟦t⟧`
algebraic over `ℂ[t]`. -/
theorem noGoB_jensen_series (g : PowerSeries (onsager_Angle 1))
    (hg0 : PowerSeries.constantCoeff g = 1) (a : ℕ) (U : ℂ[X][X])
    (hU : (PowerSeries.C noGoB_z : PowerSeries (onsager_Angle 1)) ^ a * g =
      noGoB_evalAt noGoB_z (U.map (algebraMap ℂ[X] ℂ⟦X⟧))) :
    ∃ b : ℂ⟦X⟧, PowerSeries.constantCoeff b = 1 ∧ IsAlgebraic ℂ[X] b ∧
      noGoB_ct ((PowerSeries.log ℂ).subst (g - 1)) = PowerSeries.logOf b := by
  have hz1 : (Finsupp.single (0 : Fin 1) (1 : ℤ)) 0 ≠ 0 := by simp
  have hz2 : (Finsupp.single (0 : Fin 1) (-1 : ℤ)) 0 ≠ 0 := by simp
  -- modulo `t`, `U ≡ z^a`
  have hVred : (U.map (algebraMap ℂ[X] ℂ⟦X⟧)).map (PowerSeries.constantCoeff (R := ℂ)) =
      Polynomial.X ^ a := by
    apply noGoB_eval₂_injective hz1
    change ((U.map (algebraMap ℂ[X] ℂ⟦X⟧)).map (PowerSeries.constantCoeff (R := ℂ))).eval₂
      (algebraMap ℂ (onsager_Angle 1)) noGoB_z =
        (Polynomial.X ^ a : ℂ[X]).eval₂ (algebraMap ℂ (onsager_Angle 1)) noGoB_z
    rw [← noGoB_constantCoeff_evalAt, ← hU, map_mul, map_pow, PowerSeries.constantCoeff_C, hg0,
      mul_one, Polynomial.eval₂_X_pow]
  have hU0 : U ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero, Polynomial.map_zero] at hVred
    exact pow_ne_zero a Polynomial.X_ne_zero hVred.symm
  -- Weierstrass factorisation and algebraicity of the cofactor
  obtain ⟨f, B, hfm, hfd, hflow, hVfB⟩ := noGoB_factor _ a hVred
  have hBalg := noGoB_isAlgebraic_coeff_of_monic_mul U hU0 f B hfm hVfB 0
  -- `g = f^{rev}(t, z⁻¹) · B(t, z)`
  have hunit : (PowerSeries.C noGoB_zInv : PowerSeries (onsager_Angle 1)) ^ a *
      (PowerSeries.C noGoB_z) ^ a = 1 := by
    rw [← mul_pow, ← map_mul, mul_comm, noGoB_z_mul_zInv, map_one, one_pow]
  have hgfac : g = noGoB_evalAt noGoB_zInv f.reverse * noGoB_evalAt noGoB_z B := by
    have h1 : (PowerSeries.C noGoB_z : PowerSeries (onsager_Angle 1)) ^ a * g =
        (PowerSeries.C noGoB_z) ^ a *
          (noGoB_evalAt noGoB_zInv f.reverse * noGoB_evalAt noGoB_z B) := by
      rw [hU, hVfB, map_mul, ← noGoB_evalAt_reverse f, hfd]
      ring
    calc g = (PowerSeries.C noGoB_zInv) ^ a * ((PowerSeries.C noGoB_z) ^ a * g) := by
          rw [← mul_assoc, hunit, one_mul]
      _ = noGoB_evalAt noGoB_zInv f.reverse * noGoB_evalAt noGoB_z B := by
          rw [h1, ← mul_assoc, hunit, one_mul]
  -- both factors are `1` at `t = 0`
  have hc1 : PowerSeries.constantCoeff (noGoB_evalAt noGoB_zInv f.reverse) = 1 := by
    rw [noGoB_constantCoeff_evalAt, noGoB_map_reverse_eq_one f hfm (hfd ▸ hflow),
      Polynomial.eval₂_one]
  have hc2 : PowerSeries.constantCoeff (noGoB_evalAt noGoB_z B) = 1 := by
    have h := congrArg (PowerSeries.constantCoeff (R := onsager_Angle 1)) hgfac
    rw [map_mul, hc1, one_mul, hg0] at h
    exact h.symm
  -- the two logarithms
  have e1 : noGoB_ct ((PowerSeries.log ℂ).subst (noGoB_evalAt noGoB_zInv f.reverse - 1)) =
      PowerSeries.logOf (f.reverse.coeff 0) := noGoB_ct_log_evalAt hz2 f.reverse hc1
  have e2 : noGoB_ct ((PowerSeries.log ℂ).subst (noGoB_evalAt noGoB_z B - 1)) =
      PowerSeries.logOf (B.coeff 0) := noGoB_ct_log_evalAt hz1 B hc2
  have e3 : noGoB_ct (noGoB_evalAt noGoB_z B) = B.coeff 0 := noGoB_ct_evalAt hz1 B
  refine ⟨B.coeff 0, ?_, hBalg, ?_⟩
  · have h := noGoB_constantCoeff_ct (noGoB_evalAt noGoB_z B)
    rw [e3, hc2, AddMonoidAlgebra.coeff_one_zero] at h
    exact h
  · rw [hgfac, noGoB_log_mul hc1 hc2, noGoB_ct_add, e1, e2, Polynomial.coeff_zero_reverse,
      hfm.leadingCoeff, noGoB_logOf_one, zero_add]

/-- **(B2) Formal Jensen formula for one angle.** For a polynomial `P` in one coupling with
Laurent-polynomial coefficients in one angle and `P(0, z) = 1`, the torus mean
`(2π)⁻¹ ∫ log P(t, e^{iθ}) dθ` is `log b` for a series `b ∈ 1 + tℂ⟦t⟧` that is algebraic over
`ℂ[t]` (equivalently over `ℂ(t)`). The single coupling variable of `Fin 1` is renamed to the
variable of `ℂ⟦t⟧`. -/
theorem noGoB_jensen (P : MvPolynomial (Fin 1) (onsager_Angle 1))
    (hP : MvPolynomial.constantCoeff P = 1) :
    ∃ b : ℂ⟦X⟧, PowerSeries.constantCoeff b = 1 ∧ IsAlgebraic ℂ[X] b ∧
      MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) (onsager_torusMean (onsager_log P)) =
        PowerSeries.logOf b := by
  obtain ⟨a, U, hU⟩ := noGoB_clear P
  have hg0 : PowerSeries.constantCoeff
      (MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) (P : onsager_Ser 1 1)) = 1 :=
    (MvPowerSeries.constantCoeff_rename _ _).trans ((onsager_lg_constantCoeff_coe P).trans hP)
  obtain ⟨b, hb0, hbalg, hb⟩ := noGoB_jensen_series _ hg0 a U hU
  refine ⟨b, hb0, hbalg, ?_⟩
  have hP1 : MvPowerSeries.constantCoeff ((P : onsager_Ser 1 1) - 1) = 0 := by
    rw [map_sub, map_one, onsager_lg_constantCoeff_coe, hP, sub_self]
  rw [noGoB_rename_torusMean, onsager_log, noGoB_rename_log hP1, map_sub, map_one]
  exact hb

end

end Ising3D
