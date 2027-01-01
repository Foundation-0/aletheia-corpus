import Ising.PaperII.MagneticField.Transforms.Moment
import Ising.PaperII.MagneticField.Transforms.UnitGen

/-!
# Stage ExAI (second part): the finite integral unit `Ĝ_L` and its Bezout form

`cubic_ising_onsager.tex`, appendix "Integer product factors and convergence"
(tex l.3948-3953).

* `exAI_un_order`, `exAI_G_coeff_dvd`: "At finite volume, `[ξ^n] G_L` belongs to `ℤ[y]`, and its
  expression on the right of `field:finite-bridge` vanishes to thermal order `n` by the
  field-degree bound of `P_L`. Hence it is divisible by `(1 - y)^n`";
* `exAI_Ghat_spec`, `exAI_Ghat_constantCoeff`, `exAI_G_eq_rescale`: "Set `s = (1 - y) ξ` to
  obtain a unit `Ĝ_L(y, s) ∈ 1 + s ℤ[y][[s]]`": `G_L(y, ξ) = Ĝ_L(y, (1 - y) ξ)`;
* `exAI_un_logDeriv`: the logarithmic derivative `s ∂_s Ĝ_L / Ĝ_L` has the coefficients
  `-N B_n` for `1 ≤ n ≤ L/2`;
* `exAI_Ghat_coeff_log`, `exAI_Ghat_coeff_pow`: "its normalized logarithm is, through any fixed
  order `R`, equal to `-Σ_{n ≤ R} B_n(y) s^n / n` for all sufficiently large tori" (`L ≥ 2R`),
  and the exponentiated form `Ĝ_L ≡ exp(-Σ B_n s^n / n)^N` modulo `s^{R+1}`;
* `exAI_bezout_exists`, `exAI_bezout`: "integers `u₁, u₂` with `u₁ L³ + u₂ (L+1)³ = 1`. Modulo
  `s^{R+1}` this gives `exp(-Σ_{n ≤ R} B_n s^n / n) = Ĝ_L^{u₁} Ĝ_{L+1}^{u₂}`";
* `exAI_unit_integral`: "the unit on the left is integral to all orders", by this torus route
  (stage ExAE proves the same statement, `exAE_exp_integral`, by a cluster product).
-/

open Polynomial
open scoped PowerSeries

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### Divisibility of the coefficients of `G_L` -/

/-- **Thermal order of `[ξ^n] G_L` (tex l.3949).** For `L ≥ 3`, the coefficient of `ξ^n` of
`G_L`, after the substitution `y = y(v) = ((1 - v)/(1 + v))²`, vanishes to order at least `n` in
`v`: by `field:finite-bridge` it is `(1 + v)^{-3N} [ξ^n] Σ_A v^{|A|} (1 - 4ξ)^{|∂A|/2}`, and a
term contributes to `ξ^n` only if `n ≤ |∂A|/2 ≤ |A|` (the field-degree bound of `P_L`). -/
theorem exAI_un_order (L : ℕ) [NeZero L] (hL : 3 ≤ L) (n m : ℕ) (hm : m < n) :
    PowerSeries.coeff m (exAI_yv ℚ (PowerSeries.coeff n (exAI_G L))) = 0 := by
  have hbr := congrArg (fun p : Polynomial ℚ⟦X⟧ ↦ p.coeff n) (exAI_ss_bridge ℚ L hL)
  simp only [coeff_mul_C, coeff_map, exAI_ss_aeval_P, finsetSum_coeff] at hbr
  have hdvd : (PowerSeries.X : ℚ⟦X⟧) ^ n ∣
      exAI_yv ℚ ((exAH_W L).coeff n) * (1 + PowerSeries.X) ^ (3 * L ^ 3) := by
    rw [hbr]
    refine Finset.dvd_sum fun A _ ↦ ?_
    rw [coeff_C_mul]
    by_cases hk : n ≤ (exAI_odd L A).card / 2
    · have hA2 : (exAI_odd L A).card / 2 ≤ A.card := by
        have h := exAI_card_bdry_le A
        rw [← exAI_odd_eq_bdry L A] at h
        omega
      exact Dvd.dvd.mul_right (pow_dvd_pow _ (hk.trans hA2)) _
    · have hdeg : ((1 - C 4 * X : Polynomial ℚ⟦X⟧) ^ ((exAI_odd L A).card / 2)).natDegree <
          n := by
        refine lt_of_le_of_lt (natDegree_pow_le.trans ?_) (not_le.1 hk)
        calc (exAI_odd L A).card / 2 * (1 - C 4 * X : Polynomial ℚ⟦X⟧).natDegree
            ≤ (exAI_odd L A).card / 2 * 1 := Nat.mul_le_mul_left _ exAI_ss_natDegree_le
          _ = (exAI_odd L A).card / 2 := mul_one _
      rw [coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
      exact dvd_zero _
  have hunit : (1 + PowerSeries.X : ℚ⟦X⟧) ^ (3 * L ^ 3) *
      PowerSeries.invOfUnit ((1 + PowerSeries.X) ^ (3 * L ^ 3)) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ _ (by simp)
  have hdvd2 : (PowerSeries.X : ℚ⟦X⟧) ^ n ∣ exAI_yv ℚ ((exAH_W L).coeff n) := by
    have h := Dvd.dvd.mul_right hdvd
      (PowerSeries.invOfUnit ((1 + PowerSeries.X : ℚ⟦X⟧) ^ (3 * L ^ 3)) 1)
    rwa [mul_assoc, hunit, mul_one] at h
  rw [exAI_G_coeff]
  exact PowerSeries.X_pow_dvd_iff.1 hdvd2 m hm

/-- **Divisibility (tex l.3949).** For `L ≥ 3` and every `n`, `(1 - y)^n` divides `[ξ^n] G_L`
in `ℤ[y]`, "by the same polynomial argument as for `field:B-polynomial`"
(`exAI_dvd_of_yv_order`). -/
theorem exAI_G_coeff_dvd (L : ℕ) [NeZero L] (hL : 3 ≤ L) (n : ℕ) :
    (1 - X : ℤ[X]) ^ n ∣ PowerSeries.coeff n (exAI_G L) :=
  exAI_dvd_of_yv_order n _ fun m hm ↦ exAI_un_order L hL n m hm

/-! ### The unit `Ĝ_L` -/

/-- **The unit `Ĝ_L` (tex l.3950).** For `L ≥ 3` the divisions defining `Ĝ_L` are exact:
`[ξ^n] G_L = (1 - y)^n [s^n] Ĝ_L` for every `n`, i.e. `G_L(y, ξ) = Ĝ_L(y, (1 - y) ξ)`. -/
theorem exAI_Ghat_spec (L : ℕ) [NeZero L] (hL : 3 ≤ L) (n : ℕ) :
    PowerSeries.coeff n (exAI_G L) = (1 - X) ^ n * PowerSeries.coeff n (exAI_Ghat L) := by
  have hmonic : ((X - 1 : ℤ[X]) ^ n).Monic := by
    have h := (monic_X_sub_C (1 : ℤ)).pow n
    rwa [C_1] at h
  have hpow : (1 - X : ℤ[X]) ^ n * (-1) ^ n = (X - 1) ^ n := by
    rw [← mul_pow]
    congr 1
    ring
  have hdvd : (X - 1 : ℤ[X]) ^ n ∣ PowerSeries.coeff n (exAI_G L) := by
    rw [← hpow]
    obtain ⟨c, hc⟩ := exAI_G_coeff_dvd L hL n
    refine ⟨(-1) ^ n * c, ?_⟩
    have h1 : ((-1 : ℤ[X]) ^ n) * (-1) ^ n = 1 := by
      rw [← mul_pow]
      simp
    rw [hc]
    linear_combination (-(1 - X) ^ n * c) * h1
  have hmod := (modByMonic_eq_zero_iff_dvd hmonic).2 hdvd
  have hdiv := modByMonic_add_div (PowerSeries.coeff n (exAI_G L)) ((X - 1 : ℤ[X]) ^ n)
  rw [hmod, zero_add] at hdiv
  rw [exAI_Ghat, PowerSeries.coeff_mk, ← mul_assoc, hpow, hdiv]

/-- `Ĝ_L` has constant term `1`: `Ĝ_L ∈ 1 + s ℤ[y][[s]]` (tex l.3950). -/
theorem exAI_Ghat_constantCoeff (L : ℕ) [NeZero L] :
    PowerSeries.constantCoeff (exAI_Ghat L) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, exAI_Ghat, PowerSeries.coeff_mk,
    pow_zero, pow_zero, one_mul, divByMonic_one, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    exAI_G_constantCoeff]

/-- `G_L(y, ξ) = Ĝ_L(y, (1 - y) ξ)` for `L ≥ 3` (tex l.3950, `s = (1 - y) ξ`). -/
theorem exAI_G_eq_rescale (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    exAI_G L = PowerSeries.rescale (1 - X : ℤ[X]) (exAI_Ghat L) := by
  ext n : 1
  rw [PowerSeries.coeff_rescale, exAI_Ghat_spec L hL n]

/-- `Ĝ_L` over `ℚ[y]` has constant term `1`. -/
theorem exAI_un_constantCoeff (L : ℕ) [NeZero L] :
    PowerSeries.constantCoeff
      ((exAI_Ghat L).map (mapRingHom (Int.castRingHom ℚ))) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, exAI_Ghat_constantCoeff, map_one]

/-- Over `ℚ[y]`: `G_L(y, ξ) = Ĝ_L(y, (1 - y) ξ)` for `L ≥ 3`. -/
theorem exAI_un_Gser_rescale (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    exAI_Gser L = PowerSeries.rescale (1 - X : ℚ[X])
      ((exAI_Ghat L).map (mapRingHom (Int.castRingHom ℚ))) := by
  ext n : 1
  rw [exAI_Gser, PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_map,
    exAI_Ghat_spec L hL n, map_mul, map_pow]
  simp

/-- **The logarithmic derivative of `Ĝ_L`.** For `L ≥ 3` there is a series `E` over `ℚ[y]`
with `s ∂_s Ĝ_L = Ĝ_L · E` and `[s^n] E = -N B_n(y)` for `1 ≤ n ≤ L/2`, `N = L³`: by
`field:D-transform` and stabilisation, `[ξ^n] (-ξ ∂_ξ G_L / G_L) = N D_n = N (1 - y)^n B_n`. -/
theorem exAI_un_logDeriv (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    ∃ E : (ℚ[X])⟦X⟧,
      exAE_cl_IsLogDeriv ((exAI_Ghat L).map (mapRingHom (Int.castRingHom ℚ))) E ∧
      ∀ n, 1 ≤ n → 2 * n ≤ L → PowerSeries.coeff n E =
        -(((L ^ 3 : ℕ) : ℚ[X]) * (exAE_B n).map (Int.castRingHom ℚ)) := by
  set Gh := (exAI_Ghat L).map (mapRingHom (Int.castRingHom ℚ)) with hGh
  have hc : PowerSeries.constantCoeff Gh = 1 := exAI_un_constantCoeff L
  have hinv : Gh * PowerSeries.invOfUnit Gh 1 = 1 :=
    PowerSeries.mul_invOfUnit Gh 1 (by rw [hc, Units.val_one])
  set E := PowerSeries.X * d⁄dX Gh * PowerSeries.invOfUnit Gh 1 with hE
  have hE1 : exAE_cl_IsLogDeriv Gh E := by
    unfold exAE_cl_IsLogDeriv
    linear_combination (-(PowerSeries.X * d⁄dX Gh)) * hinv
  refine ⟨E, hE1, fun n hn hnL ↦ ?_⟩
  have h1 : exAE_cl_IsLogDeriv (exAI_Gser L) (PowerSeries.rescale (1 - X : ℚ[X]) E) := by
    rw [exAI_un_Gser_rescale L hL]
    exact exAI_ug_rescale _ _ _ hE1
  have h2 : exAE_cl_IsLogDeriv (exAI_Gser L)
      (-(((L ^ 3 : ℕ) : (ℚ[X])⟦X⟧) * exAI_DL L)) := by
    unfold exAE_cl_IsLogDeriv
    linear_combination exAI_DL_mul L
  have h3 := exAI_ug_logDeriv_unique _ _ _ (exAI_Gser_constantCoeff L) h1 h2
  have hN : ((L ^ 3 : ℕ) : (ℚ[X])⟦X⟧) = PowerSeries.C ((L ^ 3 : ℕ) : ℚ[X]) :=
    (map_natCast _ _).symm
  have hX : (1 - X : ℤ[X]).map (Int.castRingHom ℚ) = 1 - X := by simp
  have h4 := congrArg (PowerSeries.coeff n) h3
  rw [PowerSeries.coeff_rescale, map_neg, hN, PowerSeries.coeff_C_mul,
    exAI_DL_coeff_stable L n hn hnL, (exAE_height_divisibility n hn).1, Polynomial.map_mul,
    Polynomial.map_pow, hX] at h4
  have hne : (1 - X : ℚ[X]) ^ n ≠ 0 := by
    refine pow_ne_zero n fun h ↦ ?_
    have h0 := congrArg (eval 0) h
    simp at h0
  refine mul_left_cancel₀ hne ?_
  rw [h4]
  ring

/-! ### The normalised logarithm and the Bezout form -/

/-- **The exponentiated form.** For `L ≥ 3` and `2R ≤ L`, modulo `s^{R+1}`:
`Ĝ_L ≡ exp(-Σ_n B_n(y) s^n / n)^N`, `N = L³`. -/
theorem exAI_Ghat_coeff_pow (L : ℕ) [NeZero L] (hL : 3 ≤ L) (r : ℕ) (hr : 2 * r ≤ L) :
    ∀ k ≤ r, PowerSeries.coeff k ((exAI_Ghat L).map (mapRingHom (Int.castRingHom ℚ))) =
      PowerSeries.coeff k
        (exAA_expNeg (fun n : ℕ ↦ (exAE_B n).map (Int.castRingHom ℚ)) ^ (L ^ 3)) := by
  obtain ⟨E, hE, hB⟩ := exAI_un_logDeriv L hL
  exact exAI_ug_pow_eq _ E _ (L ^ 3) r (exAI_un_constantCoeff L) hE
    fun n hn hnr ↦ hB n hn (by omega)

/-- **The normalised logarithm of the unit (tex l.3950-3951).** For `L ≥ 3`, `n ≥ 1` and
`2n ≤ L`: `N^{-1} [s^n] log Ĝ_L = -B_n(y)/n`, `N = L³`; i.e. `N^{-1} log Ĝ_L` equals
`-Σ_{n ≤ R} B_n(y) s^n / n` through any order `R ≤ L/2`. -/
theorem exAI_Ghat_coeff_log (L : ℕ) [NeZero L] (hL : 3 ≤ L) (n : ℕ) (hn : 1 ≤ n)
    (hnL : 2 * n ≤ L) :
    ((L : ℚ) ^ 3)⁻¹ • PowerSeries.coeff n ((PowerSeries.log ℚ[X]).subst
        ((exAI_Ghat L).map (mapRingHom (Int.castRingHom ℚ)) - 1) : (ℚ[X])⟦X⟧) =
      -((n : ℚ)⁻¹ • (exAE_B n).map (Int.castRingHom ℚ)) := by
  obtain ⟨E, hE, hB⟩ := exAI_un_logDeriv L hL
  have h := exAI_ug_coeff_log _ E (exAI_un_constantCoeff L) hE n
  rw [hB n hn hnL] at h
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hL0 : (L : ℚ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.2 (NeZero.ne L))
  have hna : C ((n : ℚ)⁻¹) * (n : ℚ[X]) = 1 := by
    rw [← map_natCast (C (R := ℚ)), ← C_mul, inv_mul_cancel₀ hn0, C_1]
  have hNb : C (((L : ℚ) ^ 3)⁻¹) * ((L ^ 3 : ℕ) : ℚ[X]) = 1 := by
    rw [← map_natCast (C (R := ℚ)), ← C_mul]
    push_cast
    rw [inv_mul_cancel₀ hL0, C_1]
  rw [smul_eq_C_mul, smul_eq_C_mul]
  linear_combination (C ((n : ℚ)⁻¹) * C (((L : ℚ) ^ 3)⁻¹)) * h -
    (C (((L : ℚ) ^ 3)⁻¹) * PowerSeries.coeff n ((PowerSeries.log ℚ[X]).subst
      ((exAI_Ghat L).map (mapRingHom (Int.castRingHom ℚ)) - 1) : (ℚ[X])⟦X⟧)) * hna -
    (C ((n : ℚ)⁻¹) * (exAE_B n).map (Int.castRingHom ℚ)) * hNb

/-- Consecutive volumes are coprime: there are integers `u₁`, `u₂` with
`u₁ L³ + u₂ (L + 1)³ = 1` (tex l.3951). -/
theorem exAI_bezout_exists (L : ℕ) :
    ∃ u₁ u₂ : ℤ, u₁ * (L ^ 3 : ℕ) + u₂ * ((L + 1) ^ 3 : ℕ) = 1 := by
  have hcop : Nat.Coprime (L ^ 3) ((L + 1) ^ 3) :=
    Nat.Coprime.pow 3 3 (Nat.coprime_self_add_right.2 (Nat.coprime_one_right L))
  obtain ⟨u, w, huw⟩ := Nat.isCoprime_iff_coprime.2 hcop
  exact ⟨u, w, huw⟩

/-- **The Bezout form of the unit (tex l.3951-3953).** Let `L ≥ 3`, `2R ≤ L`, and let `u₁`, `u₂`
be integers with `u₁ L³ + u₂ (L + 1)³ = 1`. Modulo `s^{R+1}`,
`exp(-Σ_n B_n(y) s^n / n) = Ĝ_L(y, s)^{u₁} · Ĝ_{L+1}(y, s)^{u₂}`; the right side is a power series
over `ℤ[y]` ("integral, including for negative powers, since both factors have constant term
one": `exAI_ug_zpow`). -/
theorem exAI_bezout (L : ℕ) [NeZero L] (hL : 3 ≤ L) (r : ℕ) (hr : 2 * r ≤ L) (u₁ u₂ : ℤ)
    (hu : u₁ * (L ^ 3 : ℕ) + u₂ * ((L + 1) ^ 3 : ℕ) = 1) :
    ∀ k ≤ r, PowerSeries.coeff k ((exAI_ug_zpow (exAI_Ghat L) u₁ *
        exAI_ug_zpow (exAI_Ghat (L + 1)) u₂).map (mapRingHom (Int.castRingHom ℚ))) =
      PowerSeries.coeff k (exAA_expNeg fun n : ℕ ↦ (exAE_B n).map (Int.castRingHom ℚ)) := by
  obtain ⟨E₁, hE₁, hB₁⟩ := exAI_un_logDeriv L hL
  obtain ⟨E₂, hE₂, hB₂⟩ := exAI_un_logDeriv (L + 1) (by omega)
  rw [map_mul, exAI_ug_zpow_map _ _ (exAI_Ghat_constantCoeff L),
    exAI_ug_zpow_map _ _ (exAI_Ghat_constantCoeff (L + 1))]
  exact exAI_ug_bezout _ _ E₁ E₂ _ (L ^ 3) ((L + 1) ^ 3) r u₁ u₂ hu
    (exAI_un_constantCoeff L) (exAI_un_constantCoeff (L + 1)) hE₁ hE₂
    (fun n hn hnr ↦ hB₁ n hn (by omega)) (fun n hn hnr ↦ hB₂ n hn (by omega))

/-- **The integral unit by the torus route (tex l.3953).** "Since `R` was arbitrary, the unit on
the left is integral to all orders": there is a power series `U` over `ℤ[y]` with constant term
`1` whose image over `ℚ[y]` is `exp(-Σ_{n ≥ 1} B_n(y) s^n / n)`. Its coefficient of `s^k` is that
of `Ĝ_L^{u₁} Ĝ_{L+1}^{u₂}` on the tori of sides `L = 2k + 3` and `L + 1`. (Stage ExAE proves the
same statement by a cluster product: `exAE_exp_integral`.) -/
theorem exAI_unit_integral :
    ∃ U : (ℤ[X])⟦X⟧, PowerSeries.constantCoeff U = 1 ∧
      U.map (mapRingHom (Int.castRingHom ℚ)) =
        exAA_expNeg (fun n : ℕ ↦ (exAE_B n).map (Int.castRingHom ℚ)) := by
  choose u₁ u₂ hu using fun L : ℕ ↦ exAI_bezout_exists L
  set V : ℕ → (ℤ[X])⟦X⟧ := fun k ↦ exAI_ug_zpow (exAI_Ghat (2 * k + 3)) (u₁ (2 * k + 3)) *
    exAI_ug_zpow (exAI_Ghat (2 * k + 3 + 1)) (u₂ (2 * k + 3)) with hV
  refine ⟨PowerSeries.mk fun k ↦ PowerSeries.coeff k (V k), ?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hV]
    simp only
    rw [map_mul, exAI_ug_zpow_constantCoeff _ (exAI_Ghat_constantCoeff _),
      exAI_ug_zpow_constantCoeff _ (exAI_Ghat_constantCoeff _), mul_one]
  · ext k : 1
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, ← PowerSeries.coeff_map]
    exact exAI_bezout (2 * k + 3) (by omega) k (by omega) _ _ (hu (2 * k + 3)) k le_rfl

end

end Ising3D
