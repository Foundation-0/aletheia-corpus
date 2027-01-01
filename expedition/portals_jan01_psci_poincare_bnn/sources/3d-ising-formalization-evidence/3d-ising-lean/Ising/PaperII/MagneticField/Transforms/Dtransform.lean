import Ising.PaperII.MagneticField.Transforms.BridgeDefs
import Ising.PaperII.Moments.Transforms.Euler
import Ising.PaperII.Moments.Tori.FoldProduct
import Ising.PaperII.Moments.Heights.Height
import Ising.PaperII.Cubic.Coefficients.Newton

/-!
# Stage ExAI (second part): the series `G_L`, the transformed density `D_L` and `D_n = C_n`

`cubic_ising_onsager.tex`, tex l.807-818 and l.827.

* `exAI_G_mul`, `exAI_G_eq_W`, `exAI_G_constantCoeff`, `exAI_G_coeff_eq_zero`: the series
  `G_L(y, ξ) = Q_L^mag(y, ζ)/(1 + ζ)^N` is the polynomial `W_L(y, ξ)` of the reciprocal basis
  (`exAH_W L`): "an integral series in `ξ` with polynomial coefficients in `y`", of degree at
  most `N/2` in `ξ`, with constant term one;
* `exAI_DL_mul`: `N D_L G_L = -ξ ∂_ξ G_L` (the logarithmic derivative without logarithm);
* `exAI_DL_transform`, `exAI_DL_eq`: equation `field:D-transform`,
  `D_L = ζ/(1 - ζ) - (1 + ζ)/(1 - ζ) · ρ_L(y, ζ)`, `ζ = ζ(ξ)` the Catalan series;
* `exAI_DL_coeff`: for every torus, `[ξ^n] D_L = ½ binom(2n, n) + Σ_{m=1}^n binom(2n, n+m)
  q_{L,m}`, the finite-volume moment polynomial; `exAI_DL_moment`: at `y = e^{-4K}`, `K ≥ 0`,
  this is `4^n M_{n,L}/2` with `M_{n,L} = ∫ λ^n dν_{L,K}` (tex l.827);
* `exAI_DL_coeff_stable`: for `n ≥ 1` and `L ≥ 2n`, `[ξ^n] D_L = C_n` (`exAE_C n`);
* `exAI_D_spec`, `exAI_D_eq_C`, `exAI_D_natDegree_le`, `exAI_D_moment`: the stable coefficient
  `D_n` is an integer polynomial of degree at most `3n`, equal to `C_n`: the two routes give the
  same polynomials (tex l.524, l.827).
-/

open Polynomial MeasureTheory
open scoped PowerSeries

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### The series `G_L` -/

/-- **Folding.** For every ring homomorphism `φ : ℤ[y] → R`, the image of `Q_L^mag` at the
Catalan series is `Q_L^mag(ζ(ξ)) = W_L(ξ) (1 + ζ(ξ))^N` in `R⟦ξ⟧`, `N = L³`: the expansion of
`Q_L^mag` in the reciprocal basis `ζ^j (1 + ζ)^{N - 2j}` and `ζ = ξ (1 + ζ)²`. -/
theorem exAI_dt_Q_subst {R : Type*} [CommRing R] (φ : ℤ[X] →+* R) (L : ℕ) [NeZero L] :
    (((exAH_Q L).map φ : R[X]) : R⟦X⟧).subst (exAA_catR R) =
      (((exAH_W L).map φ : R[X]) : R⟦X⟧) * (1 + exAA_catR R) ^ (L ^ 3) := by
  obtain ⟨hdeg, -, hQ⟩ := exAH_W_spec L
  have hs := exAA_catR_hasSubst R
  have hcat := exAA_catR_eq R
  have hW : (((exAH_W L).map φ : R[X]) : R⟦X⟧) =
      ∑ j ∈ Finset.range (L ^ 3 / 2 + 1),
        PowerSeries.C (φ ((exAH_W L).coeff j)) * PowerSeries.X ^ j := by
    have h1 : ((exAH_W L).map φ).natDegree < L ^ 3 / 2 + 1 :=
      lt_of_le_of_lt (natDegree_map_le) (Nat.lt_succ_of_le hdeg)
    conv_lhs => rw [as_sum_range' ((exAH_W L).map φ) _ h1]
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_monomial, coeff_map,
      PowerSeries.monomial_eq_C_mul_X_pow]
  rw [PowerSeries.subst_coe hs, hW, Finset.sum_mul]
  conv_lhs => rw [hQ]
  rw [Polynomial.map_sum, map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj2 : 2 * j + (L ^ 3 - 2 * j) = L ^ 3 := by
    have := Finset.mem_range.1 hj
    omega
  have hpow : exAA_catR R ^ j = PowerSeries.X ^ j * (1 + exAA_catR R) ^ (2 * j) := by
    conv_lhs => rw [hcat]
    rw [mul_pow, ← pow_mul]
  rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow,
    Polynomial.map_add, Polynomial.map_one, Polynomial.map_X, Polynomial.map_C, map_mul,
    map_mul, map_pow, map_pow, map_add, map_one, aeval_X, aeval_C, hpow]
  have hpow2 : (1 + exAA_catR R) ^ (L ^ 3) =
      (1 + exAA_catR R) ^ (2 * j) * (1 + exAA_catR R) ^ (L ^ 3 - 2 * j) := by
    rw [← pow_add, hj2]
  rw [hpow2]
  change PowerSeries.C (φ ((exAH_W L).coeff j)) *
    (PowerSeries.X ^ j * (1 + exAA_catR R) ^ (2 * j)) * (1 + exAA_catR R) ^ (L ^ 3 - 2 * j) = _
  ring

/-- `(1 + ζ)^N` is invertible. -/
theorem exAI_dt_cat_inv {R : Type*} [CommRing R] (N : ℕ) :
    (1 + exAA_catR R) ^ N * PowerSeries.invOfUnit ((1 + exAA_catR R) ^ N) 1 = 1 :=
  PowerSeries.mul_invOfUnit _ _ (by simp [exAA_catR_constantCoeff])

/-- `G_L (1 + ζ)^N = Q_L^mag(y, ζ)`, `ζ = ζ(ξ)` the Catalan series: the definition of `G_L`
without division. -/
theorem exAI_G_mul (L : ℕ) [NeZero L] :
    exAI_G L * (1 + exAA_catR ℤ[X]) ^ (L ^ 3) =
      ((exAH_Q L : (ℤ[X])[X]) : (ℤ[X])⟦X⟧).subst (exAA_catR ℤ[X]) := by
  rw [exAI_G]
  linear_combination (((exAH_Q L : (ℤ[X])[X]) : (ℤ[X])⟦X⟧).subst (exAA_catR ℤ[X])) *
    exAI_dt_cat_inv (R := ℤ[X]) (L ^ 3)

/-- **`G_L` is a polynomial in `ξ`** (tex l.813: "an integral series in `ξ` with polynomial
coefficients in `y`"): `G_L(y, ξ) = W_L(y, ξ)`, the polynomial of the reciprocal basis with
`Q_L^mag = (1 + ζ)^N W_L(y, ζ/(1 + ζ)²)`. -/
theorem exAI_G_eq_W (L : ℕ) [NeZero L] :
    exAI_G L = ((exAH_W L : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) := by
  have h := exAI_dt_Q_subst (RingHom.id ℤ[X]) L
  rw [Polynomial.map_id, Polynomial.map_id] at h
  rw [exAI_G, h]
  linear_combination ((exAH_W L : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) * exAI_dt_cat_inv (R := ℤ[X]) (L ^ 3)

/-- The coefficients of `G_L` are those of `W_L`. -/
theorem exAI_G_coeff (L : ℕ) [NeZero L] (n : ℕ) :
    PowerSeries.coeff n (exAI_G L) = (exAH_W L).coeff n := by
  rw [exAI_G_eq_W, Polynomial.coeff_coe]

/-- `G_L` has constant term `1`. -/
theorem exAI_G_constantCoeff (L : ℕ) [NeZero L] : PowerSeries.constantCoeff (exAI_G L) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, exAI_G_coeff, (exAH_W_spec L).2.1]

/-- `G_L` has degree at most `N/2` in `ξ`: its coefficients beyond `N/2 = L³/2` vanish. -/
theorem exAI_G_coeff_eq_zero (L : ℕ) [NeZero L] {n : ℕ} (hn : L ^ 3 / 2 < n) :
    PowerSeries.coeff n (exAI_G L) = 0 := by
  rw [exAI_G_coeff]
  exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (exAH_W_spec L).1 hn)

/-- `G_L` over `ℚ[y]` is the polynomial `W_L` over `ℚ[y]`. -/
theorem exAI_Gser_eq (L : ℕ) [NeZero L] :
    exAI_Gser L = (((exAH_W L).map (mapRingHom (Int.castRingHom ℚ)) : (ℚ[X])[X]) : (ℚ[X])⟦X⟧) := by
  rw [exAI_Gser, exAI_G_eq_W, Polynomial.polynomial_map_coe]

/-- `G_L` over `ℚ[y]` has constant term `1`. -/
theorem exAI_Gser_constantCoeff (L : ℕ) [NeZero L] :
    PowerSeries.constantCoeff (exAI_Gser L) = 1 := by
  rw [exAI_Gser, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, exAI_G_constantCoeff, map_one]

/-- Over `ℚ[y]`: `G_L (1 + ζ)^N = Q_L^mag(y, ζ)`, `ζ = ζ(ξ)`. -/
theorem exAI_Gser_mul (L : ℕ) [NeZero L] :
    exAI_Gser L * (1 + exAA_catR ℚ[X]) ^ (L ^ 3) = (exAH_Qser L).subst (exAA_catR ℚ[X]) := by
  rw [exAI_Gser_eq, exAH_Qser, ← Polynomial.polynomial_map_coe]
  exact (exAI_dt_Q_subst (mapRingHom (Int.castRingHom ℚ)) L).symm

/-! ### The transformed density `D_L` -/

/-- **The transformed density without logarithm:** `N D_L G_L = -ξ ∂_ξ G_L` in `(ℚ[y])⟦ξ⟧`,
`N = L³`, i.e. `D_L = -(ξ/N) ∂_ξ log G_L` (`field:D-transform`, first equality). -/
theorem exAI_DL_mul (L : ℕ) [NeZero L] :
    ((L ^ 3 : ℕ) : (ℚ[X])⟦X⟧) * (exAI_DL L * exAI_Gser L) =
      -(PowerSeries.X * d⁄dX (exAI_Gser L)) := by
  have h := cubAG_nw_deriv_log_mul (exAI_Gser L) (exAI_Gser_constantCoeff L)
  have hL0 : (L : ℚ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.2 (NeZero.ne L))
  have h3 : ((L ^ 3 : ℕ) : (ℚ[X])⟦X⟧) * exAI_DL L = -(PowerSeries.X *
      d⁄dX ((PowerSeries.log ℚ[X]).subst (exAI_Gser L - 1) : (ℚ[X])⟦X⟧)) := by
    rw [exAI_DL, mul_neg, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    push_cast
    rw [mul_inv_cancel₀ hL0, one_smul]
  rw [← mul_assoc, h3, neg_mul, mul_assoc, h]

/-- **Equation `field:D-transform` (tex l.814-817), cleared of the denominator `1 - ζ`:**
`D_L (1 - ζ) = ζ - (1 + ζ) ρ_L(y, ζ)` in `(ℚ[y])⟦ξ⟧`, where `ζ = ζ(ξ)` is the Catalan series and
`ρ_L = (ζ/N) ∂_ζ log Q_L^mag` is the down-spin density (`exAH_rhoL L`). -/
theorem exAI_DL_transform (L : ℕ) [NeZero L] :
    exAI_DL L * (1 - exAA_catR ℚ[X]) =
      exAA_catR ℚ[X] - (1 + exAA_catR ℚ[X]) * (exAH_rhoL L).subst (exAA_catR ℚ[X]) := by
  have hNR : ∀ a : ℚ[X], ((L ^ 3 : ℕ) : ℚ[X]) * a = 0 → a = 0 := by
    intro a ha
    have hne : ((L ^ 3 : ℕ) : ℚ[X]) ≠ 0 := by
      rw [← map_natCast (C (R := ℚ)), Ne, C_eq_zero]
      exact_mod_cast pow_ne_zero 3 (NeZero.ne L)
    exact (mul_eq_zero.1 ha).resolve_left hne
  exact exAA_D_transform (L ^ 3) hNR (exAH_Qser L) (exAH_rhoL L) (exAI_Gser L) (exAI_DL L)
    (exAH_Qser_constantCoeff L) (exAH_rhoL_mul L) (exAI_Gser_mul L) (exAI_DL_mul L)

/-- **Equation `field:D-transform` (tex l.814-817) as printed:**
`D_L(y, ξ) = ζ/(1 - ζ) - (1 + ζ)/(1 - ζ) · ρ_L(y, ζ)`, with `1/(1 - ζ)` the series
`exAA_catInvR`. -/
theorem exAI_DL_eq (L : ℕ) [NeZero L] :
    exAI_DL L = exAA_catR ℚ[X] * exAA_catInvR ℚ[X] -
      (1 + exAA_catR ℚ[X]) * exAA_catInvR ℚ[X] *
        (exAH_rhoL L).subst (exAA_catR ℚ[X]) := by
  linear_combination (-(exAI_DL L)) * exAA_catInvR_mul ℚ[X] +
    exAA_catInvR ℚ[X] * exAI_DL_transform L

/-- The down-spin density has no constant term. -/
theorem exAI_dt_rhoL_coeff_zero (L : ℕ) [NeZero L] :
    PowerSeries.coeff 0 (exAH_rhoL L) = 0 := by
  rw [exAH_rhoL, PowerSeries.coeff_smul, PowerSeries.coeff_zero_X_mul, smul_zero]

/-- **The coefficients of `D_L` on every torus.** For `n ≥ 1`,
`[ξ^n] D_L = ½ binom(2n, n) + Σ_{m=1}^n binom(2n, n+m) q_{L,m}(y)`, where
`q_{L,m} = -[ζ^m] ρ_L` are the normalised inverse power sums of the torus (`exAH_qL L m`): the
finite-volume form of the moment polynomial (ons:moment-poly). -/
theorem exAI_DL_coeff (L : ℕ) [NeZero L] (n : ℕ) (hn : 1 ≤ n) :
    PowerSeries.coeff n (exAI_DL L) = ((n.centralBinom / 2 : ℕ) : ℚ[X]) +
      ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : ℚ[X]) * exAH_qL L m := by
  have hs := exAA_catR_hasSubst ℚ[X]
  have hneg : -(exAH_rhoL L) = PowerSeries.mk fun m ↦ if m = 0 then 0 else exAH_qL L m := by
    ext m
    rw [PowerSeries.coeff_mk, map_neg]
    split_ifs with hm
    · rw [hm, exAI_dt_rhoL_coeff_zero, neg_zero]
    · rw [exAH_rhoL_coeff, neg_neg]
  have hsub : (PowerSeries.mk fun m ↦ if m = 0 then 0 else exAH_qL L m).subst
      (exAA_catR ℚ[X]) = -((exAH_rhoL L).subst (exAA_catR ℚ[X])) := by
    rw [← hneg, ← PowerSeries.coe_substAlgHom hs, map_neg]
  rw [← exAA_C_transform (exAH_qL L) n hn, hsub, exAI_DL_eq]
  congr 1
  ring

/-- **The stable coefficients are the moment polynomials (tex l.818, l.827).** For `n ≥ 1` and
every torus of side `L ≥ 2n` (even or odd), `[ξ^n] D_L = C_n(y)`, the integer polynomial
`exAE_C n` of (ons:moment-poly). -/
theorem exAI_DL_coeff_stable (L : ℕ) [NeZero L] (n : ℕ) (hn : 1 ≤ n) (hL : 2 * n ≤ L) :
    PowerSeries.coeff n (exAI_DL L) = (exAE_C n).map (Int.castRingHom ℚ) := by
  rw [exAI_DL_coeff L n hn, exAE_C, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_C]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hm
  rw [Polynomial.map_mul, Polynomial.map_C, exAH_torus_stab m L h1 (by omega)]
  simp

/-- **The finite Yang–Lee factorisation (tex l.827):** at `y = e^{-4K}`, `K ≥ 0`, for every torus
and `n ≥ 1`, `[ξ^n] D_L = 4^n M_{n,L}/2`, where `M_{n,L} = ∫ λ^n dν_{L,K}` is the `n`-th moment
of the folded empirical measure of the torus zeros. -/
theorem exAI_DL_moment (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (n : ℕ) (hn : 1 ≤ n) :
    aeval (exAE_y K) (PowerSeries.coeff n (exAI_DL L)) =
      (4 : ℝ) ^ n * (∫ t, t ^ n ∂(exAH_nuL L K)) / 2 := by
  obtain ⟨c, hc⟩ := exAE_centralBinom_even n hn
  have h2 : ((n.centralBinom / 2 : ℕ) : ℝ) = (n.centralBinom : ℝ) / 2 := by
    rw [hc]
    simp
  rw [exAH_torus_moment_qL L K hK n, exAI_DL_coeff L n hn, map_add, map_sum, map_natCast, h2]
  simp only [map_mul, map_natCast]
  ring

/-! ### The stable coefficients `D_n` -/

/-- **`D_n ∈ ℤ[y]` (tex l.818).** For `n ≥ 1` the stable coefficient `D_n` is an integer
polynomial whose image in `ℚ[y]` is `[ξ^n] D_L` on EVERY torus of side `L ≥ 2n`. -/
theorem exAI_D_spec (n : ℕ) (hn : 1 ≤ n) (L : ℕ) [NeZero L] (hL : 2 * n ≤ L) :
    (exAI_D n).map (Int.castRingHom ℚ) = PowerSeries.coeff n (exAI_DL L) := by
  have hex : ∃ P : ℤ[X],
      P.map (Int.castRingHom ℚ) = PowerSeries.coeff n (exAI_DL (2 * n + 3)) :=
    ⟨exAE_C n, (exAI_DL_coeff_stable (2 * n + 3) n hn (by omega)).symm⟩
  have h : exAI_D n = Classical.choose hex := by
    simp only [exAI_D, hex, ↓reduceDIte]
  rw [h, Classical.choose_spec hex, exAI_DL_coeff_stable (2 * n + 3) n hn (by omega),
    exAI_DL_coeff_stable L n hn hL]

/-- **The two routes give the same polynomials (tex l.524, l.827).** For `n ≥ 1` the stable
coefficient `D_n` of the transformed density (the route through the finite bridge) is the moment
polynomial `C_n` of (ons:moment-poly) (the route through the magnetic zeros): `D_n = C_n`. -/
theorem exAI_D_eq_C (n : ℕ) (hn : 1 ≤ n) : exAI_D n = exAE_C n := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [exAI_D_spec n hn (2 * n + 3) (by omega),
    exAI_DL_coeff_stable (2 * n + 3) n hn (by omega)]

/-- `D_n` has degree at most `3n` (tex l.818). -/
theorem exAI_D_natDegree_le (n : ℕ) (hn : 1 ≤ n) : (exAI_D n).natDegree ≤ 3 * n := by
  rw [exAI_D_eq_C n hn]
  exact exAE_C_natDegree_le n

/-- **The physical moments (tex l.827).** For `K ≥ 0` and `n ≥ 1`, `D_n(e^{-4K}) = 4^n M_n/2`,
where `M_n = ∫ λ^n dν_K` is the `n`-th moment of the thermodynamic measure `ν_K`
(`exAH_nu K`): the finite bridge identifies the physical moments at every ferromagnetic
temperature. -/
theorem exAI_D_moment (K : ℝ) (hK : 0 ≤ K) (n : ℕ) (hn : 1 ≤ n) :
    aeval (exAE_y K) (exAI_D n) = (4 : ℝ) ^ n * (∫ t, t ^ n ∂(exAH_nu K)) / 2 := by
  rw [exAI_D_eq_C n hn, exAH_nu_moment_C K hK n hn]
  field_simp

end

end Ising3D
