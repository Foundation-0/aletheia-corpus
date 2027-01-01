import Ising.PaperII.ClosedForms.Frobenius.Frob
import Ising.PaperII.ClosedForms.Frobenius.Lift
import Ising.Shared.ClosedForms.Onsager.LogEuler
import Ising.PaperII.ClosedForms.ZeroField.Torus

/-!
# Stage NoGoC, part C-f: the Frobenius defect of one torus mean

Let `P(t, z)` be a symbol in one coupling with integer Laurent-polynomial coefficients in `m`
angles and `P(0, z) = 1`. Write `P = β(Q)` with an ordinary polynomial
`Q ∈ ℤ[X_0, …, X_m]`, `Q(0) = 1` (`noGoC_exists_lift`; `β` undoes the substitution
`t = X_0 (X_1 ⋯ X_m)^d`). Then

* the torus mean of `log P` is the rational series `T(t) = ∑_n [X^{(n, dn, …, dn)}] log Q · tⁿ`
  (`noGoC_coeff_torusMean_log`): both logarithms are the same finite combination of the
  coefficients of the powers `(Q - 1)^l` (`noGoC_beta_coeff`);
* the exponents `(n, dn, …, dn)` are linear in `n`, so the Frobenius defect of `T` is the
  extraction along the same ray of `(log Q)(X²) - 2 log Q = log(1 + 2H)`, `H = N / Q²`
  (`noGoC_frob_main`, `noGoC_coeff_defect_diag`);
* hence the defect lies in `2 ℤ_(2)⟦t⟧`, and modulo `2^k` it is a finite combination with
  constants of `ℤ_(2)` of the coefficients of the rational series `H^l = N^l / Q^(2l)`,
  `1 ≤ l ≤ 2k`, along the ray, which are `2`-automatic (`noGoC_rational_diag_isAuto`).

The main statement is `noGoC_defect_single`.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-- The coefficient of `z^b` in the product of a rational constant and a Laurent polynomial. -/
theorem noGoC_coeff_algebraMap_mul {m : ℕ} (q : ℚ) (x : onsager_Angle m) (b : Fin m →₀ ℤ) :
    (algebraMap ℚ (onsager_Angle m) q * x).coeff b = (q : ℂ) * x.coeff b := by
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, AddMonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, Rat.smul_def]

/-- Viewing polynomials as power series commutes with `P ↦ (P - 1)^l`. -/
theorem noGoC_coe_sub_one_pow {σ R : Type*} [CommRing R] (P : MvPolynomial σ R) (l : ℕ) :
    ((P : MvPowerSeries σ R) - 1) ^ l =
      (((P - 1) ^ l : MvPolynomial σ R) : MvPowerSeries σ R) := by
  rw [MvPolynomial.coe_pow]
  congr 1
  ext n
  rw [map_sub, MvPolynomial.coeff_coe, MvPolynomial.coeff_coe, ← MvPolynomial.coe_one,
    MvPolynomial.coeff_coe, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]

/-- The coefficients of `log(1 + U)` over a `ℚ`-algebra, summed up to any `N ≥ |e|`. -/
theorem noGoC_coeff_log_subst_le {σ R : Type*} [CommRing R] [Algebra ℚ R]
    {U : MvPowerSeries σ R} (hU : MvPowerSeries.constantCoeff U = 0) (e : σ →₀ ℕ) (N : ℕ)
    (hN : e.degree ≤ N) :
    MvPowerSeries.coeff e ((PowerSeries.log R).subst U) =
      ∑ l ∈ Icc 1 N, algebraMap ℚ R ((-1 : ℚ) ^ (l + 1) / l) * MvPowerSeries.coeff e (U ^ l) := by
  rw [cubAA_coeff_log_subst hU e]
  refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hN) fun l hl hl2 ↦ ?_
  have hnl : e.degree < l := by
    rw [Finset.mem_Icc] at hl hl2
    omega
  rw [cubAA_fm_coeff_pow_eq_zero hU hnl, mul_zero]

/-- **The torus mean of `log β(Q)` is the extraction of `log Q` along the ray
`(n, dn, …, dn)`.** -/
theorem noGoC_coeff_torusMean_log (m d : ℕ) (Q : MvPolynomial (Fin (m + 1)) ℤ)
    (hP : MvPolynomial.constantCoeff (noGoC_beta m d Q) = 1) (e : Fin 1 →₀ ℕ) :
    MvPowerSeries.coeff e (onsager_torusMean (onsager_log (noGoC_beta m d Q))) =
      ((MvPowerSeries.coeff (noGoC_diag m d (e 0)) (noGoC_polyLog Q) : ℚ) : ℂ) := by
  have hQ : MvPolynomial.constantCoeff Q = 1 := by
    have h := noGoC_beta_coeff m d Q 0
    rw [noGoC_diag_eq_zero, Finsupp.single_zero, ← MvPolynomial.constantCoeff_eq,
      ← MvPolynomial.constantCoeff_eq, hP] at h
    have h1 : ((1 : onsager_Angle m).coeff 0 : ℂ) = 1 := by
      rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    rw [h1] at h
    exact_mod_cast h.symm
  have hb : MvPowerSeries.constantCoeff
      ((noGoC_beta m d Q : onsager_Ser 1 m) - 1) = 0 := by
    rw [map_sub, map_one, onsager_lg_constantCoeff_coe, hP, sub_self]
  have he : e = Finsupp.single 0 (e 0) := Finsupp.unique_single e
  set N : ℕ := max e.degree (noGoC_diag m d (e 0)).degree with hN
  have hpow : ∀ l : ℕ, (MvPowerSeries.coeff e
      (((noGoC_beta m d Q : onsager_Ser 1 m) - 1) ^ l)).coeff 0 =
        (((((Q - 1) ^ l).coeff (noGoC_diag m d (e 0)) : ℤ) : ℚ) : ℂ) := by
    intro l
    have h1 : ((noGoC_beta m d Q : onsager_Ser 1 m) - 1) ^ l =
        ((noGoC_beta m d ((Q - 1) ^ l) : MvPolynomial (Fin 1) (onsager_Angle m)) :
          onsager_Ser 1 m) := by
      rw [noGoC_coe_sub_one_pow, map_pow, map_sub, map_one]
    rw [h1, MvPolynomial.coeff_coe]
    conv_lhs => rw [he]
    rw [noGoC_beta_coeff, Rat.cast_intCast]
  rw [onsager_lg_coeff_torusMean, onsager_log, noGoB_log_subst_eq hb,
    noGoC_coeff_log_subst_le hb e N (le_max_left _ _),
    noGoC_coeff_polyLog Q hQ _ N (le_max_right _ _), AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, Rat.cast_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [noGoC_coeff_algebraMap_mul, hpow l, Rat.cast_mul]

/-- The coefficients of `f(X²)` along the ray `(n, dn, …, dn)`. -/
theorem noGoC_coeff_expand_diag (m d : ℕ) (f : MvPowerSeries (Fin (m + 1)) ℚ) (n : ℕ) :
    MvPowerSeries.coeff (noGoC_diag m d n) (MvPowerSeries.expand 2 two_ne_zero f) =
      if 2 ∣ n then MvPowerSeries.coeff (noGoC_diag m d (n / 2)) f else 0 := by
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    rw [Nat.mul_div_cancel_left j two_pos, noGoC_diag_two_mul, MvPowerSeries.coeff_expand_smul]
  · exact MvPowerSeries.coeff_expand_of_not_dvd 2 two_ne_zero f (i := 0)
      (by rwa [noGoC_diag_zero])

/-- The Frobenius defect of the extraction of a series `f` along the ray `(n, dn, …, dn)` is the
extraction of `f(X²) - 2 f`. -/
theorem noGoC_coeff_defect_diag (m d : ℕ) (f : MvPowerSeries (Fin (m + 1)) ℚ) (n : ℕ) :
    PowerSeries.coeff n (noGoC_defect
        (PowerSeries.mk fun j ↦ MvPowerSeries.coeff (noGoC_diag m d j) f)) =
      MvPowerSeries.coeff (noGoC_diag m d n) (MvPowerSeries.expand 2 two_ne_zero f - 2 • f) := by
  rw [noGoC_coeff_defect, PowerSeries.coeff_mk, PowerSeries.coeff_mk, map_sub,
    noGoC_coeff_expand_diag, map_nsmul, nsmul_eq_mul]
  norm_num

/-- Finite sums of sequences with a finite binary kernel. -/
theorem noGoC_isAuto_seq_sum {ι R : Type*} [AddCommMonoid R] (s : Finset ι) (a : ι → ℕ → R)
    (h : ∀ i ∈ s, cubAL_IsAuto (cubAL_ofSeq (a i))) :
    cubAL_IsAuto (cubAL_ofSeq fun n ↦ ∑ i ∈ s, a i n) := by
  have h2 := cubAL_isAuto_finset_sum s (fun i ↦ cubAL_ofSeq (a i)) h
  have e : (cubAL_ofSeq fun n ↦ ∑ i ∈ s, a i n) = ∑ i ∈ s, cubAL_ofSeq (a i) := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [e]
  exact h2

/-- **The Frobenius defect of one torus mean.** Let `P` be a polynomial in one coupling with
integer Laurent-polynomial coefficients in `m` angles and `P(0, z) = 1`. Then
`TM log P` has rational coefficients, its Frobenius defect lies in `2 ℤ_(2)⟦t⟧`, and the defect is
`2`-automatic modulo every power of two. -/
theorem noGoC_defect_single {m : ℕ} (P : MvPolynomial (Fin 1) (onsager_Angle m))
    (hP : MvPolynomial.constantCoeff P = 1) (hInt : noGoC_IntSym P) :
    ∃ T : PowerSeries ℚ, onsager_torusMean (onsager_log P) = noGoC_toFin T ∧
      (∀ n, noGoC_TwoDvd (PowerSeries.coeff n (noGoC_defect T))) ∧
      noGoC_AutoMod fun n ↦ PowerSeries.coeff n (noGoC_defect T) := by
  obtain ⟨d, Q, hQ, rfl⟩ := noGoC_exists_lift P hP hInt
  obtain ⟨N, H, hH0, hpow, hmain⟩ := noGoC_frob_main Q hQ
  have hcoeff : ∀ n, PowerSeries.coeff n (noGoC_defect
      (PowerSeries.mk fun j ↦ MvPowerSeries.coeff (noGoC_diag m d j) (noGoC_polyLog Q))) =
        MvPowerSeries.coeff (noGoC_diag m d n) ((PowerSeries.log ℚ).subst
          ((2 : MvPowerSeries (Fin (m + 1)) ℚ) * MvPowerSeries.map (Int.castRingHom ℚ) H)) := by
    intro n
    rw [noGoC_coeff_defect_diag, hmain]
  have htwo : ∀ n, noGoC_TwoDvd (PowerSeries.coeff n (noGoC_defect
      (PowerSeries.mk fun j ↦ MvPowerSeries.coeff (noGoC_diag m d j) (noGoC_polyLog Q)))) := by
    intro n
    rw [hcoeff]
    exact (noGoC_mv_log_one_add_two H hH0 0 _).1
  refine ⟨PowerSeries.mk fun j ↦ MvPowerSeries.coeff (noGoC_diag m d j) (noGoC_polyLog Q), ?_,
    htwo, fun n ↦ noGoC_mem_Z2_of_twoDvd (htwo n), fun k ↦ ?_⟩
  · ext e
    rw [noGoC_coeff_torusMean_log m d Q hP e]
    change _ = ((PowerSeries.coeff (e 0) (PowerSeries.mk fun j ↦
      MvPowerSeries.coeff (noGoC_diag m d j) (noGoC_polyLog Q)) : ℚ) : ℂ)
    rw [PowerSeries.coeff_mk]
  · have e1 : (fun n ↦ noGoC_res k (PowerSeries.coeff n (noGoC_defect
        (PowerSeries.mk fun j ↦ MvPowerSeries.coeff (noGoC_diag m d j) (noGoC_polyLog Q))))) =
        fun n ↦ ∑ l ∈ Icc 1 (2 * k), noGoC_res k ((-1) ^ (l + 1) * 2 ^ l / l) *
          ((MvPowerSeries.coeff (noGoC_diag m d n) (H ^ l) : ℤ) : ZMod (2 ^ k)) := by
      funext n
      rw [hcoeff]
      exact (noGoC_mv_log_one_add_two H hH0 k _).2
    rw [e1]
    refine noGoC_isAuto_seq_sum _ _ fun l _ ↦ ?_
    have hQl : MvPolynomial.constantCoeff (Q ^ (2 * l)) = 1 := by rw [map_pow, hQ, one_pow]
    exact cubAL_isAuto_comp (fun x ↦ noGoC_res k ((-1) ^ (l + 1) * 2 ^ l / l) * x)
      (noGoC_rational_diag_isAuto m d (N ^ l) (Q ^ (2 * l)) hQl (H ^ l) (hpow l) k)

end Ising3D
