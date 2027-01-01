import Ising.PaperII.ClosedForms.Frobenius.Log
import Ising.PaperII.Automata.TransitionSystems.Denominator

/-!
# Stage NoGoC, parts C-c and C-d: the Frobenius defect of the logarithm of an integral polynomial

Everything in this file is about ordinary polynomials and power series in variables indexed by
an arbitrary type `σ`, with integer and rational coefficients.

* `noGoC_polyLog Q`: the series `log Q ∈ ℚ⟦X⟧` of a polynomial `Q ∈ ℤ[X]` with `Q(0) = 1`, and
  its coefficients `noGoC_coeff_polyLog`.
* `noGoC_mv_coeff_log_two`, `noGoC_mv_log_one_add_two`: the multivariate form of part C-b. For
  `H ∈ ℤ⟦X⟧` without constant term the coefficients of `log(1 + 2H)` lie in `2 ℤ_(2)`, and
  modulo `2^k` they are the finite combination `∑_{1 ≤ l ≤ 2k} ((-1)^(l+1) 2^l / l) [X^ν] H^l`.
* `noGoC_frob_main` (Frobenius and the defect identity): `Q(X²) = Q(X)² (1 + 2H)` with
  `H = N / Q² ∈ ℤ⟦X⟧`, `N ∈ ℤ[X]`, `H(0) = 0`, because `Q(X²) ≡ Q(X)² (mod 2)`; hence
  `(log Q)(X²) - 2 log Q = log(1 + 2H)`.

Auxiliary statements: `noGoC_constantCoeff_coe` (the constant term of a polynomial seen as a
power series), `noGoC_coe_sub_one` (the series of `Q - 1`) and `noGoC_expand_eq_sq_add` (the
polynomial identity `Q(X²) = Q² + 2N` with `N(0) = 0`).
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-- The logarithm of an integral polynomial with constant term `1`, as a power series with
rational coefficients: `log Q = ∑_{l ≥ 1} (-1)^(l+1) (Q - 1)^l / l`. -/
noncomputable def noGoC_polyLog {σ : Type*} (Q : MvPolynomial σ ℤ) : MvPowerSeries σ ℚ :=
  (PowerSeries.log ℚ).subst (MvPowerSeries.map (Int.castRingHom ℚ) (Q : MvPowerSeries σ ℤ) - 1)

/-- The constant term of an integral polynomial seen as a power series is its constant term. -/
theorem noGoC_constantCoeff_coe {σ : Type*} (Q : MvPolynomial σ ℤ) :
    MvPowerSeries.constantCoeff (Q : MvPowerSeries σ ℤ) = MvPolynomial.constantCoeff Q := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
    ← MvPolynomial.constantCoeff_eq]

/-- The power series of the polynomial `Q - 1` is the series of `Q` minus `1`. -/
theorem noGoC_coe_sub_one {σ : Type*} (Q : MvPolynomial σ ℤ) :
    ((Q - 1 : MvPolynomial σ ℤ) : MvPowerSeries σ ℤ) = (Q : MvPowerSeries σ ℤ) - 1 := by
  rw [eq_sub_iff_add_eq, ← MvPolynomial.coe_one, ← MvPolynomial.coe_add, sub_add_cancel]

/-- The polynomial Frobenius congruence in exact form: `Q(X²) = Q(X)² + 2 N` for a polynomial
`N ∈ ℤ[X]`, and `N(0) = 0` when `Q(0) = 1`. -/
theorem noGoC_expand_eq_sq_add {σ : Type*} (Q : MvPolynomial σ ℤ)
    (hQ : MvPolynomial.constantCoeff Q = 1) :
    ∃ N : MvPolynomial σ ℤ, MvPolynomial.constantCoeff N = 0 ∧
      MvPolynomial.expand 2 Q = Q ^ 2 + (N + N) := by
  obtain ⟨c, hc⟩ := cubAL_two_dvd_sq_sub_expand Q
  have hE : MvPolynomial.expand 2 Q = Q ^ 2 + (-c + -c) := by
    linear_combination -hc
  refine ⟨-c, ?_, hE⟩
  have h := congrArg MvPolynomial.constantCoeff hE
  rw [MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_expand_zero 2 two_ne_zero,
    ← MvPolynomial.constantCoeff_eq, map_add, map_pow, hQ, one_pow, map_add] at h
  omega

/-- The coefficients of `log Q`: `[X^ν] log Q = ∑_{l = 1}^{N} ((-1)^(l+1) / l) [X^ν] (Q - 1)^l`
for every `N ≥ |ν|`. -/
theorem noGoC_coeff_polyLog {σ : Type*} (Q : MvPolynomial σ ℤ)
    (hQ : MvPolynomial.constantCoeff Q = 1) (ν : σ →₀ ℕ) (N : ℕ) (hN : ν.degree ≤ N) :
    MvPowerSeries.coeff ν (noGoC_polyLog Q) =
      ∑ l ∈ Icc 1 N, ((-1) ^ (l + 1) / l) * ((((Q - 1) ^ l).coeff ν : ℤ) : ℚ) := by
  rw [noGoC_polyLog]
  set U : MvPowerSeries σ ℚ :=
    MvPowerSeries.map (Int.castRingHom ℚ) (Q : MvPowerSeries σ ℤ) - 1 with hU
  have hU0 : MvPowerSeries.constantCoeff U = 0 := by
    rw [hU, map_sub, MvPowerSeries.constantCoeff_map, noGoC_constantCoeff_coe, hQ, map_one,
      map_one, sub_self]
  have hpow : ∀ l : ℕ, MvPowerSeries.coeff ν (U ^ l) = ((((Q - 1) ^ l).coeff ν : ℤ) : ℚ) := by
    intro l
    have h2 : U = MvPowerSeries.map (Int.castRingHom ℚ)
        ((Q - 1 : MvPolynomial σ ℤ) : MvPowerSeries σ ℤ) := by
      rw [hU, noGoC_coe_sub_one, map_sub, map_one]
    rw [h2, ← map_pow, ← MvPolynomial.coe_pow, MvPowerSeries.coeff_map, MvPolynomial.coeff_coe,
      Int.coe_castRingHom]
  have h3 : MvPowerSeries.coeff ν ((PowerSeries.log ℚ).subst U) =
      ∑ l ∈ Icc 1 ν.degree, ((-1) ^ (l + 1) / l) * ((((Q - 1) ^ l).coeff ν : ℤ) : ℚ) := by
    refine (cubAA_coeff_log_subst (R := ℚ) hU0 ν).trans (Finset.sum_congr rfl fun l _ ↦ ?_)
    rw [hpow l, Algebra.algebraMap_self, RingHom.id_apply]
  rw [h3]
  refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hN) fun l hl hl2 ↦ ?_
  have hnl : ν.degree < l := by
    rw [Finset.mem_Icc] at hl hl2
    omega
  rw [← hpow l, cubAA_fm_coeff_pow_eq_zero hU0 hnl, mul_zero]

/-- The exact expansion of the coefficients of `log(1 + 2H)`, `H ∈ ℤ⟦X⟧` without constant term:
`[X^ν] log(1 + 2H) = ∑_{l = 1}^{N} ((-1)^(l+1) 2^l / l) [X^ν] H^l` for every `N ≥ |ν|`. -/
theorem noGoC_mv_coeff_log_two {σ : Type*} (H : MvPowerSeries σ ℤ)
    (hH : MvPowerSeries.constantCoeff H = 0) (ν : σ →₀ ℕ) (N : ℕ) (hN : ν.degree ≤ N) :
    MvPowerSeries.coeff ν ((PowerSeries.log ℚ).subst
        ((2 : MvPowerSeries σ ℚ) * MvPowerSeries.map (Int.castRingHom ℚ) H)) =
      ∑ l ∈ Icc 1 N, ((-1) ^ (l + 1) * 2 ^ l / l) *
        ((MvPowerSeries.coeff ν (H ^ l) : ℤ) : ℚ) := by
  set U : MvPowerSeries σ ℚ :=
    (2 : MvPowerSeries σ ℚ) * MvPowerSeries.map (Int.castRingHom ℚ) H with hU
  have hU0 : MvPowerSeries.constantCoeff U = 0 := by
    rw [hU, map_mul, MvPowerSeries.constantCoeff_map, hH, map_zero, mul_zero]
  have hpow : ∀ l : ℕ, MvPowerSeries.coeff ν (U ^ l) =
      2 ^ l * ((MvPowerSeries.coeff ν (H ^ l) : ℤ) : ℚ) := by
    intro l
    have h2 : U = MvPowerSeries.C (2 : ℚ) * MvPowerSeries.map (Int.castRingHom ℚ) H := by
      rw [hU, map_ofNat]
    rw [h2, mul_pow, ← map_pow, ← map_pow, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_map,
      Int.coe_castRingHom]
  have h3 : MvPowerSeries.coeff ν ((PowerSeries.log ℚ).subst U) =
      ∑ l ∈ Icc 1 ν.degree, ((-1) ^ (l + 1) * 2 ^ l / l) *
        ((MvPowerSeries.coeff ν (H ^ l) : ℤ) : ℚ) := by
    refine (cubAA_coeff_log_subst (R := ℚ) hU0 ν).trans (Finset.sum_congr rfl fun l _ ↦ ?_)
    rw [hpow l, Algebra.algebraMap_self, RingHom.id_apply]
    ring
  rw [h3]
  refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hN) fun l hl hl2 ↦ ?_
  have hnl : ν.degree < l := by
    rw [Finset.mem_Icc] at hl hl2
    omega
  rw [cubAA_fm_coeff_pow_eq_zero hH hnl, Int.cast_zero, mul_zero]

/-- **The logarithm of `1 + 2H` modulo `2^k`, several variables.** For `H ∈ ℤ⟦X⟧` without
constant term, every coefficient of `log(1 + 2H)` lies in `2 ℤ_(2)`, and modulo `2^k` it is the
finite combination `∑_{1 ≤ l ≤ 2k} ((-1)^(l+1) 2^l / l) [X^ν] H^l` with constants of `ℤ_(2)`. -/
theorem noGoC_mv_log_one_add_two {σ : Type*} (H : MvPowerSeries σ ℤ)
    (hH : MvPowerSeries.constantCoeff H = 0) (k : ℕ) (ν : σ →₀ ℕ) :
    noGoC_TwoDvd (MvPowerSeries.coeff ν ((PowerSeries.log ℚ).subst
      ((2 : MvPowerSeries σ ℚ) * MvPowerSeries.map (Int.castRingHom ℚ) H))) ∧
    noGoC_res k (MvPowerSeries.coeff ν ((PowerSeries.log ℚ).subst
        ((2 : MvPowerSeries σ ℚ) * MvPowerSeries.map (Int.castRingHom ℚ) H))) =
      ∑ l ∈ Icc 1 (2 * k), noGoC_res k ((-1) ^ (l + 1) * 2 ^ l / l) *
        ((MvPowerSeries.coeff ν (H ^ l) : ℤ) : ZMod (2 ^ k)) := by
  constructor
  · have h := coeff_log_subst_natCast_mul_div_mem_pLocal Nat.prime_two H hH ν
    rw [noGoC_TwoDvd]
    exact_mod_cast h
  · have hmem : ∀ l ∈ Icc 1 (max ν.degree (2 * k)),
        ((-1 : ℚ) ^ (l + 1) * 2 ^ l / l) * ((MvPowerSeries.coeff ν (H ^ l) : ℤ) : ℚ) ∈
          noGoC_Z2 := by
      intro l hl
      exact mul_mem (noGoC_mem_Z2_of_twoDvd (noGoC_logCoeff k l (Finset.mem_Icc.mp hl).1).1)
        (noGoC_intCast_mem_Z2 _)
    rw [noGoC_mv_coeff_log_two H hH ν (max ν.degree (2 * k)) (le_max_left _ _),
      noGoC_res_sum k _ _ hmem]
    symm
    refine (Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (le_max_right _ _))
      fun l hl hl2 ↦ ?_).trans (Finset.sum_congr rfl fun l hl ↦ ?_)
    · have hl1 : 1 ≤ l ∧ 2 * k ≤ l := by
        rw [Finset.mem_Icc] at hl hl2
        omega
      rw [(noGoC_logCoeff k l hl1.1).2 hl1.2, zero_mul]
    · rw [noGoC_res_mul_intCast k
        (noGoC_mem_Z2_of_twoDvd (noGoC_logCoeff k l (Finset.mem_Icc.mp hl).1).1)]

/-- **Frobenius and the defect identity.** For `Q ∈ ℤ[X]` with `Q(0) = 1` there are a polynomial
`N ∈ ℤ[X]` and a series `H ∈ ℤ⟦X⟧` without constant term with `Q^(2l) H^l = N^l` for every `l`
(so `H = N / Q²`) and `(log Q)(X²) - 2 log Q = log(1 + 2H)`. -/
theorem noGoC_frob_main {σ : Type*} (Q : MvPolynomial σ ℤ)
    (hQ : MvPolynomial.constantCoeff Q = 1) :
    ∃ (N : MvPolynomial σ ℤ) (H : MvPowerSeries σ ℤ), MvPowerSeries.constantCoeff H = 0 ∧
      (∀ l : ℕ, ((Q ^ (2 * l) : MvPolynomial σ ℤ) : MvPowerSeries σ ℤ) * H ^ l =
        ((N ^ l : MvPolynomial σ ℤ) : MvPowerSeries σ ℤ)) ∧
      MvPowerSeries.expand 2 two_ne_zero (noGoC_polyLog Q) - 2 • noGoC_polyLog Q =
        (PowerSeries.log ℚ).subst
          ((2 : MvPowerSeries σ ℚ) * MvPowerSeries.map (Int.castRingHom ℚ) H) := by
  obtain ⟨N, hN0, hN⟩ := noGoC_expand_eq_sq_add Q hQ
  set q : MvPowerSeries σ ℤ := (Q : MvPowerSeries σ ℤ) with hq
  have hq1 : MvPowerSeries.constantCoeff q = 1 := by
    rw [hq, noGoC_constantCoeff_coe, hQ]
  have hc : MvPowerSeries.constantCoeff (q ^ 2) = ((1 : ℤˣ) : ℤ) := by
    rw [map_pow, hq1, one_pow, Units.val_one]
  set V : MvPowerSeries σ ℤ := MvPowerSeries.invOfUnit (q ^ 2) 1 with hV
  have hqV : q ^ 2 * V = 1 := MvPowerSeries.mul_invOfUnit _ _ hc
  set H : MvPowerSeries σ ℤ := (N : MvPowerSeries σ ℤ) * V with hH
  have hqH : q ^ 2 * H = (N : MvPowerSeries σ ℤ) := by
    rw [hH, mul_left_comm, hqV, mul_one]
  have hH0 : MvPowerSeries.constantCoeff H = 0 := by
    rw [hH, map_mul, noGoC_constantCoeff_coe, hN0, zero_mul]
  refine ⟨N, H, hH0, fun l ↦ ?_, ?_⟩
  · rw [MvPolynomial.coe_pow, MvPolynomial.coe_pow, pow_mul, ← mul_pow, hqH]
  · have hexp : MvPowerSeries.expand 2 two_ne_zero q = q ^ 2 * (1 + 2 * H) := by
      rw [hq, MvPowerSeries.expand_eq_expand, hN, MvPolynomial.coe_add, MvPolynomial.coe_add,
        MvPolynomial.coe_pow, ← hq, mul_add, mul_one, mul_left_comm, hqH, two_mul]
    set qQ : MvPowerSeries σ ℚ := MvPowerSeries.map (Int.castRingHom ℚ) q with hqQ
    set h : MvPowerSeries σ ℚ := MvPowerSeries.map (Int.castRingHom ℚ) H with hh
    have hexpQ : MvPowerSeries.expand 2 two_ne_zero qQ = qQ * qQ * (1 + 2 * h) := by
      rw [hqQ, ← MvPowerSeries.map_expand, hexp, map_mul, map_pow, map_add, map_one, map_mul,
        map_ofNat, pow_two]
    have hqQ1 : MvPowerSeries.constantCoeff qQ = 1 := by
      rw [hqQ, MvPowerSeries.constantCoeff_map, hq1, map_one]
    have hh0 : MvPowerSeries.constantCoeff h = 0 := by
      rw [hh, MvPowerSeries.constantCoeff_map, hH0, map_zero]
    have h₀ : MvPowerSeries.constantCoeff (qQ - 1) = 0 := by
      rw [map_sub, hqQ1, map_one, sub_self]
    have hqq1 : MvPowerSeries.constantCoeff (qQ * qQ) = 1 := by
      rw [map_mul, hqQ1, mul_one]
    have hh1 : MvPowerSeries.constantCoeff (1 + 2 * h) = 1 := by
      rw [map_add, map_one, map_mul, hh0, mul_zero, add_zero]
    have hE : MvPowerSeries.expand 2 two_ne_zero (noGoC_polyLog Q) =
        (PowerSeries.log ℚ).subst (MvPowerSeries.expand 2 two_ne_zero qQ - 1) := by
      rw [noGoC_polyLog, PowerSeries.subst, PowerSeries.subst,
        MvPowerSeries.expand_subst 2 two_ne_zero
          (PowerSeries.HasSubst.of_constantCoeff_zero h₀).const, map_sub, map_one]
    rw [hE, hexpQ, cubAA_log_mul hqq1 hh1, cubAA_log_mul hqQ1 hqQ1, add_sub_cancel_left,
      two_nsmul, noGoC_polyLog, add_sub_cancel_left]

end Ising3D
