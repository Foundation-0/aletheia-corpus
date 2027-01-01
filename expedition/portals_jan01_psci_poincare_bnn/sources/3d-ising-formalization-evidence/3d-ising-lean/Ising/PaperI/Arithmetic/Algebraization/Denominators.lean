import Ising.Shared.Foundations.CollectedResults

/-!
# Arithmetic algebraisation over `ℚ(z)` and the denominators `L_N = lcm(1, …, N)`

Clauses of `prop:arith` and of the proof of `thm:mer` in
`manuscript/ising_obstructions_combined.tex` (l.2489-2587):

* `combR_isAlgebraic_rat_of_complex`: a series `f ∈ ℚ⟦z⟧` algebraic over `ℂ[z]` is algebraic
  over `ℚ[z]`. From a nonzero `P ∈ ℂ[z][Y]` with `P(f) = 0`, pick a coefficient `P_{i₀} ≠ 0`
  and a `ℚ`-linear functional `λ : ℂ → ℚ` with `λ(P_{i₀}) ≠ 0` (coefficientwise); since `f` has
  rational coefficients, applying `λ` to every coefficient of `P` gives a nonzero `Q ∈ ℚ[z][Y]`
  with `Q(f) = 0`.
* `combR_algebraization_rat`: `prop:arith` with the conclusion over `ℚ(z)`, i.e. the library's
  `artAlg_algebraization` followed by this descent.
* `combR_lcmUpto_dvd`: `L_{2n} ∣ L_n C(2n, n)`, prime by prime: `v_p(L_{2n}) - v_p(L_n)` counts
  the `k ≥ 1` with `n < p^k ≤ 2n`, and each such `k` gives a carry in Kummer's formula for
  `v_p C(2n, n)`.
* `combR_lcmUpto_le`: `L_N ≤ 16^N`, by strong induction from `L_{2n} ≤ L_n · 4ⁿ`
  (using `C(2n, n) ≤ 4ⁿ`) and `L_{2n+1} ∣ L_{2n+2}`.
* `combR_log_den`: `L_N [z^n] F ∈ ℤ` and `L_N [z^n] (P - log 2) ∈ ℤ` for `n ≤ N`, from
  `k pₖ ∈ ℤ` (`exists_int_natCast_mul_coeff_isotropicSeries`), `p₀ = 0` and `n ∣ L_N` for
  `1 ≤ n ≤ N`; together with `combR_lcmUpto_le` the denominators are `d_N = L_N ≤ 16^N`.
-/

open scoped PowerSeries Polynomial LaurentSeries
open Filter Topology

namespace Ising3D

noncomputable section

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)
local notation "𝔸" => Polynomial (ZMod 2)

/-- **Descent of algebraicity** (used for `prop:arith`, l.2490): a series with rational
coefficients that is algebraic over `ℂ(z)` is algebraic over `ℚ(z)`. -/
theorem combR_isAlgebraic_rat_of_complex (f : ℚ⟦X⟧)
    (h : IsAlgebraic ℂ[X] (PowerSeries.map (algebraMap ℚ ℂ) f)) : IsAlgebraic ℚ[X] f := by
  classical
  obtain ⟨P, hP0, hP⟩ := h
  obtain ⟨i₀, hi₀⟩ : ∃ i, P.coeff i ≠ 0 :=
    ⟨P.natDegree, Polynomial.leadingCoeff_ne_zero.mpr hP0⟩
  obtain ⟨lam, hlam⟩ : ∃ lam : ℂ →ₗ[ℚ] ℚ, polyFunctional lam (P.coeff i₀) ≠ 0 :=
    not_forall.mp fun hall ↦ hi₀ (eq_zero_of_forall_polyFunctional _ hall)
  set r : Finset ℕ := Finset.range (P.natDegree + 1) with hr
  set Q : Polynomial ℚ[X] :=
    ∑ i ∈ r, Polynomial.monomial i (polyFunctional lam (P.coeff i)) with hQ
  refine ⟨Q, fun hQ0 ↦ hlam ?_, ?_⟩
  · have hc := congrArg (fun R : Polynomial ℚ[X] ↦ R.coeff i₀) hQ0
    simp only [hQ, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply,
      Polynomial.coeff_zero] at hc
    rw [Finset.sum_ite_eq'] at hc
    have hmem : i₀ ∈ r := by
      rw [hr, Finset.mem_range]
      exact Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hi₀)
    simpa only [hmem, ↓reduceIte] using hc
  · rw [Polynomial.aeval_eq_sum_range] at hP
    rw [hQ, map_sum]
    ext n
    have h1 := congrArg (fun F : ℂ⟦X⟧ ↦ lam (PowerSeries.coeff n F)) hP
    simp only [map_zero, map_sum] at h1
    rw [map_zero, map_sum, ← h1, ← hr]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def, ← map_pow, lam_coeff_smul_map]

/-- **Proposition `prop:arith` with the conclusion over `ℚ(z)`** (l.2489-2491): a convergent
`f ∈ ℚ⟦z⟧` with common denominators `d_N ≤ D^{N+1}` that is algebraic over `Mer(ℂ)` is algebraic
over `ℚ(z)`. -/
theorem combR_algebraization_rat (f : ℚ⟦X⟧) (D : ℕ) (hD : 1 ≤ D)
    (hden : ∀ N : ℕ, ∃ d : ℕ, 0 < d ∧ d ≤ D ^ (N + 1) ∧
      ∀ n ≤ N, ∃ a : ℤ, (d : ℚ) * PowerSeries.coeff n f = a)
    (ρ : ℝ) (hρ : 0 < ρ) (hconv : Summable fun n ↦ |((PowerSeries.coeff n f : ℚ) : ℝ)| * ρ ^ n)
    (halg : ¬ artMerTranscendental (PowerSeries.map (algebraMap ℚ ℂ) f)) :
    IsAlgebraic ℚ[X] f :=
  combR_isAlgebraic_rat_of_complex f (artAlg_algebraization f D hD hden ρ hρ hconv halg)

/-- **The divisibility `L_{2n}/L_n ∣ C(2n, n)`** (l.2580-2584), in multiplied form. -/
theorem combR_lcmUpto_dvd (n : ℕ) :
    Nat.lcmUpto (2 * n) ∣ Nat.lcmUpto n * (2 * n).choose n := by
  have hc : (2 * n).choose n ≠ 0 := Nat.choose_ne_zero (by omega)
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero _)
    (mul_ne_zero (Nat.lcmUpto_ne_zero n) hc)]
  intro p hp
  rw [Nat.factorization_mul (Nat.lcmUpto_ne_zero n) hc, Finsupp.add_apply,
    Nat.factorization_lcmUpto _ hp, Nat.factorization_lcmUpto _ hp, two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_self _)]
  have hmono : p.log n ≤ p.log (n + n) := Nat.log_mono_right (by omega)
  calc p.log (n + n) = p.log n + (Finset.Ioc (p.log n) (p.log (n + n))).card := by
        rw [Nat.card_Ioc]
        omega
    _ ≤ _ := by
        gcongr
        intro i hi
        rw [Finset.mem_Ioc] at hi
        have hnn : n + n ≠ 0 := by
          rintro h0
          rw [h0, Nat.log_zero_right] at hi
          omega
        have h1 : n < p ^ i := Nat.lt_pow_of_log_lt hp.one_lt hi.1
        have h2 : p ^ i ≤ n + n := Nat.pow_le_of_le_log hnn hi.2
        rw [Finset.mem_filter, Finset.mem_Ico, Nat.mod_eq_of_lt h1]
        exact ⟨⟨by omega, by omega⟩, h2⟩

/-- **The bound `L_N ≤ 16^N`** (l.2584-2587) for `L_N = lcm(1, …, N)`, `L_0 = 1`. -/
theorem combR_lcmUpto_le (N : ℕ) : Nat.lcmUpto N ≤ 16 ^ N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  have hstep : ∀ n : ℕ, 0 < n → n < N →
      Nat.lcmUpto (2 * n) ≤ 16 ^ n * 4 ^ n := fun n _ hnN ↦
    (Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos n) (Nat.choose_pos (by omega)))
      (combR_lcmUpto_dvd n)).trans (Nat.mul_le_mul (ih n hnN)
        (by simpa only [Nat.centralBinom_eq_two_mul_choose] using Nat.centralBinom_le_four_pow n))
  have h416 : ∀ k : ℕ, 4 ^ (2 * k) = 16 ^ k := fun k ↦ by rw [pow_mul]; norm_num
  obtain ⟨n, rfl | rfl⟩ := N.even_or_odd'
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Nat.le_of_dvd (by norm_num) (Nat.lcmUpto_dvd_factorial 0)
    · calc Nat.lcmUpto (2 * n) ≤ 16 ^ n * 4 ^ n := hstep n hn (by omega)
        _ ≤ 16 ^ n * 16 ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) n)
        _ = 16 ^ (2 * n) := by rw [two_mul, pow_add]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact (Nat.le_of_dvd (by norm_num) (Nat.lcmUpto_dvd_factorial 1)).trans (by norm_num)
    · calc Nat.lcmUpto (2 * n + 1) ≤ Nat.lcmUpto (2 * (n + 1)) :=
            Nat.le_of_dvd (Nat.lcmUpto_pos _) (Nat.lcmUpto_dvd_lcmUpto (by omega))
        _ ≤ 16 ^ (n + 1) * 4 ^ (n + 1) := hstep (n + 1) (by omega) (by omega)
        _ ≤ 16 ^ (n + 1) * 4 ^ (2 * n) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
        _ = 16 ^ (2 * n + 1) := by rw [h416, ← pow_add]; ring_nf

/-- **The denominators of `F` and `P - log 2`** (l.2572-2576): `L_N [z^n] f ∈ ℤ` for `n ≤ N`, for
`f = F` and for `f = P - log 2` (hence also for `2(P - log 2)`), so `d_N = L_N ≤ 16^N`. -/
theorem combR_log_den (N n : ℕ) (hn : n ≤ N) :
    (∃ a : ℤ, (Nat.lcmUpto N : ℚ) * PowerSeries.coeff n artMerFQ = a) ∧
      ∃ a : ℤ, (Nat.lcmUpto N : ℚ) * PowerSeries.coeff n artMerPQ = a := by
  have hF : ∀ m ≤ N, ∃ a : ℤ, (Nat.lcmUpto N : ℚ) * PowerSeries.coeff m artMerFQ = a := by
    intro m hm
    obtain ⟨b, hb⟩ := exists_int_natCast_mul_coeff_isotropicSeries
    rw [artMer_coeff_FQ]
    split_ifs with h2
    · rcases Nat.eq_zero_or_pos (m / 2) with h0 | hpos
      · rw [h0, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_isotropicSeries]
        exact ⟨0, by simp⟩
      · obtain ⟨c, hc⟩ := ack_ising_dvd_lcmUpto hpos (by omega : m / 2 ≤ N)
        refine ⟨c * b (m / 2), ?_⟩
        rw [hc, Int.cast_mul, ← hb]
        push_cast
        ring
    · exact ⟨0, by simp⟩
  refine ⟨hF n hn, ?_⟩
  obtain ⟨a, ha⟩ := hF n hn
  rw [artMerPQ, map_add, PowerSeries.coeff_mk, mul_add, ha]
  split_ifs with h
  · obtain ⟨c, hc⟩ := ack_ising_dvd_lcmUpto (Nat.one_le_iff_ne_zero.mpr h.1) hn
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast h.1
    refine ⟨3 * c + a, ?_⟩
    rw [hc]
    push_cast
    field_simp
  · exact ⟨a, by simp⟩

end

end Ising3D
