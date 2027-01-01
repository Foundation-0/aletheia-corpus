import Ising.Shared.Consequences.DifferentialEquations.Artanh

/-!
# Reciprocal-odd rational series with a single pole at `1` are even polynomial sequences

Stated without polynomials: the even extension `x ↦ c_{|x|}` of the coefficient sequence is
annihilated by the `M`-th finite difference, `M` any bound on the pole order.
-/

open scoped Polynomial PowerSeries LaurentSeries

namespace Ising3D

/-- The window identity: if `c 0 = 0` and the binomial convolution
`N k = Σ_{i ≤ k} (-1)^i C(M,i) c (k - i)` vanishes for `k ≥ M` and satisfies
`N (M - k) = (-1)^(M+1) N k` on `[0, M]`, then the even extension `x ↦ c_{|x|}` is annihilated
by the `M`-th finite difference. -/
theorem sum_choose_mul_natAbs_eq_zero_of_antipalindromic (c N : ℕ → ℚ) (M : ℕ)
    (hN : ∀ k, N k = ∑ i ∈ Finset.range (k + 1), (-1 : ℚ) ^ i * (M.choose i : ℚ) * c (k - i))
    (hbig : ∀ k, M ≤ k → N k = 0) (hpal : ∀ k ≤ M, N (M - k) = (-1) ^ (M + 1) * N k)
    (hc0 : c 0 = 0) (x : ℤ) :
    ∑ i ∈ Finset.range (M + 1), (-1 : ℚ) ^ i * (M.choose i : ℚ) * c (x + (i : ℤ)).natAbs = 0 := by
  have hext : ∀ (g : ℕ → ℚ) (K : ℕ), M ≤ K →
      ∑ i ∈ Finset.range (M + 1), (-1 : ℚ) ^ i * (M.choose i : ℚ) * g i =
        ∑ i ∈ Finset.range (K + 1), (-1 : ℚ) ^ i * (M.choose i : ℚ) * g i := by
    intro g K hK
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun i _ hi ↦ ?_
    rw [Finset.mem_range, not_lt] at hi
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, zero_mul]
  have hflip : ∀ g : ℕ → ℚ,
      ∑ i ∈ Finset.range (M + 1), (-1 : ℚ) ^ i * (M.choose i : ℚ) * g (M - i) =
        (-1) ^ M * ∑ i ∈ Finset.range (M + 1), (-1 : ℚ) ^ i * (M.choose i : ℚ) * g i := by
    intro g
    rw [← Finset.sum_range_reflect, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show M + 1 - 1 - i = M - i by omega, Nat.sub_sub_self hi, Nat.choose_symm hi]
    have h1 : (-1 : ℚ) ^ M = (-1) ^ (M - i) * (-1) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi]
    have h2 : (-1 : ℚ) ^ i * (-1) ^ i = 1 := by
      rw [← mul_pow]
      norm_num
    rw [h1]
    linear_combination (-(-1 : ℚ) ^ (M - i) * (M.choose i : ℚ) * g i) * h2
  have hNt : ∀ t K, t ≤ K → ∑ i ∈ Finset.range (K + 1),
      (-1 : ℚ) ^ i * (M.choose i : ℚ) * (if i ≤ t then c (t - i) else 0) = N t := by
    intro t K htK
    simp only [mul_ite, mul_zero]
    rw [← Finset.sum_filter, hN t]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg x
  · have h := hflip fun j ↦ c (n + M - j)
    have h' := hext (fun j ↦ c (n + M - j)) (n + M) (by omega)
    calc _ = ∑ i ∈ Finset.range (M + 1), (-1 : ℚ) ^ i * (M.choose i : ℚ) * c (n + M - (M - i)) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          congr 2
          omega
      _ = 0 := by rw [h, h', ← hN, hbig _ (by omega), mul_zero]
  · have e : ∀ i ∈ Finset.range (M + 1),
        (-1 : ℚ) ^ i * (M.choose i : ℚ) * c (-(n : ℤ) + (i : ℤ)).natAbs =
          (-1 : ℚ) ^ i * (M.choose i : ℚ) * (if i ≤ n then c (n - i) else 0) +
          (-1 : ℚ) ^ i * (M.choose i : ℚ) *
            (if M - i ≤ M - n then c (M - n - (M - i)) else 0) := by
      intro i hi
      have hi : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [← mul_add]
      congr 1
      split_ifs with h1 h2 h2
      · rw [show M - n - (M - i) = 0 by omega, hc0, add_zero]
        congr 1
        omega
      · rw [add_zero]
        congr 1
        omega
      · rw [zero_add]
        congr 1
        omega
      · omega
    have h := hflip fun j ↦ if j ≤ M - n then c (M - n - j) else 0
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib,
      hext (fun i ↦ if i ≤ n then c (n - i) else 0) (M + n) (by omega),
      hNt n (M + n) (by omega), h, hNt (M - n) M (by omega)]
    rcases le_or_gt n M with hn | hn
    · rw [hpal n hn]
      have h2 : (-1 : ℚ) ^ M * (-1) ^ M = 1 := by
        rw [← mul_pow]
        norm_num
      linear_combination (-N n) * h2
    · have h0 := hpal M le_rfl
      rw [Nat.sub_self, hbig M le_rfl, mul_zero] at h0
      rw [hbig n hn.le, show M - n = 0 by omega, h0, mul_zero, add_zero]

/-- If `R (1 - X)^M = N` with `R(1/X) = -R(X)`, then `N` has degree at most `M` and is
anti-palindromic: `N_{M-k} = (-1)^(M+1) N_k` for `k ≤ M`. -/
theorem coeff_antipalindromic_of_reciprocal_eq_neg (R : RatFunc ℚ) (N : ℚ[X]) (M : ℕ)
    (hRN : R * algebraMap ℚ[X] (RatFunc ℚ) ((1 - Polynomial.X) ^ M) =
      algebraMap ℚ[X] (RatFunc ℚ) N)
    (hodd : reciprocal R = -R) :
    (∀ k, M < k → N.coeff k = 0) ∧ ∀ k ≤ M, N.coeff (M - k) = (-1) ^ (M + 1) * N.coeff k := by
  obtain ⟨ψ, hψ, hX⟩ := exists_ringHom_reciprocal
  set D := N.natDegree with hD
  have hψN : ψ (algebraMap ℚ[X] (RatFunc ℚ) N) * RatFunc.X ^ (D + M) =
      algebraMap ℚ[X] (RatFunc ℚ) (∑ i ∈ Finset.range (D + M + 1),
        Polynomial.C (N.coeff i) * Polynomial.X ^ (D + M - i)) := by
    conv_lhs => rw [N.as_sum_range_C_mul_X_pow' (n := D + M + 1) (by omega)]
    simp only [map_sum, map_mul, map_pow, Finset.sum_mul, RatFunc.algebraMap_C,
      RatFunc.algebraMap_X, ratFunc_C_eq_ratCast, map_ratCast]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi : i ≤ D + M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_assoc]
    congr 1
    rw [← pow_sub_mul_pow RatFunc.X hi, mul_left_comm, ← mul_pow, hX, one_pow, mul_one]
  have key : ∑ i ∈ Finset.range (D + M + 1),
      Polynomial.C (N.coeff i) * Polynomial.X ^ (D + M - i) =
        Polynomial.C ((-1 : ℚ) ^ (M + 1)) * N * Polynomial.X ^ D := by
    apply RatFunc.algebraMap_injective ℚ
    rw [← hψN, map_mul, map_mul, ← hRN]
    simp only [map_mul, map_pow, map_sub, map_one, map_neg, RatFunc.algebraMap_X]
    rw [← hψ R, hodd]
    have h1 : (1 - ψ RatFunc.X) * RatFunc.X = -(1 - RatFunc.X) := by
      linear_combination -hX
    rw [pow_add, show -R * (1 - ψ RatFunc.X) ^ M * (RatFunc.X ^ D * RatFunc.X ^ M) =
        -R * ((1 - ψ RatFunc.X) * RatFunc.X) ^ M * RatFunc.X ^ D by rw [mul_pow]; ring, h1,
      neg_pow]
    ring
  have hcoeff : ∀ k, (if k ≤ M then N.coeff (M - k) else 0) = (-1) ^ (M + 1) * N.coeff k := by
    intro k
    have h := congrArg (fun p : ℚ[X] ↦ p.coeff (k + D)) key
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_mul_X_pow, mul_ite, mul_one, mul_zero] at h
    rw [← h]
    split_ifs with hk
    · rw [Finset.sum_eq_single_of_mem (M - k) (by simp only [Finset.mem_range]; omega)]
      · rw [ite_eq_left (by omega)]
      · intro i hi' hi
        rw [Finset.mem_range] at hi'
        rw [ite_eq_right (by omega)]
    · refine (Finset.sum_eq_zero fun i hi ↦ ite_eq_right ?_).symm
      rw [Finset.mem_range] at hi
      omega
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have h := hcoeff k
    rw [ite_eq_right (by omega)] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (by norm_num))
  · have h := hcoeff k
    rwa [ite_eq_left hk] at h

/-- Let `S = Σ c_a X^a` be the expansion of a rational function `R` whose only pole is at `1`,
of order at most `M`, with `R(1/X) = -R(X)` and `c_0 = 0`. Then the even extension
`x ↦ c_{|x|}` of the coefficient sequence to `ℤ` is annihilated by the `M`-th finite
difference. -/
theorem sum_choose_mul_coeff_natAbs_eq_zero (S : ℚ⟦X⟧) (R : RatFunc ℚ) (M : ℕ)
    (hR : (R : ℚ⸨X⸩) = ((S : ℚ⟦X⟧) : ℚ⸨X⸩))
    (hpole : ∃ L : ℕ, R.denom ∣ (Polynomial.X - 1) ^ L)
    (hcap : R.denom.rootMultiplicity 1 ≤ M)
    (hodd : reciprocal R = -R)
    (h0 : PowerSeries.coeff 0 S = 0) (x : ℤ) :
    ∑ i ∈ Finset.range (M + 1),
      (-1 : ℚ) ^ i * (M.choose i : ℚ) * PowerSeries.coeff (x + (i : ℤ)).natAbs S = 0 := by
  obtain ⟨L, hL⟩ := hpole
  have hprime : Prime (Polynomial.X - 1 : ℚ[X]) := by
    simpa using Polynomial.prime_X_sub_C (1 : ℚ)
  obtain ⟨m, -, hm⟩ := (dvd_prime_pow hprime L).mp hL
  have hmM : m ≤ M := by
    refine le_trans ?_ hcap
    rw [Polynomial.le_rootMultiplicity_iff R.denom_ne_zero]
    simpa using hm.symm.dvd
  obtain ⟨Q, hQ⟩ : R.denom ∣ (1 - Polynomial.X) ^ M :=
    hm.dvd.trans ((pow_dvd_pow _ hmM).trans (pow_dvd_pow_of_dvd ⟨-1, by ring⟩ M))
  have hden : R * algebraMap ℚ[X] (RatFunc ℚ) R.denom = algebraMap ℚ[X] (RatFunc ℚ) R.num :=
    ((div_eq_iff (RatFunc.algebraMap_ne_zero R.denom_ne_zero)).mp (RatFunc.num_div_denom R)).symm
  have hRN : R * algebraMap ℚ[X] (RatFunc ℚ) ((1 - Polynomial.X) ^ M) =
      algebraMap ℚ[X] (RatFunc ℚ) (R.num * Q) := by
    rw [hQ, map_mul, map_mul, ← mul_assoc, hden]
  obtain ⟨hF1, hF2⟩ := coeff_antipalindromic_of_reciprocal_eq_neg R (R.num * Q) M hRN hodd
  have hPS : (1 - PowerSeries.X) ^ M * S = ((R.num * Q : ℚ[X]) : ℚ⟦X⟧) := by
    have key : ∀ P : ℚ[X], ((algebraMap ℚ[X] (RatFunc ℚ) P : RatFunc ℚ) : ℚ⸨X⸩) =
        ((P : ℚ⟦X⟧) : ℚ⸨X⸩) := fun P ↦ (RatFunc.coe_coe P).symm
    have h := congrArg (fun r : RatFunc ℚ ↦ (r : ℚ⸨X⸩)) hRN
    rw [map_mul, key, key, hR, ← map_mul] at h
    rw [← HahnSeries.ofPowerSeries_injective h, mul_comm, Polynomial.coe_pow, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_X]
  have hc1 : ∀ i, PowerSeries.coeff i ((1 - PowerSeries.X : ℚ⟦X⟧) ^ M) =
      (-1) ^ i * (M.choose i : ℚ) := by
    intro i
    have h : (1 - PowerSeries.X : ℚ⟦X⟧) ^ M =
        PowerSeries.rescale (-1) (((1 + Polynomial.X) ^ M : ℚ[X]) : ℚ⟦X⟧) := by
      rw [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X, map_pow,
        map_add, map_one, PowerSeries.rescale_X, map_neg, map_one, neg_one_mul, sub_eq_add_neg]
    rw [h, PowerSeries.coeff_rescale, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]
  have hN : ∀ k, (R.num * Q).coeff k = ∑ i ∈ Finset.range (k + 1),
      (-1 : ℚ) ^ i * (M.choose i : ℚ) * PowerSeries.coeff (k - i) S := by
    intro k
    rw [← Polynomial.coeff_coe, ← hPS, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
        PowerSeries.coeff i ((1 - PowerSeries.X : ℚ⟦X⟧) ^ M) * PowerSeries.coeff j S)]
    simp only [hc1, Nat.succ_eq_add_one]
  have hc0 : (R.num * Q).coeff 0 = 0 := by
    rw [hN 0]
    simp [h0]
  refine sum_choose_mul_natAbs_eq_zero_of_antipalindromic (fun a ↦ PowerSeries.coeff a S)
    (fun k ↦ (R.num * Q).coeff k) M hN (fun k hk ↦ ?_) hF2 h0 x
  rcases hk.lt_or_eq with hk | rfl
  · exact hF1 k hk
  · have h := hF2 0 (Nat.zero_le _)
    rwa [Nat.sub_zero, hc0, mul_zero] at h

end Ising3D
