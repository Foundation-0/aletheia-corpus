import Ising.PaperII.Cubic.Coefficients.Definitions

/-!
# The partition polynomial (stage AG, tex 1667-1704)

`manuscript/cubic_ising_ams.tex`, tex 1667-1704. For `n ≥ 1`, `𝒦_n = {k ∈ ℕⁿ : Σ_j j k_j = n}`,
`K(k) = Σ_j k_j` and
`𝒬_n(a₁, …, a_n) = Σ_{k ∈ 𝒦_n} (-1)^{K-1} n (K-1)! / Π_j k_j! · Π_j a_j^{k_j}`:

* `cubAG_Qcoeff_multinomial`: `n (K-1)! / Π_i k_i! = Σ_{j : k_j > 0} j (K-1)! / ((k_j - 1)!
  Π_{i ≠ j} k_i!)`, and `cubAG_multinomial_nat`: each quotient on the right is a natural number
  (a multinomial coefficient); hence `cubAG_Qcoeff_int`: the coefficients of `𝒬_n` are integers;
* `cubAG_Q_eq_coeff_log`: `𝒬_n(a₁, …, a_n) = n [uⁿ] log A(u)`, `A(u) = 1 + Σ_{j ≥ 1} a_j u^j`,
  by the expansion `log A = Σ_{K ≥ 1} (-1)^{K-1} (A - 1)^K / K` and the multinomial theorem.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset

/-! ### Factorial quotients as multinomial coefficients -/

/-- Lowering the entry `k_j > 0` of `k` by one lowers `K(k) = Σ_i k_i` by one:
`Σ_i (k - e_j)_i = K(k) - 1`. -/
theorem cubAG_pp_sum_update {n : ℕ} (k : Fin n → ℕ) (j : Fin n) (hj : 0 < k j) :
    ∑ i, Function.update k j (k j - 1) i = cubAG_Ktot k - 1 := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ j), cubAG_Ktot,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase]
  omega

/-- The factorial product of the lowered tuple `k - e_j`:
`Π_i (k - e_j)_i! = (k_j - 1)! Π_{i ≠ j} k_i!`. -/
theorem cubAG_pp_prod_update {n : ℕ} (k : Fin n → ℕ) (j : Fin n) :
    ∏ i, ((Function.update k j (k j - 1) i).factorial : ℚ) =
      ((k j - 1).factorial : ℚ) * ∏ i ∈ univ.erase j, ((k i).factorial : ℚ) := by
  have := Finset.prod_update_of_mem (Finset.mem_univ j) (fun i ↦ ((k i).factorial : ℚ))
    ((k j - 1).factorial : ℚ)
  rw [Finset.sdiff_singleton_eq_erase] at this
  rw [← this]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases h : i = j
  · subst h; simp
  · simp [Function.update_of_ne h]

/-- For `k_j > 0` the quotient `(K-1)! / ((k_j - 1)! Π_{i ≠ j} k_i!)` is the multinomial
coefficient `Nat.multinomial` of the tuple `k - e_j`, whose entries sum to `K - 1`. -/
theorem cubAG_pp_quot_eq_multinomial (n : ℕ) (k : Fin n → ℕ) (j : Fin n) (hj : 0 < k j) :
    ((cubAG_Ktot k - 1).factorial : ℚ) /
      (((k j - 1).factorial : ℚ) * ∏ i ∈ univ.erase j, ((k i).factorial : ℚ)) =
      (Nat.multinomial univ (Function.update k j (k j - 1)) : ℚ) := by
  have hspec := Nat.multinomial_spec univ (Function.update k j (k j - 1))
  rw [cubAG_pp_sum_update k j hj] at hspec
  have hq : ((cubAG_Ktot k - 1).factorial : ℚ) =
      (∏ i, ((Function.update k j (k j - 1) i).factorial : ℚ)) *
        (Nat.multinomial univ (Function.update k j (k j - 1)) : ℚ) := by
    rw [← hspec]; push_cast; rfl
  rw [hq, cubAG_pp_prod_update]
  have hne : ((k j - 1).factorial : ℚ) * ∏ i ∈ univ.erase j, ((k i).factorial : ℚ) ≠ 0 := by
    refine mul_ne_zero (by positivity) (Finset.prod_ne_zero_iff.2 fun i _ ↦ by positivity)
  field_simp

/-- The multinomial identity of tex 1684-1690: for `k ∈ 𝒦_n`,
`n (K-1)! / Π_i k_i! = Σ_{j : k_j > 0} j (K-1)! / ((k_j - 1)! Π_{i ≠ j} k_i!)` (Lean index
`j : Fin n` is the paper's `j + 1`). -/
theorem cubAG_Qcoeff_multinomial (n : ℕ) (k : Fin n → ℕ) (hk : k ∈ cubAG_Kset n) :
    (n : ℚ) * ((cubAG_Ktot k - 1).factorial : ℚ) / ∏ i, ((k i).factorial : ℚ) =
      ∑ j ∈ univ.filter (fun j ↦ 0 < k j), ((j : ℕ) + 1 : ℚ) *
        (((cubAG_Ktot k - 1).factorial : ℚ) /
          (((k j - 1).factorial : ℚ) * ∏ i ∈ univ.erase j, ((k i).factorial : ℚ))) := by
  rw [cubAG_mem_Kset] at hk
  have hF : ∏ i, ((k i).factorial : ℚ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ ↦ by positivity
  have key : ∀ j : Fin n, (if 0 < k j then ((j : ℕ) + 1 : ℚ) *
        (((cubAG_Ktot k - 1).factorial : ℚ) /
          (((k j - 1).factorial : ℚ) * ∏ i ∈ univ.erase j, ((k i).factorial : ℚ))) else 0) =
      ((j : ℕ) + 1 : ℚ) * (k j : ℚ) *
        (((cubAG_Ktot k - 1).factorial : ℚ) / ∏ i, ((k i).factorial : ℚ)) := by
    intro j
    by_cases h : 0 < k j
    · simp only [h, ↓reduceIte]
      have hprod : ((k j - 1).factorial : ℚ) * (∏ i ∈ univ.erase j, ((k i).factorial : ℚ)) *
          (k j : ℚ) = ∏ i, ((k i).factorial : ℚ) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Nat.mul_factorial_pred h.ne']
        push_cast; ring
      have hne : ((k j - 1).factorial : ℚ) * ∏ i ∈ univ.erase j, ((k i).factorial : ℚ) ≠ 0 :=
        mul_ne_zero (by positivity) (Finset.prod_ne_zero_iff.2 fun i _ ↦ by positivity)
      rw [← hprod]
      field_simp
    · have h0 : k j = 0 := by omega
      simp [h0]
  rw [Finset.sum_filter, Finset.sum_congr rfl fun j _ ↦ key j, ← Finset.sum_mul]
  have hn : (n : ℚ) = ∑ j : Fin n, ((j : ℕ) + 1 : ℚ) * (k j : ℚ) := by
    have h1 := congrArg (fun m : ℕ ↦ (m : ℚ)) hk
    push_cast at h1
    exact h1.symm
  rw [hn, mul_div_assoc]

/-- Each factorial quotient `(K-1)! / ((k_j - 1)! Π_{i ≠ j} k_i!)`, `k_j > 0`, is a natural number
(a multinomial coefficient, tex 1691). -/
theorem cubAG_multinomial_nat (n : ℕ) (k : Fin n → ℕ) (j : Fin n) (hj : 0 < k j) :
    ∃ N : ℕ, ((cubAG_Ktot k - 1).factorial : ℚ) /
      (((k j - 1).factorial : ℚ) * ∏ i ∈ univ.erase j, ((k i).factorial : ℚ)) = N :=
  ⟨_, cubAG_pp_quot_eq_multinomial n k j hj⟩

/-- The coefficients `(-1)^{K-1} n (K-1)! / Π_j k_j!` of `𝒬_n` are integers (tex 1683-1691). -/
theorem cubAG_Qcoeff_int (n : ℕ) (k : Fin n → ℕ) (hk : k ∈ cubAG_Kset n) :
    ∃ c : ℤ, cubAG_Qcoeff n k = c := by
  refine ⟨(-1) ^ (cubAG_Ktot k - 1) * ∑ j ∈ univ.filter (fun j ↦ 0 < k j),
    ((j : ℤ) + 1) * (Nat.multinomial univ (Function.update k j (k j - 1)) : ℤ), ?_⟩
  rw [cubAG_Qcoeff, cubAG_Qcoeff_multinomial n k hk]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [cubAG_pp_quot_eq_multinomial n k j (Finset.mem_filter.1 hj).2]

/-! ### Coefficients of `log A(u)` -/

/-- Coefficients of a substitution `g(U)`, `U(0) = 0`, as a finite sum:
`[uⁿ] g(U) = Σ_{K ≤ n} [X^K] g · [uⁿ] U^K` (only `K ≤ n` contributes since `u^K ∣ U^K`). -/
theorem cubAG_pp_coeff_subst_range {R : Type*} [CommRing R] (g : PowerSeries R)
    {U : PowerSeries R} (hU : PowerSeries.constantCoeff U = 0) (n : ℕ) :
    PowerSeries.coeff n (g.subst U) =
      ∑ K ∈ range (n + 1), PowerSeries.coeff K g • PowerSeries.coeff n (U ^ K) := by
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hU) g n]
  refine finsum_eq_sum_of_support_subset _ fun K hK ↦ ?_
  rw [Function.mem_support] at hK
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h
  have hdvd : (PowerSeries.X : PowerSeries R) ^ K ∣ U ^ K :=
    pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.2 hU) K
  exact hK (by rw [PowerSeries.X_pow_dvd_iff.1 hdvd n (by omega), smul_zero])

/-- The truncation `V_n(u) = Σ_{j=1}^{n} a_j u^j` of `A(u) - 1` (Lean index `j : Fin n` is the
paper's `j + 1`). -/
def cubAG_pp_V {R : Type*} [CommRing R] (n : ℕ) (a : ℕ → R) : PowerSeries R :=
  ∑ j : Fin n, PowerSeries.C (a ((j : ℕ) + 1)) * PowerSeries.X ^ ((j : ℕ) + 1)

/-- The coefficients of `A(u) - 1`: `[u^m] (A - 1) = a_m` for `m ≥ 1` and `0` for `m = 0`. -/
theorem cubAG_pp_coeff_Aser_sub_one {R : Type*} [CommRing R] (a : ℕ → R) (m : ℕ) :
    PowerSeries.coeff m (cubAG_Aser a - 1) = if m = 0 then 0 else a m := by
  rw [map_sub, cubAG_Aser, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  split_ifs <;> simp

/-- The coefficients of the truncation agree with those of `A - 1` up to degree `n`:
`[u^m] V_n = a_m` for `1 ≤ m ≤ n` and `0` for `m = 0`. -/
theorem cubAG_pp_coeff_V {R : Type*} [CommRing R] (n : ℕ) (a : ℕ → R) (m : ℕ) (hm : m ≤ n) :
    PowerSeries.coeff m (cubAG_pp_V n a) = if m = 0 then 0 else a m := by
  rw [cubAG_pp_V, map_sum]
  simp only [PowerSeries.coeff_C_mul_X_pow]
  split_ifs with h
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    exact ite_eq_right_iff.2 fun hc ↦ by omega
  · rw [Fintype.sum_eq_single ⟨m - 1, by omega⟩]
    · simp only [show m - 1 + 1 = m by omega, ↓reduceIte]
    · intro j hj
      refine ite_eq_right_iff.2 fun hc ↦ absurd (Fin.ext ?_) hj
      simp only
      omega

/-- `[uⁿ] (A - 1)^K = [uⁿ] V_n^K`: the two series agree modulo `u^{n+1}`, hence so do their
`K`-th powers. -/
theorem cubAG_pp_coeff_pow_eq_V {R : Type*} [CommRing R] (n : ℕ) (a : ℕ → R) (K : ℕ) :
    PowerSeries.coeff n ((cubAG_Aser a - 1) ^ K) = PowerSeries.coeff n (cubAG_pp_V n a ^ K) := by
  have h1 : (PowerSeries.X : PowerSeries R) ^ (n + 1) ∣ (cubAG_Aser a - 1) - cubAG_pp_V n a := by
    refine PowerSeries.X_pow_dvd_iff.2 fun m hm ↦ ?_
    rw [map_sub, cubAG_pp_coeff_Aser_sub_one, cubAG_pp_coeff_V n a m (by omega), sub_self]
  have h2 := h1.trans (sub_dvd_pow_sub_pow _ _ K)
  have h3 := PowerSeries.X_pow_dvd_iff.1 h2 n (by omega)
  rw [map_sub, sub_eq_zero] at h3
  exact h3

/-- The multinomial theorem for `V_n^K`: `[uⁿ] V_n^K = Σ_{k ∈ 𝒦_n, K(k) = K} K!/Π_j k_j! ·
Π_j a_j^{k_j}` (the multinomial coefficient is `Nat.multinomial`). -/
theorem cubAG_pp_coeff_V_pow {R : Type*} [CommRing R] (n : ℕ) (a : ℕ → R) (K : ℕ) :
    PowerSeries.coeff n (cubAG_pp_V n a ^ K) =
      ∑ k ∈ cubAG_Kset n, if cubAG_Ktot k = K then
        (Nat.multinomial univ k : R) * ∏ j : Fin n, a ((j : ℕ) + 1) ^ k j else 0 := by
  rw [cubAG_pp_V, Finset.sum_pow_eq_sum_piAntidiag, map_sum]
  have hterm : ∀ k : Fin n → ℕ, ((Nat.multinomial univ k : ℕ) : PowerSeries R) *
      ∏ j : Fin n, (PowerSeries.C (a ((j : ℕ) + 1)) * PowerSeries.X ^ ((j : ℕ) + 1)) ^ k j =
      PowerSeries.C ((Nat.multinomial univ k : R) * ∏ j : Fin n, a ((j : ℕ) + 1) ^ k j) *
        PowerSeries.X ^ (∑ j : Fin n, ((j : ℕ) + 1) * k j) := by
    intro k
    simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, ← pow_mul,
      Finset.prod_pow_eq_pow_sum, map_mul, map_natCast]
    ring
  simp only [hterm, PowerSeries.coeff_C_mul_X_pow]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_piAntidiag, cubAG_mem_Kset, cubAG_Ktot]
  simp only [Finset.mem_univ, implies_true, and_true]
  exact ⟨fun h ↦ ⟨h.2.symm, h.1⟩, fun h ↦ ⟨h.2, h.1.symm⟩⟩

/-- The coefficient identity behind `𝒬_n = n [uⁿ] log A`: for `k ∈ 𝒦_n`, `n ≥ 1`, with
`K = K(k) ≥ 1`, `n · (-1)^{K+1}/K · K!/Π_j k_j! = (-1)^{K-1} n (K-1)!/Π_j k_j!`. -/
theorem cubAG_pp_term {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (hn : 1 ≤ n)
    (k : Fin n → ℕ) (hk : k ∈ cubAG_Kset n) :
    (n : R) * (PowerSeries.coeff (cubAG_Ktot k) (PowerSeries.log R) *
      (Nat.multinomial univ k : R)) = algebraMap ℚ R (cubAG_Qcoeff n k) := by
  rw [cubAG_mem_Kset] at hk
  have hK : 1 ≤ cubAG_Ktot k := by
    by_contra h
    have h0 : ∀ j, k j = 0 := fun j ↦ by
      have := Finset.single_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      rw [← cubAG_Ktot] at this; omega
    simp [h0] at hk; omega
  rw [PowerSeries.coeff_log]
  simp only [show cubAG_Ktot k ≠ 0 by omega, ↓reduceIte]
  have hspec := Nat.multinomial_spec univ k
  have hq : ((Nat.multinomial univ k : ℕ) : ℚ) =
      (cubAG_Ktot k : ℚ) * ((cubAG_Ktot k - 1).factorial : ℚ) / ∏ j, ((k j).factorial : ℚ) := by
    have hF : ∏ j, ((k j).factorial : ℚ) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ ↦ by positivity
    rw [eq_div_iff hF]
    have h2 := congrArg (fun m : ℕ ↦ (m : ℚ)) hspec
    simp only [Nat.cast_mul, Nat.cast_prod] at h2
    rw [mul_comm, h2, ← cubAG_Ktot]
    rw [← Nat.mul_factorial_pred (by omega : cubAG_Ktot k ≠ 0)]
    push_cast; ring
  have hcast : (n : R) = algebraMap ℚ R (n : ℚ) := (map_natCast _ _).symm
  have hcast2 : ((Nat.multinomial univ k : ℕ) : R) =
      algebraMap ℚ R ((Nat.multinomial univ k : ℕ) : ℚ) := (map_natCast _ _).symm
  rw [hcast, hcast2, ← map_mul, ← map_mul, hq, cubAG_Qcoeff]
  congr 1
  have hpow : (-1 : ℚ) ^ (cubAG_Ktot k + 1) = (-1) ^ (cubAG_Ktot k - 1) := by
    rw [show cubAG_Ktot k + 1 = cubAG_Ktot k - 1 + 2 by omega, pow_add]; norm_num
  have hK0 : (cubAG_Ktot k : ℚ) ≠ 0 := by
    have : (0 : ℚ) < cubAG_Ktot k := by exact_mod_cast hK
    exact this.ne'
  rw [hpow]
  field_simp

/-- `𝒬_n(a₁, …, a_n) = n [uⁿ] log A(u)` for `n ≥ 1`, `A(u) = 1 + Σ_{j ≥ 1} a_j u^j`, over any
commutative `ℚ`-algebra (tex 1692-1695). -/
theorem cubAG_Q_eq_coeff_log {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (hn : 1 ≤ n)
    (a : ℕ → R) :
    cubAG_Q n a = (n : R) * PowerSeries.coeff n ((PowerSeries.log R).subst (cubAG_Aser a - 1)) := by
  have hU : PowerSeries.constantCoeff (cubAG_Aser a - 1) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, cubAG_pp_coeff_Aser_sub_one]
    simp
  rw [cubAG_pp_coeff_subst_range _ hU n]
  simp only [smul_eq_mul, cubAG_pp_coeff_pow_eq_V, cubAG_pp_coeff_V_pow, Finset.mul_sum]
  rw [Finset.sum_comm, cubAG_Q]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  have hKle : cubAG_Ktot k ∈ range (n + 1) := by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have hkw := cubAG_mem_Kset.1 hk
    rw [cubAG_Ktot]
    calc ∑ j, k j ≤ ∑ j : Fin n, ((j : ℕ) + 1) * k j :=
          Finset.sum_le_sum fun j _ ↦ Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      _ = n := hkw
  simp only [hKle, ↓reduceIte]
  rw [← cubAG_pp_term n hn k hk]
  ring

end

end Ising3D
