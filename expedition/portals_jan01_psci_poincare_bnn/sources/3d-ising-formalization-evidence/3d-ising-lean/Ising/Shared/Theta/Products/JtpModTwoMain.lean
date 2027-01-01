import Ising.Shared.Theta.Products.JtpModTwoFinite

/-!
# Jacobi triple product, one-variable form

For natural numbers `c < b` the Jacobi triple product identity

`Σ_{k ∈ ℤ} (-1)^k q^{b k² + c k}
    = ∏_{j ≥ 1} (1 - q^{2bj}) (1 - q^{b(2j-1)+c}) (1 - q^{b(2j-1)-c})`

holds in `R⟦q⟧` for every commutative ring `R` (`jtpModTwo_signed`, coefficient form
`jtpModTwo_coeff`); over `ZMod 2` the signs disappear and the coefficient of `q^e` on the left is
the number of integers `k` with `b k² + c k = e` (`jtpModTwo_main`).

The infinite products are the coefficientwise products `jtpModTwoProd a = ∏_{n ≥ 1} (1 - qⁿ)^{a n}`
(the coefficient of `q^N` is that of the finite product over `n ≤ N`).

## Proof

Fix `e` and put `N = 2e`, `Q = q^{2b}`. Modulo `q^{e+1}` the product is the finite product over
`n ≤ 2bN` (`jtpModTwo_coeff_prod_mul`), which is regrouped by residue classes modulo `2b`
(`jtpModTwo_prod_residue`) into `(Q; Q)_N ∏_{i<N} (1 - q^{b+c} Qⁱ) ∏_{i<N} (1 - q^{b-c} Qⁱ)`. By the
finite Jacobi triple product (`jtpModTwo_finite`) this is
`Σ_{|k| ≤ N} (-1)^k q^{b k² + c k} [2N, N+k]_Q (Q; Q)_N`, and
`[2N, N+k]_Q (Q; Q)_N ≡ 1` modulo `q^{e+1}` whenever `b k² + c k ≤ e`, because then `|k| ≤ e`
(`jtpModTwo_coeff_term`, from `jtpModTwo_gauss_mul_poch_dvd_of_le`).
-/

open Finset PowerSeries

namespace Ising3D

variable {R : Type*} [CommRing R]

/-- `∏_{n ≥ 1} (1 - qⁿ)^{a n}`: the factor of index `n` is `≡ 1` modulo `qⁿ`, so the coefficient
of `q^N` is that of the finite product over `n ≤ N`. -/
noncomputable def jtpModTwoProd {R : Type*} [CommRing R] (a : ℕ → ℕ) : PowerSeries R :=
  PowerSeries.mk fun N ↦
    PowerSeries.coeff N
      (∏ n ∈ Finset.range N, (1 - PowerSeries.X ^ (n + 1) : PowerSeries R) ^ a (n + 1))

/-- The coefficient of `q^N` in `∏_{n ≥ 1} (1 - qⁿ)^{a n}` is that of the finite product over
`n ≤ M`, for every `M ≥ N`. -/
theorem jtpModTwo_coeff_prod_range (a : ℕ → ℕ) (N M : ℕ) (h : N ≤ M) :
    coeff N (∏ n ∈ range M, (1 - (X : R⟦X⟧) ^ (n + 1)) ^ a (n + 1)) =
      coeff N (jtpModTwoProd a) := by
  induction M, h using Nat.le_induction with
  | base => simp [jtpModTwoProd]
  | succ M hM ih =>
    have hd : (X : R⟦X⟧) ^ (M + 1) ∣ (1 - X ^ (M + 1)) ^ a (M + 1) - 1 := by
      have h1 := sub_dvd_pow_sub_pow (1 - (X : R⟦X⟧) ^ (M + 1)) 1 (a (M + 1))
      rwa [one_pow, sub_sub_cancel_left, neg_dvd] at h1
    have h0 := X_pow_dvd_iff.1
      (Dvd.dvd.mul_left hd (∏ n ∈ range M, (1 - (X : R⟦X⟧) ^ (n + 1)) ^ a (n + 1))) N (by omega)
    rw [prod_range_succ, ← ih, ← sub_eq_zero, ← map_sub, ← h0]
    congr 1
    ring

/-- `∏_{n ≥ 1} (1 - qⁿ)^{a n}` is congruent modulo `q^{M+1}` to the finite product over
`n ≤ M`. -/
theorem jtpModTwo_X_pow_dvd_prod_sub (a : ℕ → ℕ) (M : ℕ) :
    (X : R⟦X⟧) ^ (M + 1) ∣
      jtpModTwoProd a - ∏ n ∈ range M, (1 - (X : R⟦X⟧) ^ (n + 1)) ^ a (n + 1) := by
  refine X_pow_dvd_iff.2 fun m hm ↦ ?_
  rw [map_sub, jtpModTwo_coeff_prod_range a m M (by omega), sub_self]

/-- The coefficient of `q^e` in a product of two infinite products `∏ (1 - qⁿ)^{a n}` is that of
the product of the finite products over `n ≤ M`, for every `M ≥ e`. -/
theorem jtpModTwo_coeff_prod_mul (a₁ a₂ : ℕ → ℕ) (e M : ℕ) (h : e ≤ M) :
    coeff e (jtpModTwoProd (R := R) a₁ * jtpModTwoProd a₂) =
      coeff e ((∏ n ∈ range M, (1 - (X : R⟦X⟧) ^ (n + 1)) ^ a₁ (n + 1)) *
        ∏ n ∈ range M, (1 - (X : R⟦X⟧) ^ (n + 1)) ^ a₂ (n + 1)) := by
  have h1 := jtpModTwo_X_pow_dvd_prod_sub (R := R) a₁ M
  have h2 := jtpModTwo_X_pow_dvd_prod_sub (R := R) a₂ M
  have h3 := X_pow_dvd_iff.1 (dvd_add (Dvd.dvd.mul_left h2 (jtpModTwoProd (R := R) a₁))
    (Dvd.dvd.mul_right h1 (∏ n ∈ range M, (1 - (X : R⟦X⟧) ^ (n + 1)) ^ a₂ (n + 1)))) e (by omega)
  rw [← sub_eq_zero, ← map_sub, ← h3]
  congr 1
  ring

/-- Two numbers in `{1, …, d}` with the same residue modulo `d` are equal. -/
theorem jtpModTwo_eq_of_mod_eq (d u v : ℕ) (hu : 0 < u) (hud : u ≤ d) (hv : 0 < v) (hvd : v ≤ d)
    (h : u % d = v % d) : u = v := by
  rcases eq_or_lt_of_le hud with hu' | hu'
  · rcases eq_or_lt_of_le hvd with hv' | hv'
    · omega
    · rw [hu', Nat.mod_self, Nat.mod_eq_of_lt hv'] at h
      omega
  · rcases eq_or_lt_of_le hvd with hv' | hv'
    · rw [hv', Nat.mod_self, Nat.mod_eq_of_lt hu'] at h
      omega
    · rwa [Nat.mod_eq_of_lt hu', Nat.mod_eq_of_lt hv'] at h

/-- Regrouping by a residue class: for `1 ≤ r ≤ d`, the factors `1 - qⁿ` with `n ≤ dN` and
`n ≡ r` modulo `d` are the `1 - q^{r + dj}` with `j < N`. -/
theorem jtpModTwo_prod_residue (d r ρ : ℕ) (hr : 0 < r) (hrd : r ≤ d) (hρ : r % d = ρ) (N : ℕ) :
    ∏ n ∈ range (d * N), (1 - (X : R⟦X⟧) ^ (n + 1)) ^ (if (n + 1) % d = ρ then 1 else 0) =
      ∏ j ∈ range N, (1 - (X : R⟦X⟧) ^ (r + d * j)) := by
  subst hρ
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, prod_range_add, ih, prod_range_succ]
    congr 1
    rw [prod_eq_single (r - 1)]
    · have h1 : d * N + (r - 1) + 1 = r + d * N := by omega
      rw [h1]
      simp
    · intro x hx hxr
      have hne : (d * N + x + 1) % d ≠ r % d := by
        rw [add_assoc, Nat.mul_add_mod]
        intro h
        have h2 := jtpModTwo_eq_of_mod_eq d (x + 1) r (by omega)
          (by have := mem_range.1 hx; omega) hr hrd h
        omega
      simp [hne]
    · intro h
      exact absurd (mem_range.2 (by omega)) h

/-- Signs can be pulled out of coefficients: `[q^e] ((-1)^m F) = (-1)^m [q^e] F`. -/
theorem jtpModTwo_coeff_neg_one_pow_mul (m e : ℕ) (F : R⟦X⟧) :
    coeff e ((-1) ^ m * F) = (-1) ^ m * coeff e F := by
  rcases Nat.even_or_odd m with h | h <;> simp [h.neg_one_pow]

/-- The coefficient of `q^e` in the term of index `j = N + k` of the finite Jacobi triple
product, multiplied by `(Q; Q)_N` with `Q = q^{2b}`: for `N ≥ 2e` it is `1` if `b k² + c k = e`
and `0` otherwise, since `[2N, N+k]_Q (Q; Q)_N ≡ 1` modulo `q^{e+1}` when `|k| ≤ e`. -/
theorem jtpModTwo_coeff_term (b c : ℕ) (hcb : c < b) (e N j : ℕ) (hN : 2 * e ≤ N)
    (hj : j ≤ N + N) :
    coeff e ((X : R⟦X⟧) ^ jtpModTwoExp b c N j *
      (jtpModTwoGauss ((X : R⟦X⟧) ^ (2 * b)) (N + N) j * jtpModTwoPoch (X ^ (2 * b)) N)) =
      if jtpModTwoExp b c N j = e then 1 else 0 := by
  have hd : (X : R⟦X⟧) ^ (e + 1) ∣ X ^ jtpModTwoExp b c N j *
      (jtpModTwoGauss ((X : R⟦X⟧) ^ (2 * b)) (N + N) j * jtpModTwoPoch (X ^ (2 * b)) N - 1) := by
    rcases Nat.lt_or_ge e (jtpModTwoExp b c N j) with h | h
    · exact Dvd.dvd.mul_right (pow_dvd_pow X (by omega)) _
    · have hk := jtpModTwo_natAbs_le b c hcb ((j : ℤ) - N)
      rw [← jtpModTwoExp_cast b c hcb.le] at hk
      have h1 := jtpModTwo_gauss_mul_poch_dvd_of_le ((X : R⟦X⟧) ^ (2 * b)) (N + N) j N (e + 1) hj
        (by omega) (by omega) (by omega)
      rw [← pow_mul] at h1
      exact Dvd.dvd.mul_left ((pow_dvd_pow X
        (Nat.le_mul_of_pos_left (e + 1) (by omega : 0 < 2 * b))).trans h1) _
  have h0 := X_pow_dvd_iff.1 hd e (by omega)
  rw [mul_sub, mul_one, map_sub, sub_eq_zero] at h0
  rw [h0, coeff_X_pow]
  simp only [eq_comm]

/-- **Jacobi triple product**, one-variable form over a commutative ring, coefficientwise: for
`c < b` the coefficient of `q^e` in
`∏_{j ≥ 1} (1 - q^{2bj}) (1 - q^{b(2j-1)+c}) (1 - q^{b(2j-1)-c})` is
`Σ (-1)^k` over the integers `k` with `b k² + c k = e` (all of which satisfy `|k| ≤ e`). -/
theorem jtpModTwo_coeff (b c : ℕ) (hcb : c < b) (e : ℕ) :
    coeff e (jtpModTwoProd (R := R) (fun m ↦ if m % (2 * b) = 0 then 1 else 0) *
        jtpModTwoProd (fun m ↦ (if m % (2 * b) = b + c then 1 else 0) +
          (if m % (2 * b) = b - c then 1 else 0))) =
      ∑ k ∈ (Icc (-(e : ℤ)) e).filter (fun k : ℤ ↦ (b : ℤ) * k ^ 2 + (c : ℤ) * k = e),
        (-1) ^ k.natAbs := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2 * e := ⟨_, rfl⟩
  have hM : e ≤ 2 * b * N := by
    rw [hN]
    nlinarith
  have hP : ∏ j ∈ range N, (1 - (X : R⟦X⟧) ^ (2 * b + 2 * b * j)) =
      jtpModTwoPoch (X ^ (2 * b)) N :=
    prod_congr rfl fun j _ ↦ by rw [← pow_mul, Nat.mul_succ, add_comm]
  rw [jtpModTwo_coeff_prod_mul _ _ e (2 * b * N) hM,
    jtpModTwo_prod_residue (2 * b) (2 * b) 0 (by omega) le_rfl (Nat.mod_self _) N, hP]
  simp only [pow_add (1 - _ : R⟦X⟧)]
  rw [prod_mul_distrib,
    jtpModTwo_prod_residue (2 * b) (b + c) (b + c) (by omega) (by omega)
      (Nat.mod_eq_of_lt (by omega)) N,
    jtpModTwo_prod_residue (2 * b) (b - c) (b - c) (by omega) (by omega)
      (Nat.mod_eq_of_lt (by omega)) N,
    jtpModTwo_finite R b c hcb.le N N, mul_sum, map_sum]
  have hterm : ∀ j ∈ range (N + N + 1),
      coeff e (jtpModTwoPoch ((X : R⟦X⟧) ^ (2 * b)) N *
        ((-1) ^ (j + N) * X ^ jtpModTwoExp b c N j *
          jtpModTwoGauss ((X : R⟦X⟧) ^ (2 * b)) (N + N) j)) =
        if jtpModTwoExp b c N j = e then (-1) ^ (j + N) else 0 := by
    intro j hj
    have e1 : jtpModTwoPoch ((X : R⟦X⟧) ^ (2 * b)) N *
        ((-1) ^ (j + N) * X ^ jtpModTwoExp b c N j *
          jtpModTwoGauss ((X : R⟦X⟧) ^ (2 * b)) (N + N) j) =
        (-1) ^ (j + N) * (X ^ jtpModTwoExp b c N j *
          (jtpModTwoGauss ((X : R⟦X⟧) ^ (2 * b)) (N + N) j *
            jtpModTwoPoch ((X : R⟦X⟧) ^ (2 * b)) N)) := by ring
    rw [e1, jtpModTwo_coeff_neg_one_pow_mul,
      jtpModTwo_coeff_term b c hcb e N j (by omega) (by have := mem_range.1 hj; omega)]
    split_ifs <;> simp
  rw [sum_congr rfl hterm, ← sum_filter]
  refine sum_nbij' (fun j ↦ (j : ℤ) - N) (fun k ↦ (k + N).toNat) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨-, hj2⟩ := mem_filter.1 hj
    have hc := jtpModTwoExp_cast b c hcb.le N j
    rw [hj2] at hc
    have hk := jtpModTwo_natAbs_le b c hcb ((j : ℤ) - N)
    rw [← hc] at hk
    exact mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, hc.symm⟩
  · intro k hk
    obtain ⟨hk1, hk2⟩ := mem_filter.1 hk
    obtain ⟨hk3, hk4⟩ := mem_Icc.1 hk1
    refine mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩
    rw [jtpModTwoExp, Int.toNat_of_nonneg (by omega : 0 ≤ k + N), add_sub_cancel_right, hk2,
      Int.toNat_natCast]
  · intro j _
    simp
  · intro k hk
    obtain ⟨hk3, -⟩ := mem_Icc.1 (mem_filter.1 hk).1
    omega
  · intro j _
    rw [neg_one_pow_eq_pow_mod_two (j + N), neg_one_pow_eq_pow_mod_two ((j : ℤ) - N).natAbs]
    congr 1
    omega

/-- **Jacobi triple product**, one-variable form over a commutative ring: for `c < b`,
`Σ_{k ∈ ℤ} (-1)^k q^{b k² + c k}
  = ∏_{j ≥ 1} (1 - q^{2bj}) (1 - q^{b(2j-1)+c}) (1 - q^{b(2j-1)-c})`. -/
theorem jtpModTwo_signed (b c : ℕ) (hcb : c < b) :
    (PowerSeries.mk fun e : ℕ ↦
        ∑ k ∈ (Icc (-(e : ℤ)) e).filter (fun k : ℤ ↦ (b : ℤ) * k ^ 2 + (c : ℤ) * k = e),
          ((-1) ^ k.natAbs : R)) =
      jtpModTwoProd (fun m ↦ if m % (2 * b) = 0 then 1 else 0) *
        jtpModTwoProd (fun m ↦ (if m % (2 * b) = b + c then 1 else 0) +
          (if m % (2 * b) = b - c then 1 else 0)) := by
  ext e
  rw [coeff_mk, jtpModTwo_coeff b c hcb e]

/-- **Jacobi triple product modulo two**, one-variable form: for `0 ≤ c < b`,
`Σ_{k ∈ ℤ} q^{b k² + c k} = ∏_{j ≥ 1} (1 - q^{2bj}) (1 + q^{b(2j-1)+c}) (1 + q^{b(2j-1)-c})`
over `F₂` (for `c = 0` the two residue classes coincide and the factor is squared). -/
theorem jtpModTwo_main (b c : ℕ) (hcb : c < b) :
    (PowerSeries.mk fun e ↦
        (Nat.card {k : ℤ // (b : ℤ) * k ^ 2 + (c : ℤ) * k = (e : ℤ)} : ZMod 2)) =
      jtpModTwoProd (fun m ↦ if m % (2 * b) = 0 then 1 else 0) *
        jtpModTwoProd (fun m ↦ (if m % (2 * b) = b + c then 1 else 0) +
          (if m % (2 * b) = b - c then 1 else 0)) := by
  ext e
  have h1 : (-1 : ZMod 2) = 1 := by decide
  rw [coeff_mk, jtpModTwo_coeff b c hcb e]
  simp only [h1, one_pow, sum_const, nsmul_eq_mul, mul_one]
  congr 1
  refine Nat.subtype_card _ fun k ↦ ?_
  simp only [mem_filter, mem_Icc, and_iff_right_iff_imp]
  intro hk
  have h2 := jtpModTwo_natAbs_le b c hcb k
  omega

end Ising3D
