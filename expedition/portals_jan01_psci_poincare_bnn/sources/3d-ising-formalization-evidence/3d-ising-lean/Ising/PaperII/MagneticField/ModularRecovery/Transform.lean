import Ising.PaperII.MagneticField.ModularRecovery.Definitions
import Ising.PaperII.MagneticField.Transforms.Moment
import Ising.PaperII.MagneticField.Transforms.PhiArrays

/-!
# Stage ExAJ: the thermal and the magnetic finite transform

Source: `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`, Theorem
field:transform (tex l.843-857, inventory entry J77, clauses (a), (b), (c)), its proof
(tex l.862-867, J79) and the remark on thermal orders (tex l.859, J78).

With `d = (1 - y)/4`, relation (field:moment-vanishing) reads
`d^n B_n(1 - 4d) = (-1)^{n+1} n [s^n] Φ(v(d), 1 + s)`, where `v = d (1 + v)²` is the Catalan
series (`exAJ_shift_identity`). Extracting the coefficient of `d^{n+j}` with
`[d^M] v(d)^m = C_{M,m}` (`exAA_catR_coeff_pow`) gives `exAJ_bstar_phi`,

`b*_{n,j} = (-1)^{n+1} n Σ_{m ≤ n+j} C_{n+j,m} Σ_{k ≤ m} binom(k, n) φ_{m,k}`,

with `φ_{m,k} = [v^m q^k] Φ`. From it:

* `exAJ_magnetic`: **the magnetic transform** (field:magnetic-transform), an identity between
  integers (division-free), through `n binom(k, n) = k binom(k-1, n-1)` and
  `a_{m,k} = k φ_{m,k}`;
* `exAJ_thermal_int`: the thermal transform cleared of its denominator,
  `(n + j) b*_{n,j} = (-1)^{n+1} n Σ_m binom(2(n+j), n+j-m) Σ_k binom(k, n) h_{m-1,k}`, through
  `(n + j) C_{n+j,m} = m binom(2(n+j), n+j-m)` and `h_{m-1,k} = m φ_{m,k}`;
* `exAJ_thermal`: **the thermal transform** (field:thermal-transform) for `β_{n,j}` over `ℚ`.

All three hold for every `j ≥ 0` (the paper states them for `0 ≤ j ≤ 2n`; for `j > 2n` both sides
vanish). The transforms of an arbitrary integer array are the explicit functions `exAJ_magT`
and `exAJ_thermT`; they only read the entries with `n ≤ k ≤ m ≤ n + j`
(`exAJ_magT_modEq`, `exAJ_thermT_modEq`), which gives the remark "only thermal orders up to
`3n` enter the reconstruction of the `n`th moment polynomial" (`exAJ_orders_magnetic`,
`exAJ_orders_thermal`).

Nothing is evaluated at numerals: every statement is universally quantified.
-/

open Polynomial
open scoped PowerSeries

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### The identity `d^n B_n(1 - 4d) = (-1)^{n+1} n [s^n] Φ(v(d), 1 + s)` -/

/-- `C_n(1 - 4d) = (4d)^n B_n(1 - 4d)` for `n ≥ 1`: the factorisation `C_n = (1 - y)^n B_n`
of Theorem ons:height in the variable `d = (1 - y)/4`. -/
theorem exAJ_C_comp (n : ℕ) (hn : 1 ≤ n) :
    (exAE_C n).comp (1 - 4 * X) = (4 * X) ^ n * (exAE_B n).comp (1 - 4 * X) := by
  conv_lhs => rw [(exAE_height_divisibility n hn).1]
  rw [mul_comp, pow_comp, sub_comp, one_comp, X_comp, sub_sub_cancel]

/-- **The identity of tex l.862-865 (J79).** For `n ≥ 1`, as power series in `d` over `ℚ`:
`d^n B_n(1 - 4d) = (-1)^{n+1} n [s^n] Φ(v(d), 1 + s)`, where `v(d) = d (1 + v(d))²` is the
Catalan series `exAA_catR ℚ` and `[s^n] Φ(v, 1 + s) = exAI_PhiShift n` (a power series in `v`).
This is (field:moment-vanishing) in the variable `d = (1 - y)/4`. -/
theorem exAJ_shift_identity (n : ℕ) (hn : 1 ≤ n) :
    (PowerSeries.X : ℚ⟦X⟧) ^ n *
        PowerSeries.map (Int.castRingHom ℚ) (((exAE_B n).comp (1 - 4 * X) : ℤ[X]) : ℤ⟦X⟧) =
      PowerSeries.C ((-1 : ℚ) ^ (n + 1) * n) *
        (exAI_PhiShift n).subst (exAA_catR ℚ) := by
  have hs := exAA_catR_hasSubst ℚ
  have h1 := exAI_yv_subst_cat ℚ (exAE_C n)
  rw [exAI_mv_series n hn, exAJ_C_comp n hn, PowerSeries.subst_mul hs,
    PowerSeries.C_eq_algebraMap, ← PowerSeries.coe_substAlgHom hs, AlgHom.commutes,
    PowerSeries.coe_substAlgHom hs, ← PowerSeries.C_eq_algebraMap] at h1
  have h4a : PowerSeries.map (Int.castRingHom ℚ) (((4 : ℤ[X]) : ℤ⟦X⟧)) = 4 := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_ofNat, map_ofNat]
  have h4 : PowerSeries.map (Int.castRingHom ℚ) (((4 * X : ℤ[X]) ^ n : ℤ[X]) : ℤ⟦X⟧) =
      PowerSeries.C ((4 : ℚ) ^ n) * PowerSeries.X ^ n := by
    rw [Polynomial.coe_pow, Polynomial.coe_mul, Polynomial.coe_X, map_pow, map_mul,
      PowerSeries.map_X, h4a, mul_pow, map_pow, map_ofNat]
  rw [Polynomial.coe_mul, RingHom.map_mul (PowerSeries.map (Int.castRingHom ℚ)), h4] at h1
  have hC : (PowerSeries.C ((4 : ℚ) ^ n) : ℚ⟦X⟧) ≠ 0 := by
    intro h0
    have h5 := congrArg (PowerSeries.coeff 0) h0
    rw [PowerSeries.coeff_zero_C, map_zero] at h5
    exact pow_ne_zero n (by norm_num) h5
  refine mul_left_cancel₀ hC ?_
  have h6 : (PowerSeries.C ((-1 : ℚ) ^ (n + 1) * 4 ^ n * n) : ℚ⟦X⟧) =
      PowerSeries.C ((4 : ℚ) ^ n) * PowerSeries.C ((-1 : ℚ) ^ (n + 1) * n) := by
    rw [← map_mul]
    congr 1
    ring
  rw [h6] at h1
  linear_combination -h1

/-- The array `φ_{m,k} = [v^m q^k] Φ` of coefficients of the limiting free energy `Φ(v, q)`
(`exAI_Phi`); `h_{m-1,k} = m φ_{m,k}` and `a_{m,k} = k φ_{m,k}`. -/
def exAJ_phi (m k : ℕ) : ℚ :=
  MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k) exAI_Phi

/-- `a_{m,k} = k φ_{m,k}`, with the integer array `exAI_a`. -/
theorem exAJ_a_eq (m k : ℕ) : ((exAI_a m k : ℤ) : ℚ) = (k : ℚ) * exAJ_phi m k := by
  rw [exAI_a_cast, exAI_aQ, exAJ_phi]

/-- `h_{m-1,k} = m φ_{m,k}` for `m ≥ 1`, with the integer array `exAI_h`. -/
theorem exAJ_h_eq (m k : ℕ) (hm : 1 ≤ m) :
    ((exAI_h (m - 1) k : ℤ) : ℚ) = (m : ℚ) * exAJ_phi m k := by
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel, exAI_h_cast, exAI_hQ, exAJ_phi]
  push_cast
  rfl

/-- **Coefficient extraction (tex l.866).** For `n ≥ 1` and every `j`:
`b*_{n,j} = (-1)^{n+1} n Σ_{m ≤ n+j} C_{n+j,m} Σ_{k ≤ m} binom(k, n) φ_{m,k}`, the coefficient
of `d^{n+j}` in `exAJ_shift_identity`, with `[d^M] v(d)^m = C_{M,m}`. -/
theorem exAJ_bstar_phi (n : ℕ) (hn : 1 ≤ n) (j : ℕ) :
    (exAJ_bstar n j : ℚ) = (-1) ^ (n + 1) * n *
      ∑ m ∈ Finset.range (n + j + 1), (exAA_CMm (n + j) m : ℚ) *
        ∑ k ∈ Finset.range (m + 1), (Nat.choose k n : ℚ) * exAJ_phi m k := by
  have h := congrArg (PowerSeries.coeff (j + n)) (exAJ_shift_identity n hn)
  rw [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_map, Polynomial.coeff_coe,
    PowerSeries.coeff_C_mul,
    exAA_coeff_subst _ _ (exAA_catR_constantCoeff ℚ) (j + n) (j + n) le_rfl] at h
  rw [exAJ_bstar, ← eq_intCast (Int.castRingHom ℚ), h, add_comm n j, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [exAA_catR_coeff_pow, exAI_PhiShift, PowerSeries.coeff_mk]
  simp only [exAJ_phi]
  ring

/-! ### Sums over the natural index ranges -/

/-- A sum over `k ≤ m` whose terms vanish for `k < n` is the sum over `n ≤ k ≤ m`. -/
theorem exAJ_sum_range_eq_Icc {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n m : ℕ)
    (hf : ∀ k, k < n → f k = 0) :
    ∑ k ∈ Finset.range (m + 1), f k = ∑ k ∈ Finset.Icc n m, f k := by
  symm
  refine Finset.sum_subset (fun k hk ↦ ?_) fun k hk hk2 ↦ ?_
  · rw [Finset.mem_Icc] at hk
    exact Finset.mem_range.2 (by omega)
  · rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc] at hk2
    exact hf k (by omega)

/-- The coefficient extraction with the paper's index ranges `n ≤ k ≤ m ≤ n + j`: the terms
with `k < n` vanish because `binom(k, n) = 0`. -/
theorem exAJ_bstar_phi_Icc (n : ℕ) (hn : 1 ≤ n) (j : ℕ) :
    (exAJ_bstar n j : ℚ) = (-1) ^ (n + 1) * n *
      ∑ m ∈ Finset.Icc n (n + j), (exAA_CMm (n + j) m : ℚ) *
        ∑ k ∈ Finset.Icc n m, (Nat.choose k n : ℚ) * exAJ_phi m k := by
  rw [exAJ_bstar_phi n hn j]
  congr 1
  have hin : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), (Nat.choose k n : ℚ) * exAJ_phi m k =
      ∑ k ∈ Finset.Icc n m, (Nat.choose k n : ℚ) * exAJ_phi m k := fun m ↦
    exAJ_sum_range_eq_Icc _ n m fun k hk ↦ by
      rw [Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, zero_mul]
  simp only [hin]
  refine exAJ_sum_range_eq_Icc _ n (n + j) fun m hm ↦ ?_
  rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, mul_zero]

/-! ### The transforms of an arbitrary integer array -/

/-- The magnetic transform (field:magnetic-transform) of an integer array `a`:
`(-1)^{n+1} Σ_{m=n}^{n+j} C_{n+j,m} Σ_{k=n}^{m} binom(k-1, n-1) a_{m,k}`, an integer combination
of the entries `a_{m,k}` with `n ≤ k ≤ m ≤ n + j`. -/
def exAJ_magT (a : ℕ → ℕ → ℤ) (n j : ℕ) : ℤ :=
  (-1) ^ (n + 1) * ∑ m ∈ Finset.Icc n (n + j), exAA_CMm (n + j) m *
    ∑ k ∈ Finset.Icc n m, (Nat.choose (k - 1) (n - 1) : ℤ) * a m k

/-- The numerator of the thermal transform (field:thermal-transform) of an integer array `h`
(indexed as `h_{i,k}`, `i = m - 1`):
`(-1)^{n+1} n Σ_{m=n}^{n+j} binom(2(n+j), n+j-m) Σ_{k=n}^{m} binom(k, n) h_{m-1,k}`. The thermal
transform itself is this integer divided by `4^j (n + j)`. -/
def exAJ_thermT (h : ℕ → ℕ → ℤ) (n j : ℕ) : ℤ :=
  (-1) ^ (n + 1) * n * ∑ m ∈ Finset.Icc n (n + j),
    (Nat.choose (2 * (n + j)) (n + j - m) : ℤ) *
      ∑ k ∈ Finset.Icc n m, (Nat.choose k n : ℤ) * h (m - 1) k

/-- The magnetic transform only reads the entries `a_{m,k}` with `n ≤ k ≤ m ≤ n + j`, and it is
compatible with congruences: arrays congruent modulo `N` on this range have congruent
transforms. (For `N = 0` this is equality.) -/
theorem exAJ_magT_modEq (N : ℤ) (a b : ℕ → ℕ → ℤ) (n j : ℕ)
    (h : ∀ m k, n ≤ k → k ≤ m → m ≤ n + j → a m k ≡ b m k [ZMOD N]) :
    exAJ_magT a n j ≡ exAJ_magT b n j [ZMOD N] := by
  unfold exAJ_magT
  refine Int.ModEq.mul_left _ ?_
  rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun m hm ↦ ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine Dvd.dvd.mul_left (Finset.dvd_sum fun k hk ↦ ?_) _
  rw [← mul_sub]
  rw [Finset.mem_Icc] at hm hk
  exact Dvd.dvd.mul_left (Int.modEq_iff_dvd.1 (h m k hk.1 hk.2 hm.2)) _

/-- The numerator of the thermal transform only reads the entries `h_{i,k}` with
`n ≤ k ≤ i + 1 ≤ n + j`, and it is compatible with congruences. (For `N = 0` this is
equality.) -/
theorem exAJ_thermT_modEq (N : ℤ) (a b : ℕ → ℕ → ℤ) (n j : ℕ) (hn : 1 ≤ n)
    (h : ∀ i k, n ≤ k → k ≤ i + 1 → i + 1 ≤ n + j → a i k ≡ b i k [ZMOD N]) :
    exAJ_thermT a n j ≡ exAJ_thermT b n j [ZMOD N] := by
  unfold exAJ_thermT
  refine Int.ModEq.mul_left _ ?_
  rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun m hm ↦ ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine Dvd.dvd.mul_left (Finset.dvd_sum fun k hk ↦ ?_) _
  rw [← mul_sub]
  rw [Finset.mem_Icc] at hm hk
  exact Dvd.dvd.mul_left
    (Int.modEq_iff_dvd.1 (h (m - 1) k hk.1 (by omega) (by omega))) _

/-! ### Theorem field:transform, clauses (a), (b), (c) -/

/-- **The magnetic transform (field:magnetic-transform), tex l.850-853; J77 (b), (c).** For
`n ≥ 1` and every `j ≥ 0` (the paper: `0 ≤ j ≤ 2n`),
`b*_{n,j} = (-1)^{n+1} Σ_{m=n}^{n+j} C_{n+j,m} Σ_{k=n}^{m} binom(k-1, n-1) a_{m,k}`.
It is an identity between integers: "the second transform is division-free". -/
theorem exAJ_magnetic (n : ℕ) (hn : 1 ≤ n) (j : ℕ) :
    exAJ_bstar n j = (-1) ^ (n + 1) * ∑ m ∈ Finset.Icc n (n + j), exAA_CMm (n + j) m *
      ∑ k ∈ Finset.Icc n m, (Nat.choose (k - 1) (n - 1) : ℤ) * exAI_a m k := by
  have hinj : Function.Injective ((↑) : ℤ → ℚ) := Int.cast_injective
  apply hinj
  rw [exAJ_bstar_phi_Icc n hn j]
  push_cast
  rw [mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h := congrArg (fun x : ℕ ↦ (x : ℚ)) (exAA_choose_absorb n k hn)
  simp only [Nat.cast_mul] at h
  rw [exAJ_a_eq]
  linear_combination exAJ_phi m k * h

/-- The magnetic transform in terms of `exAJ_magT`: `b*_{n,j}` is the transform of the integer
array `a_{m,k} = exAI_a m k`. -/
theorem exAJ_bstar_eq_magT (n : ℕ) (hn : 1 ≤ n) (j : ℕ) :
    exAJ_bstar n j = exAJ_magT exAI_a n j :=
  exAJ_magnetic n hn j

/-- **The thermal transform without its denominator.** For `n ≥ 1` and every `j ≥ 0`,
`(n + j) b*_{n,j} = (-1)^{n+1} n Σ_{m=n}^{n+j} binom(2(n+j), n+j-m) Σ_{k=n}^{m} binom(k, n)
h_{m-1,k}`, an identity between integers. -/
theorem exAJ_thermal_int (n : ℕ) (hn : 1 ≤ n) (j : ℕ) :
    ((n + j : ℕ) : ℤ) * exAJ_bstar n j = (-1) ^ (n + 1) * n *
      ∑ m ∈ Finset.Icc n (n + j), (Nat.choose (2 * (n + j)) (n + j - m) : ℤ) *
        ∑ k ∈ Finset.Icc n m, (Nat.choose k n : ℤ) * exAI_h (m - 1) k := by
  have hsum : ((n : ℚ) + j) * ∑ m ∈ Finset.Icc n (n + j), (exAA_CMm (n + j) m : ℚ) *
        ∑ k ∈ Finset.Icc n m, (Nat.choose k n : ℚ) * exAJ_phi m k =
      ∑ m ∈ Finset.Icc n (n + j), (Nat.choose (2 * (n + j)) (n + j - m) : ℚ) *
        ∑ k ∈ Finset.Icc n m, (Nat.choose k n : ℚ) * (exAI_h (m - 1) k : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    have h := congrArg (fun x : ℤ ↦ (x : ℚ)) (exAA_CMm_mul (n + j) m hm.2)
    push_cast at h
    rw [← mul_assoc, h, mul_comm (m : ℚ), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [exAJ_h_eq m k (by omega)]
    ring
  have hinj : Function.Injective ((↑) : ℤ → ℚ) := Int.cast_injective
  apply hinj
  push_cast
  rw [exAJ_bstar_phi_Icc n hn j, ← hsum]
  ring

/-- The thermal transform in terms of `exAJ_thermT`:
`(n + j) 4^j β_{n,j} = (n + j) b*_{n,j}` is the numerator of the thermal transform of the integer
array `h_{i,k} = exAI_h i k`. -/
theorem exAJ_beta_eq_thermT (n : ℕ) (hn : 1 ≤ n) (j : ℕ) :
    ((n + j : ℕ) : ℤ) * (4 ^ j * exAJ_beta n j) = exAJ_thermT exAI_h n j := by
  rw [← exAJ_bstar_eq, exAJ_thermal_int n hn j, exAJ_thermT]

/-- **The thermal transform (field:thermal-transform), tex l.845-849; J77 (a).** For `n ≥ 1`
and every `j ≥ 0` (the paper: `0 ≤ j ≤ 2n`),
`β_{n,j} = (-1)^{n+1} n / (4^j (n + j)) · Σ_{m=n}^{n+j} binom(2(n+j), n+j-m) Σ_{k=n}^{m}
binom(k, n) h_{m-1,k}`. -/
theorem exAJ_thermal (n : ℕ) (hn : 1 ≤ n) (j : ℕ) :
    (exAJ_beta n j : ℚ) = (-1) ^ (n + 1) * n / (4 ^ j * (n + j)) *
      ∑ m ∈ Finset.Icc n (n + j), (Nat.choose (2 * (n + j)) (n + j - m) : ℚ) *
        ∑ k ∈ Finset.Icc n m, (Nat.choose k n : ℚ) * exAI_h (m - 1) k := by
  have h := congrArg (fun x : ℤ ↦ (x : ℚ)) (exAJ_thermal_int n hn j)
  rw [exAJ_bstar_eq] at h
  push_cast at h
  have hnj : ((n : ℚ) + j) ≠ 0 := by positivity
  have h4 : ((4 : ℚ) ^ j) ≠ 0 := by positivity
  field_simp
  linear_combination h

/-! ### Thermal orders (tex l.859, J78) -/

/-- **Only thermal orders up to `3n` enter (magnetic form).** For `n ≥ 1` and `j ≤ 2n`, the
coefficient `b*_{n,j} = 4^j β_{n,j}` is the magnetic transform of ANY integer array that agrees
with `a_{m,k}` at the thermal orders `m ≤ 3n` (and `k ≤ m`). -/
theorem exAJ_orders_magnetic (n : ℕ) (hn : 1 ≤ n) (a : ℕ → ℕ → ℤ)
    (ha : ∀ m k, m ≤ 3 * n → k ≤ m → a m k = exAI_a m k) (j : ℕ) (hj : j ≤ 2 * n) :
    exAJ_bstar n j = exAJ_magT a n j := by
  rw [exAJ_bstar_eq_magT n hn j]
  refine Int.modEq_zero_iff.1 (exAJ_magT_modEq 0 _ _ n j fun m k _ hk hm ↦ ?_)
  rw [ha m k (by omega) hk]

/-- **Only thermal orders up to `3n` enter (thermal form).** For `n ≥ 1` and `j ≤ 2n`, the
integer `(n + j) 4^j β_{n,j}` is the numerator of the thermal transform of ANY integer array
that agrees with `h_{m-1,k}` at the thermal orders `m ≤ 3n`, i.e. with `h_{i,k}` for `i < 3n`
(and `k ≤ i + 1`). -/
theorem exAJ_orders_thermal (n : ℕ) (hn : 1 ≤ n) (h : ℕ → ℕ → ℤ)
    (hh : ∀ i k, i < 3 * n → k ≤ i + 1 → h i k = exAI_h i k) (j : ℕ) (hj : j ≤ 2 * n) :
    ((n + j : ℕ) : ℤ) * (4 ^ j * exAJ_beta n j) = exAJ_thermT h n j := by
  rw [exAJ_beta_eq_thermT n hn j]
  refine Int.modEq_zero_iff.1 (exAJ_thermT_modEq 0 _ _ n j hn fun i k _ hk hi ↦ ?_)
  rw [hh i k (by omega) hk]

/-- **The `n`th moment polynomial from the thermal orders `m ≤ 3n`** (tex l.859): for `n ≥ 1`
and any integer array `a` that agrees with `a_{m,k}` for `k ≤ m ≤ 3n`,
`B_n(y) = Σ_{j=0}^{2n} (T_j / 4^j) (1 - y)^j`, where `T_j` is the magnetic transform of `a` and
the division by `4^j` is exact. -/
theorem exAJ_B_of_magT (n : ℕ) (hn : 1 ≤ n) (a : ℕ → ℕ → ℤ)
    (ha : ∀ m k, m ≤ 3 * n → k ≤ m → a m k = exAI_a m k) :
    exAE_B n = ∑ j ∈ Finset.range (2 * n + 1), C (exAJ_magT a n j / 4 ^ j) * (1 - X) ^ j := by
  conv_lhs => rw [exAJ_B_expansion n hn]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [← exAJ_orders_magnetic n hn a ha j (by omega), exAJ_bstar_eq,
    Int.mul_ediv_cancel_left _ (pow_ne_zero j (by norm_num))]

/-- **The `n`th moment polynomial from the thermal orders `m ≤ 3n`, thermal form** (tex l.859):
for `n ≥ 1` and any integer array `h` that agrees with `h_{m-1,k}` for `k ≤ m ≤ 3n`,
`B_n(y) = Σ_{j=0}^{2n} (T_j / (4^j (n + j))) (1 - y)^j` in `ℚ[y]`, where `T_j` is the numerator
of the thermal transform of `h`. -/
theorem exAJ_B_of_thermT (n : ℕ) (hn : 1 ≤ n) (h : ℕ → ℕ → ℤ)
    (hh : ∀ i k, i < 3 * n → k ≤ i + 1 → h i k = exAI_h i k) :
    (exAE_B n).map (Int.castRingHom ℚ) = ∑ j ∈ Finset.range (2 * n + 1),
      C ((exAJ_thermT h n j : ℚ) / (4 ^ j * (n + j))) * (1 - X) ^ j := by
  conv_lhs => rw [exAJ_B_expansion n hn]
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_X, Polynomial.map_C, eq_intCast]
  congr 2
  have h1 := congrArg (fun x : ℤ ↦ (x : ℚ)) (exAJ_orders_thermal n hn h hh j (by omega))
  push_cast at h1
  have hnj : ((n : ℚ) + j) ≠ 0 := by positivity
  have h4 : ((4 : ℚ) ^ j) ≠ 0 := by positivity
  field_simp
  linear_combination h1

end

end Ising3D
