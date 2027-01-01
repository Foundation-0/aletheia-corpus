import Ising.Shared.Foundations.Prelude

/-!
# Stage ExAA: the Catalan series `ζ = ξ (1 + ζ)²` and its coefficient identities

Generic formal algebra for `cubic_ising_onsager.tex` (inventory entries J69, J71, J79, J113,
generic parts): tex 807 ("Put `ξ = ζ/(1+ζ)²`, so that `x = 4ξ`, `q = 1 - 4ξ`. Its formal inverse at
zero, `ζ = ξ(1+ζ)²`, has integer Catalan coefficients"), tex 814-817 (field:D-transform),
tex 862-867 ("Lagrange inversion gives `[d^M] v(d)^m = (m/M) binom(2M, M-m) = C_{M,m}`"), and the
pure identity `ζ/(1-ζ) = ½((1-4ξ)^{-1/2} - 1)` of tex 3985.

## Definitions

* `exAA_cat : ℤ⟦X⟧`, the series `ζ(ξ) = Σ_{n ≥ 1} Cat_n ξ^n` (`Cat_n` the Catalan numbers);
* `exAA_catInv : ℤ⟦X⟧`, the inverse `1/(1 - ζ)`;
* `exAA_CMm M m : ℤ`, the kernel `C_{M,m} = binom(2M-1, M-m) - binom(2M-1, M-m-1)` of
  (field:binomial-kernel), with binomial coefficients outside their natural range equal to zero
  (in particular `C_{M,m} = 0` for `M < m`);
* `exAA_catR R`, `exAA_catInvR R`: the images of `ζ` and `1/(1-ζ)` over a commutative ring `R`.

## Results

* `exAA_cat_eq`: `ζ = ξ (1 + ζ)²`; `exAA_cat_sq`: `(1 - ζ)² = (1 - 4ξ)(1 + ζ)²`;
* `exAA_coeff_cat_pow_mul`: `[ξ^n] (1+ζ) ζ^m / (1-ζ) = binom(2n, n+m)` for all `m, n ≥ 0`;
* `exAA_coeff_cat_div`: `[ξ^n] ζ/(1-ζ) = ½ binom(2n, n)` for `n ≥ 1`;
* `exAA_cat_div_sqrt`, `exAA_cat_div_sqrt_unique`: `1 + 2ζ/(1-ζ)` is the inverse square root of
  `1 - 4ξ` with constant coefficient `1`, i.e. `ζ/(1-ζ) = ½((1-4ξ)^{-1/2} - 1)` in `ℤ⟦ξ⟧`;
* `exAA_coeff_cat_pow`: `[ξ^M] ζ^m = C_{M,m}` for all `M, m ≥ 0` (Lagrange inversion);
* `exAA_CMm_mul`, `exAA_CMm_rat`: `C_{M,m} = (m/M) binom(2M, M-m)` for `M ≥ m ≥ 1`.

The proofs avoid Lagrange inversion: the functional equation gives three-term recursions in `m`
that match Pascal's rule applied twice.
-/

set_option autoImplicit false

namespace Ising3D

open PowerSeries

/-- The Catalan series `ζ(ξ) = Σ_{n ≥ 1} Cat_n ξ^n ∈ ℤ⟦ξ⟧`, the formal inverse at zero of
`ξ = ζ/(1+ζ)²` (tex 807). -/
noncomputable def exAA_cat : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else (catalan n : ℤ)

/-- The coefficients of `ζ`: `[ξ^0] ζ = 0` and `[ξ^n] ζ = Cat_n` for `n ≥ 1`. -/
theorem exAA_cat_coeff (n : ℕ) :
    coeff n exAA_cat = if n = 0 then 0 else (catalan n : ℤ) := by
  simp [exAA_cat, coeff_mk]

/-- `ζ` has constant coefficient `0`. -/
theorem exAA_cat_constantCoeff : constantCoeff exAA_cat = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, exAA_cat_coeff]
  simp

/-- `1 + ζ` is the Catalan generating function. -/
theorem exAA_one_add_cat : 1 + exAA_cat = catalanSeries.map (Nat.castRingHom ℤ) := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [exAA_cat_constantCoeff]
  · simp [exAA_cat_coeff, hn.ne', coeff_one]

/-- **The functional equation** `ζ = ξ (1 + ζ)²` (tex 807): `ζ` is the formal inverse at zero of
`ξ = ζ/(1+ζ)²`, with integer (Catalan) coefficients. -/
theorem exAA_cat_eq : exAA_cat = X * (1 + exAA_cat) ^ 2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℤ)) catalanSeries_sq_mul_X_add_one
  rw [map_add, map_mul, map_pow, map_one, PowerSeries.map_X, ← exAA_one_add_cat] at h
  linear_combination -h

/-- `(1 - ζ)² = (1 - 4ξ)(1 + ζ)²`, that is `q = 1 - 4ξ = ((1-ζ)/(1+ζ))²` (tex 807). -/
theorem exAA_cat_sq : (1 - exAA_cat) ^ 2 = (1 - 4 * X) * (1 + exAA_cat) ^ 2 := by
  linear_combination (-4 : PowerSeries ℤ) * exAA_cat_eq

/-- The inverse `1/(1 - ζ) ∈ ℤ⟦ξ⟧` (the constant coefficient of `1 - ζ` is `1`). -/
noncomputable def exAA_catInv : PowerSeries ℤ := invOfUnit (1 - exAA_cat) 1

/-- `(1 - ζ) · (1/(1-ζ)) = 1`. -/
theorem exAA_catInv_mul : (1 - exAA_cat) * exAA_catInv = 1 :=
  mul_invOfUnit _ _ (by simp [exAA_cat_constantCoeff])

/-- `1/(1-ζ)` has constant coefficient `1`. -/
theorem exAA_catInv_constantCoeff : constantCoeff exAA_catInv = 1 := by
  have h := congrArg constantCoeff exAA_catInv_mul
  simpa [exAA_cat_constantCoeff] using h

/-- The constant coefficient of `ζ^m` is `1` for `m = 0` and `0` otherwise. -/
theorem exAA_coeff_zero_cat_pow (m : ℕ) :
    coeff 0 (exAA_cat ^ m) = if m = 0 then 1 else 0 := by
  rw [coeff_zero_eq_constantCoeff_apply, map_pow, exAA_cat_constantCoeff]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · simp [hm.ne']

/-- `[X^n] (2 φ) = 2 [X^n] φ`. -/
theorem exAA_coeff_two_mul {R : Type*} [CommRing R] (n : ℕ) (φ : PowerSeries R) :
    coeff n (2 * φ) = 2 * coeff n φ := by
  have h : (2 : PowerSeries R) = C (2 : R) := (map_ofNat C 2).symm
  rw [h, coeff_C_mul]

/-- Pascal's rule applied twice:
`binom(a+2, k+2) = binom(a, k) + 2 binom(a, k+1) + binom(a, k+2)`. -/
theorem exAA_choose_add_two (a k : ℕ) :
    Nat.choose (a + 2) (k + 2) = Nat.choose a k + 2 * Nat.choose a (k + 1) +
      Nat.choose a (k + 2) := by
  rw [Nat.choose_succ_succ' (a + 1) (k + 1), Nat.choose_succ_succ' a k,
    Nat.choose_succ_succ' a (k + 1)]
  ring

/-- **Coefficient extraction** (the kernel of the transform (field:D-transform), tex 814-817):
`[ξ^n] (1+ζ) ζ^m / (1-ζ) = binom(2n, n+m)` for all `m, n ≥ 0`. -/
theorem exAA_coeff_cat_pow_mul (m n : ℕ) :
    coeff n ((1 + exAA_cat) * exAA_cat ^ m * exAA_catInv) = (Nat.choose (2 * n) (n + m) : ℤ) := by
  have hrec : ∀ m : ℕ, (1 + exAA_cat) * exAA_cat ^ (m + 1) * exAA_catInv =
      X * ((1 + exAA_cat) * exAA_cat ^ m * exAA_catInv +
        2 * ((1 + exAA_cat) * exAA_cat ^ (m + 1) * exAA_catInv) +
        (1 + exAA_cat) * exAA_cat ^ (m + 2) * exAA_catInv) := by
    intro m
    linear_combination ((1 + exAA_cat) * exAA_cat ^ m * exAA_catInv) * exAA_cat_eq
  have hzero : (1 + exAA_cat) * exAA_cat ^ 0 * exAA_catInv =
      1 + X * (2 * ((1 + exAA_cat) * exAA_cat ^ 0 * exAA_catInv +
        (1 + exAA_cat) * exAA_cat ^ 1 * exAA_catInv)) := by
    linear_combination exAA_catInv_mul + 2 * exAA_catInv * exAA_cat_eq
  induction n generalizing m with
  | zero =>
    have h0 : coeff 0 ((1 + exAA_cat) * exAA_cat ^ m * exAA_catInv) =
        (1 + 0) * (0 : ℤ) ^ m * 1 := by
      rw [coeff_zero_eq_constantCoeff_apply]
      simp only [map_mul, map_add, map_one, map_pow, exAA_cat_constantCoeff,
        exAA_catInv_constantCoeff]
    rw [h0]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · simp [hm.ne', Nat.choose_eq_zero_of_lt hm]
  | succ n ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h1 : Nat.choose (2 * (n + 1)) (n + 1 + 0) =
          2 * (Nat.choose (2 * n) (n + 0) + Nat.choose (2 * n) (n + 1)) := by
        have e : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
        rw [e, add_zero, add_zero, Nat.choose_succ_succ' (2 * n + 1) n, ← Nat.choose_symm_half n,
          Nat.choose_succ_succ' (2 * n) n]
        ring
      have hc1 : coeff (n + 1) (1 : PowerSeries ℤ) = 0 := by
        rw [coeff_one]
        simp
      rw [hzero, map_add, coeff_succ_X_mul, hc1, zero_add, exAA_coeff_two_mul, map_add, ih 0,
        ih 1, h1]
      push_cast
      ring
    · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [hrec m, coeff_succ_X_mul, map_add, map_add, ih m, ih (m + 2), exAA_coeff_two_mul,
        ih (m + 1)]
      have e1 : 2 * (n + 1) = 2 * n + 2 := by ring
      have e2 : n + 1 + (m + 1) = n + m + 2 := by ring
      have e3 : n + (m + 1) = n + m + 1 := by ring
      have e4 : n + (m + 2) = n + m + 2 := by ring
      rw [e1, e2, e3, e4, exAA_choose_add_two]
      push_cast
      ring

/-- `2 ζ/(1-ζ) = (1+ζ)/(1-ζ) - 1`. -/
theorem exAA_two_mul_cat_div :
    2 * (exAA_cat * exAA_catInv) = (1 + exAA_cat) * exAA_cat ^ 0 * exAA_catInv - 1 := by
  linear_combination -exAA_catInv_mul

/-- **The half central binomial coefficients:** `[ξ^n] ζ/(1-ζ) = ½ binom(2n, n)` for `n ≥ 1`
(the constant term of (ons:moment-poly); `binom(2n, n)` is even for `n ≥ 1`). -/
theorem exAA_coeff_cat_div (n : ℕ) (hn : 1 ≤ n) :
    coeff n (exAA_cat * exAA_catInv) = ((n.centralBinom / 2 : ℕ) : ℤ) := by
  have h := congrArg (coeff n) exAA_two_mul_cat_div
  have hc1 : coeff n (1 : PowerSeries ℤ) = 0 := by
    rw [coeff_one]
    simp only [show n ≠ 0 by omega, ↓reduceIte]
  rw [exAA_coeff_two_mul, map_sub, exAA_coeff_cat_pow_mul, hc1, add_zero, sub_zero,
    ← Nat.centralBinom_eq_two_mul_choose] at h
  obtain ⟨c, hc⟩ := Nat.two_dvd_centralBinom_of_one_le hn
  rw [hc, Nat.mul_div_cancel_left c (by norm_num)]
  rw [hc] at h
  push_cast at h
  linarith

/-- **The pure identity of tex 3985:** `ζ/(1-ζ) = ½((1-4ξ)^{-1/2} - 1)`, in the division-free
form `(1 + 2ζ/(1-ζ))² (1 - 4ξ) = 1`: the series `1 + 2ζ/(1-ζ)` is an inverse square root of
`1 - 4ξ` in `ℤ⟦ξ⟧` (see `exAA_cat_div_sqrt_unique` for uniqueness). -/
theorem exAA_cat_div_sqrt : (1 + 2 * (exAA_cat * exAA_catInv)) ^ 2 * (1 - 4 * X) = 1 := by
  have h1 : 1 + 2 * (exAA_cat * exAA_catInv) = (1 + exAA_cat) * exAA_catInv := by
    linear_combination -exAA_catInv_mul
  rw [h1]
  calc ((1 + exAA_cat) * exAA_catInv) ^ 2 * (1 - 4 * X)
      = exAA_catInv ^ 2 * ((1 - 4 * X) * (1 + exAA_cat) ^ 2) := by ring
    _ = ((1 - exAA_cat) * exAA_catInv) ^ 2 := by rw [← exAA_cat_sq]; ring
    _ = 1 := by rw [exAA_catInv_mul, one_pow]

/-- Uniqueness of the inverse square root: a series `S ∈ ℤ⟦ξ⟧` with constant coefficient `1` and
`S² (1 - 4ξ) = 1` equals `1 + 2ζ/(1-ζ)`. So `1 + 2ζ/(1-ζ) = (1-4ξ)^{-1/2}`. -/
theorem exAA_cat_div_sqrt_unique (S : PowerSeries ℤ) (h0 : constantCoeff S = 1)
    (h : S ^ 2 * (1 - 4 * X) = 1) : S = 1 + 2 * (exAA_cat * exAA_catInv) := by
  set T : PowerSeries ℤ := 1 + 2 * (exAA_cat * exAA_catInv) with hT
  have hTc : constantCoeff T = 1 := by
    rw [hT]
    simp [exAA_cat_constantCoeff]
  have hne : (1 - 4 * X : PowerSeries ℤ) ≠ 0 := by
    intro h4
    have := congrArg constantCoeff h4
    simp at this
  have hsq : S ^ 2 = T ^ 2 := by
    have h5 : (S ^ 2 - T ^ 2) * (1 - 4 * X) = 0 := by
      rw [sub_mul, h, exAA_cat_div_sqrt, sub_self]
    rcases mul_eq_zero.1 h5 with h6 | h6
    · exact sub_eq_zero.1 h6
    · exact absurd h6 hne
  have hprod : (S - T) * (S + T) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.1 hprod with h7 | h7
  · exact sub_eq_zero.1 h7
  · exfalso
    have := congrArg constantCoeff h7
    rw [map_add, h0, hTc, map_zero] at this
    norm_num at this

/-- The three-term recursion `ζ^{m+1} = ξ (ζ^m + 2 ζ^{m+1} + ζ^{m+2})`. -/
theorem exAA_cat_pow_succ (m : ℕ) :
    exAA_cat ^ (m + 1) = X * (exAA_cat ^ m + 2 * exAA_cat ^ (m + 1) + exAA_cat ^ (m + 2)) := by
  linear_combination exAA_cat ^ m * exAA_cat_eq

/-- Subtraction-free form of the Lagrange coefficients:
`[ξ^{N+1}] ζ^m = binom(2N+1, N+m) - binom(2N+1, N+m+1)` for all `N, m ≥ 0`. -/
theorem exAA_coeff_cat_pow_succ (N m : ℕ) :
    coeff (N + 1) (exAA_cat ^ m) =
      (Nat.choose (2 * N + 1) (N + m) : ℤ) - Nat.choose (2 * N + 1) (N + m + 1) := by
  induction N generalizing m with
  | zero =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [coeff_one]
    · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [exAA_cat_pow_succ, coeff_succ_X_mul, map_add, map_add, exAA_coeff_two_mul,
        exAA_coeff_zero_cat_pow, exAA_coeff_zero_cat_pow, exAA_coeff_zero_cat_pow]
      rcases Nat.eq_zero_or_pos m with rfl | hm'
      · simp
      · have e1 : Nat.choose (2 * 0 + 1) (0 + (m + 1)) = 0 :=
          Nat.choose_eq_zero_of_lt (by omega)
        have e2 : Nat.choose (2 * 0 + 1) (0 + (m + 1) + 1) = 0 :=
          Nat.choose_eq_zero_of_lt (by omega)
        rw [e1, e2]
        simp [hm'.ne']
  | succ N ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hc1 : coeff (N + 1 + 1) (1 : PowerSeries ℤ) = 0 := by
        rw [coeff_one]
        simp
      rw [pow_zero, hc1, add_zero, Nat.choose_symm_half (N + 1)]
      simp
    · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [exAA_cat_pow_succ, coeff_succ_X_mul, map_add, map_add, exAA_coeff_two_mul, ih m,
        ih (m + 1), ih (m + 2)]
      have e1 : 2 * (N + 1) + 1 = 2 * N + 1 + 2 := by ring
      have e2 : N + 1 + (m + 1) = N + m + 2 := by ring
      have e3 : N + m + 2 + 1 = N + m + 1 + 2 := by ring
      rw [e1, e2, e3, exAA_choose_add_two, exAA_choose_add_two]
      have e4 : N + (m + 1) = N + m + 1 := by ring
      have e5 : N + (m + 2) = N + m + 1 + 1 := by ring
      have e6 : N + m + 1 + 1 + 1 = N + m + 1 + 2 := by ring
      rw [e4, e5, e6]
      push_cast
      ring

/-- The binomial kernel `C_{M,m} = binom(2M-1, M-m) - binom(2M-1, M-m-1)` of
(field:binomial-kernel), tex 837-841, defined in the paper for `M ≥ m ≥ 1`. "Binomial coefficients
outside their natural range are zero": the second binomial is dropped when `M - m - 1 < 0`, and
`C_{M,m} = 0` when `M < m` (so that `C_{M,m} = [d^M] v(d)^m` for all `M, m ≥ 0`, see
`exAA_coeff_cat_pow`). -/
def exAA_CMm (M m : ℕ) : ℤ :=
  if M < m then 0
  else (Nat.choose (2 * M - 1) (M - m) : ℤ) -
    if m < M then (Nat.choose (2 * M - 1) (M - m - 1) : ℤ) else 0

/-- For `m ≤ M` the kernel is the paper's difference of binomial coefficients; it is a difference
of two affine pullbacks `(M, m) ↦ (2M-1, M-m)`, `(2M-1, M-m-1)` of the binomial array
(tex 867). -/
theorem exAA_CMm_of_le (M m : ℕ) (h : m ≤ M) :
    exAA_CMm M m = (Nat.choose (2 * M - 1) (M - m) : ℤ) -
      if m < M then (Nat.choose (2 * M - 1) (M - m - 1) : ℤ) else 0 := by
  unfold exAA_CMm
  simp only [show ¬ M < m by omega, ↓reduceIte]

/-- `C_{M,m} = 0` for `M < m`. -/
theorem exAA_CMm_of_lt (M m : ℕ) (h : M < m) : exAA_CMm M m = 0 := by
  unfold exAA_CMm
  simp only [h, ↓reduceIte]

/-- **Lagrange inversion for the Catalan series** (tex 867): `[ξ^M] ζ^m = C_{M,m}` for all
`M, m ≥ 0` (for `M ≥ m ≥ 1` this is the paper's `[d^M] v(d)^m = C_{M,m}` with `v = d (1+v)²`;
for `M < m` both sides vanish). -/
theorem exAA_coeff_cat_pow (M m : ℕ) : coeff M (exAA_cat ^ m) = exAA_CMm M m := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rw [exAA_coeff_zero_cat_pow]
    unfold exAA_CMm
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · simp [hm, hm.ne']
  · obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
    rw [exAA_coeff_cat_pow_succ]
    by_cases h1 : N + 1 < m
    · have z1 : Nat.choose (2 * N + 1) (N + m) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have z2 : Nat.choose (2 * N + 1) (N + m + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [exAA_CMm_of_lt _ _ h1, z1, z2]
      simp
    · rw [exAA_CMm_of_le _ _ (by omega)]
      have e0 : 2 * (N + 1) - 1 = 2 * N + 1 := by omega
      have s1 : Nat.choose (2 * N + 1) (N + 1 - m) = Nat.choose (2 * N + 1) (N + m) :=
        Nat.choose_symm_of_eq_add (by omega)
      rw [e0, s1]
      by_cases h2 : m < N + 1
      · have s2 : Nat.choose (2 * N + 1) (N + 1 - m - 1) = Nat.choose (2 * N + 1) (N + m + 1) :=
          Nat.choose_symm_of_eq_add (by omega)
        simp only [h2, ↓reduceIte, s2]
      · have z2 : Nat.choose (2 * N + 1) (N + m + 1) = 0 :=
          Nat.choose_eq_zero_of_lt (by omega)
        simp only [h2, ↓reduceIte, z2, Nat.cast_zero]

/-- **The Lagrange form of the kernel, division-free:** `M · C_{M,m} = m · binom(2M, M-m)` for
`m ≤ M`. -/
theorem exAA_CMm_mul (M m : ℕ) (h : m ≤ M) :
    (M : ℤ) * exAA_CMm M m = (m : ℤ) * (Nat.choose (2 * M) (M - m) : ℤ) := by
  rw [exAA_CMm_of_le M m h]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · obtain rfl : m = 0 := by omega
    simp
  · obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
    have e0 : 2 * (N + 1) - 1 = 2 * N + 1 := by omega
    rw [e0]
    by_cases h2 : m < N + 1
    · simp only [h2, ↓reduceIte]
      obtain ⟨i, hi⟩ : ∃ i, N + 1 - m = i + 1 := ⟨N - m, by omega⟩
      have hi2 : N + 1 - m - 1 = i := by omega
      rw [hi2, hi]
      have e1 : 2 * (N + 1) = 2 * N + 1 + 1 := by ring
      rw [e1, Nat.choose_succ_succ' (2 * N + 1) i]
      have key := Nat.add_one_mul_choose_eq (2 * N + 1) i
      rw [Nat.choose_succ_succ' (2 * N + 1) i] at key
      have keyZ : ((2 * N + 1 + 1 : ℕ) : ℤ) * (Nat.choose (2 * N + 1) i : ℤ) =
          ((Nat.choose (2 * N + 1) i : ℤ) + (Nat.choose (2 * N + 1) (i + 1) : ℤ)) * (i + 1) := by
        exact_mod_cast key
      have hm : (m : ℤ) = N + 1 - (i + 1) := by omega
      rw [hm]
      push_cast at keyZ ⊢
      linear_combination (-1 : ℤ) * keyZ
    · obtain rfl : m = N + 1 := by omega
      simp

/-- **The Lagrange form of the kernel** (tex 867):
`C_{M,m} = (m/M) binom(2M, M-m)` for `M ≥ m ≥ 1`. -/
theorem exAA_CMm_rat (M m : ℕ) (hm : 1 ≤ m) (hM : m ≤ M) :
    (exAA_CMm M m : ℚ) = (m : ℚ) / M * (Nat.choose (2 * M) (M - m) : ℚ) := by
  have h := exAA_CMm_mul M m hM
  have hq : (M : ℚ) * (exAA_CMm M m : ℚ) = (m : ℚ) * (Nat.choose (2 * M) (M - m) : ℚ) := by
    exact_mod_cast h
  have hM0 : (M : ℚ) ≠ 0 := by
    have : 0 < M := by omega
    positivity
  field_simp
  linarith

/-- The Catalan series `ζ` over a commutative ring `R` (image of `exAA_cat`). -/
noncomputable def exAA_catR (R : Type*) [CommRing R] : PowerSeries R :=
  exAA_cat.map (Int.castRingHom R)

/-- The inverse `1/(1 - ζ)` over a commutative ring `R` (image of `exAA_catInv`). -/
noncomputable def exAA_catInvR (R : Type*) [CommRing R] : PowerSeries R :=
  exAA_catInv.map (Int.castRingHom R)

/-- Over `ℤ` the general-ring series is `exAA_cat`. -/
theorem exAA_catR_int : exAA_catR ℤ = exAA_cat := by
  ext n
  simp [exAA_catR]

/-- Over `ℤ` the general-ring inverse is `exAA_catInv`. -/
theorem exAA_catInvR_int : exAA_catInvR ℤ = exAA_catInv := by
  ext n
  simp [exAA_catInvR]

/-- The series `ζ` and `1/(1-ζ)` are natural in the ring. -/
theorem exAA_catR_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (exAA_catR R).map f = exAA_catR S ∧ (exAA_catInvR R).map f = exAA_catInvR S := by
  constructor <;> ext n <;> simp [exAA_catR, exAA_catInvR]

/-- `ζ` has constant coefficient `0` over any ring. -/
theorem exAA_catR_constantCoeff (R : Type*) [CommRing R] : constantCoeff (exAA_catR R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, exAA_catR, coeff_map,
    coeff_zero_eq_constantCoeff_apply, exAA_cat_constantCoeff, map_zero]

/-- The functional equation `ζ = ξ (1 + ζ)²` over any commutative ring. -/
theorem exAA_catR_eq (R : Type*) [CommRing R] :
    exAA_catR R = X * (1 + exAA_catR R) ^ 2 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) exAA_cat_eq
  rw [map_mul, map_pow, map_add, map_one, PowerSeries.map_X] at h
  exact h

/-- `(1 - ζ)² = (1 - 4ξ)(1 + ζ)²` over any commutative ring. -/
theorem exAA_catR_sq (R : Type*) [CommRing R] :
    (1 - exAA_catR R) ^ 2 = (1 - 4 * X) * (1 + exAA_catR R) ^ 2 := by
  linear_combination (-4 : PowerSeries R) * exAA_catR_eq R

/-- `(1 - ζ) · (1/(1-ζ)) = 1` over any commutative ring. -/
theorem exAA_catInvR_mul (R : Type*) [CommRing R] :
    (1 - exAA_catR R) * exAA_catInvR R = 1 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) exAA_catInv_mul
  rw [map_mul, map_sub, map_one] at h
  exact h

/-- `[ξ^n] (1+ζ) ζ^m / (1-ζ) = binom(2n, n+m)` over any commutative ring. -/
theorem exAA_catR_coeff_pow_mul (R : Type*) [CommRing R] (m n : ℕ) :
    coeff n ((1 + exAA_catR R) * exAA_catR R ^ m * exAA_catInvR R) =
      (Nat.choose (2 * n) (n + m) : R) := by
  have h : coeff n (PowerSeries.map (Int.castRingHom R)
      ((1 + exAA_cat) * exAA_cat ^ m * exAA_catInv)) =
      Int.castRingHom R (Nat.choose (2 * n) (n + m) : ℤ) := by
    rw [coeff_map, exAA_coeff_cat_pow_mul]
  simp only [map_mul, map_add, map_one, map_pow, eq_intCast, Int.cast_natCast] at h
  exact h

/-- `[ξ^n] ζ/(1-ζ) = ½ binom(2n, n)` for `n ≥ 1`, over any commutative ring. -/
theorem exAA_catR_coeff_div (R : Type*) [CommRing R] (n : ℕ) (hn : 1 ≤ n) :
    coeff n (exAA_catR R * exAA_catInvR R) = ((n.centralBinom / 2 : ℕ) : R) := by
  have h : coeff n (PowerSeries.map (Int.castRingHom R) (exAA_cat * exAA_catInv)) =
      Int.castRingHom R ((n.centralBinom / 2 : ℕ) : ℤ) := by
    rw [coeff_map, exAA_coeff_cat_div n hn]
  simp only [map_mul, eq_intCast, Int.cast_natCast] at h
  exact h

/-- `[ξ^M] ζ^m = C_{M,m}` over any commutative ring. -/
theorem exAA_catR_coeff_pow (R : Type*) [CommRing R] (M m : ℕ) :
    coeff M (exAA_catR R ^ m) = (exAA_CMm M m : R) := by
  have h : coeff M (PowerSeries.map (Int.castRingHom R) (exAA_cat ^ m)) =
      Int.castRingHom R (exAA_CMm M m) := by
    rw [coeff_map, exAA_coeff_cat_pow]
  simp only [map_pow, eq_intCast] at h
  exact h

end Ising3D
