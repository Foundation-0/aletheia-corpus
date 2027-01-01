import Ising.PaperII.Moments.Recovery.Main
import Ising.PaperII.ClosedForms.Moments.Definitions

set_option autoImplicit false

/-!
# Paper II, stage P2L: balanced packing (Appendix B.4, Theorem `thm:pack`)

Source: `appendices/B-integer-reconstruction.tex`, §"Kronecker substitution and the balance
function" (l.318-406), of the paper in `IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`.

With `M = 2^{9N}` and `R_n = 2^{9n}` the integer `W_n = B_n(M) = Σ_j a_{n,j} M^j` determines every
coefficient `a_{n,k}` of `B_n`, `1 ≤ n ≤ N`, `0 ≤ k ≤ 2n`.

## General packing (any integer array, any modulus)

The mechanism is stated for an array `a : ℕ → ℤ` on `0 ≤ j ≤ D` with `|a_j| < H`, a base `M` with
`2H ≤ M` and a modulus `R ∣ M` with `2H ≤ R`; the paper's case is `H = 2^{8n}`, `M = 2^{9N}`,
`R = 2^{9n}`, `D = 2n`.

* `p2L_rem R r = r - R ⌊r/R⌋` (eq:packingnotation); `bal_R` is the library's `exAA_bal R`;
* `p2L_round W M k = ⌊(2W + M^k)/(2 M^k)⌋`;
* `p2L_upper`, `p2L_lower`: the integer part `U_k` and the fractional part `δ_k` of `W/M^k`;
* `p2L_pack_split`, `p2L_pack_lower_bound`, `p2L_pack_round`, `p2L_pack_upper_sub`: the steps of
  the proof of `thm:pack`; `p2L_pack_general`: the recovery.

## The Ising array

* `p2L_W n N = B_n(2^{9N})` (eq:Wexact), `p2L_W_eq_sum`;
* `p2L_b n k = rem_{R_n}(a_{n,k})`, with the bridge `p2L_b_eq_val` to the library's residue
  `exAF_b n k`;
* `p2L_pack` (`thm:pack`, eq:packfull), `p2L_pack_residue`, `p2L_pack_indep` (the inner remainder
  does not depend on `N ≥ n`), `p2L_pack_steps` (the displays of the proof for the Ising array).
-/

open Polynomial

namespace Ising3D

/-! ### Remainder, rounding -/

/-- `rem_R(r) = r - R ⌊r/R⌋` of (eq:packingnotation); the floor is taken in `ℚ`. -/
def p2L_rem (R r : ℤ) : ℤ := r - R * ⌊(r : ℚ) / R⌋

/-- The rounded quotient `⌊(2W + M^k)/(2 M^k)⌋` of (eq:packfull) and (eq:main-b); the floor is
taken in `ℚ`. It is applied to a rational number `W`, which in the paper is an integer. -/
def p2L_round (W : ℚ) (M : ℤ) (k : ℕ) : ℤ := ⌊(2 * W + (M : ℚ) ^ k) / (2 * (M : ℚ) ^ k)⌋

/-- For `R > 0`, `rem_R(r)` is the remainder `r % R` of the division with remainder. -/
theorem p2L_rem_eq_emod (R r : ℤ) (hR : 0 < R) : p2L_rem R r = r % R := by
  obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hR.le
  have h := Rat.floor_intCast_div_natCast r d
  rw [p2L_rem, Int.cast_natCast, h, Int.emod_def]

/-- "For `r ∈ ℤ` and an integer `R > 0`, `rem_R(r)` is the least nonnegative residue of `r` modulo
`R`": it is congruent to `r`, and `0 ≤ rem_R(r) < R`. -/
theorem p2L_rem_spec (R r : ℤ) (hR : 0 < R) :
    p2L_rem R r ≡ r [ZMOD R] ∧ 0 ≤ p2L_rem R r ∧ p2L_rem R r < R := by
  rw [p2L_rem_eq_emod R r hR]
  exact ⟨Int.mod_modEq r R, Int.emod_nonneg r hR.ne', Int.emod_lt_of_pos r hR⟩

/-- For `R > 0` the remainder depends only on the class modulo `R`. -/
theorem p2L_rem_congr (R r s : ℤ) (hR : 0 < R) (h : r ≡ s [ZMOD R]) :
    p2L_rem R r = p2L_rem R s := by
  rw [p2L_rem_eq_emod R r hR, p2L_rem_eq_emod R s hR]
  exact h

/-- For `R > 0` the balanced residue may be computed from the least nonnegative residue. -/
theorem p2L_bal_rem (R r : ℤ) (hR : 0 < R) : exAA_bal R (p2L_rem R r) = exAA_bal R r :=
  exAA_bal_congr R _ _ hR (p2L_rem_spec R r hR).1

/-- For an integer `W` and `M > 0` the rounded quotient is the integer division
`(2W + M^k) / (2 M^k)`. -/
theorem p2L_round_eq_ediv (W M : ℤ) (hM : 0 < M) (k : ℕ) :
    p2L_round W M k = (2 * W + M ^ k) / (2 * M ^ k) := by
  obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hM.le
  have h := Rat.floor_intCast_div_natCast (2 * W + (d : ℤ) ^ k) (2 * d ^ k)
  push_cast at h
  rw [p2L_round, Int.cast_natCast, h]

/-! ### Packing of an arbitrary integer array -/

/-- `U_k = Σ_{j=k}^{D} a_j M^{j-k}`, the integer part of `W/M^k` in the proof of `thm:pack`. -/
def p2L_upper (a : ℕ → ℤ) (M : ℤ) (D k : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc k D, a j * M ^ (j - k)

/-- `δ_k = Σ_{j=0}^{k-1} a_j M^{j-k}`, the remaining part of `W/M^k` in the proof of
`thm:pack`. -/
def p2L_lower (a : ℕ → ℤ) (M : ℤ) (k : ℕ) : ℚ :=
  ∑ j ∈ Finset.range k, (a j : ℚ) * (M : ℚ) ^ ((j : ℤ) - k)

/-- **`W/M^k = U_k + δ_k`** (first display of the proof of `thm:pack`), `W = Σ_{j ≤ D} a_j M^j`,
for every integer array, `M ≠ 0` and `k ≤ D`. -/
theorem p2L_pack_split (a : ℕ → ℤ) (M : ℤ) (hM : M ≠ 0) (D k : ℕ) (hk : k ≤ D) :
    ((∑ j ∈ Finset.range (D + 1), a j * M ^ j : ℤ) : ℚ) / (M : ℚ) ^ k =
      (p2L_upper a M D k : ℚ) + p2L_lower a M k := by
  have hMq : (M : ℚ) ≠ 0 := Int.cast_ne_zero.2 hM
  have hMk : (M : ℚ) ^ k ≠ 0 := pow_ne_zero k hMq
  have hsplit := Finset.sum_range_add_sum_Ico (fun j ↦ (a j : ℚ) * (M : ℚ) ^ j)
    (show k ≤ D + 1 by omega)
  have hIcc : Finset.Ico k (D + 1) = Finset.Icc k D := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [div_eq_iff hMk, p2L_upper, p2L_lower]
  push_cast
  rw [← hsplit, hIcc, add_mul, Finset.sum_mul, Finset.sum_mul, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hj.1]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, ← zpow_natCast (M : ℚ) k, ← zpow_add₀ hMq, sub_add_cancel, zpow_natCast]

/-- **The bound for `δ_k`** (second display of the proof of `thm:pack`): if `|a_j| < H` for
`j < k` and `2H ≤ M`, then
`|δ_k| ≤ (H - 1) Σ_{ℓ=1}^{k} M^{-ℓ} ≤ (H - 1)/(M - 1) < 1/2`. -/
theorem p2L_pack_lower_bound (a : ℕ → ℤ) (H M : ℤ) (hH : 1 ≤ H) (k : ℕ)
    (ha : ∀ j < k, |a j| < H) (hM : 2 * H ≤ M) :
    |p2L_lower a M k| ≤ ((H : ℚ) - 1) * ∑ l ∈ Finset.Icc 1 k, ((M : ℚ) ^ l)⁻¹ ∧
      ((H : ℚ) - 1) * ∑ l ∈ Finset.Icc 1 k, ((M : ℚ) ^ l)⁻¹ ≤ ((H : ℚ) - 1) / (M - 1) ∧
      ((H : ℚ) - 1) / (M - 1) < 1 / 2 := by
  have hHq : (1 : ℚ) ≤ H := by exact_mod_cast hH
  have hMq : 2 * (H : ℚ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℚ) < M := by linarith
  have hM1 : (0 : ℚ) < (M : ℚ) - 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have hre : ∑ l ∈ Finset.Icc 1 k, ((M : ℚ) ^ l)⁻¹ =
        ∑ j ∈ Finset.range k, (M : ℚ) ^ ((j : ℤ) - k) := by
      refine (Finset.sum_bij (fun j _ ↦ k - j) ?_ ?_ ?_ ?_).symm
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [Finset.mem_Icc]
        omega
      · intro i hi j hj hij
        rw [Finset.mem_range] at hi hj
        omega
      · intro l hl
        rw [Finset.mem_Icc] at hl
        exact ⟨k - l, Finset.mem_range.2 (by omega), by omega⟩
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [← zpow_natCast, ← zpow_neg, Nat.cast_sub hj.le, neg_sub]
    rw [hre, Finset.mul_sum, p2L_lower]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have h1 : |a j| ≤ H - 1 := by
      have := ha j (Finset.mem_range.1 hj)
      omega
    have h1q : |(a j : ℚ)| ≤ (H : ℚ) - 1 := by exact_mod_cast h1
    rw [abs_mul, abs_of_pos (zpow_pos hM0 _)]
    exact mul_le_mul_of_nonneg_right h1q (zpow_pos hM0 _).le
  · have hgeo : ((M : ℚ) - 1) * ∑ l ∈ Finset.Icc 1 k, ((M : ℚ) ^ l)⁻¹ = 1 - ((M : ℚ) ^ k)⁻¹ := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih fun j hj ↦ ha j (by omega)]
        field_simp
        ring
    have hle : ∑ l ∈ Finset.Icc 1 k, ((M : ℚ) ^ l)⁻¹ ≤ 1 / ((M : ℚ) - 1) := by
      rw [le_div_iff₀ hM1, mul_comm, hgeo]
      have : (0 : ℚ) < ((M : ℚ) ^ k)⁻¹ := inv_pos.2 (pow_pos hM0 k)
      linarith
    have := mul_le_mul_of_nonneg_left hle (by linarith : (0 : ℚ) ≤ (H : ℚ) - 1)
    rwa [mul_one_div] at this
  · rw [div_lt_iff₀ hM1]
    linarith

/-- **Rounding gives `U_k`** (third display of the proof of `thm:pack`): if `|a_j| < H` for all
`j < k` and `2H ≤ M`, then `⌊(2W + M^k)/(2M^k)⌋ = ⌊U_k + 1/2 + δ_k⌋ = U_k`. "This holds for either
sign of `W`". -/
theorem p2L_pack_round (a : ℕ → ℤ) (H M : ℤ) (hH : 1 ≤ H) (D k : ℕ) (hk : k ≤ D)
    (ha : ∀ j < k, |a j| < H) (hM : 2 * H ≤ M) :
    p2L_round ((∑ j ∈ Finset.range (D + 1), a j * M ^ j : ℤ) : ℚ) M k =
        ⌊(p2L_upper a M D k : ℚ) + 1 / 2 + p2L_lower a M k⌋ ∧
      ⌊(p2L_upper a M D k : ℚ) + 1 / 2 + p2L_lower a M k⌋ = p2L_upper a M D k := by
  have hM0 : M ≠ 0 := by omega
  have hMk : (M : ℚ) ^ k ≠ 0 := pow_ne_zero k (Int.cast_ne_zero.2 hM0)
  constructor
  · rw [p2L_round]
    congr 1
    have h := p2L_pack_split a M hM0 D k hk
    rw [add_assoc, add_comm (1 / 2 : ℚ), ← add_assoc, ← h]
    field_simp
  · obtain ⟨h1, h2, h3⟩ := p2L_pack_lower_bound a H M hH k ha hM
    have h4 := abs_lt.1 ((h1.trans h2).trans_lt h3)
    rw [Int.floor_eq_iff]
    constructor <;> linarith [h4.1, h4.2]

/-- **`U_k - a_k = M Σ_{j=k+1}^{D} a_j M^{j-k-1}`** (fourth display of the proof of
`thm:pack`), for every integer array and `k ≤ D`. -/
theorem p2L_pack_upper_sub (a : ℕ → ℤ) (M : ℤ) (D k : ℕ) (hk : k ≤ D) :
    p2L_upper a M D k - a k = M * ∑ j ∈ Finset.Icc (k + 1) D, a j * M ^ (j - k - 1) := by
  have h : Finset.Icc k D = insert k (Finset.Icc (k + 1) D) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [p2L_upper, h, Finset.sum_insert (by simp), Nat.sub_self, pow_zero, mul_one,
    add_sub_cancel_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  rw [show j - k = (j - k - 1) + 1 by omega, pow_succ, Nat.add_sub_cancel]
  ring

/-- **Balanced packing of an arbitrary integer array.** Let `|a_j| < H` for `j ≤ D`, let
`2H ≤ M`, and let `R > 0` divide `M` with `2H ≤ R`. Then for `k ≤ D` the integer
`W = Σ_{j ≤ D} a_j M^j` determines `a_k`:
`rem_R(⌊(2W + M^k)/(2M^k)⌋) = rem_R(a_k)` and `bal_R(rem_R(⌊(2W + M^k)/(2M^k)⌋)) = a_k`.
(`2H ≤ M` follows from `2H ≤ R` if `M > 0`.) -/
theorem p2L_pack_general (a : ℕ → ℤ) (H M R : ℤ) (D k : ℕ) (hk : k ≤ D)
    (ha : ∀ j ≤ D, |a j| < H) (hM0 : 0 < M) (hR : 0 < R) (hRM : R ∣ M) (hHR : 2 * H ≤ R) :
    p2L_rem R (p2L_round ((∑ j ∈ Finset.range (D + 1), a j * M ^ j : ℤ) : ℚ) M k) =
        p2L_rem R (a k) ∧
      exAA_bal R (p2L_rem R
        (p2L_round ((∑ j ∈ Finset.range (D + 1), a j * M ^ j : ℤ) : ℚ) M k)) = a k := by
  have hH : 1 ≤ H := by
    have h1 := ha k hk
    have h2 := abs_nonneg (a k)
    omega
  have hHM : 2 * H ≤ M := hHR.trans (Int.le_of_dvd hM0 hRM)
  obtain ⟨h1, h2⟩ := p2L_pack_round a H M hH D k hk (fun j hj ↦ ha j (by omega)) hHM
  have hmod : p2L_upper a M D k ≡ a k [ZMOD R] := by
    refine (Int.modEq_iff_dvd.2 ?_).symm
    rw [p2L_pack_upper_sub a M D k hk]
    exact Dvd.dvd.mul_right hRM _
  rw [h1.trans h2, p2L_rem_congr R _ _ hR hmod]
  refine ⟨rfl, ?_⟩
  rw [p2L_bal_rem R _ hR]
  have h3 := abs_lt.1 (ha k hk)
  exact exAA_bal_unique R _ _ hR (Int.ModEq.refl _) (by linarith [h3.1]) (by linarith [h3.2])

/-! ### The Ising array -/

/-- The packed integer `W_n = B_n(M)`, `M = 2^{9N}` (eq:Wexact). -/
noncomputable def p2L_W (n N : ℕ) : ℤ := (exAE_B n).eval (2 ^ (9 * N))

/-- **(eq:Wexact).** `W_n = B_n(M) = Σ_{j=0}^{2n} a_{n,j} M^j`, `M = 2^{9N}`, `n ≥ 1`. -/
theorem p2L_W_eq_sum (n N : ℕ) (hn : 1 ≤ n) :
    p2L_W n N = ∑ j ∈ Finset.range (2 * n + 1), exAR_arr n j * (2 ^ (9 * N)) ^ j := by
  rw [p2L_W, eval_eq_sum_range' (n := 2 * n + 1)
    (Nat.lt_succ_of_le (exAE_height_divisibility n hn).2)]
  rfl

/-- The residue `b_{n,k} = rem_{R_n}(a_{n,k})`, `R_n = 2^{9n}`, of the paper, as an integer in
`[0, R_n)`. -/
noncomputable def p2L_b (n k : ℕ) : ℤ := p2L_rem (2 ^ (9 * n)) (exAR_arr n k)

/-- Bridge to the library: `b_{n,k}` is the canonical representative of the class
`exAF_b n k ∈ ℤ/2^{9n}`. -/
theorem p2L_b_eq_val (n k : ℕ) : p2L_b n k = ((exAF_b n k).val : ℤ) := by
  have h : NeZero (2 ^ (9 * n)) := ⟨by positivity⟩
  rw [p2L_b, p2L_rem_eq_emod _ _ (by positivity), exAF_b, ZMod.val_intCast]
  push_cast
  rfl

/-- `0 ≤ b_{n,k} < R_n`. -/
theorem p2L_b_range (n k : ℕ) : 0 ≤ p2L_b n k ∧ p2L_b n k < 2 ^ (9 * n) :=
  (p2L_rem_spec _ _ (by positivity)).2

/-- `a_{n,k} = bal_{R_n}(b_{n,k})` for `n ≥ 1` (second equation of (eq:main-b)). -/
theorem p2L_bal_b (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    exAA_bal (2 ^ (9 * n)) (p2L_b n k) = exAR_arr n k := by
  rw [p2L_b_eq_val]
  exact exAR_arr_bal n hn k

/-- **The steps of the proof of `thm:pack`, for the Ising array** (`M = 2^{9N}`, `N ≥ n ≥ 1`,
`k ≤ 2n`, `U_k = p2L_upper`, `δ_k = p2L_lower`): `W_n/M^k = U_k + δ_k`;
`|δ_k| ≤ (2^{8n} - 1) Σ_{ℓ=1}^{k} M^{-ℓ} ≤ (2^{8n} - 1)/(M - 1) < 1/2`;
`⌊(2W_n + M^k)/(2M^k)⌋ = U_k`; `U_k - a_{n,k} = M Σ_{j=k+1}^{2n} a_{n,j} M^{j-k-1}`, a multiple of
`R_n`; `rem_{R_n}(U_k) = rem_{R_n}(a_{n,k}) = b_{n,k}`. -/
theorem p2L_pack_steps (n N k : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) (hk : k ≤ 2 * n) :
    (p2L_W n N : ℚ) / ((2 ^ (9 * N) : ℤ) : ℚ) ^ k =
        (p2L_upper (exAR_arr n) (2 ^ (9 * N)) (2 * n) k : ℚ) +
          p2L_lower (exAR_arr n) (2 ^ (9 * N)) k ∧
      |p2L_lower (exAR_arr n) (2 ^ (9 * N)) k| ≤
        ((2 : ℚ) ^ (8 * n) - 1) * ∑ l ∈ Finset.Icc 1 k, (((2 : ℚ) ^ (9 * N)) ^ l)⁻¹ ∧
      ((2 : ℚ) ^ (8 * n) - 1) * ∑ l ∈ Finset.Icc 1 k, (((2 : ℚ) ^ (9 * N)) ^ l)⁻¹ ≤
        ((2 : ℚ) ^ (8 * n) - 1) / (2 ^ (9 * N) - 1) ∧
      ((2 : ℚ) ^ (8 * n) - 1) / (2 ^ (9 * N) - 1) < 1 / 2 ∧
      p2L_round (p2L_W n N) (2 ^ (9 * N)) k =
        p2L_upper (exAR_arr n) (2 ^ (9 * N)) (2 * n) k ∧
      p2L_upper (exAR_arr n) (2 ^ (9 * N)) (2 * n) k - exAR_arr n k =
        2 ^ (9 * N) * ∑ j ∈ Finset.Icc (k + 1) (2 * n),
          exAR_arr n j * (2 ^ (9 * N)) ^ (j - k - 1) ∧
      (2 : ℤ) ^ (9 * n) ∣ p2L_upper (exAR_arr n) (2 ^ (9 * N)) (2 * n) k - exAR_arr n k ∧
      p2L_rem (2 ^ (9 * n)) (p2L_upper (exAR_arr n) (2 ^ (9 * N)) (2 * n) k) = p2L_b n k := by
  have hdvd : (2 : ℤ) ^ (9 * n) ∣ 2 ^ (9 * N) := pow_dvd_pow 2 (by omega)
  have hM : 2 * (2 : ℤ) ^ (8 * n) ≤ 2 ^ (9 * N) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have ha : ∀ j < k, |exAR_arr n j| < 2 ^ (8 * n) := fun j _ ↦ (exAF_height n hn j).1
  have h1 := p2L_pack_split (exAR_arr n) (2 ^ (9 * N)) (by positivity) (2 * n) k hk
  have h2 := p2L_pack_lower_bound (exAR_arr n) (2 ^ (8 * n)) (2 ^ (9 * N))
    (one_le_pow₀ (by norm_num)) k ha hM
  have h3 := p2L_pack_round (exAR_arr n) (2 ^ (8 * n)) (2 ^ (9 * N))
    (one_le_pow₀ (by norm_num)) (2 * n) k hk ha hM
  have h4 := p2L_pack_upper_sub (exAR_arr n) (2 ^ (9 * N)) (2 * n) k hk
  rw [← p2L_W_eq_sum n N hn] at h1 h3
  have h5 : (2 : ℤ) ^ (9 * n) ∣
      p2L_upper (exAR_arr n) (2 ^ (9 * N)) (2 * n) k - exAR_arr n k := by
    rw [h4]
    exact Dvd.dvd.mul_right hdvd _
  push_cast at h2
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, h3.1.trans h3.2, h4, h5,
    p2L_rem_congr _ _ _ (by positivity) (Int.modEq_iff_dvd.2 h5).symm⟩

/-- **Theorem `thm:pack`, the inner remainder**: for `N ≥ n ≥ 1` and `0 ≤ k ≤ 2n`,
`rem_{R_n}(⌊(2W_n + M^k)/(2M^k)⌋) = b_{n,k}`, `M = 2^{9N}`, `R_n = 2^{9n}`; the right side does not
involve `N`. -/
theorem p2L_pack_residue (n N k : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) (hk : k ≤ 2 * n) :
    p2L_rem (2 ^ (9 * n)) (p2L_round (p2L_W n N) (2 ^ (9 * N)) k) = p2L_b n k := by
  obtain ⟨-, -, -, -, h5, -, -, h8⟩ := p2L_pack_steps n N k hn hN hk
  rw [h5, h8]

/-- **Theorem `thm:pack`, (eq:packfull).** For `N ≥ n ≥ 1`, `M = 2^{9N}`, `R_n = 2^{9n}` and
`0 ≤ k ≤ 2n`, `a_{n,k} = bal_{R_n}(rem_{R_n}(⌊(2W_n + M^k)/(2M^k)⌋))`, where `W_n = B_n(M)` and
`a_{n,k} = [y^k] B_n(y)`. "In particular the inner remainder gives the same residue `b_{n,k}` for
every `N ≥ n`" (second clause). -/
theorem p2L_pack (n N k : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) (hk : k ≤ 2 * n) :
    exAR_arr n k = exAA_bal (2 ^ (9 * n))
        (p2L_rem (2 ^ (9 * n)) (p2L_round (p2L_W n N) (2 ^ (9 * N)) k)) ∧
      p2L_rem (2 ^ (9 * n)) (p2L_round (p2L_W n N) (2 ^ (9 * N)) k) = p2L_b n k := by
  have h := p2L_pack_residue n N k hn hN hk
  exact ⟨by rw [h, p2L_bal_b n hn k], h⟩

/-- The inner remainder of (eq:packfull) is the same for any two truncation orders
`N, N' ≥ n`. -/
theorem p2L_pack_indep (n N N' k : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) (hN' : n ≤ N')
    (hk : k ≤ 2 * n) :
    p2L_rem (2 ^ (9 * n)) (p2L_round (p2L_W n N) (2 ^ (9 * N)) k) =
      p2L_rem (2 ^ (9 * n)) (p2L_round (p2L_W n N') (2 ^ (9 * N')) k) := by
  rw [p2L_pack_residue n N k hn hN hk, p2L_pack_residue n N' k hn hN' hk]

end Ising3D
