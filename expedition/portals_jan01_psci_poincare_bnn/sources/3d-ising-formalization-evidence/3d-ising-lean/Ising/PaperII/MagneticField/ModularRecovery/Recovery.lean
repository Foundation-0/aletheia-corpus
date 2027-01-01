import Ising.PaperII.MagneticField.ModularRecovery.Transform
import Ising.PaperII.Moments.Recovery.Recovery

/-!
# Stage ExAJ: exact modular recovery of `B_n` from the finite transforms

Source: `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`, Theorem
field:transform, clause "To recover `B_n` exactly, it suffices to evaluate this array modulo
`2^{12n}`, divide by `4^j` with the corresponding precision loss, perform the integer binomial
change of basis, and use balanced residues modulo `2^{8n}`" (tex l.856, inventory entry J77 (e)),
and its proof in the appendix (tex l.3943, J107):

"For exact modular reconstruction in (field:magnetic-transform), `b*_{n,j}` is divisible by
`4^j`. At precision `2^{12n}`, division by this power retains at least `8n` bits, since
`j ≤ 2n`. Convert from the `(1 - y)` basis to the ordinary monomial basis by integer binomial
sums and use (field:B-height-proof) with the balanced-residue rule. Formula
(field:thermal-transform) is a second independent transform: precision
`12n + ⌈log₂(3n)⌉` suffices for the `h` inputs to account for the additional denominator `n + j`
(divide its two-primary part and invert the odd part)."

* `exAJ_div_two_pow`: exact division of a residue by a power of two with precision loss;
* `exAJ_recover`: the explicit evaluator (division by `4^j`, binomial change of basis, balanced
  residue modulo `2^{8n}`); `exAJ_recovery`: it outputs `[y^k] B_n` for EVERY choice of integer
  representatives of `b*_{n,j}` modulo `2^{12n}`, `j ≤ 2n`; `exAJ_recovery_poly`: the polynomial
  `B_n`; `exAJ_recovery_val`: the canonical representatives;
* `exAJ_recovery_magnetic`: the whole pipeline from any integer array congruent to `a_{m,k}`
  modulo `2^{12n}` at the thermal orders `m ≤ 3n`;
* `exAJ_thermal_precision`: the thermal transform at precision `12n + ⌈log₂(3n)⌉`: the numerator
  is divisible by `2^{2j + v₂(n+j)}`, and the quotient times the inverse of the odd part of
  `n + j` is `β_{n,j}` modulo `2^{8n}`; `exAJ_thermalBeta`, `exAJ_thermal_recovery`: the
  resulting evaluator of `[y^k] B_n`.

`⌈log₂(3n)⌉` is `Nat.clog 2 (3 * n)` and `v₂` is `padicValNat 2`. Nothing is evaluated at
numerals.
-/

open Polynomial

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### Exact division by a power of two -/

/-- **Division with precision loss.** If `S = 2^e β`, `T ≡ S` modulo `2^P` and `e + q ≤ P`, then
`2^e` divides `T` and `T / 2^e ≡ β` modulo `2^q`: dividing a residue modulo `2^P` of a multiple
of `2^e` by `2^e` retains `P - e` bits. -/
theorem exAJ_div_two_pow (S T β : ℤ) (e q P : ℕ) (hS : S = 2 ^ e * β)
    (hT : T ≡ S [ZMOD 2 ^ P]) (hP : e + q ≤ P) :
    (2 : ℤ) ^ e ∣ T ∧ T / 2 ^ e ≡ β [ZMOD 2 ^ q] := by
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.1 hT
  have hP2 : (2 : ℤ) ^ P = 2 ^ e * (2 ^ q * 2 ^ (P - e - q)) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hTe : T = 2 ^ e * (β - 2 ^ q * 2 ^ (P - e - q) * t) := by
    rw [hS, hP2] at ht
    linear_combination -ht
  refine ⟨⟨_, hTe⟩, ?_⟩
  rw [hTe, Int.mul_ediv_cancel_left _ (pow_ne_zero e two_ne_zero), Int.modEq_iff_dvd]
  exact ⟨2 ^ (P - e - q) * t, by ring⟩

/-- A congruence of integers modulo `2^q` is an equality in `ZMod (2^q)`. -/
theorem exAJ_zmod_eq_of_modEq (q : ℕ) (a b : ℤ) (h : a ≡ b [ZMOD 2 ^ q]) :
    (a : ZMod (2 ^ q)) = (b : ZMod (2 ^ q)) := by
  rw [ZMod.intCast_eq_intCast_iff]
  push_cast
  exact h

/-- The recovery condition modulo `2^{8n}`: `2 |[y^k] B_n| < 2^{8n}` for `n ≥ 1`, from
(field:B-height-proof), `|[y^k] B_n| < 2^{8n-1}`. -/
theorem exAJ_two_mul_coeff_lt (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    2 * |(exAE_B n).coeff k| < 2 ^ (8 * n) := by
  obtain ⟨-, -, h3⟩ := exAF_height n hn k
  have h4 : (2 : ℤ) ^ (8 * n) = 2 * 2 ^ (8 * n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [h4]
  linarith

/-! ### Recovery from the scaled array `b*` (magnetic route) -/

/-- **The exact evaluator of Theorem field:transform** (tex l.856): from integers `r_j`
(`j ≤ 2n`, representatives of `b*_{n,j}` modulo `2^{12n}`) it divides by `4^j`, performs the
integer binomial change of basis `Σ_j (r_j / 4^j) (-1)^k binom(j, k)` and takes the balanced
residue modulo `2^{8n}`. By `exAJ_recovery` the output is `[y^k] B_n`. -/
def exAJ_recover (n : ℕ) (r : ℕ → ℤ) (k : ℕ) : ℤ :=
  exAA_bal (2 ^ (8 * n))
    (∑ j ∈ Finset.range (2 * n + 1), r j / 4 ^ j * ((-1) ^ k * (Nat.choose j k : ℤ)))

/-- **Division by `4^j`** (tex l.3943): if `r ≡ b*_{n,j}` modulo `2^{12n}` and `j ≤ 2n`, then
`4^j` divides `r` and `r / 4^j ≡ β_{n,j}` modulo `2^{8n}` ("division by this power retains at
least `8n` bits, since `j ≤ 2n`"). -/
theorem exAJ_recovery_div (n j : ℕ) (hj : j ≤ 2 * n) (r : ℤ)
    (hr : r ≡ exAJ_bstar n j [ZMOD 2 ^ (12 * n)]) :
    (4 : ℤ) ^ j ∣ r ∧ r / 4 ^ j ≡ exAJ_beta n j [ZMOD 2 ^ (8 * n)] := by
  have h4 : (4 : ℤ) ^ j = 2 ^ (2 * j) := by
    rw [pow_mul]
    norm_num
  rw [h4]
  exact exAJ_div_two_pow (exAJ_bstar n j) r (exAJ_beta n j) (2 * j) (8 * n) (12 * n)
    (by rw [exAJ_bstar_eq, h4]) hr (by omega)

/-- **Exact recovery (Theorem field:transform, tex l.856; J77 (e), J107).** Let `n ≥ 1` and let
`r_j` be ANY integers with `r_j ≡ b*_{n,j}` modulo `2^{12n}` for `0 ≤ j ≤ 2n`. Then
(i) `4^j ∣ r_j`; (ii) `r_j / 4^j ≡ β_{n,j}` modulo `2^{8n}`; (iii) for every `k`,
`[y^k] B_n = bal_{2^{8n}} (Σ_{j=0}^{2n} (r_j / 4^j) (-1)^k binom(j, k))`. -/
theorem exAJ_recovery (n : ℕ) (hn : 1 ≤ n) (r : ℕ → ℤ)
    (hr : ∀ j, j ≤ 2 * n → r j ≡ exAJ_bstar n j [ZMOD 2 ^ (12 * n)]) :
    (∀ j, j ≤ 2 * n → (4 : ℤ) ^ j ∣ r j) ∧
    (∀ j, j ≤ 2 * n → r j / 4 ^ j ≡ exAJ_beta n j [ZMOD 2 ^ (8 * n)]) ∧
    ∀ k : ℕ, (exAE_B n).coeff k = exAA_bal (2 ^ (8 * n))
      (∑ j ∈ Finset.range (2 * n + 1), r j / 4 ^ j * ((-1) ^ k * (Nat.choose j k : ℤ))) := by
  refine ⟨fun j hj ↦ (exAJ_recovery_div n j hj (r j) (hr j hj)).1,
    fun j hj ↦ (exAJ_recovery_div n j hj (r j) (hr j hj)).2, fun k ↦ ?_⟩
  refine (exAA_bal_two_pow_eq (8 * n) _ _ ?_ (exAJ_two_mul_coeff_lt n hn k)).symm
  rw [exAJ_B_coeff n hn k]
  push_cast
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [exAJ_zmod_eq_of_modEq (8 * n) _ _
    (exAJ_recovery_div n j (by omega) (r j) (hr j (by omega))).2]

/-- The evaluator `exAJ_recover` outputs the coefficients of `B_n`: for `n ≥ 1` and any integer
representatives `r_j` of `b*_{n,j}` modulo `2^{12n}` (`j ≤ 2n`),
`exAJ_recover n r k = [y^k] B_n` for every `k`. -/
theorem exAJ_recover_eq (n : ℕ) (hn : 1 ≤ n) (r : ℕ → ℤ)
    (hr : ∀ j, j ≤ 2 * n → r j ≡ exAJ_bstar n j [ZMOD 2 ^ (12 * n)]) (k : ℕ) :
    exAJ_recover n r k = (exAE_B n).coeff k :=
  ((exAJ_recovery n hn r hr).2.2 k).symm

/-- The polynomial `B_n` from the evaluator: for `n ≥ 1` and any integer representatives `r_j`
of `b*_{n,j}` modulo `2^{12n}` (`j ≤ 2n`), `B_n = Σ_{k=0}^{2n} (exAJ_recover n r k) y^k`. -/
theorem exAJ_recovery_poly (n : ℕ) (hn : 1 ≤ n) (r : ℕ → ℤ)
    (hr : ∀ j, j ≤ 2 * n → r j ≡ exAJ_bstar n j [ZMOD 2 ^ (12 * n)]) :
    exAE_B n = ∑ k ∈ Finset.range (2 * n + 1), C (exAJ_recover n r k) * X ^ k := by
  have hdeg : (exAE_B n).natDegree < 2 * n + 1 :=
    Nat.lt_succ_of_le (exAE_height_divisibility n hn).2
  conv_lhs => rw [as_sum_range' (exAE_B n) (2 * n + 1) hdeg]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [exAJ_recover_eq n hn r hr k, C_mul_X_pow_eq_monomial]

/-- Exact recovery from the canonical representatives of the residues
`b*_{n,j} mod 2^{12n}` ("it suffices to evaluate this array modulo `2^{12n}`"). -/
theorem exAJ_recovery_val (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    exAJ_recover n (fun j ↦ (((exAJ_bstar n j : ℤ) : ZMod (2 ^ (12 * n))).val : ℤ)) k =
      (exAE_B n).coeff k := by
  refine exAJ_recover_eq n hn _ (fun j _ ↦ ?_) k
  have h := (ZMod.intCast_eq_intCast_iff
    ((((exAJ_bstar n j : ℤ) : ZMod (2 ^ (12 * n))).val : ℤ)) (exAJ_bstar n j) (2 ^ (12 * n))).1
    (by rw [Int.cast_natCast, ZMod.natCast_zmod_val])
  push_cast at h
  exact h

/-- **The whole magnetic pipeline** (Theorem field:transform, tex l.850-857): for `n ≥ 1` and
ANY integer array `a` congruent to `a_{m,k}` modulo `2^{12n}` at the thermal orders `m ≤ 3n`
(`k ≤ m`), the evaluator applied to the magnetic transform of `a` outputs `[y^k] B_n`. -/
theorem exAJ_recovery_magnetic (n : ℕ) (hn : 1 ≤ n) (a : ℕ → ℕ → ℤ)
    (ha : ∀ m k, m ≤ 3 * n → k ≤ m → a m k ≡ exAI_a m k [ZMOD 2 ^ (12 * n)]) (k : ℕ) :
    exAJ_recover n (exAJ_magT a n) k = (exAE_B n).coeff k := by
  refine exAJ_recover_eq n hn _ (fun j hj ↦ ?_) k
  rw [exAJ_bstar_eq_magT n hn j]
  exact exAJ_magT_modEq _ _ _ n j fun m k _ hk hm ↦ ha m k (by omega) hk

/-! ### The thermal transform at precision `12n + ⌈log₂(3n)⌉` -/

/-- The two-primary part and the odd part of a positive integer `N`:
`N = 2^{v₂(N)} · (N / 2^{v₂(N)})` with an odd second factor. -/
theorem exAJ_two_adic_decomp (N : ℕ) (hN : N ≠ 0) :
    2 ^ padicValNat 2 N * (N / 2 ^ padicValNat 2 N) = N ∧ Odd (N / 2 ^ padicValNat 2 N) := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hN
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
  have hv : padicValNat 2 (2 ^ k * m) = k := by
    rw [Nat.padicValNat_def, Nat.multiplicity_mul (by positivity) hm0,
      Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd hm.not_two_dvd_nat, add_zero]
  rw [hv, Nat.mul_div_cancel_left m (by positivity)]
  exact ⟨rfl, hm⟩

/-- `v₂(N) ≤ ⌈log₂ M⌉` for `1 ≤ N ≤ M`. -/
theorem exAJ_padicVal_le_clog (N M : ℕ) (hN : N ≠ 0) (hM : N ≤ M) :
    padicValNat 2 N ≤ Nat.clog 2 M := by
  obtain ⟨h1, h2⟩ := exAJ_two_adic_decomp N hN
  have h3 : 2 ^ padicValNat 2 N ≤ N := by
    have h4 : 1 ≤ N / 2 ^ padicValNat 2 N := h2.pos
    calc 2 ^ padicValNat 2 N = 2 ^ padicValNat 2 N * 1 := (mul_one _).symm
      _ ≤ 2 ^ padicValNat 2 N * (N / 2 ^ padicValNat 2 N) := Nat.mul_le_mul_left _ h4
      _ = N := h1
  have h5 : 2 ^ padicValNat 2 N ≤ 2 ^ Nat.clog 2 M :=
    h3.trans (hM.trans (Nat.le_pow_clog one_lt_two M))
  exact (Nat.pow_le_pow_iff_right one_lt_two).1 h5

/-- **Precision of the thermal transform (tex l.3943, J107).** Let `n ≥ 1`, `0 ≤ j ≤ 2n`, and
let `h` be ANY integer array congruent to `h_{m-1,k}` modulo `2^P`, `P = 12n + ⌈log₂(3n)⌉`, at
the thermal orders `m ≤ 3n` (`k ≤ m`). Let `T` be the numerator of the thermal transform of `h`
(`exAJ_thermT`) and `v = v₂(n + j)`. Then (i) `2^{2j+v}` divides `T` ("divide its two-primary
part"); (ii) `T / 2^{2j+v} ≡ o · β_{n,j}` modulo `2^{8n}`, where `o = (n+j)/2^v` is the odd part
of the denominator; (iii) `β_{n,j} = o⁻¹ · (T / 2^{2j+v})` in `ZMod (2^{8n})` ("invert the odd
part"). -/
theorem exAJ_thermal_precision (n : ℕ) (hn : 1 ≤ n) (h : ℕ → ℕ → ℤ)
    (hh : ∀ i k, i < 3 * n → k ≤ i + 1 →
      h i k ≡ exAI_h i k [ZMOD 2 ^ (12 * n + Nat.clog 2 (3 * n))])
    (j : ℕ) (hj : j ≤ 2 * n) :
    (2 : ℤ) ^ (2 * j + padicValNat 2 (n + j)) ∣ exAJ_thermT h n j ∧
    exAJ_thermT h n j / 2 ^ (2 * j + padicValNat 2 (n + j)) ≡
      (((n + j) / 2 ^ padicValNat 2 (n + j) : ℕ) : ℤ) * exAJ_beta n j [ZMOD 2 ^ (8 * n)] ∧
    (exAJ_beta n j : ZMod (2 ^ (8 * n))) =
      (((n + j) / 2 ^ padicValNat 2 (n + j) : ℕ) : ZMod (2 ^ (8 * n)))⁻¹ *
        ((exAJ_thermT h n j / 2 ^ (2 * j + padicValNat 2 (n + j)) : ℤ) : ZMod (2 ^ (8 * n))) := by
  obtain ⟨hdec, hodd⟩ := exAJ_two_adic_decomp (n + j) (by omega)
  have hv := exAJ_padicVal_le_clog (n + j) (3 * n) (by omega) (by omega)
  have hS : exAJ_thermT exAI_h n j = 2 ^ (2 * j + padicValNat 2 (n + j)) *
      ((((n + j) / 2 ^ padicValNat 2 (n + j) : ℕ) : ℤ) * exAJ_beta n j) := by
    rw [← exAJ_beta_eq_thermT n hn j]
    have h4 : (4 : ℤ) ^ j = 2 ^ (2 * j) := by
      rw [pow_mul]
      norm_num
    have h5 : ((n + j : ℕ) : ℤ) = 2 ^ padicValNat 2 (n + j) *
        (((n + j) / 2 ^ padicValNat 2 (n + j) : ℕ) : ℤ) := by
      exact_mod_cast hdec.symm
    rw [h4, pow_add]
    linear_combination (2 ^ (2 * j) * exAJ_beta n j) * h5
  have hT : exAJ_thermT h n j ≡ exAJ_thermT exAI_h n j
      [ZMOD 2 ^ (12 * n + Nat.clog 2 (3 * n))] :=
    exAJ_thermT_modEq _ _ _ n j hn fun i k _ hk hi ↦ hh i k (by omega) hk
  obtain ⟨hd, hq⟩ := exAJ_div_two_pow _ _ _ (2 * j + padicValNat 2 (n + j)) (8 * n)
    (12 * n + Nat.clog 2 (3 * n)) hS hT (by omega)
  refine ⟨hd, hq, ?_⟩
  have hcop : Nat.Coprime ((n + j) / 2 ^ padicValNat 2 (n + j)) (2 ^ (8 * n)) :=
    Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 hodd)
  have h6 := exAJ_zmod_eq_of_modEq (8 * n) _ _ hq
  have h7 := ZMod.coe_mul_inv_eq_one _ hcop
  rw [h6, Int.cast_mul, Int.cast_natCast, ← mul_assoc,
    mul_comm ((_ : ZMod (2 ^ (8 * n)))⁻¹), h7, one_mul]

/-- The residue of `β_{n,j}` modulo `2^{8n}` computed from an integer array `h` by the thermal
transform (tex l.3943): the numerator `exAJ_thermT h n j` divided by `2^{2j + v₂(n+j)}`, times
the inverse of the odd part of `n + j`. -/
def exAJ_thermalBeta (n : ℕ) (h : ℕ → ℕ → ℤ) (j : ℕ) : ZMod (2 ^ (8 * n)) :=
  (((n + j) / 2 ^ padicValNat 2 (n + j) : ℕ) : ZMod (2 ^ (8 * n)))⁻¹ *
    ((exAJ_thermT h n j / 2 ^ (2 * j + padicValNat 2 (n + j)) : ℤ) : ZMod (2 ^ (8 * n)))

/-- **Exact recovery by the thermal transform** (tex l.3943, "a second independent
transform"): for `n ≥ 1` and ANY integer array `h` congruent to `h_{m-1,k}` modulo
`2^{12n + ⌈log₂(3n)⌉}` at the thermal orders `m ≤ 3n` (`k ≤ m`),
`[y^k] B_n = bal_{2^{8n}} (Σ_{j=0}^{2n} β'_j (-1)^k binom(j, k))` with the residues
`β'_j = exAJ_thermalBeta n h j` (the canonical representative of the sum is taken). -/
theorem exAJ_thermal_recovery (n : ℕ) (hn : 1 ≤ n) (h : ℕ → ℕ → ℤ)
    (hh : ∀ i k, i < 3 * n → k ≤ i + 1 →
      h i k ≡ exAI_h i k [ZMOD 2 ^ (12 * n + Nat.clog 2 (3 * n))]) (k : ℕ) :
    (exAE_B n).coeff k = exAA_bal (2 ^ (8 * n))
      (((∑ j ∈ Finset.range (2 * n + 1), exAJ_thermalBeta n h j *
        ((-1) ^ k * (Nat.choose j k : ZMod (2 ^ (8 * n))))).val : ℕ) : ℤ) := by
  refine (exAA_bal_zmod_val (8 * n) _ _ ?_ (exAJ_two_mul_coeff_lt n hn k)).symm
  rw [exAJ_B_coeff n hn k]
  push_cast
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [(exAJ_thermal_precision n hn h hh j (by omega)).2.2, exAJ_thermalBeta]

end

end Ising3D
