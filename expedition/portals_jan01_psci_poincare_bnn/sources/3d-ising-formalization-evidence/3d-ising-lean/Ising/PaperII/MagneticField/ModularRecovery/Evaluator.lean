import Ising.PaperII.MagneticField.ModularRecovery.Recovery
import Ising.PaperII.Moments.Recovery.Product
import Ising.PaperII.Moments.Transforms.Pow

/-!
# Stage ExAJ: the product polynomials `A_n` from the integer recursion; the modular evaluator

Source: `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`, Theorem
field:transform, last clause "The product polynomials then follow from the exact integer
recursion (field:product-recursion)" (tex l.857, inventory entry J77 (f)), and the appendix,
tex l.3957 (J110):

"There is no cumulative loss of binary precision along the divisor recursion. [...] knowing
`A_m mod 2^p` for proper divisors `m` suffices for their contributions in
(field:product-recursion) modulo `2^{p+v₂(n)}`. For the `n`th product coefficient modulo `2^p`
it suffices to compute `B_m mod 2^{p+v₂(m)}` for `m ∣ n` and apply the recursion in increasing
divisor order. At each step divide the numerator by the known two-primary part of the divisor
and invert its odd part. This is an exact modular evaluator, not a claim of joint automaticity
of the product-coefficient array."

* `exAJ_A_determined`: the recursion `m A_m = B_m - Σ_{d ∣ m, d < m} d A_d^{m/d}` (`m ∣ n`)
  determines `A_n` from the `B_m`, `m ∣ n`;
* `exAJ_divCoeff`, `exAJ_Anum`, `exAJ_Aeval`: the explicit evaluator: from integer polynomials
  `B'_m` it forms the numerator `B'_n - Σ_{m ∣ n, m < n} m A'_m^{n/m}` with the previously
  computed `A'_m`, divides it coefficientwise by `2^{v₂(n)}` and multiplies by an inverse of the
  odd part of `n` modulo `2^p`;
* `exAJ_Aeval_congr`: its value at `n` only depends on the `B'_m` with `m ∣ n`;
* `exAJ_Aeval_spec`: the generic correctness statement (any sequences `A`, `B` of integer
  polynomials related by the divisor recursion; `p ≥ 1`): if `B'_m ≡ B_m` modulo
  `2^{p+v₂(m)}` for all `m ∣ n`, then the numerator is congruent to `n A_n` modulo
  `2^{p+v₂(n)}`, the division by `2^{v₂(n)}` is exact, and the output is `≡ A_n` modulo `2^p`;
* `exAJ_A_evaluator`: the statement for `B_n = exAE_B n`, `A_n = exAE_A n`, as equalities of
  polynomials over `ZMod (2^p)`;
* `exAJ_A_recover`: at precision `p = 8n` the balanced residues of the output are the integer
  coefficients of `A_n` (by the height bound (field:height)).

`v₂` is `padicValNat 2`. Nothing is evaluated at numerals.
-/

open Polynomial

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### The exact integer recursion determines `A_n` -/

/-- **J77 (f): the product polynomials follow from the exact integer recursion** (tex l.857,
(field:product-recursion)). If integer polynomials `A'_m`, `m ∣ n`, satisfy the triangular
relation `m A'_m = B_m - Σ_{d ∣ m, d < m} d A'_d^{m/d}` for every divisor `m` of `n ≥ 1`, then
`A'_n = A_n`: the polynomial `A_n` is determined by the `B_m`, `m ∣ n`. -/
theorem exAJ_A_determined (A : ℕ → ℤ[X]) :
    ∀ n : ℕ, 1 ≤ n →
      (∀ m ∈ n.divisors, (m : ℤ[X]) * A m =
        exAE_B m - ∑ d ∈ m.properDivisors, (d : ℤ[X]) * A d ^ (m / d)) →
      A n = exAE_A n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hA
    have h1 := hA n (Nat.mem_divisors_self n (by omega))
    have h2 := exAE_A_recursion n hn
    have h3 : ∑ d ∈ n.properDivisors, (d : ℤ[X]) * A d ^ (n / d) =
        ∑ d ∈ n.properDivisors, (d : ℤ[X]) * exAE_A d ^ (n / d) := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd2 := Nat.mem_properDivisors.1 hd
      rw [ih d hd2.2 (Nat.pos_of_mem_properDivisors hd) fun m hm ↦
        hA m (Nat.divisors_subset_of_dvd (by omega) hd2.1 hm)]
    rw [h3, ← h2] at h1
    have hn0 : (n : ℤ[X]) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    exact mul_left_cancel₀ hn0 h1

/-! ### The evaluator -/

/-- Coefficientwise integer division of an integer polynomial by an integer `c` (used with
`c = 2^{v₂(n)}` on polynomials all of whose coefficients are divisible by `c`). -/
def exAJ_divCoeff (P : ℤ[X]) (c : ℤ) : ℤ[X] := ∑ k ∈ P.support, C (P.coeff k / c) * X ^ k

/-- The coefficients of `exAJ_divCoeff P c` are the quotients `[X^k] P / c`. -/
theorem exAJ_divCoeff_coeff (P : ℤ[X]) (c : ℤ) (k : ℕ) :
    (exAJ_divCoeff P c).coeff k = P.coeff k / c := by
  rw [exAJ_divCoeff, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq P.support k fun i ↦ P.coeff i / c]
  split_ifs with hk
  · rfl
  · rw [notMem_support_iff.1 hk, Int.zero_ediv]

/-- Exact coefficientwise division: `(c Q) / c = Q` for `c ≠ 0`. -/
theorem exAJ_divCoeff_mul (Q : ℤ[X]) (c : ℤ) (hc : c ≠ 0) : exAJ_divCoeff (C c * Q) c = Q := by
  ext k
  rw [exAJ_divCoeff_coeff, coeff_C_mul, Int.mul_ediv_cancel_left _ hc]

/-- The numerator of the triangular relation (field:product-recursion):
`B_n - Σ_{m ∣ n, m < n} m A_m^{n/m}`, for sequences `B`, `A` of integer polynomials. -/
def exAJ_Anum (B A : ℕ → ℤ[X]) (n : ℕ) : ℤ[X] :=
  B n - ∑ m ∈ n.properDivisors, (m : ℤ[X]) * A m ^ (n / m)

/-- **The modular evaluator of the product polynomials** (tex l.3957). From a sequence `B'` of
integer polynomials (representatives of `B_m` modulo `2^{p+v₂(m)}`) it computes, in increasing
divisor order, `A'_n = u_n · (B'_n - Σ_{m ∣ n, m < n} m A'_m^{n/m}) / 2^{v₂(n)}`, where the
division is coefficientwise and `u_n` is the canonical representative of the inverse modulo
`2^p` of the odd part `n / 2^{v₂(n)}` of `n`. -/
def exAJ_Aeval (p : ℕ) (B : ℕ → ℤ[X]) (n : ℕ) : ℤ[X] :=
  C ((((((n / 2 ^ padicValNat 2 n : ℕ) : ZMod (2 ^ p))⁻¹).val : ℕ) : ℤ)) *
    exAJ_divCoeff (B n - ∑ m ∈ (Nat.properDivisors n).attach,
      (m.1 : ℤ[X]) * exAJ_Aeval p B m.1 ^ (n / m.1)) (2 ^ padicValNat 2 n)
termination_by n
decreasing_by exact (Nat.mem_properDivisors.1 m.2).2

/-- The defining equation of the evaluator: one step of the recursion. -/
theorem exAJ_Aeval_eq (p : ℕ) (B : ℕ → ℤ[X]) (n : ℕ) :
    exAJ_Aeval p B n =
      C ((((((n / 2 ^ padicValNat 2 n : ℕ) : ZMod (2 ^ p))⁻¹).val : ℕ) : ℤ)) *
        exAJ_divCoeff (exAJ_Anum B (exAJ_Aeval p B) n) (2 ^ padicValNat 2 n) := by
  rw [exAJ_Aeval, exAJ_Anum, Finset.sum_attach n.properDivisors
    fun m ↦ (m : ℤ[X]) * exAJ_Aeval p B m ^ (n / m)]

/-- **Increasing divisor order.** The value of the evaluator at `n` only depends on the inputs
`B'_m` with `m ∣ n`. -/
theorem exAJ_Aeval_congr (p : ℕ) (B B' : ℕ → ℤ[X]) :
    ∀ n : ℕ, 1 ≤ n → (∀ m ∈ n.divisors, B m = B' m) → exAJ_Aeval p B n = exAJ_Aeval p B' n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hB
    rw [exAJ_Aeval_eq p B n, exAJ_Aeval_eq p B' n, exAJ_Anum, exAJ_Anum,
      hB n (Nat.mem_divisors_self n (by omega))]
    congr 3
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd2 := Nat.mem_properDivisors.1 hd
    rw [ih d hd2.2 (Nat.pos_of_mem_properDivisors hd) fun m hm ↦
      hB m (Nat.divisors_subset_of_dvd (by omega) hd2.1 hm)]

/-- `v₂(m) + v₂(n/m) = v₂(n)` for a divisor `m` of `n ≥ 1`. -/
theorem exAJ_padicVal_div (n m : ℕ) (hn : 1 ≤ n) (hm : m ∣ n) :
    padicValNat 2 m + padicValNat 2 (n / m) = padicValNat 2 n := by
  obtain ⟨c, rfl⟩ := hm
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hn
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hn
  rw [Nat.mul_div_cancel_left c (Nat.pos_of_ne_zero hm0), Nat.padicValNat_def,
    Nat.padicValNat_def, Nat.padicValNat_def, Nat.multiplicity_mul hm0 hc0]

/-- A positive integer as a polynomial constant: `n = 2^{v₂(n)} · o` with `o` its odd part. -/
theorem exAJ_natCast_decomp (n : ℕ) (hn : n ≠ 0) :
    (n : ℤ[X]) = 2 ^ padicValNat 2 n * ((n / 2 ^ padicValNat 2 n : ℕ) : ℤ[X]) := by
  have h := congrArg (fun x : ℕ ↦ (x : ℤ[X])) (exAJ_two_adic_decomp n hn).1
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h.symm

/-- **Correctness of the modular evaluator, generic form (tex l.3957, J110).** Let `A`, `B` be
sequences of integer polynomials with `n A_n = B_n - Σ_{m ∣ n, m < n} m A_m^{n/m}` for all
`n ≥ 1`, and let `p ≥ 1`. If `B'_m ≡ B_m` modulo `2^{p+v₂(m)}` for every divisor `m` of `n ≥ 1`,
then: (i) the numerator formed with the evaluated `A'_m` is congruent to `n A_n` modulo
`2^{p+v₂(n)}` ("no cumulative loss of binary precision"); (ii) it is divisible by `2^{v₂(n)}`
(the division by the two-primary part of `n` is exact); (iii) the output `A'_n` is congruent to
`A_n` modulo `2^p`. -/
theorem exAJ_Aeval_spec (p : ℕ) (hp : 1 ≤ p) (B A B' : ℕ → ℤ[X])
    (hA : ∀ n : ℕ, 1 ≤ n →
      (n : ℤ[X]) * A n = B n - ∑ m ∈ n.properDivisors, (m : ℤ[X]) * A m ^ (n / m)) :
    ∀ n : ℕ, 1 ≤ n →
      (∀ m ∈ n.divisors, (2 : ℤ[X]) ^ (p + padicValNat 2 m) ∣ B' m - B m) →
      (2 : ℤ[X]) ^ (p + padicValNat 2 n) ∣
          exAJ_Anum B' (exAJ_Aeval p B') n - (n : ℤ[X]) * A n ∧
        (2 : ℤ[X]) ^ padicValNat 2 n ∣ exAJ_Anum B' (exAJ_Aeval p B') n ∧
        (2 : ℤ[X]) ^ p ∣ exAJ_Aeval p B' n - A n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hB
    have hn0 : n ≠ 0 := by omega
    -- the contributions of the proper divisors
    have hterm : ∀ m ∈ n.properDivisors, (2 : ℤ[X]) ^ (p + padicValNat 2 n) ∣
        (m : ℤ[X]) * exAJ_Aeval p B' m ^ (n / m) - (m : ℤ[X]) * A m ^ (n / m) := by
      intro m hm
      have hm2 := Nat.mem_properDivisors.1 hm
      have hmpos := Nat.pos_of_mem_properDivisors hm
      have h1 := (ih m hm2.2 hmpos fun d hd ↦
        hB d (Nat.divisors_subset_of_dvd hn0 hm2.1 hd)).2.2
      have h2 := exAA_two_adic_pow (exAJ_Aeval p B' m) (A m) p (n / m) hp h1
      have h3 : p + padicValNat 2 n = padicValNat 2 m + (p + padicValNat 2 (n / m)) := by
        have := exAJ_padicVal_div n m hn hm2.1
        omega
      rw [← mul_sub, h3, pow_add, exAJ_natCast_decomp m (by omega), mul_assoc]
      exact mul_dvd_mul_left _ (Dvd.dvd.mul_left h2 _)
    have hsum : (2 : ℤ[X]) ^ (p + padicValNat 2 n) ∣
        ∑ m ∈ n.properDivisors, (m : ℤ[X]) * exAJ_Aeval p B' m ^ (n / m) -
          ∑ m ∈ n.properDivisors, (m : ℤ[X]) * A m ^ (n / m) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.dvd_sum hterm
    have hnum : (2 : ℤ[X]) ^ (p + padicValNat 2 n) ∣
        exAJ_Anum B' (exAJ_Aeval p B') n - (n : ℤ[X]) * A n := by
      have h4 := dvd_sub (hB n (Nat.mem_divisors_self n hn0)) hsum
      rw [hA n hn, exAJ_Anum]
      convert h4 using 1
      ring
    obtain ⟨T, hT⟩ := hnum
    -- the numerator is `2^{v₂(n)} (o A_n + 2^p T)`
    have hfac : exAJ_Anum B' (exAJ_Aeval p B') n = C ((2 : ℤ) ^ padicValNat 2 n) *
        (((n / 2 ^ padicValNat 2 n : ℕ) : ℤ[X]) * A n + 2 ^ p * T) := by
      have h5 : (C ((2 : ℤ) ^ padicValNat 2 n) : ℤ[X]) = 2 ^ padicValNat 2 n := by
        rw [C_pow]
        rfl
      rw [h5]
      have h6 := exAJ_natCast_decomp n hn0
      rw [pow_add] at hT
      linear_combination hT + A n * h6
    refine ⟨⟨T, hT⟩, ?_, ?_⟩
    · rw [hfac, C_pow]
      exact Dvd.intro _ rfl
    · -- the inverse of the odd part
      have hodd := (exAJ_two_adic_decomp n hn0).2
      have hcop : Nat.Coprime (n / 2 ^ padicValNat 2 n) (2 ^ p) :=
        Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 hodd)
      have hinv := ZMod.mul_val_inv hcop
      have hdvd : ((2 ^ p : ℕ) : ℤ) ∣
          ((n / 2 ^ padicValNat 2 n : ℕ) : ℤ) *
            ((((((n / 2 ^ padicValNat 2 n : ℕ) : ZMod (2 ^ p))⁻¹).val : ℕ) : ℤ)) - 1 := by
        refine (ZMod.intCast_eq_intCast_iff_dvd_sub 1 _ (2 ^ p)).1 ?_
        rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_one]
        exact hinv.symm
      obtain ⟨s, hs⟩ := hdvd
      rw [exAJ_Aeval_eq, hfac, exAJ_divCoeff_mul _ _ (pow_ne_zero _ two_ne_zero)]
      refine ⟨C s * A n + C ((((((n / 2 ^ padicValNat 2 n : ℕ) :
        ZMod (2 ^ p))⁻¹).val : ℕ) : ℤ)) * T, ?_⟩
      have hs2 := congrArg (fun z : ℤ ↦ (C z : ℤ[X])) hs
      simp only [C_sub, C_mul, C_1] at hs2
      have h7 : (C (((2 ^ p : ℕ) : ℤ)) : ℤ[X]) = 2 ^ p := by
        push_cast
        rw [C_pow]
        rfl
      have h8 : (C (((n / 2 ^ padicValNat 2 n : ℕ) : ℤ)) : ℤ[X]) =
          ((n / 2 ^ padicValNat 2 n : ℕ) : ℤ[X]) := C_eq_natCast _
      rw [h7, h8] at hs2
      linear_combination A n * hs2

/-! ### The evaluator for the moment polynomials -/

/-- Two integer polynomials have the same image over `ZMod (2^q)` if and only if their difference
is divisible by `2^q` in `ℤ[X]`. -/
theorem exAJ_map_zmod_eq_iff (q : ℕ) (P Q : ℤ[X]) :
    P.map (Int.castRingHom (ZMod (2 ^ q))) = Q.map (Int.castRingHom (ZMod (2 ^ q))) ↔
      (2 : ℤ[X]) ^ q ∣ P - Q := by
  have h1 : ((2 : ℤ[X]) ^ q) = C ((2 : ℤ) ^ q) := by
    rw [C_pow]
    rfl
  rw [h1, C_dvd_iff_dvd_coeff]
  constructor
  · intro h k
    have h2 := congrArg (fun R : (ZMod (2 ^ q))[X] ↦ R.coeff k) h
    simp only [coeff_map, eq_intCast] at h2
    have h3 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h2
    rw [coeff_sub, ← dvd_neg, neg_sub]
    push_cast at h3
    exact h3
  · intro h
    ext k
    have h2 := h k
    rw [coeff_sub, ← dvd_neg, neg_sub] at h2
    rw [coeff_map, coeff_map, eq_intCast, eq_intCast, ZMod.intCast_eq_intCast_iff_dvd_sub]
    push_cast
    exact h2

/-- **The exact modular evaluator of the product polynomials (tex l.3957; J110, J77 (f)).** Let
`p ≥ 1`, `n ≥ 1`, and let `B'_m` be ANY integer polynomials with `B'_m ≡ B_m` modulo
`2^{p+v₂(m)}` for every divisor `m` of `n`. Then the evaluator `exAJ_Aeval p B'`, which applies
the recursion (field:product-recursion) in increasing divisor order, dividing each numerator by
`2^{v₂(m)}` (exactly: clause (i)) and inverting the odd part of `m`, outputs `A_n` modulo `2^p`
(clause (ii)). -/
theorem exAJ_A_evaluator (p : ℕ) (hp : 1 ≤ p) (B : ℕ → ℤ[X]) (n : ℕ) (hn : 1 ≤ n)
    (hB : ∀ m ∈ n.divisors,
      (B m).map (Int.castRingHom (ZMod (2 ^ (p + padicValNat 2 m)))) =
        (exAE_B m).map (Int.castRingHom (ZMod (2 ^ (p + padicValNat 2 m))))) :
    (2 : ℤ[X]) ^ padicValNat 2 n ∣ exAJ_Anum B (exAJ_Aeval p B) n ∧
    (exAJ_Aeval p B n).map (Int.castRingHom (ZMod (2 ^ p))) =
      (exAE_A n).map (Int.castRingHom (ZMod (2 ^ p))) := by
  have h := exAJ_Aeval_spec p hp exAE_B exAE_A B exAE_A_recursion n hn fun m hm ↦
    (exAJ_map_zmod_eq_iff _ _ _).1 (hB m hm)
  exact ⟨h.2.1, (exAJ_map_zmod_eq_iff _ _ _).2 h.2.2⟩

/-- **Exact product polynomials from the evaluator.** For `n ≥ 1` and integer polynomials
`B'_m ≡ B_m` modulo `2^{8n+v₂(m)}` (`m ∣ n`), the balanced residues modulo `2^{8n}` of the
coefficients of the evaluator's output at precision `p = 8n` are the integer coefficients of
`A_n`, by the height bound `|[y^k] A_n| < 2^{8n-1}` of (field:height). -/
theorem exAJ_A_recover (n : ℕ) (hn : 1 ≤ n) (B : ℕ → ℤ[X])
    (hB : ∀ m ∈ n.divisors,
      (B m).map (Int.castRingHom (ZMod (2 ^ (8 * n + padicValNat 2 m)))) =
        (exAE_B m).map (Int.castRingHom (ZMod (2 ^ (8 * n + padicValNat 2 m))))) (k : ℕ) :
    (exAE_A n).coeff k = exAA_bal (2 ^ (8 * n)) ((exAJ_Aeval (8 * n) B n).coeff k) := by
  have h := (exAJ_A_evaluator (8 * n) (by omega) B n hn hB).2
  have h2 := congrArg (fun P : (ZMod (2 ^ (8 * n)))[X] ↦ P.coeff k) h
  simp only [coeff_map, eq_intCast] at h2
  have h3 : 2 * |(exAE_A n).coeff k| < 2 ^ (8 * n) := by
    have h4 := (exAF_field_height n hn k).2
    have h5 : (2 : ℤ) ^ (8 * n) = 2 * 2 ^ (8 * n - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [h5]
    linarith
  exact (exAA_bal_two_pow_eq (8 * n) _ _ h2 h3).symm

end

end Ising3D
