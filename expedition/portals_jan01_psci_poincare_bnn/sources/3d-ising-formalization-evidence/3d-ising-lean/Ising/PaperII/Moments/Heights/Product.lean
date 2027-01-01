import Ising.PaperII.Moments.Heights.Unit

/-!
# Stage ExAE: integrality of the product polynomials `A_n` and the divisor relation

Theorem field:global of `cubic_ising_onsager.tex`, clauses (c) and (e) (tex 714-723, inventory
entry J53 (c), (e)), the definition (field:product-recursion) (tex 697-702, entry J52) and the
appendix argument (tex 3953, entry J108): "Successive extraction of factors `1 - A_n s^n`
therefore yields integer polynomials. Taking formal logarithms gives (field:moments) and
(field:product-recursion); the degree bound follows from the latter by induction."

The polynomials `A_n` are defined over `ℚ` by the triangular relation (`exAE_AQ`). They are the
product coefficients of the unit `exp(-Σ B_n s^n / n)` (`exAE_AQ_eq_unitFactor`), which is
integral (`exAE_exp_integral`); hence they are integer polynomials.

* `exAE_A_integral`: for every `n` there is `P ∈ ℤ[y]` with image `A_n` and `deg P ≤ 2n`;
* `exAE_A_map`, `exAE_A_natDegree_le`, `exAE_A_unique`: the integer polynomial `exAE_A n` of the
  definitions file has image `exAE_AQ n`, degree at most `2n`, and is the only such polynomial;
* `exAE_A_recursion`: `n A_n = B_n - Σ_{m ∣ n, m < n} m A_m^{n/m}` in `ℤ[y]` (the division by `n`
  in (field:product-recursion) is exact);
* `exAE_divisor`: `B_n = Σ_{m ∣ n} m A_m^{n/m}` in `ℤ[y]`, `n ≥ 1` (field:moments);
* `exAE_A_product`: `exp(-Σ B_n s^n / n) = ∏_{n ≥ 1} (1 - A_n s^n)` as formal power series (every
  coefficient of the partial products is eventually that of the unit), the formal content of
  (field:global-product).
-/

open Polynomial

set_option autoImplicit false

namespace Ising3D

/-- The triangular relation (field:product-recursion) without division:
`n A_n = B_n - Σ_{m ∣ n, m < n} m A_m^{n/m}` in `ℚ[y]`, for `n ≥ 1`. -/
theorem exAE_AQ_recursion (n : ℕ) (hn : 1 ≤ n) :
    (n : ℚ[X]) * exAE_AQ n = (exAE_B n).map (Int.castRingHom ℚ) -
      ∑ m ∈ n.properDivisors, (m : ℚ[X]) * exAE_AQ m ^ (n / m) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [exAE_AQ_succ]
  have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
  have hsm : ∀ (c : ℚ) (p : ℚ[X]), c • p = C c * p := fun c p ↦ smul_eq_C_mul c
  have hsum : ∑ m ∈ (k + 1).properDivisors, (m : ℚ) • exAE_AQ m ^ ((k + 1) / m) =
      ∑ m ∈ (k + 1).properDivisors, (m : ℚ[X]) * exAE_AQ m ^ ((k + 1) / m) :=
    Finset.sum_congr rfl fun m _ ↦ by rw [hsm, C_eq_natCast]
  rw [hsum, hsm, ← mul_assoc]
  have hc : ((k + 1 : ℕ) : ℚ[X]) * C ((k : ℚ) + 1)⁻¹ = 1 := by
    rw [← C_eq_natCast, ← C_mul]
    push_cast
    rw [mul_inv_cancel₀ hk, C_1]
  rw [hc, one_mul]

/-- The polynomials `A_n` of (field:product-recursion) are the product coefficients of the unit
`exp(-Σ B_n s^n / n)`: "successive extraction of factors `1 - A_n s^n`". -/
theorem exAE_AQ_eq_unitFactor (n : ℕ) (hn : 1 ≤ n) :
    exAE_AQ n =
      exAA_unitFactor (exAA_expNeg fun k : ℕ ↦ (exAE_B k).map (Int.castRingHom ℚ)) n :=
  exAA_unitFactor_eq_of_recursion (fun k : ℕ ↦ (exAE_B k).map (Int.castRingHom ℚ)) exAE_AQ
    exAE_AQ_recursion n hn

/-- `deg A_n ≤ 2n` over `ℚ` (induction on the triangular relation, tex 3953). -/
theorem exAE_AQ_natDegree_le (n : ℕ) : (exAE_AQ n).natDegree ≤ 2 * n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0, exAE_AQ_zero, natDegree_zero]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [exAE_AQ_succ]
      refine (natDegree_smul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le ?_ ?_))
      · exact natDegree_map_le.trans (exAE_height_divisibility (k + 1) hpos).2
      · refine natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
        obtain ⟨hmd, hmn⟩ := Nat.mem_properDivisors.1 hm
        refine (natDegree_smul_le _ _).trans (natDegree_pow_le.trans ?_)
        have h1 := ih m hmn
        have h2 : (k + 1) / m * (2 * m) = 2 * (k + 1) := by
          rw [mul_left_comm, Nat.div_mul_cancel hmd]
        calc (k + 1) / m * (exAE_AQ m).natDegree ≤ (k + 1) / m * (2 * m) :=
              Nat.mul_le_mul_left _ h1
          _ = 2 * (k + 1) := h2

/-- **Theorem field:global (c)** (tex 714): the polynomials `A_n` of (field:product-recursion)
belong to `ℤ[y]` and have degree at most `2n`. -/
theorem exAE_A_integral (n : ℕ) :
    ∃ P : ℤ[X], P.map (Int.castRingHom ℚ) = exAE_AQ n ∧ P.natDegree ≤ 2 * n := by
  have hex : ∃ P : ℤ[X], P.map (Int.castRingHom ℚ) = exAE_AQ n := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · exact ⟨0, by rw [h0, exAE_AQ_zero, Polynomial.map_zero]⟩
    · obtain ⟨U, -, hU⟩ := exAE_exp_integral
      refine ⟨exAA_unitFactor U n, ?_⟩
      rw [exAE_AQ_eq_unitFactor n hpos, ← hU, exAA_unitFactor_map, coe_mapRingHom]
  obtain ⟨P, hP⟩ := hex
  refine ⟨P, hP, ?_⟩
  rw [← natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) (RingHom.injective_int _), hP]
  exact exAE_AQ_natDegree_le n

/-- The integer product polynomial `exAE_A n` has image `A_n` in `ℚ[y]`: the division in
(field:product-recursion) is exact ("part of the theorem", tex 702). -/
theorem exAE_A_map (n : ℕ) : (exAE_A n).map (Int.castRingHom ℚ) = exAE_AQ n := by
  have hex : ∃ P : ℤ[X], P.map (Int.castRingHom ℚ) = exAE_AQ n :=
    (exAE_A_integral n).imp fun _ h ↦ h.1
  unfold exAE_A
  split_ifs
  exact Classical.choose_spec hex

/-- `exAE_A n` is the only integer polynomial with image `A_n`. -/
theorem exAE_A_unique (n : ℕ) (P : ℤ[X]) (hP : P.map (Int.castRingHom ℚ) = exAE_AQ n) :
    P = exAE_A n :=
  Polynomial.map_injective _ (RingHom.injective_int _) (hP.trans (exAE_A_map n).symm)

/-- **Theorem field:global (c), degree** (tex 714): `deg A_n ≤ 2n`. -/
theorem exAE_A_natDegree_le (n : ℕ) : (exAE_A n).natDegree ≤ 2 * n := by
  rw [← natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) (RingHom.injective_int _),
    exAE_A_map]
  exact exAE_AQ_natDegree_le n

/-- **The triangular relation (field:product-recursion) in `ℤ[y]`**:
`n A_n = B_n - Σ_{m ∣ n, m < n} m A_m^{n/m}` for `n ≥ 1`. -/
theorem exAE_A_recursion (n : ℕ) (hn : 1 ≤ n) :
    (n : ℤ[X]) * exAE_A n =
      exAE_B n - ∑ m ∈ n.properDivisors, (m : ℤ[X]) * exAE_A m ^ (n / m) := by
  apply Polynomial.map_injective _ (RingHom.injective_int (Int.castRingHom ℚ))
  rw [Polynomial.map_mul, Polynomial.map_natCast, exAE_A_map, exAE_AQ_recursion n hn,
    Polynomial.map_sub, Polynomial.map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun m _ ↦ ?_)
  rw [Polynomial.map_mul, Polynomial.map_natCast, Polynomial.map_pow, exAE_A_map]

/-- **The divisor relation (field:moments), Theorem field:global (e)** (tex 716-719): for
`n ≥ 1`, `B_n = Σ_{m ∣ n} m A_m^{n/m}` in `ℤ[y]`. -/
theorem exAE_divisor (n : ℕ) (hn : 1 ≤ n) :
    exAE_B n = ∑ m ∈ n.divisors, (m : ℤ[X]) * exAE_A m ^ (n / m) := by
  have hn0 : n ≠ 0 := by omega
  have h := exAE_A_recursion n hn
  rw [← Nat.cons_self_properDivisors hn0, Finset.sum_cons, Nat.div_self (by omega), pow_one]
  linear_combination -h

/-- **The formal product (field:global-product)**: the unit `exp(-Σ B_n s^n / n)` over `ℚ[y]` is
the product `∏_{n ≥ 1} (1 - A_n s^n)` coefficientwise; for `k ≤ n` the coefficient of `s^k` in
`∏_{m=1}^{n} (1 - A_m s^m)` is that of the unit. -/
theorem exAE_A_product (n k : ℕ) (hk : k ≤ n) :
    PowerSeries.coeff k (∏ m ∈ Finset.Icc 1 n,
      (1 - PowerSeries.C ((exAE_A m).map (Int.castRingHom ℚ)) * PowerSeries.X ^ m)) =
      PowerSeries.coeff k
        (exAA_expNeg fun j : ℕ ↦ (exAE_B j).map (Int.castRingHom ℚ)) := by
  rw [← exAA_unitFactor_spec _ (exAA_expNeg_constantCoeff _) n k hk]
  refine congrArg _ (Finset.prod_congr rfl fun m hm ↦ ?_)
  rw [exAE_A_map, exAE_AQ_eq_unitFactor m (Finset.mem_Icc.1 hm).1]

end Ising3D
