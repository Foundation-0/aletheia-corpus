import Ising.Shared.Consequences.Correlations.Ott
import Ising.PaperII.Moments.Heights.Definitions
import Ising.PaperII.Moments.Heights.Height
import Ising.PaperII.Moments.Recovery.Height
import Ising.PaperII.ClosedForms.Criteria.Definitions
import Ising.PaperII.Results.Definitions.Identification
import Ising.PaperII.Results.Definitions.Model
import Ising.PaperII.Arithmetic.FoldedAlgebra.Roots
import Ising.PaperII.Numerics.WalkRecursion.Definitions
import Ising.PaperII.Numerics.WalkRecursion.Main
import Ising.PaperII.Numerics.WalkRecursion.Trunc
import Ising.PaperII.Numerics.CoefficientTables.Sim

/-!
# The table rows `B_n`, `n ≤ 9`, from the walk-tree recursion: TbnKPoly

Part of the extension of C54 (the order-32 table equals `Bpoly n`) beyond `n = 3`. Route: the
library's walk-tree recursion (`sawT_main_trunc`, `sawT_C_eq`) evaluated at the integer
`Y = B = 2^{8N}` by a computable list model `tbnK_R`; the height bound `exAF_height` turns the
integer identity into the polynomial identity. Design (17 December 2026):
`IsingNonDFinite_data/evidence/paper2_2026_12_18/design_tableBn/PLAN.md`.
-/

set_option autoImplicit false

open Polynomial
open scoped PowerSeries

namespace Ising3D

/-! ## Missing lemmas: from the values at `Y = B` to the polynomials -/

/-- `reflect` commutes with finite sums. -/
theorem tbnK_aux_p_reflect_sum {ι : Type*} (N : ℕ) (s : Finset ι) (f : ι → ℤ[X]) :
    reflect N (∑ i ∈ s, f i) = ∑ i ∈ s, reflect N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, reflect_add, ih]

/-- Reflecting twice at `M ≤ N` multiplies by `X^{N-M}` when the degree is at most `M`. -/
theorem tbnK_aux_p_reflect_reflect (M N : ℕ) (hMN : M ≤ N) (f : ℤ[X])
    (hf : f.natDegree ≤ M) : reflect N (reflect M f) = X ^ (N - M) * f := by
  have hg : (reflect M f).natDegree ≤ M :=
    natDegree_reflect_le.trans (max_le le_rfl hf)
  have h := reflect_mul (reflect M f) (1 : ℤ[X]) hg (natDegree_one.trans_le (Nat.zero_le (N - M)))
  rw [mul_one, Nat.add_sub_cancel' hMN, reflect_reflect, reflect_one] at h
  rw [h, mul_comm]

/-- `reflect_n ((1 - X)^n) = (X - 1)^n`. -/
theorem tbnK_aux_p_reflect_one_sub_pow (n : ℕ) :
    reflect n ((1 - X : ℤ[X]) ^ n) = (X - 1) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, reflect_one, pow_zero]
  | succ k ih =>
    have h1 : (1 - X : ℤ[X]).natDegree ≤ 1 := (natDegree_sub_le (1 : ℤ[X]) X).trans (by simp)
    have hk : ((1 - X : ℤ[X]) ^ k).natDegree ≤ k :=
      natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left k h1)
    rw [pow_succ, reflect_mul _ _ hk h1, ih, reflect_sub, reflect_one, reflect_one_X, pow_succ]
    ring

set_option linter.unusedVariables false in
/-- (M6) The reflected moment polynomial `Y^{3n} C_n(1/Y)` at `Y = B`, from the density of the
recursion (`sawT_C_eq`, `sawT_main_trunc` for the degrees). -/
theorem tbnK_reflect_C_eval (N n : ℕ) (hn : 1 ≤ n) (hnN : n ≤ N) (B : ℤ) :
    (reflect (3 * n) (exAE_C n)).eval B =
      ((Nat.centralBinom n / 2 : ℕ) : ℤ) * B ^ (3 * n) -
        ∑ m ∈ Finset.Icc 1 n, ((Nat.choose (2 * n) (n + m) : ℕ) : ℤ) * B ^ (3 * (n - m)) *
          (PowerSeries.coeff m (sawT_rhot N)).eval B := by
  rw [sawT_C_eq N n hnN, sawT_Cout, reflect_add, reflect_C, tbnK_aux_p_reflect_sum, eval_add,
    eval_finsetSum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Finset.mem_Icc.1 hm
  rw [reflect_C_mul, reflect_neg, tbnK_aux_p_reflect_reflect (3 * m) (3 * n) (by omega) _
    (sawT_main_trunc N m hm'.1 (hm'.2.trans hnN)).1]
  simp only [eval_mul, eval_C, eval_neg, eval_pow, eval_X]
  rw [show 3 * n - 3 * m = 3 * (n - m) by omega]
  ring

/-- (M7) The divisibility `C_n = (1 - y)^n B_n` (`exAE_height_divisibility`), reflected. -/
theorem tbnK_reflect_C_eq (n : ℕ) (hn : 1 ≤ n) :
    reflect (3 * n) (exAE_C n) = (X - 1) ^ n * reflect (2 * n) (exAE_B n) := by
  obtain ⟨hC, hdeg⟩ := exAE_height_divisibility n hn
  have h1 : (1 - X : ℤ[X]).natDegree ≤ 1 := (natDegree_sub_le (1 : ℤ[X]) X).trans (by simp)
  have hk : ((1 - X : ℤ[X]) ^ n).natDegree ≤ n :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left n h1)
  rw [hC, show 3 * n = n + 2 * n by ring, reflect_mul _ _ hk hdeg,
    tbnK_aux_p_reflect_one_sub_pow]

/-- Digits, the zero case: an integer polynomial with coefficients of absolute value below
`B > 0` vanishing at `B` is zero (induction on the degree bound `d`). -/
theorem tbnK_aux_p_eq_zero_of_eval {B : ℤ} (hB : 0 < B) (d : ℕ) :
    ∀ D : ℤ[X], D.natDegree ≤ d → (∀ k, |D.coeff k| < B) → D.eval B = 0 → D = 0 := by
  induction d with
  | zero =>
    intro D hd hc he
    rw [eq_C_of_natDegree_le_zero hd, eval_C] at he
    rw [eq_C_of_natDegree_le_zero hd, he, C_0]
  | succ d ih =>
    intro D hd hc he
    have hsplit := divX_mul_X_add D
    have he' : (divX D).eval B * B + D.coeff 0 = 0 := by
      rw [← he]
      conv_rhs => rw [← hsplit]
      simp only [eval_add, eval_mul, eval_X, eval_C]
    have hdvd : B ∣ D.coeff 0 := ⟨-(divX D).eval B, by linarith⟩
    have hc0 : D.coeff 0 = 0 := Int.eq_zero_of_abs_lt_dvd hdvd (hc 0)
    have hq : (divX D).eval B = 0 := by
      rw [hc0, add_zero] at he'
      exact (mul_eq_zero.1 he').resolve_right hB.ne'
    have hdx : divX D = 0 := by
      refine ih (divX D) ?_ (fun k ↦ by rw [coeff_divX]; exact hc (k + 1)) hq
      rw [natDegree_divX_eq_natDegree_tsub_one]
      omega
    rw [← hsplit, hdx, hc0]
    simp

/-- (M8) Digits: integer polynomials whose coefficients differ by less than `B > 0` and that
agree at `B` are equal. -/
theorem tbnK_eq_of_eval_eq (P Q : ℤ[X]) (B : ℤ) (hB : 0 < B)
    (hc : ∀ k, |P.coeff k - Q.coeff k| < B) (h : P.eval B = Q.eval B) : P = Q := by
  have hD : ∀ k, |(P - Q).coeff k| < B := fun k ↦ by rw [coeff_sub]; exact hc k
  have h0 : (P - Q).eval B = 0 := by rw [eval_sub, h, sub_self]
  exact sub_eq_zero.1 (tbnK_aux_p_eq_zero_of_eval hB (P - Q).natDegree (P - Q) le_rfl hD h0)

/-- The table row of `n` as an integer polynomial. -/
noncomputable def tbnK_dataBZ (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (2 * n + 1), C (IsingGalois.dataCoeff n k) * X ^ k

/-- (M9a) The row polynomial maps to `dataB`. -/
theorem tbnK_dataB_map (n : ℕ) :
    IsingGalois.dataB n = (tbnK_dataBZ n).map (Int.castRingHom ℚ) := by
  simp [IsingGalois.dataB, tbnK_dataBZ, Polynomial.map_sum]

/-- A list sum over `List.range n` is the `Finset.range` sum. -/
theorem tbnK_aux_p_sum_map_range (g : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map g).sum = ∑ j ∈ Finset.range n, g j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- (M9b) The list sum `tbnK_bhatL` is the reflected row polynomial at `B`. -/
theorem tbnK_bhatL_eq (B : ℤ) (n : ℕ) :
    tbnK_bhatL B n = (reflect (2 * n) (tbnK_dataBZ n)).eval B := by
  rw [tbnK_bhatL, tbnK_aux_p_sum_map_range, tbnK_dataBZ, tbnK_aux_p_reflect_sum,
    eval_finsetSum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [reflect_C_mul_X_pow, revAt_le (by simp at hk; omega)]
  simp [IsingGalois.dataCoeff]

/-- (M9c) The list sum `tbnK_chatL` is the sum of (M6). -/
theorem tbnK_chatL_eq (B : ℤ) (N n : ℕ) (hN : N ≤ 15) (hnN : n ≤ N) :
    tbnK_chatL B (tbnK_rhoL B N) n =
      ((Nat.centralBinom n / 2 : ℕ) : ℤ) * B ^ (3 * n) -
        ∑ m ∈ Finset.Icc 1 n, ((Nat.choose (2 * n) (n + m) : ℕ) : ℤ) * B ^ (3 * (n - m)) *
          (PowerSeries.coeff m (sawT_rhot N)).eval B := by
  rw [tbnK_chatL, tbnK_aux_p_sum_map_range,
    show Finset.Icc 1 n = Finset.Ico 1 (n + 1) by ext; simp,
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [tbnK_rhoL_spec B N hN (j + 1) (by simp at hj; omega), add_comm 1 j]

/-- The coefficients of the row polynomial: the table entries for `k ≤ 2n`, zero beyond. -/
theorem tbnK_aux_p_dataBZ_coeff (n k : ℕ) :
    (tbnK_dataBZ n).coeff k =
      if k ∈ Finset.range (2 * n + 1) then IsingGalois.dataCoeff n k else 0 := by
  rw [tbnK_dataBZ, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]

/-- The height bound of the table rows gives the height bound of the row polynomial. -/
theorem tbnK_aux_p_dataBZ_coeff_lt (n : ℕ)
    (hrow : ∀ k ∈ Finset.range (2 * n + 1), |IsingGalois.dataCoeff n k| < 2 ^ (8 * n - 1))
    (k : ℕ) : |(tbnK_dataBZ n).coeff k| < 2 ^ (8 * n - 1) := by
  rw [tbnK_aux_p_dataBZ_coeff]
  split_ifs with hk
  · exact hrow k hk
  · rw [abs_zero]
    positivity

/-- **(M10) Assembly.** If the finite check holds at `B = 2^{8N}` and the table rows have
height below `2^{8n-1}`, then the rows `n ≤ N` are the polynomials `B_n` of section 4. -/
theorem tbnK_rows_of_check (N : ℕ) (hN : N ≤ 15)
    (hchk : tbnK_checkAll ((2 ^ (8 * N) : ℕ) : ℤ) N
      (tbnK_rhoL ((2 ^ (8 * N) : ℕ) : ℤ) N) = true)
    (hdata : ∀ n ∈ Finset.Icc 1 N, ∀ k ∈ Finset.range (2 * n + 1),
      |IsingGalois.dataCoeff n k| < 2 ^ (8 * n - 1)) :
    ∀ n ∈ Finset.Icc 1 N, IsingGalois.dataB n = IsingGalois.Bpoly n := by
  intro n hn
  obtain ⟨h1, hnN⟩ := Finset.mem_Icc.1 hn
  set B : ℤ := ((2 ^ (8 * N) : ℕ) : ℤ) with hBdef
  have hB2 : (2 : ℤ) ^ (8 * n) ≤ B := by
    rw [hBdef]
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hB1 : B - 1 ≠ 0 := by
    have : (2 : ℤ) ≤ 2 ^ (8 * n) := le_self_pow₀ (by norm_num) (by omega)
    omega
  have hchk' : tbnK_chatL B (tbnK_rhoL B N) n = (B - 1) ^ n * tbnK_bhatL B n := by
    have h := List.all_eq_true.1 hchk (n - 1) (List.mem_range.2 (by omega))
    rw [Nat.sub_add_cancel h1] at h
    exact beq_iff_eq.1 h
  have key : (B - 1) ^ n * tbnK_bhatL B n =
      (B - 1) ^ n * (reflect (2 * n) (exAE_B n)).eval B := by
    rw [← hchk', tbnK_chatL_eq B N n hN hnN, ← tbnK_reflect_C_eval N n h1 hnN,
      tbnK_reflect_C_eq n h1, eval_mul, eval_pow, eval_sub, eval_X, eval_one]
  have hev := mul_left_cancel₀ (pow_ne_zero n hB1) key
  rw [tbnK_bhatL_eq] at hev
  have hpow : (2 : ℤ) ^ (8 * n - 1) + 2 ^ (8 * n - 1) = 2 ^ (8 * n) := by
    rw [← two_mul, ← pow_succ', Nat.sub_add_cancel (by omega)]
  have heq := tbnK_eq_of_eval_eq _ _ B (by positivity) (fun k ↦ by
    rw [coeff_reflect, coeff_reflect]
    have ha := tbnK_aux_p_dataBZ_coeff_lt n (hdata n hn) (revAt (2 * n) k)
    have hb := (exAF_height n h1 (revAt (2 * n) k)).2.2
    calc _ ≤ |(tbnK_dataBZ n).coeff (revAt (2 * n) k)| +
          |(exAE_B n).coeff (revAt (2 * n) k)| := abs_sub _ _
      _ < _ := by linarith) hev
  have hZ : tbnK_dataBZ n = exAE_B n := by simpa using congrArg (reflect (2 * n)) heq
  rw [tbnK_dataB_map, hZ, IsingGalois.ch_Bpoly_eq n h1]

end Ising3D
