import Ising.PaperII.Automata.DigitSeries.Definitions
import Ising.PaperII.Cubic.AnalyticPressure.Main

/-!
# Stage AQ, part 3: exact reconstruction from finite residue recursions

Section `bulk:exact-reconstruction` of `manuscript/cubic_ising_ams.tex` (tex 3390-3473).

* The residues `r_p(n)` of the distinguished state functions (`cubAQ_r`, stage AO's state system
  of `n ↦ E_n mod 2^p`): `0 ≤ r_p(n) < 2^p`, `r_p(n) ≡ E_n (mod 2^p)`, and they are the unique
  such integers (`cubAQ_residue_defs`, I85); the case formula of `bal_{2^p}` (`cubAQ_bal_spec`).
* The finite-precision reconstruction `bulk:recovery` (I86, `cubAQ_thm_recovery`): with
  `π(n) = 6n + 6`, `h_n = bal_{2^{π(n)}}(r_{π(n)}(n+1))`; hence the reconstructions of `H₃`,
  `F₃` and `G₃ = exp F₃`. The proof is the paper's: `h_n ∈ ℤ` (stage AB),
  `h_n ≡ r_{π(n)}(n+1) (mod 2^{π(n)})` (`h_n = E_{n+1}`), and `|h_n| < 2^{6n+5} = 2^{π(n)-1}`
  (stage AF, eq. `bulk:energy-coefficient-bound`); an integer in `(-2^{q-1}, 2^{q-1})` is its
  balanced residue modulo `2^q` (`cubAQ_bal_emod`).
* "Each coefficient is obtained by a finite deterministic calculation" is formalised as explicit
  formulas (convention G6): `h_n` is the balanced residue of the output of the explicit finite
  state system at precision `π(n)` (state set of size `≤ cubAO_EBound (π(n))`) read along the
  binary digits of `n + 1`; `[z^{n+1}] F₃ = h_n/(n+1)`; and `[z^m] G₃` is a finite sum
  `Σ_{k ≤ m} (k!)⁻¹ [z^m] F_m(z)^k` of a polynomial `F_m` (`cubAQ_Fpoly m`) built from the
  reconstructed values `h_0, …, h_{m-1}` (`cubAQ_coeff_G3`).

No coefficient is evaluated: every statement is quantified over `n` (and `p`, `m`).
-/

set_option autoImplicit false

namespace Ising3D

open PowerSeries

/-! ## The residues `r_p(n)` and the balanced residue -/

/-- `r_p(n) = ⟨E_n⟩_p`. -/
theorem cubAQ_r_eq (p n : ℕ) : cubAQ_r p n = cubAQ_rep p (cubAO_Eint n) := by
  rw [cubAQ_r, cubAQ_stateFun_E, cubAO_Emod, cubAQ_val_intCast]

/-- `r_p(n + 1) = ⟨h_n⟩_p` (`E_{n+1} = h_n`). -/
theorem cubAQ_r_succ (p n : ℕ) : cubAQ_r p (n + 1) = cubAQ_rep p (cubAO_hint n) := by
  rw [cubAQ_r_eq, ← cubAO_hint_eq]

/-- **Definitions of Section `bulk:exact-reconstruction` (I85, tex 3393-3400).** For the
distinguished state `s_p` and state functions `e_{p,s}` of the state system of stage AO:
the output `e_{p,s_p}(n)` is the residue of `E_n` in `R_p = ℤ/2^pℤ`; `r_p(n)` is a
representative of it; `0 ≤ r_p(n) < 2^p` and `r_p(n) ≡ E_n (mod 2^p)`; and `r_p(n)` is the
only integer with these two properties (it is the least nonnegative representative). -/
theorem cubAQ_residue_defs (p n : ℕ) :
    cubAP_stateFun (cubAO_delta (cubAO_ESys p)) (cubAO_ESys p).out (cubAO_EInit p) n =
      cubAO_Emod p n ∧
    ((cubAQ_r p n : ℕ) : ZMod (2 ^ p)) =
      cubAP_stateFun (cubAO_delta (cubAO_ESys p)) (cubAO_ESys p).out (cubAO_EInit p) n ∧
    cubAQ_r p n < 2 ^ p ∧
    (∀ k : ℤ, cubAB_E n = k → (cubAQ_r p n : ℤ) ≡ k [ZMOD 2 ^ p]) ∧
    (∀ k r : ℤ, cubAB_E n = k → 0 ≤ r → r < 2 ^ p → r ≡ k [ZMOD 2 ^ p] →
      r = cubAQ_r p n) := by
  have hk : ∀ k : ℤ, cubAB_E n = k → k = cubAO_Eint n := fun k hk ↦ by
    exact_mod_cast hk.symm.trans (cubAO_Eint_spec n)
  refine ⟨congrFun (cubAQ_stateFun_E p) n, ZMod.natCast_zmod_val _, ?_, fun k h ↦ ?_,
    fun k r h hr0 hr1 hrk ↦ ?_⟩
  · rw [cubAQ_r_eq]
    exact cubAQ_rep_lt p _
  · rw [hk k h, cubAQ_r_eq, cubAQ_rep_cast]
    exact Int.mod_modEq _ _
  · rw [hk k h] at hrk
    rw [cubAQ_r_eq, cubAQ_rep_cast, ← Int.emod_eq_of_lt hr0 hr1]
    exact hrk

/-- **The balanced residue** (tex 3402-3410): `bal_{2^p}(r) = r` for `0 ≤ r < 2^{p-1}` and
`bal_{2^p}(r) = r - 2^p` for `2^{p-1} ≤ r < 2^p`; for `p ≥ 1` and `0 ≤ r < 2^p` it is a
representative of `r` modulo `2^p` in `[-2^{p-1}, 2^{p-1})`. -/
theorem cubAQ_bal_spec (p : ℕ) (r : ℤ) :
    (0 ≤ r → r < 2 ^ (p - 1) → cubAQ_bal p r = r) ∧
    (2 ^ (p - 1) ≤ r → r < 2 ^ p → cubAQ_bal p r = r - 2 ^ p) ∧
    (1 ≤ p → 0 ≤ r → r < 2 ^ p →
      cubAQ_bal p r ≡ r [ZMOD 2 ^ p] ∧ -2 ^ (p - 1) ≤ cubAQ_bal p r ∧
        cubAQ_bal p r < 2 ^ (p - 1)) := by
  refine ⟨fun _ h ↦ by simp [cubAQ_bal, h], fun h _ ↦ by simp [cubAQ_bal, not_lt.mpr h],
    fun hp h0 h1 ↦ ?_⟩
  have h2 : (2 : ℤ) ^ p = 2 * 2 ^ (p - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  by_cases h : r < 2 ^ (p - 1)
  · have hb : cubAQ_bal p r = r := by simp [cubAQ_bal, h]
    rw [hb]
    exact ⟨Int.ModEq.refl _, by linarith, h⟩
  · have hb : cubAQ_bal p r = r - 2 ^ p := by simp [cubAQ_bal, h]
    rw [hb]
    refine ⟨?_, by linarith, by linarith⟩
    rw [Int.ModEq, Int.sub_emod_right]

/-- An integer `a` with `|a| < 2^{q-1}` (`q ≥ 1`) is the balanced residue of `a mod 2^q`
(proof of Theorem `bulk:recovery`, tex 3452-3455). -/
theorem cubAQ_bal_emod {q : ℕ} (hq : 1 ≤ q) (a : ℤ) (ha : |a| < 2 ^ (q - 1)) :
    cubAQ_bal q (a % 2 ^ q) = a := by
  have h2 : (2 : ℤ) ^ q = 2 * 2 ^ (q - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hpos : (0 : ℤ) < 2 ^ (q - 1) := by positivity
  obtain ⟨hlo, hhi⟩ := abs_lt.mp ha
  rcases le_or_gt 0 a with h | h
  · rw [Int.emod_eq_of_lt h (by rw [h2]; linarith)]
    simp [cubAQ_bal, hhi]
  · have hmod : a % 2 ^ q = a + 2 ^ q := by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt (by rw [h2]; linarith) (by linarith)]
    rw [hmod]
    have hn : ¬ (a + 2 ^ q < 2 ^ (q - 1)) := by
      rw [h2]
      linarith
    simp [cubAQ_bal, hn]

/-! ## The reconstruction -/

/-- `|h_n| < 2^{6n+5}` for the integer `h_n` (eq. `bulk:energy-coefficient-bound`, stage AF). -/
theorem cubAQ_hint_abs_lt (n : ℕ) : |cubAO_hint n| < 2 ^ (6 * n + 5) := by
  have h1 := cubAF_abs_h_le n
  have h2 := cubAF_bd_lt n
  rw [cubAO_hint_spec, Rat.cast_intCast] at h1
  have h3 : |((cubAO_hint n : ℤ) : ℝ)| < 2 ^ (6 * n + 5) := lt_of_le_of_lt h1 h2
  rw [← Int.cast_abs] at h3
  exact_mod_cast h3

/-- `π(n) - 1 = 6n + 5`. -/
theorem cubAQ_pi_sub_one (n : ℕ) : cubAQ_pi n - 1 = 6 * n + 5 := by
  unfold cubAQ_pi
  omega

/-- **Equation `bulk:recovery-eq`**: `h_n = bal_{2^{π(n)}}(r_{π(n)}(n+1))`. -/
theorem cubAQ_h_eq_bal (n : ℕ) :
    cubAB_h n = (cubAQ_bal (cubAQ_pi n) (cubAQ_r (cubAQ_pi n) (n + 1)) : ℚ) := by
  have hq : 1 ≤ cubAQ_pi n := by
    unfold cubAQ_pi
    omega
  have ha : |cubAO_hint n| < 2 ^ (cubAQ_pi n - 1) := by
    rw [cubAQ_pi_sub_one]
    exact cubAQ_hint_abs_lt n
  rw [cubAQ_r_succ, cubAQ_rep_cast, cubAQ_bal_emod hq _ ha, cubAO_hint_spec]

/-- Equation `bulk:reconstructed-pressure`: `H₃(z) = Σ_n zⁿ bal_{2^{π(n)}}(r_{π(n)}(n+1))`. -/
theorem cubAQ_H3_eq :
    cubAB_H3 = PowerSeries.mk fun n ↦
      (cubAQ_bal (cubAQ_pi n) (cubAQ_r (cubAQ_pi n) (n + 1)) : ℚ) := by
  ext n
  rw [PowerSeries.coeff_mk, ← cubAQ_h_eq_bal]
  rfl

/-- Equation `bulk:reconstructed-integral`:
`F₃(z) = Σ_n z^{n+1}/(n+1) · bal_{2^{π(n)}}(r_{π(n)}(n+1))`. -/
theorem cubAQ_F3_eq :
    cubAB_F3 = PowerSeries.X * PowerSeries.mk fun n ↦
      (cubAQ_bal (cubAQ_pi n) (cubAQ_r (cubAQ_pi n) (n + 1)) : ℚ) / ((n : ℚ) + 1) := by
  rw [cubAB_F3_eq_sum]
  congr 2
  funext n
  rw [cubAQ_h_eq_bal]

/-- `G₃ = exp F₃` with the reconstructed `F₃`. -/
theorem cubAQ_G3_eq :
    cubAB_G3 = (PowerSeries.exp ℚ).subst (PowerSeries.X * PowerSeries.mk fun n ↦
      (cubAQ_bal (cubAQ_pi n) (cubAQ_r (cubAQ_pi n) (n + 1)) : ℚ) / ((n : ℚ) + 1)) := by
  rw [cubAB_G3, cubAQ_F3_eq]

/-! ## Finite calculations -/

/-- The canonical binary word of `n` has value `n`. -/
theorem cubAQ_digitVal_bits (n : ℕ) : cubAP_digitVal (cubAP_bits n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [cubAP_st_bits_zero]
      rfl
    · rw [cubAP_st_bits_ne_zero n hn.ne', cubAP_digitVal, ih (n / 2) (by omega)]
      simp only
      omega

/-- The polynomial `F_m(z) = Σ_{i<m} bal_{2^{π(i)}}(r_{π(i)}(i+1))/(i+1) · z^{i+1}`: the
truncation of the reconstructed `F₃` below degree `m + 1`. -/
noncomputable def cubAQ_Fpoly (m : ℕ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range m, Polynomial.monomial (i + 1)
    ((cubAQ_bal (cubAQ_pi i) (cubAQ_r (cubAQ_pi i) (i + 1)) : ℚ) / ((i : ℚ) + 1))

/-- `F_m` is the truncation of `F₃` below degree `m + 1`. -/
theorem cubAQ_trunc_F3 (m : ℕ) : PowerSeries.trunc (m + 1) cubAB_F3 = cubAQ_Fpoly m := by
  ext i
  rw [PowerSeries.coeff_trunc, cubAQ_Fpoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  cases i with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, cubAB_constantCoeff_F3]
  | succ i =>
    rw [cubAQ_F3_eq, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
    simp only [Nat.add_right_cancel_iff, Finset.sum_ite_eq', Finset.mem_range,
      Nat.add_lt_add_iff_right]

/-- **`[z^m] G₃` is a finite calculation**: `[z^m] G₃ = Σ_{k=0}^{m} (k!)⁻¹ [z^m] F_m(z)^k`, which
uses only the reconstructed coefficients of `F₃` of degree `≤ m` (tex 3468-3472; `F₃(0) = 0`). -/
theorem cubAQ_coeff_G3 (m : ℕ) :
    PowerSeries.coeff m cubAB_G3 =
      ∑ k ∈ Finset.range (m + 1), ((k.factorial : ℚ))⁻¹ * (cubAQ_Fpoly m ^ k).coeff m := by
  have hs : PowerSeries.HasSubst cubAB_F3 :=
    PowerSeries.HasSubst.of_constantCoeff_zero' cubAB_constantCoeff_F3
  have hF : ∃ G : PowerSeries ℚ, cubAB_F3 = PowerSeries.X * G :=
    ⟨_, cubAB_F3_eq_sum⟩
  obtain ⟨G, hG⟩ := hF
  have hvan : ∀ k, m < k → PowerSeries.coeff m (cubAB_F3 ^ k) = 0 := by
    intro k hk
    rw [hG, mul_pow, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  have htr : ∀ k, PowerSeries.coeff m (cubAB_F3 ^ k) = (cubAQ_Fpoly m ^ k).coeff m := by
    intro k
    have h1 : PowerSeries.coeff m (cubAB_F3 ^ k) =
        (PowerSeries.trunc (m + 1) (cubAB_F3 ^ k)).coeff m := by
      rw [PowerSeries.coeff_trunc, ite_eq_left (Nat.lt_succ_self m)]
    rw [h1, ← PowerSeries.trunc_trunc_pow, PowerSeries.coeff_trunc,
      ite_eq_left (Nat.lt_succ_self m),
      cubAQ_trunc_F3, ← Polynomial.coe_pow, Polynomial.coeff_coe]
  rw [cubAB_G3, PowerSeries.coeff_subst' hs,
    finsum_eq_sum_of_support_subset (s := Finset.range (m + 1))]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PowerSeries.coeff_exp, htr, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply,
      one_div]
  · intro k hk
    rw [Function.mem_support] at hk
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact hk (by rw [hvan k (by omega), smul_zero])

/-! ## Final statement -/

/-- **Finite-precision reconstruction, Theorem `bulk:recovery` (I86, tex 3412-3473).** Put
`π(n) = 6n + 6` (`cubAQ_pi`). Then, for every `n ≥ 0`,
`h_n = bal_{2^{π(n)}}(r_{π(n)}(n+1))` (eq. `bulk:recovery-eq`); in particular
`H₃(z) = Σ_n zⁿ bal_{2^{π(n)}}(r_{π(n)}(n+1))`,
`F₃(z) = Σ_n z^{n+1}/(n+1) · bal_{2^{π(n)}}(r_{π(n)}(n+1))` and `G₃ = exp F₃`.
Each coefficient is given by a finite deterministic calculation (formalised as explicit formulas,
convention G6): `h_n` is the balanced residue of the output `c_{π(n)}(s^{(ℓ)})` of the explicit
finite state system of precision `π(n)` (stage AO; its state set has at most
`cubAO_EBound (π(n))` elements) after reading the `ℓ` binary digits of `n + 1`
(`cubAP_bits (n + 1)`, a word of value `n + 1`) from `s_{π(n)}`; `[z^{n+1}] F₃ = h_n/(n+1)`,
`[z⁰] F₃ = 0`; and `[z^m] G₃ = Σ_{k ≤ m} (k!)⁻¹ [z^m] F_m(z)^k` with the polynomial
`F_m = Σ_{i<m} bal_{2^{π(i)}}(r_{π(i)}(i+1))/(i+1) · z^{i+1}` (`cubAQ_Fpoly`). -/
theorem cubAQ_thm_recovery :
    (∀ n, cubAB_h n = (cubAQ_bal (cubAQ_pi n) (cubAQ_r (cubAQ_pi n) (n + 1)) : ℚ)) ∧
    cubAB_H3 = PowerSeries.mk (fun n ↦
      (cubAQ_bal (cubAQ_pi n) (cubAQ_r (cubAQ_pi n) (n + 1)) : ℚ)) ∧
    cubAB_F3 = PowerSeries.X * PowerSeries.mk (fun n ↦
      (cubAQ_bal (cubAQ_pi n) (cubAQ_r (cubAQ_pi n) (n + 1)) : ℚ) / ((n : ℚ) + 1)) ∧
    cubAB_G3 = (PowerSeries.exp ℚ).subst (PowerSeries.X * PowerSeries.mk fun n ↦
      (cubAQ_bal (cubAQ_pi n) (cubAQ_r (cubAQ_pi n) (n + 1)) : ℚ) / ((n : ℚ) + 1)) ∧
    (∀ n, cubAB_h n = (cubAQ_bal (cubAQ_pi n) ((cubAO_ESys (cubAQ_pi n)).out
        (cubAP_run (cubAO_delta (cubAO_ESys (cubAQ_pi n))) (cubAP_bits (n + 1))
          (cubAO_EInit (cubAQ_pi n)))).val : ℚ) ∧
      cubAP_digitVal (cubAP_bits (n + 1)) = n + 1 ∧
      Nat.card (cubAO_EState (cubAQ_pi n)) ≤ cubAO_EBound (cubAQ_pi n)) ∧
    PowerSeries.coeff 0 cubAB_F3 = 0 ∧
    (∀ n, PowerSeries.coeff (n + 1) cubAB_F3 =
      (cubAQ_bal (cubAQ_pi n) (cubAQ_r (cubAQ_pi n) (n + 1)) : ℚ) / ((n : ℚ) + 1)) ∧
    (∀ m, PowerSeries.coeff m cubAB_G3 =
      ∑ k ∈ Finset.range (m + 1), ((k.factorial : ℚ))⁻¹ * (cubAQ_Fpoly m ^ k).coeff m) := by
  refine ⟨cubAQ_h_eq_bal, cubAQ_H3_eq, cubAQ_F3_eq, cubAQ_G3_eq, fun n ↦
    ⟨cubAQ_h_eq_bal n, cubAQ_digitVal_bits (n + 1), cubAO_EState_card_le _⟩, ?_, fun n ↦ ?_,
    cubAQ_coeff_G3⟩
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, cubAB_constantCoeff_F3]
  · rw [cubAQ_F3_eq, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]

end Ising3D
