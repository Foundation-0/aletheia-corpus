import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Method 2 Divisor Resonator Φ(n) — Exact Prime Zero-Nodes & Uniform Gap

Formalization of `Laplace_Resonator_Primes_and_Riemann_v3.tex` (Section 2 & Section 5):
  - Theorem 1: Exact prime detection `Φ(n) = 0 ↔ Nat.Prime n` for all `n ≥ 2`, `K > 0`, `æ, β : ℝ`
  - Theorem 1(2): Algebraic divisor-power sum reduction `Φ(n) = K^æ (2π)^{-γ} ∑_{d ∣ n, 2 ≤ d ≤ √n} d^γ`
  - Proposition 4(3): Uniform composite gap `Φ(n) ≥ K^æ π^{-γ} > 0` for `γ ≥ 0`

Strictly independent of any fine-structure constant (`α`) content; retains authentic `æ` notation.
Machine-checked with Lean 4.33.1 + Mathlib4 (`0df444a360eaa60ab8c11dca51a86af692955474`), zero `sorry`s.
-/

namespace GenesisRiemann.Method2

open Finset BigOperators

/-- Normalized divisor comb kernel `C_d(n) = 1_{d ∣ n}` (real evaluation of `(1/d) ∑_{r=0}^{d-1} e^{i 2π r n / d}`). -/
noncomputable def combKernel (d n : ℕ) : ℝ :=
  if d ∣ n then 1 else 0

/-- Genesis Unity Operator channel weight `W_d = |H(i · 2π / d)| = K^æ · (2π / d)^{-γ}` with `γ = æ · β / 2`. -/
noncomputable def channelWeight (K ae beta : ℝ) (d : ℕ) : ℝ :=
  let gamma : ℝ := ae * beta / 2
  K ^ ae * (2 * Real.pi / (d : ℝ)) ^ (-gamma)

/-- Method 2 Local Resonator Field `Φ(n) = ∑_{d = 2}^{⌊√n⌋} W_d · C_d(n)`. -/
noncomputable def method2Field (K ae beta : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 2 (Nat.sqrt n), channelWeight K ae beta d * combKernel d n

lemma channelWeight_pos {K ae beta : ℝ} (hK : 0 < K) {d : ℕ} (hd : 0 < d) :
    0 < channelWeight K ae beta d := by
  unfold channelWeight
  have hpi : 0 < 2 * Real.pi / (d : ℝ) := by
    positivity
  exact mul_pos (Real.rpow_pos_of_pos hK ae) (Real.rpow_pos_of_pos hpi _)

lemma combKernel_nonneg (d n : ℕ) : 0 ≤ combKernel d n := by
  unfold combKernel
  split_ifs <;> norm_num

/-- Every summand of `Φ(n)` is non-negative for `K > 0`. -/
theorem method2Field_nonneg {K ae beta : ℝ} (hK : 0 < K) (n : ℕ) :
    0 ≤ method2Field K ae beta n := by
  unfold method2Field
  apply Finset.sum_nonneg
  intro d hd
  have hd_pos : 0 < d := by
    have h2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
    omega
  exact mul_nonneg (channelWeight_pos hK hd_pos).le (combKernel_nonneg d n)

/-- Elementary arithmetic bridge: `n ≥ 2` is prime iff it has no divisor in `[2, ⌊√n⌋]`. -/
lemma prime_iff_no_divisor_le_sqrt {n : ℕ} (hn : 2 ≤ n) :
    Nat.Prime n ↔ ∀ d ∈ Finset.Icc 2 (Nat.sqrt n), ¬(d ∣ n) := by
  constructor
  · intro hp d hd hdvd
    have h2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
    have hsq : d ≤ Nat.sqrt n := (Finset.mem_Icc.mp hd).2
    have hlt : d < n := by
      have hmul : d * d ≤ n := Nat.le_sqrt.mp hsq
      nlinarith
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
  · intro hno
    rw [Nat.prime_def_lt']
    refine ⟨hn, ?_⟩
    intro d hd2 hdn hdvd
    obtain ⟨k, hk⟩ := hdvd
    by_cases hle : d ≤ Nat.sqrt n
    · exact hno d (Finset.mem_Icc.mpr ⟨hd2, hle⟩) ⟨k, hk⟩
    · have hk2 : 2 ≤ k := by
        by_contra hklt
        have hk1 : k ≤ 1 := by omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl <;> nlinarith
      have hksq : k ≤ Nat.sqrt n := by
        rw [Nat.le_sqrt]
        have hd_gt : Nat.sqrt n < d := by omega
        have hdd : n < d * d := by
          have := Nat.lt_succ_sqrt n
          nlinarith
        nlinarith
      exact hno k (Finset.mem_Icc.mpr ⟨hk2, hksq⟩) ⟨d, by linarith⟩

/-- **Theorem 1(1) (`v3.tex`) — Exact Parameter-Invariant Prime Detection:**
For every integer `n ≥ 2` and every `K > 0`, `æ, β ∈ ℝ`, `Φ(n) = 0 ↔ Nat.Prime n`. -/
theorem method2_eq_zero_iff_prime {K ae beta : ℝ} (hK : 0 < K) {n : ℕ} (hn : 2 ≤ n) :
    method2Field K ae beta n = 0 ↔ Nat.Prime n := by
  rw [prime_iff_no_divisor_le_sqrt hn]
  unfold method2Field
  rw [Finset.sum_eq_zero_iff_of_nonneg]
  · constructor
    · intro hzero d hd hdvd
      have hterm := hzero d hd
      have hd_pos : 0 < d := by
        have := (Finset.mem_Icc.mp hd).1
        omega
      have hw : 0 < channelWeight K ae beta d := channelWeight_pos hK hd_pos
      unfold combKernel at hterm
      rw [if_pos hdvd, mul_one] at hterm
      exact hw.ne' hterm
    · intro hno d hd
      unfold combKernel
      rw [if_neg (hno d hd), mul_zero]
  · intro d hd
    have hd_pos : 0 < d := by
      have := (Finset.mem_Icc.mp hd).1
      omega
    exact mul_nonneg (channelWeight_pos hK hd_pos).le (combKernel_nonneg d n)

/-- **Theorem 1(2) (`v3.tex`) — Algebraic Divisor-Power Sum Reduction:**
`Φ(n) = K^æ · (2π)^{-γ} · ∑_{d ∈ [2, √n], d ∣ n} d^γ`. -/
theorem method2_divisor_sum {K ae beta : ℝ} (n : ℕ) :
    let gamma : ℝ := ae * beta / 2
    method2Field K ae beta n =
      K ^ ae * (2 * Real.pi) ^ (-gamma) *
        ∑ d ∈ (Finset.Icc 2 (Nat.sqrt n)).filter (· ∣ n), (d : ℝ) ^ gamma := by
  intro gamma
  unfold method2Field channelWeight combKernel
  dsimp only
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro d hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : 2 ≤ d := (Finset.mem_Icc.mp hd).1
    positivity
  split_ifs with hdvd
  · rw [mul_one, Real.div_rpow (by positivity) hd_pos.le, Real.rpow_neg hd_pos.le,
      div_eq_mul_inv, inv_inv]
    ring
  · ring

/-- **Proposition 4(3) (`v3.tex`) — Scale-Independent Uniform Composite Gap:**
Whenever `γ = æ·β/2 ≥ 0` and `n ≥ 2` is composite, `Φ(n) ≥ K^æ · π^{-γ} > 0`. -/
theorem method2_uniform_gap {K ae beta : ℝ} (hK : 0 < K) (hgamma : 0 ≤ ae * beta / 2)
    {n : ℕ} (hn : 2 ≤ n) (hcomp : ¬Nat.Prime n) :
    K ^ ae * Real.pi ^ (-(ae * beta / 2)) ≤ method2Field K ae beta n := by
  have hex : ∃ d ∈ Finset.Icc 2 (Nat.sqrt n), d ∣ n := by
    by_contra hall
    push Not at hall
    exact hcomp ((prime_iff_no_divisor_le_sqrt hn).mpr hall)
  rcases hex with ⟨d, hd, hdvd⟩
  have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
  have hsingle : channelWeight K ae beta d * combKernel d n ≤ method2Field K ae beta n := by
    unfold method2Field
    refine Finset.single_le_sum
      (f := fun x => channelWeight K ae beta x * combKernel x n) (fun x hx => ?_) hd
    have hx_pos : 0 < x := by
      have := (Finset.mem_Icc.mp hx).1
      omega
    exact mul_nonneg (channelWeight_pos hK hx_pos).le (combKernel_nonneg x n)
  unfold combKernel at hsingle
  rw [if_pos hdvd, mul_one] at hsingle
  refine le_trans ?_ hsingle
  unfold channelWeight
  have hKa : 0 ≤ K ^ ae := (Real.rpow_pos_of_pos hK ae).le
  refine mul_le_mul_of_nonneg_left ?_ hKa
  have hfrac : 2 * Real.pi / (d : ℝ) ≤ Real.pi := by
    have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hfrac_pos : 0 < 2 * Real.pi / (d : ℝ) := by
    have : (0 : ℝ) < (d : ℝ) := by positivity
    positivity
  rw [Real.rpow_neg Real.pi_pos.le, Real.rpow_neg hfrac_pos.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hfrac_pos _)
    (Real.rpow_le_rpow hfrac_pos.le hfrac hgamma)

end GenesisRiemann.Method2
