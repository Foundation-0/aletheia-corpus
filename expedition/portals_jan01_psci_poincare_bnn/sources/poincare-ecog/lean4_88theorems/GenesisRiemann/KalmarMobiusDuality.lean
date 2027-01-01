import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Kalmár–Möbius Proper-Divisor Resolvent Duality & Genesis Parametric Deconvolution

Machine-checked Lean 4 formalization of `Laplace_Resonator_Primes_and_Riemann_v3.tex`
(Sections 3–4, Propositions 1–2) and Quarantine Proof of `Dead_Ends_and_Why_They_Failed.md` §3.1:
  - Kalmár ordered-factorization function `f(n)` (`factorisatio numerorum`, OEIS A074206)
  - Exact prime-power law `f(p^k) = 2^{k-1}` and non-multiplicativity witness `f(6) = 3 ≠ f(2)·f(3)`
  - Proposition 1(1a): Möbius resolvent identity `(I + T_div) v = e_1` (`v_n = μ(n) n^{-γ}`)
  - Proposition 1(1b): Kalmár resolvent identity `(I - T_div) u = e_1` (`u_n = f(n) n^{-γ}`)
  - Proposition 2: Genesis parametric deconvolution `(h_γ⁻¹ * (-∂_γ h_γ))(n) = n^{-γ} Λ(n)`
-/

namespace GenesisRiemann.KalmarMobius

open Finset BigOperators ArithmeticFunction

/-- Kalmár's ordered-factorization function (`f(1) = 1`, `f(n) = ∑_{d ∣ n, d < n} f(d)`). -/
def kalmarF : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    ∑ d ∈ (Nat.properDivisors (n + 2)).attach,
      kalmarF d.1
termination_by n => n
decreasing_by
  exact (Nat.mem_properDivisors.mp d.2).2

lemma kalmarF_one : kalmarF 1 = 1 := by rw [kalmarF]

lemma kalmarF_eq_sum_properDivisors {n : ℕ} (hn : 2 ≤ n) :
    kalmarF n = ∑ d ∈ Nat.properDivisors n, kalmarF d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [kalmarF]
  simpa using (Finset.sum_attach (Nat.properDivisors (m + 2)) kalmarF)

/-- For every prime `p`, `f(p) = 1`. -/
theorem kalmarF_prime {p : ℕ} (hp : Nat.Prime p) : kalmarF p = 1 := by
  rw [kalmarF_eq_sum_properDivisors hp.two_le, hp.properDivisors, Finset.sum_singleton, kalmarF_one]

/-- Helper: proper divisors of `p^k` (`p` prime) are exactly `{p^i | i < k}`. -/
lemma properDivisors_prime_pow {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
    Nat.properDivisors (p ^ k) = (Finset.range k).image (p ^ ·) := by
  ext d
  simp only [Nat.mem_properDivisors, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hdvd, hlt⟩
    rcases (Nat.dvd_prime_pow hp).mp hdvd with ⟨i, hik, rfl⟩
    refine ⟨i, ?_, rfl⟩
    rcases eq_or_lt_of_le hik with rfl | h
    · exact absurd hlt (lt_irrefl _)
    · exact h
  · rintro ⟨i, hik, rfl⟩
    exact ⟨Nat.pow_dvd_pow p hik.le, Nat.pow_lt_pow_right hp.one_lt hik⟩

/-- **Exact Prime-Power Law (`v3.tex` §3 & `Dead_Ends` §3.1):**
For every prime `p` and `k ≥ 1`, `f(p^k) = 2^{k - 1}` (refuting `f(p^k) = k!`). -/
theorem kalmarF_prime_pow {p : ℕ} (hp : Nat.Prime p) :
    ∀ {k : ℕ}, 1 ≤ k → kalmarF (p ^ k) = 2 ^ (k - 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hpk2 : 2 ≤ p ^ k := by
      have h1 : p ≤ p ^ k := by simpa using Nat.pow_le_pow_right hp.pos hk
      exact le_trans hp.two_le h1
    rw [kalmarF_eq_sum_properDivisors hpk2, properDivisors_prime_pow hp k]
    rw [Finset.sum_image]
    · rcases eq_or_lt_of_le hk with rfl | hk2
      · simp [kalmarF_one]
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk2
        -- k = m + 2, so range (m + 2) splits as {0} ∪ {1 .. m + 1}
        have hsum :
            ∑ x ∈ Finset.range (m + 2), kalmarF (p ^ x) =
              kalmarF (p ^ 0) + ∑ j ∈ Finset.range (m + 1), kalmarF (p ^ (j + 1)) := by
          rw [Finset.sum_range_succ']
          ring
        rw [hsum, pow_zero, kalmarF_one]
        have hterms :
            ∑ j ∈ Finset.range (m + 1), kalmarF (p ^ (j + 1)) =
              ∑ j ∈ Finset.range (m + 1), 2 ^ j := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          have hjlt : j + 1 < m + 2 := by
            have := Finset.mem_range.mp hj
            omega
          have hih := ih (j + 1) hjlt (by omega)
          simpa using hih
        rw [hterms]
        have hgeom : 1 + ∑ j ∈ Finset.range (m + 1), 2 ^ j = 2 ^ (m + 1) := by
          clear ih hsum hterms hpk2 hk hk2
          induction m with
          | zero => norm_num
          | succ r hr =>
            rw [Finset.sum_range_succ]
            have : 1 + (∑ j ∈ Finset.range (r + 1), 2 ^ j) + 2 ^ (r + 1) =
                2 ^ (r + 1) + 2 ^ (r + 1) := by linarith
            calc
              1 + ((∑ j ∈ Finset.range (r + 1), 2 ^ j) + 2 ^ (r + 1))
                  = 1 + (∑ j ∈ Finset.range (r + 1), 2 ^ j) + 2 ^ (r + 1) := by ring
              _ = 2 ^ (r + 1) + 2 ^ (r + 1) := this
              _ = 2 ^ (r + 2) := by ring
        simpa using hgeom
    · intro a _ b _ hab
      exact Nat.pow_right_injective hp.two_le hab

/-- Concrete evaluation `f(6) = 3` (`Dead_Ends` §3.1). -/
theorem kalmarF_six : kalmarF 6 = 3 := by
  have hpd : Nat.properDivisors 6 = {1, 2, 3} := by decide
  rw [kalmarF_eq_sum_properDivisors (by omega), hpd]
  simp [kalmarF_one, kalmarF_prime Nat.prime_two, kalmarF_prime Nat.prime_three]

/-- **Quarantine Proof (`Dead_Ends` §3.1):** Kalmár's `f(n)` is strictly non-multiplicative. -/
theorem kalmarF_not_multiplicative : kalmarF (2 * 3) ≠ kalmarF 2 * kalmarF 3 := by
  have h2 : kalmarF 2 = 1 := kalmarF_prime Nat.prime_two
  have h3 : kalmarF 3 = 1 := kalmarF_prime Nat.prime_three
  have h6 : kalmarF (2 * 3) = 3 := kalmarF_six
  rw [h6, h2, h3]
  decide

/-- **Proposition 1(1a) (`v3.tex`) — Möbius Resolvent Identity `(I + T_div) v = e_1`:**
Writing `v_n = μ(n) · n^{-γ}`, for every `n ≥ 1`, `v_n + ∑_{b ∣ n, b < n} (n / b)^{-γ} v_b = δ_{n, 1}`. -/
theorem mobius_resolvent_identity (gamma : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (moebius n : ℝ) * (n : ℝ) ^ (-gamma) +
      ∑ b ∈ Nat.properDivisors n,
        ((n / b : ℕ) : ℝ) ^ (-gamma) * ((moebius b : ℝ) * (b : ℝ) ^ (-gamma)) =
      if n = 1 then 1 else 0 := by
  have hfactor :
      ∑ b ∈ Nat.properDivisors n,
        ((n / b : ℕ) : ℝ) ^ (-gamma) * ((moebius b : ℝ) * (b : ℝ) ^ (-gamma)) =
      (n : ℝ) ^ (-gamma) * ∑ b ∈ Nat.properDivisors n, (moebius b : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro b hb
    have hbdvd : b ∣ n := (Nat.mem_properDivisors.mp hb).1
    have hb_pos : (0 : ℝ) < (b : ℝ) := by
      have : 0 < b := Nat.pos_of_dvd_of_pos hbdvd (by omega)
      positivity
    have hq_pos : (0 : ℝ) < ((n / b : ℕ) : ℝ) := by
      have : 0 < n / b := Nat.div_pos (Nat.le_of_dvd (by omega) hbdvd) (Nat.pos_of_dvd_of_pos hbdvd (by omega))
      positivity
    have hprod : ((n / b : ℕ) : ℝ) * (b : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hbdvd
    calc
      ((n / b : ℕ) : ℝ) ^ (-gamma) * ((moebius b : ℝ) * (b : ℝ) ^ (-gamma))
          = (moebius b : ℝ) * (((n / b : ℕ) : ℝ) ^ (-gamma) * (b : ℝ) ^ (-gamma)) := by ring
      _ = (moebius b : ℝ) * (((n / b : ℕ) : ℝ) * (b : ℝ)) ^ (-gamma) := by
            rw [← Real.mul_rpow hq_pos.le hb_pos.le]
      _ = (n : ℝ) ^ (-gamma) * (moebius b : ℝ) := by rw [hprod]; ring
  rw [hfactor]
  have hcomb :
      (moebius n : ℝ) * (n : ℝ) ^ (-gamma) +
        (n : ℝ) ^ (-gamma) * ∑ b ∈ Nat.properDivisors n, (moebius b : ℝ) =
      (n : ℝ) ^ (-gamma) * ∑ b ∈ Nat.divisors n, (moebius b : ℝ) := by
    have hsplit : Nat.divisors n = insert n (Nat.properDivisors n) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_insert, Nat.mem_properDivisors]
      constructor
      · rintro ⟨hdvd, _⟩
        rcases eq_or_lt_of_le (Nat.le_of_dvd (by omega) hdvd) with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hdvd, hlt⟩
      · rintro (rfl | ⟨hdvd, _⟩)
        · exact ⟨dvd_refl d, by omega⟩
        · exact ⟨hdvd, by omega⟩
    rw [hsplit, Finset.sum_insert (by simp [Nat.mem_properDivisors])]
    ring
  rw [hcomb]
  have hsum : ∑ b ∈ Nat.divisors n, (moebius b : ℝ) = if n = 1 then 1 else 0 := by
    have hz : (∑ b ∈ Nat.divisors n, moebius b : ℤ) = if n = 1 then 1 else 0 := by
      have hmul : (moebius * (zeta : ArithmeticFunction ℤ)) n = (1 : ArithmeticFunction ℤ) n :=
        congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun x y => moebius x * (zeta : ArithmeticFunction ℤ) y),
        ArithmeticFunction.one_apply] at hmul
      have hsimp : ∑ x ∈ n.divisors, moebius x * (zeta : ArithmeticFunction ℤ) (n / x) =
          ∑ x ∈ n.divisors, moebius x := by
        refine Finset.sum_congr rfl ?_
        intro x hx
        have hxd : x ∣ n := (Nat.mem_divisors.mp hx).1
        have hne : n / x ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) hxd) (Nat.pos_of_dvd_of_pos hxd (by omega))).ne'
        simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hne]
      rw [← hsimp, hmul]
    exact_mod_cast hz
  rw [hsum]
  split_ifs with h1
  · subst h1; simp
  · simp

/-- **Proposition 1(1b) (`v3.tex`) — Kalmár Resolvent Identity `(I - T_div) u = e_1`:**
Writing `u_n = f(n) · n^{-γ}`, for every `n ≥ 1`, `u_n - ∑_{b ∣ n, b < n} (n / b)^{-γ} u_b = δ_{n, 1}`. -/
theorem kalmar_resolvent_identity (gamma : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (kalmarF n : ℝ) * (n : ℝ) ^ (-gamma) -
      ∑ b ∈ Nat.properDivisors n,
        ((n / b : ℕ) : ℝ) ^ (-gamma) * ((kalmarF b : ℝ) * (b : ℝ) ^ (-gamma)) =
      if n = 1 then 1 else 0 := by
  have hfactor :
      ∑ b ∈ Nat.properDivisors n,
        ((n / b : ℕ) : ℝ) ^ (-gamma) * ((kalmarF b : ℝ) * (b : ℝ) ^ (-gamma)) =
      (n : ℝ) ^ (-gamma) * ∑ b ∈ Nat.properDivisors n, (kalmarF b : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro b hb
    have hbdvd : b ∣ n := (Nat.mem_properDivisors.mp hb).1
    have hb_pos : (0 : ℝ) < (b : ℝ) := by
      have : 0 < b := Nat.pos_of_dvd_of_pos hbdvd (by omega)
      positivity
    have hq_pos : (0 : ℝ) < ((n / b : ℕ) : ℝ) := by
      have : 0 < n / b := Nat.div_pos (Nat.le_of_dvd (by omega) hbdvd) (Nat.pos_of_dvd_of_pos hbdvd (by omega))
      positivity
    have hprod : ((n / b : ℕ) : ℝ) * (b : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hbdvd
    calc
      ((n / b : ℕ) : ℝ) ^ (-gamma) * ((kalmarF b : ℝ) * (b : ℝ) ^ (-gamma))
          = (kalmarF b : ℝ) * (((n / b : ℕ) : ℝ) ^ (-gamma) * (b : ℝ) ^ (-gamma)) := by ring
      _ = (kalmarF b : ℝ) * (((n / b : ℕ) : ℝ) * (b : ℝ)) ^ (-gamma) := by
            rw [← Real.mul_rpow hq_pos.le hb_pos.le]
      _ = (n : ℝ) ^ (-gamma) * (kalmarF b : ℝ) := by rw [hprod]; ring
  rw [hfactor]
  by_cases h1 : n = 1
  · subst h1
    simp [kalmarF_one]
  · have hn2 : 2 ≤ n := by omega
    rw [if_neg h1, kalmarF_eq_sum_properDivisors hn2]
    push_cast
    ring

/-- **Proposition 2 (`v3.tex`) — Genesis Parametric Deconvolution `Λ_γ(n) = n^{-γ} Λ(n)`:**
`(h_γ⁻¹ * (-∂_γ h_γ))(n) = ∑_{d ∣ n} μ(d) d^{-γ} (n/d)^{-γ} ln(n/d) = n^{-γ} Λ(n)`. -/
theorem genesis_parametric_deconvolution (gamma : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ Nat.divisors n,
        ((moebius d : ℝ) * (d : ℝ) ^ (-gamma)) *
          (((n / d : ℕ) : ℝ) ^ (-gamma) * Real.log ((n / d : ℕ) : ℝ)) =
      (n : ℝ) ^ (-gamma) * ArithmeticFunction.vonMangoldt n := by
  have hfactor :
      ∑ d ∈ Nat.divisors n,
          ((moebius d : ℝ) * (d : ℝ) ^ (-gamma)) *
            (((n / d : ℕ) : ℝ) ^ (-gamma) * Real.log ((n / d : ℕ) : ℝ)) =
        (n : ℝ) ^ (-gamma) *
          ∑ d ∈ Nat.divisors n, (moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro d hd
    have hddvd : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      have : 0 < d := Nat.pos_of_dvd_of_pos hddvd (by omega)
      positivity
    have hq_pos : (0 : ℝ) < ((n / d : ℕ) : ℝ) := by
      have : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hddvd) (Nat.pos_of_dvd_of_pos hddvd (by omega))
      positivity
    have hprod : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hddvd
    calc
      ((moebius d : ℝ) * (d : ℝ) ^ (-gamma)) *
          (((n / d : ℕ) : ℝ) ^ (-gamma) * Real.log ((n / d : ℕ) : ℝ))
          = ((d : ℝ) ^ (-gamma) * ((n / d : ℕ) : ℝ) ^ (-gamma)) *
              ((moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ)) := by ring
      _ = ((d : ℝ) * ((n / d : ℕ) : ℝ)) ^ (-gamma) *
              ((moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ)) := by
            rw [← Real.mul_rpow hd_pos.le hq_pos.le]
      _ = (n : ℝ) ^ (-gamma) * ((moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ)) := by
            rw [hprod]
  rw [hfactor]
  congr 1
  have hmul : (((moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) * ArithmeticFunction.log) n =
      ArithmeticFunction.vonMangoldt n :=
    congrArg (fun f : ArithmeticFunction ℝ => f n) ArithmeticFunction.moebius_mul_log_eq_vonMangoldt
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (f := fun x y => ((moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) x * ArithmeticFunction.log y)] at hmul
  simpa [ArithmeticFunction.intCoe_apply, ArithmeticFunction.log_apply] using hmul

end GenesisRiemann.KalmarMobius
