import Ising.Shared.DifferentialEquations.Frobenius.Definitions

/-!
# The Frobenius recursion and its majorant (stage G2, sequence level)

For a double sequence `a j k` (in the application: the `k`-th Taylor coefficient of the
coefficient `m_j` of a `θ`-operator of order `n`) put `P_k(x) = Σ_{j ≤ n} a j k x^j`
(`frobSeqPoly`).  A formal series `s^λ Σ_N H_N s^N` is mapped by the operator to
`s^λ Σ_N (Σ_{k ≤ N} P_k(λ + N - k) H_{N-k}) s^N`.  This file solves the resulting recursion
against a right-hand side `b` when `P_0(λ + N) ≠ 0` for all `N ≥ 1`, and bounds the solution
geometrically (explicit majorant).  No function theory is involved.
-/

open Polynomial Filter Topology

namespace Ising3D

/-- `P_k(x) = Σ_{j ≤ n} a j k · x^j`: the polynomial built from the `k`-th coefficients. -/
noncomputable def frobSeqPoly (a : ℕ → ℕ → ℝ) (n k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), a j k * x ^ j

/-- The Frobenius coefficient sequence (F.3): `H 0 = c` and
`H (N + 1) = (b (N + 1) - Σ_{k ≤ N} P_{k+1}(λ + (N - k)) H (N - k)) / P_0(λ + (N + 1))`. -/
noncomputable def frob_coeffSeq_seq (a : ℕ → ℕ → ℝ) (n : ℕ) (b : ℕ → ℝ) (lam c : ℝ) :
    ℕ → ℝ
  | 0 => c
  | N + 1 => (b (N + 1) - ∑ k ∈ Finset.range (N + 1), frobSeqPoly a n (k + 1)
      (lam + ((N - k : ℕ) : ℝ)) * frob_coeffSeq_seq a n b lam c (N - k)) /
      frobSeqPoly a n 0 (lam + ((N + 1 : ℕ) : ℝ))

/-- **F.1.** If `a n 0 ≠ 0` and `P_0(λ + N) ≠ 0` for all `N ≥ 1`, then `|P_0(λ + N)|` grows like
`(1 + |λ| + N)^n`: there is `D ≥ 0` with `(1 + |λ| + N)^n ≤ D |P_0(λ + N)|` for all `N ≥ 1`. -/
theorem frob_coeffSeq_lower (a : ℕ → ℕ → ℝ) (n : ℕ) (lam : ℝ) (hlead : a n 0 ≠ 0)
    (hres : ∀ N : ℕ, 1 ≤ N → frobSeqPoly a n 0 (lam + N) ≠ 0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ N : ℕ, 1 ≤ N →
      (1 + |lam| + N) ^ n ≤ D * |frobSeqPoly a n 0 (lam + N)| := by
  set p : ℝ[X] := frobIndicial (fun j _ ↦ a j 0) n with hp_def
  have hp : ∀ x, p.eval x = frobSeqPoly a n 0 x := fun x ↦ by
    rw [hp_def, frobIndicial_eval]; rfl
  have hpdeg : p.natDegree = n := frobIndicial_natDegree _ n hlead
  have hlc : p.leadingCoeff = a n 0 := by
    rw [leadingCoeff, hpdeg, frobIndicial_coeff]; simp
  have hp0 : p ≠ 0 := by
    intro h; rw [h, leadingCoeff_zero] at hlc; exact hlead hlc.symm
  set q : ℝ[X] := (X + C (1 + |lam| - lam)) ^ n with hq_def
  have hqm : q.Monic := (monic_X_add_C _).pow n
  have hqdeg : q.natDegree = n := by
    rw [hq_def, (monic_X_add_C _).natDegree_pow, natDegree_X_add_C, mul_one]
  have hq : ∀ x, q.eval x = (x + (1 + |lam| - lam)) ^ n := fun x ↦ by
    simp [hq_def]
  have hdeg : p.degree = q.degree := by
    rw [degree_eq_natDegree hp0, degree_eq_natDegree hqm.ne_zero, hpdeg, hqdeg]
  have hlim := Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq hdeg
  rw [hlc, hqm.leadingCoeff, div_one] at hlim
  have hev : ∀ᶠ x in atTop, |a n 0| / 2 < |p.eval x / q.eval x| :=
    hlim.abs.eventually_const_lt (half_lt_self (abs_pos.2 hlead))
  have hev' :=
    (tendsto_atTop_add_const_left atTop lam tendsto_natCast_atTop_atTop).eventually hev
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hev'
  have hα : 0 < |a n 0| := abs_pos.2 hlead
  refine ⟨2 / |a n 0| + ∑ i ∈ Finset.range N0,
    (1 + |lam| + i) ^ n / |frobSeqPoly a n 0 (lam + i)|, by positivity, fun N hN ↦ ?_⟩
  have hP : 0 < |frobSeqPoly a n 0 (lam + N)| := abs_pos.2 (hres N hN)
  have hS : 0 ≤ ∑ i ∈ Finset.range N0, (1 + |lam| + i) ^ n / |frobSeqPoly a n 0 (lam + i)| := by
    positivity
  rcases lt_or_ge N N0 with hlt | hge
  · have hle := Finset.single_le_sum
      (f := fun i : ℕ ↦ (1 + |lam| + i) ^ n / |frobSeqPoly a n 0 (lam + i)|)
      (fun i _ ↦ by positivity) (Finset.mem_range.2 hlt)
    rw [← div_mul_cancel₀ ((1 + |lam| + N) ^ n) hP.ne']
    apply mul_le_mul_of_nonneg_right _ hP.le
    have : 0 ≤ 2 / |a n 0| := by positivity
    linarith
  · have h1 := hN0 N hge
    have hbase : lam + (N : ℝ) + (1 + |lam| - lam) = 1 + |lam| + N := by ring
    have hM : 0 < (1 + |lam| + N) ^ n := by positivity
    rw [hp, hq, abs_div, hbase, abs_of_pos hM, lt_div_iff₀ hM] at h1
    have h2 : (1 + |lam| + N) ^ n ≤ 2 / |a n 0| * |frobSeqPoly a n 0 (lam + N)| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hα]
      linarith
    calc (1 + |lam| + N) ^ n ≤ 2 / |a n 0| * |frobSeqPoly a n 0 (lam + N)| := h2
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hP.le

/-- **F.2 (explicit majorant).** A nonnegative sequence with
`u (N + 1) ≤ A β^(N+1) + K Σ_{k ≤ N} B^(k+1) u (N - k)` for all `N` is geometrically bounded. -/
theorem frob_coeffSeq_geom (u : ℕ → ℝ) (A β K B : ℝ) (hu : ∀ N, 0 ≤ u N) (hA : 0 ≤ A)
    (hβ : 0 < β) (hK : 0 ≤ K) (hB : 0 < B)
    (h : ∀ N, u (N + 1) ≤
      A * β ^ (N + 1) + K * ∑ k ∈ Finset.range (N + 1), B ^ (k + 1) * u (N - k)) :
    ∃ C Q : ℝ, 0 < Q ∧ ∀ N, u N ≤ C * Q ^ N := by
  have hKB : 0 ≤ K * B := mul_nonneg hK hB.le
  set Q : ℝ := β + 2 * B + 4 * (K * B)
  have hQ : 0 < Q := by positivity
  set C : ℝ := u 0 + 2 * A with hC_def
  have hC : 0 ≤ C := by have := hu 0; linarith
  refine ⟨C, Q, hQ, fun N ↦ ?_⟩
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases N with _ | N
    · simp only [pow_zero, mul_one, hC_def]
      linarith
    · have hterm : ∀ k ∈ Finset.range (N + 1),
          B ^ (k + 1) * u (N - k) ≤ (B * C * Q ^ N) * (1 / 2) ^ k := by
        intro k hk
        have hk' : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        have h1 : u (N - k) ≤ C * Q ^ (N - k) := ih (N - k) (by omega)
        have h2 : B ^ k ≤ Q ^ k * (1 / 2) ^ k := by
          rw [← mul_pow]; exact pow_le_pow_left₀ hB.le (by linarith) k
        have h3 : Q ^ k * Q ^ (N - k) = Q ^ N := by rw [← pow_add, Nat.add_sub_cancel' hk']
        calc B ^ (k + 1) * u (N - k) ≤ B ^ (k + 1) * (C * Q ^ (N - k)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = B * C * (B ^ k * Q ^ (N - k)) := by ring
          _ ≤ B * C * (Q ^ k * (1 / 2) ^ k * Q ^ (N - k)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by positivity))
                (by positivity)
          _ = B * C * Q ^ N * (1 / 2) ^ k := by rw [← h3]; ring
      have hsum : ∑ k ∈ Finset.range (N + 1), B ^ (k + 1) * u (N - k) ≤
          2 * (B * C * Q ^ N) := by
        calc _ ≤ ∑ k ∈ Finset.range (N + 1), (B * C * Q ^ N) * (1 / 2) ^ k :=
              Finset.sum_le_sum hterm
          _ = (B * C * Q ^ N) * ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ k := by
              rw [Finset.mul_sum]
          _ ≤ (B * C * Q ^ N) * 2 :=
              mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
          _ = _ := by ring
      have hβQ : β ^ (N + 1) ≤ Q ^ (N + 1) := pow_le_pow_left₀ hβ.le (by linarith) _
      have hQN : 0 ≤ Q ^ N := by positivity
      have hC2 : 0 ≤ C - 2 * A := by linarith [hu 0]
      have hQ4 : 0 ≤ Q - 4 * (K * B) := by linarith
      calc u (N + 1) ≤ A * β ^ (N + 1) +
            K * ∑ k ∈ Finset.range (N + 1), B ^ (k + 1) * u (N - k) := h N
        _ ≤ A * Q ^ (N + 1) + K * (2 * (B * C * Q ^ N)) :=
            add_le_add (mul_le_mul_of_nonneg_left hβQ hA) (mul_le_mul_of_nonneg_left hsum hK)
        _ = Q ^ N * (A * Q + 2 * (K * B) * C) := by ring
        _ ≤ Q ^ N * (C * Q) := by
            apply mul_le_mul_of_nonneg_left _ hQN
            nlinarith [mul_nonneg hC2 hQ.le, mul_nonneg hQ4 hC]
        _ = C * Q ^ (N + 1) := by ring

/-- **G2, sequence level (F.1–F.4).** Let `a j ·` (`j ≤ n`) and `b` be geometrically bounded,
`a n 0 ≠ 0`, `P_0(λ + N) ≠ 0` for all `N ≥ 1`, and `P_0(λ) c = b 0`.  Then there is a
geometrically bounded sequence `H` with `H 0 = c` solving the Frobenius recursion
`Σ_{k ≤ N} P_k(λ + (N - k)) H (N - k) = b N` for every `N`. -/
theorem frob_exists_coeff_seq (a : ℕ → ℕ → ℝ) (n : ℕ) (b : ℕ → ℝ) (lam c : ℝ)
    (ha : ∀ j ≤ n, ∃ C Q : ℝ, 0 < Q ∧ ∀ k, |a j k| ≤ C * Q ^ k)
    (hb : ∃ C Q : ℝ, 0 < Q ∧ ∀ N, |b N| ≤ C * Q ^ N)
    (hlead : a n 0 ≠ 0)
    (hres : ∀ N : ℕ, 1 ≤ N → frobSeqPoly a n 0 (lam + N) ≠ 0)
    (h0 : frobSeqPoly a n 0 lam * c = b 0) :
    ∃ H : ℕ → ℝ, H 0 = c ∧ (∃ C Q : ℝ, 0 < Q ∧ ∀ N, |H N| ≤ C * Q ^ N) ∧
      ∀ N, ∑ k ∈ Finset.range (N + 1),
        frobSeqPoly a n k (lam + ((N - k : ℕ) : ℝ)) * H (N - k) = b N := by
  choose! Ca Qa hQa hCa using ha
  obtain ⟨Cb, Qb, hQb, hCb⟩ := hb
  obtain ⟨D, hD0, hD⟩ := frob_coeffSeq_lower a n lam hlead hres
  set Bm : ℝ := 1 + ∑ j ∈ Finset.range (n + 1), Qa j
  set Cm : ℝ := ∑ j ∈ Finset.range (n + 1), |Ca j|
  have hQa' : ∀ j ∈ Finset.range (n + 1), 0 ≤ Qa j := fun j hj ↦
    (hQa j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).le
  have hQaB : ∀ j ≤ n, Qa j ≤ Bm := by
    intro j hj
    have := Finset.single_le_sum hQa' (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
    linarith
  have hBm : 0 < Bm := by
    have := Finset.sum_nonneg hQa'
    linarith
  have hCm : 0 ≤ Cm := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  -- F.2: the upper bound for `P_k`
  have hPk : ∀ (k : ℕ) (x M : ℝ), |x| ≤ M → 1 ≤ M →
      |frobSeqPoly a n k x| ≤ Cm * Bm ^ k * M ^ n := by
    intro k x M hx hM
    unfold frobSeqPoly
    calc |∑ j ∈ Finset.range (n + 1), a j k * x ^ j|
        ≤ ∑ j ∈ Finset.range (n + 1), |a j k * x ^ j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (n + 1), |Ca j| * (Bm ^ k * M ^ n) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        rw [abs_mul, abs_pow]
        have h1 : |a j k| ≤ |Ca j| * Bm ^ k := by
          calc |a j k| ≤ Ca j * Qa j ^ k := hCa j hj' k
            _ ≤ |Ca j| * Qa j ^ k :=
                mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (hQa j hj').le _)
            _ ≤ |Ca j| * Bm ^ k := mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (hQa j hj').le (hQaB j hj') k) (abs_nonneg _)
        have h2 : |x| ^ j ≤ M ^ n :=
          (pow_le_pow_left₀ (abs_nonneg x) hx j).trans (pow_le_pow_right₀ hM hj')
        calc |a j k| * |x| ^ j ≤ (|Ca j| * Bm ^ k) * M ^ n :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = |Ca j| * (Bm ^ k * M ^ n) := by ring
      _ = Cm * Bm ^ k * M ^ n := by rw [← Finset.sum_mul, mul_assoc]
  -- F.3: the sequence and its recursion
  obtain ⟨H, hH0, hHs⟩ : ∃ H : ℕ → ℝ, H 0 = c ∧ ∀ N, H (N + 1) =
      (b (N + 1) - ∑ k ∈ Finset.range (N + 1),
        frobSeqPoly a n (k + 1) (lam + ((N - k : ℕ) : ℝ)) * H (N - k)) /
        frobSeqPoly a n 0 (lam + ((N + 1 : ℕ) : ℝ)) :=
    ⟨frob_coeffSeq_seq a n b lam c, by rw [frob_coeffSeq_seq],
      fun N ↦ by rw [frob_coeffSeq_seq]⟩
  have hrec1 : ∀ N, frobSeqPoly a n 0 (lam + ((N + 1 : ℕ) : ℝ)) * H (N + 1) +
      ∑ k ∈ Finset.range (N + 1),
        frobSeqPoly a n (k + 1) (lam + ((N - k : ℕ) : ℝ)) * H (N - k) = b (N + 1) := by
    intro N
    rw [hHs N, mul_div_cancel₀ _ (hres (N + 1) (by omega)), sub_add_cancel]
  refine ⟨H, hH0, ?_, ?_⟩
  · -- F.4: the geometric bound
    refine frob_coeffSeq_geom (fun N ↦ |H N|) (D * |Cb|) Qb (D * Cm) Bm
      (fun N ↦ abs_nonneg _) (by positivity) hQb (by positivity) hBm (fun N ↦ ?_)
    set M : ℝ := 1 + |lam| + ((N + 1 : ℕ) : ℝ)
    have hM1 : 1 ≤ M := by
      have := abs_nonneg lam
      have : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hMn : 1 ≤ M ^ n := one_le_pow₀ hM1
    set S := ∑ k ∈ Finset.range (N + 1),
      frobSeqPoly a n (k + 1) (lam + ((N - k : ℕ) : ℝ)) * H (N - k)
    set T := ∑ k ∈ Finset.range (N + 1), Bm ^ (k + 1) * |H (N - k)| with hT_def
    have hS : |S| ≤ Cm * M ^ n * T := by
      rw [hT_def, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      have hx : |lam + ((N - k : ℕ) : ℝ)| ≤ M := by
        have h1 := abs_add_le lam ((N - k : ℕ) : ℝ)
        rw [Nat.abs_cast] at h1
        have h2 : ((N - k : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.cast_le.2 (by omega)
        linarith
      rw [abs_mul]
      calc |frobSeqPoly a n (k + 1) (lam + ((N - k : ℕ) : ℝ))| * |H (N - k)|
          ≤ (Cm * Bm ^ (k + 1) * M ^ n) * |H (N - k)| :=
            mul_le_mul_of_nonneg_right (hPk _ _ _ hx hM1) (abs_nonneg _)
        _ = Cm * M ^ n * (Bm ^ (k + 1) * |H (N - k)|) := by ring
    have hP := hD (N + 1) (by omega)
    have hPH : |frobSeqPoly a n 0 (lam + ((N + 1 : ℕ) : ℝ))| * |H (N + 1)| ≤
        |Cb| * Qb ^ (N + 1) + Cm * M ^ n * T := by
      rw [← abs_mul, show frobSeqPoly a n 0 (lam + ((N + 1 : ℕ) : ℝ)) * H (N + 1) =
        b (N + 1) - S by linarith [hrec1 N]]
      have hb1 : |b (N + 1)| ≤ |Cb| * Qb ^ (N + 1) :=
        (hCb (N + 1)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      linarith [abs_sub (b (N + 1)) S]
    have hT : 0 ≤ T := Finset.sum_nonneg fun k _ ↦ by positivity
    have key : M ^ n * |H (N + 1)| ≤ M ^ n * (D * |Cb| * Qb ^ (N + 1) + D * Cm * T) := by
      calc M ^ n * |H (N + 1)|
          ≤ D * |frobSeqPoly a n 0 (lam + ((N + 1 : ℕ) : ℝ))| * |H (N + 1)| :=
            mul_le_mul_of_nonneg_right hP (abs_nonneg _)
        _ = D * (|frobSeqPoly a n 0 (lam + ((N + 1 : ℕ) : ℝ))| * |H (N + 1)|) := by ring
        _ ≤ D * (|Cb| * Qb ^ (N + 1) + Cm * M ^ n * T) := mul_le_mul_of_nonneg_left hPH hD0
        _ ≤ M ^ n * (D * |Cb| * Qb ^ (N + 1) + D * Cm * T) := by
            have : 0 ≤ D * |Cb| * Qb ^ (N + 1) := by positivity
            nlinarith [mul_nonneg (sub_nonneg.2 hMn) this]
    exact le_of_mul_le_mul_left key (by positivity)
  · -- the recursion in the locked form
    intro N
    rcases N with _ | N
    · simp only [zero_add, Finset.sum_range_one, Nat.sub_zero, Nat.cast_zero, add_zero]
      rw [hH0]
      exact h0
    · rw [Finset.sum_range_succ']
      simp only [Nat.add_sub_add_right, Nat.sub_zero]
      rw [add_comm]
      exact hrec1 N

end Ising3D
