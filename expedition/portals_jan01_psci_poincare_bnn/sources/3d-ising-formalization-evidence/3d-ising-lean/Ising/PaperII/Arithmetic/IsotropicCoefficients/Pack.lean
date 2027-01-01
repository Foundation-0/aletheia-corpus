import Ising.PaperII.Arithmetic.IsotropicCoefficients.Quot

set_option autoImplicit false

/-!
# Paper II, stage P2O: balanced residues for the four-dimensional arrays

Source: Appendix H of the paper, l.147-170 and l.240-252
(`appendices/H-four-dimensional-model.tex`). Notation: `M = 2^{9N}`, `R_n = 2^{9n}`.

* `p2O_pack_core`: the steps of the proof of `thm:pack` for any integer array bounded by `2^{8n}`,
  from the general packing lemmas of stage P2L.
* `p2O_kron_aniso`: the multivariate Kronecker substitution
  `W_n^A = C_n^{(4)}(M, M^b, M^{b²}, M^{b³})`, `b = N + 1` (H.15).
* `p2O_pack_aniso`, with the steps `p2O_pack_aniso_steps`: the anisotropic coefficients are the
  balanced residues of the rounded quotients, for every `N ≥ n` (H.16).
* `p2O_pack_iso`, with the steps `p2O_pack_iso_steps`: the same for `B_n^{(4)}`, `0 ≤ k ≤ 3n`
  (H.26).
-/

open Polynomial

namespace Ising3D

/-- The proof of `thm:pack` for an integer array `a` with `|a_j| < 2^{8n}` (all `j`) and `W = Σ_{j ≤
D} a_j M^j`, `M = 2^{9N}`, `N ≥ n`, `0 ≤ k ≤ D`: `W/M^k = U + δ` with `U ∈ ℤ`, the lower powers
contribute `|δ| ≤ (2^{8n} - 1)/(M - 1) < 1/2`, the rounded quotient is `U`, the higher powers
contribute a multiple of `M`, hence of `R_n = 2^{9n}`, and the balanced residue is `a_k`. -/
theorem p2O_pack_core (a : ℕ → ℤ) (n N D k : ℕ) (hN : n ≤ N) (hk : k ≤ D)
    (ha : ∀ j, |a j| < 2 ^ (8 * n)) (W : ℤ)
    (hW : W = ∑ j ∈ Finset.range (D + 1), a j * (2 ^ (9 * N)) ^ j) :
    (W : ℚ) / ((2 ^ (9 * N) : ℤ) : ℚ) ^ k =
        (p2L_upper a (2 ^ (9 * N)) D k : ℚ) + p2L_lower a (2 ^ (9 * N)) k ∧
      |p2L_lower a (2 ^ (9 * N)) k| ≤ ((2 : ℚ) ^ (8 * n) - 1) / (2 ^ (9 * N) - 1) ∧
      ((2 : ℚ) ^ (8 * n) - 1) / (2 ^ (9 * N) - 1) < 1 / 2 ∧
      p2L_round W (2 ^ (9 * N)) k = p2L_upper a (2 ^ (9 * N)) D k ∧
      (2 : ℤ) ^ (9 * N) ∣ p2L_upper a (2 ^ (9 * N)) D k - a k ∧
      (2 : ℤ) ^ (9 * n) ∣ p2L_upper a (2 ^ (9 * N)) D k - a k ∧
      p2L_rem (2 ^ (9 * n)) (p2L_round W (2 ^ (9 * N)) k) = p2L_rem (2 ^ (9 * n)) (a k) ∧
      exAA_bal (2 ^ (9 * n)) (p2L_rem (2 ^ (9 * n)) (p2L_round W (2 ^ (9 * N)) k)) = a k := by
  have hdvd : (2 : ℤ) ^ (9 * n) ∣ 2 ^ (9 * N) := pow_dvd_pow 2 (by omega)
  have hM : 2 * (2 : ℤ) ^ (8 * n) ≤ 2 ^ (9 * N) ∨ N = 0 := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · exact Or.inr h0
    · left
      rw [← pow_succ']
      exact pow_le_pow_right₀ (by norm_num) (by omega)
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · -- `n = N = 0`: every entry of the array is zero
    subst h0
    obtain rfl : n = 0 := by omega
    have ha0 : ∀ j, a j = 0 := fun j ↦ by
      have h := ha j
      rw [mul_zero, pow_zero, Int.abs_lt_one_iff] at h
      exact h
    have hW0 : W = 0 := by rw [hW]; exact Finset.sum_eq_zero fun j _ ↦ by rw [ha0 j, zero_mul]
    have hU : p2L_upper a (2 ^ (9 * 0)) D k = 0 := by
      rw [p2L_upper]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [ha0 j, zero_mul]
    have hL : p2L_lower a (2 ^ (9 * 0)) k = 0 := by
      rw [p2L_lower]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [ha0 j, Int.cast_zero, zero_mul]
    have hr : p2L_round ((0 : ℤ) : ℚ) (2 ^ (9 * 0)) k = 0 := by
      rw [p2L_round]
      norm_num
    rw [hW0, hU, hL, hr, ha0 k]
    refine ⟨by simp, by simp, by norm_num, rfl, by simp, by simp, rfl, ?_⟩
    rw [p2L_bal_rem _ _ (by norm_num)]
    norm_num [exAA_bal]
  · replace hM : 2 * (2 : ℤ) ^ (8 * n) ≤ 2 ^ (9 * N) := hM.resolve_right (by omega)
    have h1 := p2L_pack_split a (2 ^ (9 * N)) (by positivity) D k hk
    have h2 := p2L_pack_lower_bound a (2 ^ (8 * n)) (2 ^ (9 * N)) (one_le_pow₀ (by norm_num)) k
      (fun j _ ↦ ha j) hM
    have h3 := p2L_pack_round a (2 ^ (8 * n)) (2 ^ (9 * N)) (one_le_pow₀ (by norm_num)) D k hk
      (fun j _ ↦ ha j) hM
    have h4 := p2L_pack_upper_sub a (2 ^ (9 * N)) D k hk
    have h5 := p2L_pack_general a (2 ^ (8 * n)) (2 ^ (9 * N)) (2 ^ (9 * n)) D k hk
      (fun j _ ↦ ha j) (by positivity) (by positivity) hdvd
    rw [← hW] at h1 h3 h5
    push_cast at h2
    have h6 : (2 : ℤ) ^ (9 * N) ∣ p2L_upper a (2 ^ (9 * N)) D k - a k := by
      rw [h4]
      exact dvd_mul_right _ _
    refine ⟨h1, h2.1.trans h2.2.1, h2.2.2, h3.1.trans h3.2, h6, hdvd.trans h6, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos n with h0 | hn
      · subst h0
        rw [p2L_rem_eq_emod _ _ (by norm_num), p2L_rem_eq_emod _ _ (by norm_num)]
        norm_num [Int.emod_one]
      · refine (h5 ?_).1
        rw [← pow_succ']
        exact pow_le_pow_right₀ (by norm_num) (by omega)
    · rcases Nat.eq_zero_or_pos n with h0 | hn
      · subst h0
        have ha0 : a k = 0 := by
          have h := ha k
          rw [mul_zero, pow_zero, Int.abs_lt_one_iff] at h
          exact h
        rw [ha0, p2L_bal_rem _ _ (by norm_num)]
        norm_num [exAA_bal]
      · refine (h5 ?_).2
        rw [← pow_succ']
        exact pow_le_pow_right₀ (by norm_num) (by omega)

/-! ### The anisotropic array (H.15, H.16) -/

/-- The largest index `j(n, …, n)`. -/
theorem p2O_idx_le {d : ℕ} (b n : ℕ) (k : Fin d → ℕ) (hk : ∀ i, k i ≤ n) :
    p2O_idx b k ≤ p2O_idx b fun _ : Fin d ↦ n :=
  Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (hk i)

/-- **The multivariate Kronecker substitution** (Appendix H l.147-158): for `1 ≤ n ≤ N`, `b = N +
1`, `M = 2^{9N}` and `j(𝐤) = k_1 + b k_2 + b² k_3 + b³ k_4`, "distinct monomials give distinct
powers of `M` in the evaluation `W_n^A = C_n^{(4)}(M, M^b, M^{b²}, M^{b³}) = ½ binom(2n, n) +
Σ_{m=1}^n binom(2n, n+m) G_m^{(4)}(M, M^b, M^{b²}, M^{b³})`", and `W_n^A = Σ_𝐤 a^A_{n,𝐤} M^{j(𝐤)}`.
-/
theorem p2O_kron_aniso (n N : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) :
    (∀ k : Fin 4 → ℕ, p2O_idx (N + 1) k =
        k 0 + (N + 1) * k 1 + (N + 1) ^ 2 * k 2 + (N + 1) ^ 3 * k 3) ∧
      (∀ k k' : Fin 4 → ℕ, (∀ i, k i ≤ n) → (∀ i, k' i ≤ n) →
        p2O_idx (N + 1) k = p2O_idx (N + 1) k' → k = k') ∧
      p2O_WA n N = p2N_ev ![(2 : ℤ) ^ (9 * N), (2 ^ (9 * N)) ^ (N + 1),
        (2 ^ (9 * N)) ^ (N + 1) ^ 2, (2 ^ (9 * N)) ^ (N + 1) ^ 3] (p2N_C 4 n) ∧
      (p2O_WA n N : ℚ) = (Nat.choose (2 * n) n : ℚ) / 2 + ∑ m ∈ Finset.Icc 1 n,
        (Nat.choose (2 * n) (n + m) : ℚ) * (p2N_ev ![(2 : ℤ) ^ (9 * N), (2 ^ (9 * N)) ^ (N + 1),
          (2 ^ (9 * N)) ^ (N + 1) ^ 2, (2 ^ (9 * N)) ^ (N + 1) ^ 3] (p2N_G 4 m) : ℤ) ∧
      p2O_WA n N = ∑ k ∈ Fintype.piFinset fun _ : Fin 4 ↦ Finset.range (n + 1),
        p2O_arr 4 n k * (2 ^ (9 * N)) ^ p2O_idx (N + 1) k := by
  have hy : (fun i : Fin 4 ↦ ((2 : ℤ) ^ (9 * N)) ^ (N + 1) ^ (i : ℕ)) =
      ![(2 : ℤ) ^ (9 * N), (2 ^ (9 * N)) ^ (N + 1), (2 ^ (9 * N)) ^ (N + 1) ^ 2,
        (2 ^ (9 * N)) ^ (N + 1) ^ 3] := by
    funext i
    fin_cases i <;> simp
  have hWA : p2O_WA n N = p2N_ev ![(2 : ℤ) ^ (9 * N), (2 ^ (9 * N)) ^ (N + 1),
      (2 ^ (9 * N)) ^ (N + 1) ^ 2, (2 ^ (9 * N)) ^ (N + 1) ^ 3] (p2N_C 4 n) := by
    rw [p2O_WA, hy]
  refine ⟨fun k ↦ ?_, fun k k' hk hk' h ↦ ?_, hWA, ?_, ?_⟩
  · rw [p2O_idx, Fin.sum_univ_four]
    simp
  · exact p2O_idx_injective (N + 1) k k' (fun i ↦ by have := hk i; omega)
      (fun i ↦ by have := hk' i; omega) h
  · rw [hWA]
    have h1 : ∀ P : MvPolynomial (Fin 4) ℤ, ((p2N_ev ![(2 : ℤ) ^ (9 * N),
        (2 ^ (9 * N)) ^ (N + 1), (2 ^ (9 * N)) ^ (N + 1) ^ 2, (2 ^ (9 * N)) ^ (N + 1) ^ 3] P : ℤ) :
          ℚ) = p2N_ev (fun i ↦ ((![(2 : ℤ) ^ (9 * N), (2 ^ (9 * N)) ^ (N + 1),
            (2 ^ (9 * N)) ^ (N + 1) ^ 2, (2 ^ (9 * N)) ^ (N + 1) ^ 3] i : ℤ) : ℚ)) P := fun P ↦
      p2O_ev_hom (Int.castRingHom ℚ) _ P
    rw [h1, p2O_C_moment _ n hn, Nat.centralBinom]
    refine congrArg _ (Finset.sum_congr rfl fun m _ ↦ ?_)
    rw [h1]
  · rw [p2O_WA, p2O_C_expansion_eval]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Int.cast_id]
    congr 1
    simp only [← pow_mul]
    rw [Finset.prod_pow_eq_pow_sum, p2O_idx, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The coefficients of the Kronecker substitution of `C_n^{(4)}` are bounded by `2^{8n}`, and
`W_n^A = Σ_j w_j M^j` with these coefficients. -/
theorem p2O_kron_array (n N : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) :
    (∀ j, |(p2O_kron (N + 1) (p2N_C 4 n)).coeff j| < 2 ^ (8 * n)) ∧
      (∀ k : Fin 4 → ℕ, (∀ i, k i ≤ n) →
        (p2O_kron (N + 1) (p2N_C 4 n)).coeff (p2O_idx (N + 1) k) = p2O_arr 4 n k) ∧
      p2O_WA n N = ∑ j ∈ Finset.range (p2O_idx (N + 1) (fun _ : Fin 4 ↦ n) + 1),
        (p2O_kron (N + 1) (p2N_C 4 n)).coeff j * (2 ^ (9 * N)) ^ j := by
  obtain ⟨h1, h2⟩ := p2O_kron_coeff (N + 1) (p2N_C 4 n) n (fun i ↦ p2O_glue_degree i n)
    (Nat.lt_succ_of_le hN)
  refine ⟨fun j ↦ ?_, h1, ?_⟩
  · by_cases hj : ∃ k : Fin 4 → ℕ, (∀ i, k i ≤ n) ∧ j = p2O_idx (N + 1) k
    · obtain ⟨k, hk, rfl⟩ := hj
      rw [h1 k hk]
      exact p2O_arr_lt n hn k
    · push Not at hj
      rw [h2 j hj, abs_zero]
      positivity
  · have hdeg : (p2O_kron (N + 1) (p2N_C 4 n)).natDegree ≤ p2O_idx (N + 1) fun _ : Fin 4 ↦ n := by
      refine natDegree_le_iff_coeff_eq_zero.2 fun j hj ↦ h2 j fun k hk h ↦ ?_
      have := p2O_idx_le (N + 1) n k hk
      omega
    rw [p2O_WA, ← p2O_kron_aeval, aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    simp only [smul_eq_mul]

/-- **The rounding step for the anisotropic array** (Appendix H l.159-162): "treat absent powers as
having coefficient zero. In the quotient `W_n^A/M^{j(𝐤)}` the contribution from lower powers has
modulus at most `(2^{8n} - 1)/(M - 1) < 1/2`. Every higher power contributes a multiple of `R_n`."
Here `W_n^A/M^{j(𝐤)} = U + δ`, the integer `U` is the rounded quotient, and `U ≡ a^A_{n,𝐤}` modulo
`R_n`. -/
theorem p2O_pack_aniso_steps (n N : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) (k : Fin 4 → ℕ)
    (hk : ∀ i, k i ≤ n) :
    ∃ (U : ℤ) (δ : ℚ),
      (p2O_WA n N : ℚ) / ((2 ^ (9 * N) : ℤ) : ℚ) ^ p2O_idx (N + 1) k = U + δ ∧
      |δ| ≤ ((2 : ℚ) ^ (8 * n) - 1) / (2 ^ (9 * N) - 1) ∧
      ((2 : ℚ) ^ (8 * n) - 1) / (2 ^ (9 * N) - 1) < 1 / 2 ∧
      p2L_round (p2O_WA n N) (2 ^ (9 * N)) (p2O_idx (N + 1) k) = U ∧
      (2 : ℤ) ^ (9 * n) ∣ U - p2O_arr 4 n k := by
  obtain ⟨h1, h2, h3⟩ := p2O_kron_array n N hn hN
  have h := p2O_pack_core _ n N _ (p2O_idx (N + 1) k) hN (p2O_idx_le (N + 1) n k hk) h1 _ h3
  rw [h2 k hk] at h
  exact ⟨_, _, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1⟩

/-- **Balanced residues of the anisotropic array** (Appendix H l.163-170): for `1 ≤ n ≤ N` and `0 ≤
k_i ≤ n`, with `b^A_{n,𝐤} = rem_{R_n} ⌊(2 W_n^A + M^{j(𝐤)})/(2 M^{j(𝐤)})⌋` (`p2O_bA n N k`),
`a^A_{n,𝐤} = bal_{R_n}(b^A_{n,𝐤})`; "the recovered residues are independent of `N ≥ n`", and they
lie in `[0, R_n)`. -/
theorem p2O_pack_aniso (n N : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) (k : Fin 4 → ℕ)
    (hk : ∀ i, k i ≤ n) :
    p2O_arr 4 n k = exAA_bal (2 ^ (9 * n)) (p2O_bA n N k) ∧
      (∀ N' : ℕ, n ≤ N' → p2O_bA n N' k = p2O_bA n N k) ∧
      p2O_bA n N k = p2L_rem (2 ^ (9 * n)) (p2O_arr 4 n k) ∧
      0 ≤ p2O_bA n N k ∧ p2O_bA n N k < 2 ^ (9 * n) := by
  have key : ∀ N' : ℕ, n ≤ N' → p2O_bA n N' k = p2L_rem (2 ^ (9 * n)) (p2O_arr 4 n k) ∧
      exAA_bal (2 ^ (9 * n)) (p2O_bA n N' k) = p2O_arr 4 n k := by
    intro N' hN'
    obtain ⟨h1, h2, h3⟩ := p2O_kron_array n N' hn hN'
    have h := p2O_pack_core _ n N' _ (p2O_idx (N' + 1) k) hN' (p2O_idx_le (N' + 1) n k hk) h1 _ h3
    rw [h2 k hk] at h
    exact ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  obtain ⟨h1, h2⟩ := key N hN
  refine ⟨h2.symm, fun N' hN' ↦ (key N' hN').1.trans h1.symm, h1, ?_⟩
  rw [h1]
  exact (p2L_rem_spec _ _ (by positivity)).2

/-! ### The isotropic array (H.26) -/

/-- `W_n^iso = Σ_{k ≤ 3n} a^{(4)}_{n,k} M^k`. -/
theorem p2O_Wiso_eq_sum (n N : ℕ) (hn : 1 ≤ n) :
    p2O_Wiso n N = ∑ k ∈ Finset.range (3 * n + 1), p2O_a n k * (2 ^ (9 * N)) ^ k := by
  rw [p2O_Wiso, eval_eq_sum_range' (Nat.lt_succ_of_le (p2O_B_spec n hn).2.1)]
  rfl

/-- **The rounding step for `B_n^{(4)}`** (Appendix H l.240-245): "the proof of theorem `thm:pack`
applies throughout `0 ≤ k ≤ 3n`. After division of `B_n^{(4)}(M)` by `M^k`, the lower powers
contribute at most `(2^{8n} - 1)/(M - 1) < 1/2` in absolute value, and the higher powers contribute
a multiple of `M`, hence of `R_n`", and `|a^{(4)}_{n,k}| < 2^{8n} ≤ R_n/2`. -/
theorem p2O_pack_iso_steps (n N k : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) (hk : k ≤ 3 * n) :
    (∃ (U : ℤ) (δ : ℚ), (p2O_Wiso n N : ℚ) / ((2 ^ (9 * N) : ℤ) : ℚ) ^ k = U + δ ∧
      |δ| ≤ ((2 : ℚ) ^ (8 * n) - 1) / (2 ^ (9 * N) - 1) ∧
      ((2 : ℚ) ^ (8 * n) - 1) / (2 ^ (9 * N) - 1) < 1 / 2 ∧
      p2L_round (p2O_Wiso n N) (2 ^ (9 * N)) k = U ∧
      (2 : ℤ) ^ (9 * N) ∣ U - p2O_a n k ∧ (2 : ℤ) ^ (9 * n) ∣ U - p2O_a n k) ∧
      |p2O_a n k| < 2 ^ (8 * n) ∧ 2 * 2 ^ (8 * n) ≤ (2 : ℤ) ^ (9 * n) := by
  have h := p2O_pack_core (p2O_a n) n N (3 * n) k hN hk (fun j ↦ (p2O_a_height n hn j).2) _
    (p2O_Wiso_eq_sum n N hn)
  refine ⟨⟨_, _, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩,
    (p2O_a_height n hn k).2, ?_⟩
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- **Balanced residues of the isotropic coefficients** (Appendix H l.246-252): for `N ≥ n ≥ 1` and
`0 ≤ k ≤ 3n`, with `W_n^iso = B_n^{(4)}(M)`, `a^{(4)}_{n,k} = bal_{R_n}[rem_{R_n}(⌊(2 W_n^iso +
M^k)/(2 M^k)⌋)]`; the inner residue is the same for every `N ≥ n`. -/
theorem p2O_pack_iso (n N k : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) (hk : k ≤ 3 * n) :
    p2O_Wiso n N = (p2O_B n).eval (2 ^ (9 * N)) ∧
      p2O_a n k = exAA_bal (2 ^ (9 * n))
        (p2L_rem (2 ^ (9 * n)) (p2L_round (p2O_Wiso n N) (2 ^ (9 * N)) k)) ∧
      p2L_rem (2 ^ (9 * n)) (p2L_round (p2O_Wiso n N) (2 ^ (9 * N)) k) =
        p2L_rem (2 ^ (9 * n)) (p2O_a n k) := by
  have h := p2O_pack_core (p2O_a n) n N (3 * n) k hN hk (fun j ↦ (p2O_a_height n hn j).2) _
    (p2O_Wiso_eq_sum n N hn)
  exact ⟨rfl, h.2.2.2.2.2.2.2.symm, h.2.2.2.2.2.2.1⟩

end Ising3D
