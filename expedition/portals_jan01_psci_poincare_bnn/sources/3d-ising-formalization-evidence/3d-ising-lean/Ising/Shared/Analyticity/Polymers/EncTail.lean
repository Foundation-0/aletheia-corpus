import Ising.Shared.Analyticity.Polymers.EncPeierls

/-!
# Stage F of the Ott route: volume tails of the clusters (F4)

`ottEnc_prob_card_cluster_ge_le`: `P(|C_Δ| ≥ n) ≤ exp (-c_L n + a_L |Δ|)` for every `Δ ⊆ LL` and
every `n`, with `c_L = ottConst_cL l L K` and `a_L = ottConst_aL l L K` independent of `N`,
provided `c = ottConst_c l L K ≥ log 2` and `M ≥ N³ + 3`.

Route: in the non-giant case `|C_Δ| ≤ 125 |Bad(Δ)|` (`ottEnc_card_clusterOf_le`) and
`ottEnc_prob_card_badOf_ge_le` applies; the giant event has probability at most
`54 |Δ| e^{-c (M - 3)} ≤ 54 |Δ| e^{-c N³}` (`ottEnc_prob_giant_le`) and `|C_Δ| ≤ N³` always.

Helpers: `ottEnc_prob_eq_zero_of_forall_not` (an impossible event has probability `0`),
`ottEnc_constP_nonneg` and `ottEnc_constP_of_log_two_le` (`0 < 12800 p = e^{-c} ≤ 1/2`),
`ottEnc_two_pow_le_exp` (`2^56 ≤ e^44`), `ottEnc_tail_arith` (the real arithmetic) and
`ottEnc_card_clusterOf_le_cube` (`|C_Δ| ≤ N³`).
-/

namespace Ising3D

/-- An event that never occurs has probability `0`. -/
theorem ottEnc_prob_eq_zero_of_forall_not (β q : ℝ) (Λ : Finset Site) (l S T : ℕ)
    {E : ottProb_space Λ l S T → Prop} (h : ∀ ω, ¬E ω) : ottProb_prob β q Λ l S T E = 0 := by
  classical
  rw [ottProb_prob_eq_mean]
  unfold ottProb_mean
  exact Finset.sum_eq_zero fun ω _ ↦ by simp only [h ω, ↓reduceIte, mul_zero]

/-- The Peierls weight `p = ε^{1/375}` is nonnegative. -/
theorem ottEnc_constP_nonneg (l L K : ℕ) : 0 ≤ ottConst_p l L K := by
  have hlam := (ottConst_lam_pos l).le
  unfold ottConst_p
  refine Real.rpow_nonneg ?_ _
  unfold ottConst_eps
  positivity

/-- If `c = -log (12800 p) ≥ log 2`, then `0 < 12800 p ≤ 1/2` and `e^{-c} = 12800 p`. -/
theorem ottEnc_constP_of_log_two_le {l L K : ℕ} (hc : Real.log 2 ≤ ottConst_c l L K) :
    0 < 12800 * ottConst_p l L K ∧ 12800 * ottConst_p l L K ≤ 1 / 2 ∧
      Real.exp (-ottConst_c l L K) = 12800 * ottConst_p l L K := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold ottConst_c at hc ⊢
  have hx : 0 < 12800 * ottConst_p l L K := by
    rcases (ottEnc_constP_nonneg l L K).eq_or_lt with h | h
    · rw [← h, mul_zero, Real.log_zero] at hc
      linarith
    · positivity
  refine ⟨hx, ?_, by rw [neg_neg, Real.exp_log hx]⟩
  have hlog : Real.log (12800 * ottConst_p l L K) ≤ Real.log (1 / 2) := by
    rw [one_div, Real.log_inv]
    linarith
  exact (Real.log_le_log_iff hx (by norm_num)).1 hlog

/-- `2^56 ≤ e^44`. -/
theorem ottEnc_two_pow_le_exp : (2 : ℝ) ^ 56 ≤ Real.exp 44 := by
  have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have h2 : Real.exp 44 = Real.exp 1 ^ 44 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  rw [h2]
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) h1 44)
  norm_num

/-- **The arithmetic of the volume tails.** For `0 < x = e^{-c} ≤ 1/2`, `0 ≤ y ≤ x`, `d ≥ 1`,
`n ≤ V` and `M ≥ V + 3`:
`2^{54 d + 1} x^{⌈n/125⌉ - d} + 54 d y^{M - 3} ≤ exp (-(c/125) n + (c + 44) d)`. -/
theorem ottEnc_tail_arith {x c y : ℝ} (hx : 0 < x) (hx2 : x ≤ 1 / 2)
    (hxc : Real.exp (-c) = x) (hy0 : 0 ≤ y) (hyx : y ≤ x) {n V M d : ℕ} (hd : 1 ≤ d)
    (hn : n ≤ V) (hM : V + 3 ≤ M) :
    (2 : ℝ) ^ (54 * d + 1) * x ^ ((n + 124) / 125 - d) + 54 * (d : ℝ) * y ^ (M - 3) ≤
      Real.exp (-(c / 125) * n + (c + 44) * d) := by
  have hc0 : 0 ≤ c := by
    by_contra hneg
    have h1 : (1 : ℝ) ≤ Real.exp (-c) := Real.one_le_exp (by linarith)
    linarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- the common factor
  set E : ℝ := Real.exp (-(c / 125) * n + c * d) with hE
  have hEpos : 0 < E := Real.exp_pos _
  -- first term
  have h1 : x ^ ((n + 124) / 125 - d) ≤ E := by
    rw [← hxc, ← Real.exp_natCast_mul, hE]
    refine Real.exp_le_exp.2 ?_
    have hk : n ≤ 125 * (((n + 124) / 125 - d) + d) := by omega
    have hk' : (n : ℝ) ≤ 125 * ((((n + 124) / 125 - d : ℕ) : ℝ) + d) := by exact_mod_cast hk
    nlinarith
  -- second term
  have h2 : y ^ (M - 3) ≤ E := by
    have ha : y ^ (M - 3) ≤ x ^ (M - 3) := pow_le_pow_left₀ hy0 hyx _
    have hb : x ^ (M - 3) ≤ x ^ n :=
      pow_le_pow_of_le_one hx.le (by linarith) (by omega)
    have hcn : x ^ n ≤ E := by
      rw [← hxc, ← Real.exp_natCast_mul, hE]
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_nonneg hc0 hn0, mul_nonneg hc0 hd0]
    exact ha.trans (hb.trans hcn)
  -- the prefactor
  have h3 : (2 : ℝ) ^ (54 * d + 1) + 54 * (d : ℝ) ≤ Real.exp (44 * d) := by
    have ha : (54 * (d : ℝ)) ≤ (2 : ℝ) ^ (54 * d + 1) := by
      have hlt : 54 * d < 2 ^ (54 * d) := Nat.lt_two_pow_self
      have hle : 2 ^ (54 * d) ≤ 2 ^ (54 * d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast (hlt.le.trans hle)
    have hb : (2 : ℝ) ^ (54 * d + 1) + (2 : ℝ) ^ (54 * d + 1) = 2 ^ (54 * d + 2) := by ring
    have hc' : (2 : ℝ) ^ (54 * d + 2) ≤ 2 ^ (56 * d) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hd' : (2 : ℝ) ^ (56 * d) ≤ Real.exp (44 * d) := by
      rw [pow_mul, mul_comm (44 : ℝ), Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by positivity) ottEnc_two_pow_le_exp d
    linarith
  have hfin : Real.exp (-(c / 125) * n + (c + 44) * d) = Real.exp (44 * d) * E := by
    rw [hE, ← Real.exp_add]
    congr 1
    ring
  rw [hfin]
  have hpow : (0 : ℝ) ≤ 2 ^ (54 * d + 1) := by positivity
  calc (2 : ℝ) ^ (54 * d + 1) * x ^ ((n + 124) / 125 - d) + 54 * (d : ℝ) * y ^ (M - 3)
      ≤ 2 ^ (54 * d + 1) * E + 54 * (d : ℝ) * E :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hpow)
          (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = (2 ^ (54 * d + 1) + 54 * (d : ℝ)) * E := by ring
    _ ≤ Real.exp (44 * d) * E := mul_le_mul_of_nonneg_right h3 hEpos.le

/-- The cluster has at most `N³` blocks. -/
theorem ottEnc_card_clusterOf_le_cube (N M : ℕ) (bad : Finset (Site × ℕ)) (Δ : Finset Site) :
    (ottEnc_clusterOf N M bad Δ).card ≤ N ^ 3 := by
  refine (Finset.card_le_card (ottEnc_clusterOf_subset N M bad Δ)).trans (le_of_eq ?_)
  rw [ottBox_coarse, card_box]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  ring

/-- **F4 (volume tails).** Assume `ottConst_blockOK β l`, `ottConst_sweepOK β l S`,
`L ≥ 3 l + 1`, `c = ottConst_c l L K ≥ log 2` and `M ≥ N³ + 3`. Then for every `Δ ⊆ LL` and every
`n`: `P(|C_Δ| ≥ n) ≤ exp (-c_L n + a_L |Δ|)`. -/
theorem ottEnc_prob_card_cluster_ge_le {β : ℝ} {l S L K N M : ℕ} (hB : ottConst_blockOK β l)
    (hS : ottConst_sweepOK β l S) (hL : 3 * l + 1 ≤ L)
    (hc : Real.log 2 ≤ ottConst_c l L K) (hM : N ^ 3 + 3 ≤ M) {Δ : Finset Site}
    (hΔ : Δ ⊆ ottBox_coarse N) (n : ℕ) :
    ottProb_prob β (ottConst_q l) (ottBox_region L N) l S (M * K)
        (fun ω ↦ n ≤ (ottEnc_clusterAt l S L K N M ω Δ).card) ≤
      Real.exp (-ottConst_cL l L K * n + ottConst_aL l L K * Δ.card) := by
  have hβ : 0 ≤ β := hB.1.le
  have hq : 0 ≤ ottConst_q l := (ottConst_q_pos l).le
  have hq1 : ottConst_q l ≤ 1 := (ottConst_q_le_half l).trans (by norm_num)
  obtain ⟨hx, hx2, hxc⟩ := ottEnc_constP_of_log_two_le hc
  -- the event is empty for `n > N³`
  rcases Nat.lt_or_ge (N ^ 3) n with hn | hn
  · rw [ottEnc_prob_eq_zero_of_forall_not _ _ _ _ _ _ fun ω h ↦ by
      have := ottEnc_card_clusterOf_le_cube N M
        (ottEnc_notGood l S L K N M (ottProb_noise (ottBox_region L N) l S (M * K) ω)) Δ
      exact absurd (h.trans this) (by omega)]
    exact (Real.exp_pos _).le
  -- the case `Δ = ∅`
  rcases Finset.eq_empty_or_nonempty Δ with rfl | hne
  · have hempty : ∀ ω, (ottEnc_clusterAt l S L K N M ω ∅).card = 0 := fun ω ↦ by
      rw [ottEnc_clusterAt, ottEnc_cluster, ottEnc_clusterOf_empty, Finset.card_empty]
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simpa using ottProb_prob_le_one hβ hq hq1 _
    · rw [ottEnc_prob_eq_zero_of_forall_not _ _ _ _ _ _ fun ω h ↦ by
        rw [hempty ω] at h
        omega]
      exact (Real.exp_pos _).le
  -- the main case
  have hd : 1 ≤ Δ.card := hne.card_pos
  have hmono := ottProb_prob_mono hβ hq hq1
    (E := fun ω ↦ n ≤ (ottEnc_clusterAt l S L K N M ω Δ).card)
    (E' := fun ω ↦
      (¬ottEnc_giantOf M
          (ottEnc_notGood l S L K N M (ottProb_noise (ottBox_region L N) l S (M * K) ω)) Δ ∧
        (n + 124) / 125 ≤ (ottEnc_badOf M
          (ottEnc_notGood l S L K N M (ottProb_noise (ottBox_region L N) l S (M * K) ω)) Δ).card) ∨
      ottEnc_giantOf M
        (ottEnc_notGood l S L K N M (ottProb_noise (ottBox_region L N) l S (M * K) ω)) Δ)
    (fun ω hω ↦ by
      by_cases hg : ottEnc_giantOf M
        (ottEnc_notGood l S L K N M (ottProb_noise (ottBox_region L N) l S (M * K) ω)) Δ
      · exact Or.inr hg
      · refine Or.inl ⟨hg, ?_⟩
        have h125 := ottEnc_card_clusterOf_le (N := N) hg
        have hω' : n ≤ (ottEnc_clusterOf N M
          (ottEnc_notGood l S L K N M (ottProb_noise (ottBox_region L N) l S (M * K) ω))
          Δ).card := hω
        omega)
  refine (hmono.trans (ottProb_prob_or_le hβ hq hq1 _ _)).trans ?_
  refine (add_le_add (ottEnc_prob_card_badOf_ge_le hB hS hL hx2 M hΔ ((n + 124) / 125))
    (ottEnc_prob_giant_le hB hS hL K M hΔ)).trans ?_
  have hfin := ottEnc_tail_arith hx hx2 hxc
    (y := 6400 * ottConst_p l L K) (by linarith) (by linarith) hd hn hM
  unfold ottConst_cL ottConst_aL
  exact hfin

end Ising3D
