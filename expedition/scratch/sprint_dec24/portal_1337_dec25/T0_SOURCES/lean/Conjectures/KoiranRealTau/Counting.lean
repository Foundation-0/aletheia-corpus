import Conjectures.KoiranRealTau.Dominance

/-!
# Counting the test intervals
-/

namespace KoiranRealTau

open Real Finset

noncomputable section

lemma sum_delta (J : ℕ) : ∑ j ∈ Finset.Icc 1 J, δ j = c (J + 1) - c 1 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    unfold δ; ring

lemma sum_inv_sq (J : ℕ) : ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 2 := by
  have h : ∀ J : ℕ, 1 ≤ J → ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 2 - 1 / J := by
    intro J hJ
    induction J, hJ using Nat.le_induction with
    | base => norm_num
    | succ J hJ ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
      push_cast
      have : (1 : ℝ) / ((J : ℝ) + 1) ^ 2 ≤ 1 / J - 1 / ((J : ℝ) + 1) := by
        rw [div_sub_div _ _ hJ0.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  rcases Nat.eq_zero_or_pos J with h0 | h0
  · subst h0; simp
  · have := h J h0
    have : (0 : ℝ) ≤ 1 / (J : ℝ) := by positivity
    linarith

lemma al_ge {η : ℝ} (j : ℕ) (hη : η ≤ 1) :
    ww η j / A - (ww η j / A) ^ 3 / 3 ≤ al η j := by
  have hw : 0 ≤ ww η j / A := by
    have := δ_pos j; have := A_pos; unfold ww; apply div_nonneg _ A_pos.le; nlinarith
  exact arctan_ge _ hw

lemma xx_le {η : ℝ} (j : ℕ) (hj : 1 ≤ j) (hη : 0 ≤ η) (hη1 : η ≤ 1) :
    0 ≤ ww η j / A ∧ ww η j / A ≤ 1 / (3 * j) := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have h1 := δ_upper j
  have hδ := δ_pos j
  have hA := A_bounds
  have h2 : δ j ≤ 1 / j := by
    refine h1.trans ?_
    rw [div_le_div_iff₀ (by positivity) hj0]; nlinarith
  have hw : 0 ≤ ww η j := by unfold ww; nlinarith
  refine ⟨div_nonneg hw A_pos.le, ?_⟩
  rw [div_le_iff₀ A_pos]
  have : ww η j ≤ δ j / 2 := by unfold ww; nlinarith
  have h3 : 1 / (j : ℝ) = 3 * (1 / (3 * j)) := by field_simp
  nlinarith [one_div_pos.2 (show (0:ℝ) < 3 * j by positivity)]

lemma sum_xx3 {η : ℝ} (J : ℕ) (hη : 0 ≤ η) (hη1 : η ≤ 1) :
    ∑ j ∈ Finset.Icc 1 J, (ww η j / A) ^ 3 / 3 ≤ 2 / 27 := by
  have : ∑ j ∈ Finset.Icc 1 J, (ww η j / A) ^ 3 / 3 ≤
      ∑ j ∈ Finset.Icc 1 J, (1 / 27) * ((1 : ℝ) / (j : ℝ) ^ 2) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hj1 := (Finset.mem_Icc.1 hj).1
    obtain ⟨h0, h1⟩ := xx_le (η := η) j hj1 hη hη1
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have h2 : (ww η j / A) ^ 3 ≤ (1 / (3 * (j : ℝ))) ^ 3 := pow_le_pow_left₀ h0 h1 3
    have h3 : (1 / (3 * (j : ℝ))) ^ 3 ≤ 1 / (3 * (j : ℝ)) ^ 2 * 1 := by
      have : 1 / (3 * (j : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      calc (1 / (3 * (j : ℝ))) ^ 3 = (1 / (3 * (j : ℝ))) ^ 2 * (1 / (3 * (j : ℝ))) := by ring
        _ ≤ (1 / (3 * (j : ℝ))) ^ 2 * 1 := by gcongr
        _ = _ := by rw [div_pow, one_pow]
    have h4 : 1 / (3 * (j : ℝ)) ^ 2 * 1 = (1 / 9) * (1 / (j : ℝ) ^ 2) := by field_simp; norm_num
    nlinarith
  rw [← Finset.mul_sum] at this
  have := sum_inv_sq J
  nlinarith

lemma sum_xx {η : ℝ} (J : ℕ) :
    ∑ j ∈ Finset.Icc 1 J, ww η j / A = (1 - η) / Real.pi * (c (J + 1) - c 1) := by
  rw [← sum_delta J, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold ww A; field_simp

lemma c_diff (J : ℕ) : c (J + 1) - c 1 = Real.log ((2 * (J : ℝ) + 3) / 3) := by
  unfold c r
  rw [← Real.log_div (by have := Real.pi_pos; positivity) (by have := Real.pi_pos; positivity)]
  congr 1
  have := Real.pi_pos
  push_cast
  field_simp
  ring

lemma log_J_lower {n : ℕ} (hn : Real.exp 200 ≤ n) :
    Real.log n / 2 - 2 * Real.log (Real.log n) - 1 ≤ Real.log ((2 * (Jn n : ℝ) + 3) / 3) := by
  have hL := log_ge hn
  have hL0 : 0 < Real.log n := by linarith
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hn
  have hJ : Real.sqrt n / (Real.log n) ^ 2 < (Jn n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hs : 0 < Real.sqrt n / (Real.log n) ^ 2 := by positivity
  have he : Real.exp (-1) < 2 / 3 := by
    rw [Real.exp_neg]
    have : (2.7 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
  have h1 : Real.exp (-1) * (Real.sqrt n / (Real.log n) ^ 2) ≤ (2 * (Jn n : ℝ) + 3) / 3 := by
    have : (2 / 3) * (Real.sqrt n / (Real.log n) ^ 2) ≤ (2 * (Jn n : ℝ) + 3) / 3 := by
      linarith
    nlinarith [Real.exp_pos (-1)]
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (Real.exp_pos _).ne' hs.ne', Real.log_exp,
    Real.log_div (Real.sqrt_pos.2 hn0).ne' (by positivity), Real.log_sqrt hn0.le,
    Real.log_pow] at h2
  push_cast at h2
  linarith

lemma card_lower {n : ℕ} (hn : Real.exp 200 ≤ n) :
    2 * ((n : ℝ) + 1) / Real.pi *
        ((1 - 1 / Real.log n) / Real.pi * (Real.log n / 2 - 2 * Real.log (Real.log n) - 1) - 2 / 27)
      - 2 * (Jn n : ℝ) ≤ ((idxSet n (1 / Real.log n) (Jn n)).card : ℝ) := by
  have hL := log_ge hn
  have hL0 : 0 < Real.log n := by linarith
  set η : ℝ := 1 / Real.log n with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by rw [hη, div_le_one hL0]; linarith
  have hπ := Real.pi_pos
  set J := Jn n
  rw [idxSet_card, Nat.cast_sum]
  have h1 : ∀ j ∈ Finset.Icc 1 J, 2 * uu n η j - 2 ≤ (((Nn n η j - 1 : ℕ)) : ℝ) := by
    intro j _
    have h2 : 2 * uu n η j < (Nn n η j : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : (Nn n η j : ℝ) - 1 ≤ ((Nn n η j - 1 : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos (Nn n η j) with h | h
      · rw [h]; simp
      · rw [Nat.cast_sub h]; simp
    linarith
  refine le_trans ?_ (Finset.sum_le_sum h1)
  rw [Finset.sum_sub_distrib]
  simp only [← Finset.mul_sum]
  have hu : ∀ j, uu n η j = ((n : ℝ) + 1) / Real.pi * al η j := by
    intro j; unfold uu; ring
  simp only [hu, ← Finset.mul_sum]
  have hsum : ∑ j ∈ Finset.Icc 1 J, al η j ≥
      (1 - η) / Real.pi * Real.log ((2 * (J : ℝ) + 3) / 3) - 2 / 27 := by
    have h1 : ∑ j ∈ Finset.Icc 1 J, (ww η j / A - (ww η j / A) ^ 3 / 3) ≤ ∑ j ∈ Finset.Icc 1 J, al η j :=
      Finset.sum_le_sum fun j _ => al_ge j hη1
    rw [Finset.sum_sub_distrib, sum_xx, c_diff] at h1
    have := sum_xx3 (η := η) J hη0.le hη1
    linarith
  have hS := log_J_lower hn
  have hcoef : 0 ≤ (1 - η) / Real.pi := div_nonneg (by linarith) hπ.le
  have hsum2 : ∑ j ∈ Finset.Icc 1 J, al η j ≥
      (1 - η) / Real.pi * (Real.log n / 2 - 2 * Real.log (Real.log n) - 1) - 2 / 27 := by
    have := mul_le_mul_of_nonneg_left hS hcoef
    linarith
  have hnp : 0 ≤ 2 * (((n : ℝ) + 1) / Real.pi) := by positivity
  simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have := mul_le_mul_of_nonneg_left hsum2 hnp
  simp only [Nat.add_sub_cancel]
  have e : 2 * ((n : ℝ) + 1) / Real.pi = 2 * (((n : ℝ) + 1) / Real.pi) := by ring
  rw [e]
  linarith

lemma Jn_le_n {n : ℕ} (hn : Real.exp 200 ≤ n) : (Jn n : ℝ) ≤ n := by
  have hL := log_ge hn
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hn
  have hn1 : (1 : ℝ) ≤ n := by have := Real.add_one_le_exp (200 : ℝ); linarith
  refine (Jn_le hn).trans ?_
  have h1 : Real.sqrt n ≤ n := by
    rw [Real.sqrt_le_iff]; exact ⟨hn0.le, by nlinarith⟩
  rw [div_le_iff₀ (by positivity)]
  have : (1 : ℝ) ≤ Real.log n ^ 2 := by nlinarith
  nlinarith [Real.sqrt_nonneg n]

lemma count_asymp (δ' : ℝ) (hδ : 0 < δ') :
    ∃ N : ℝ, ∀ n : ℕ, N ≤ n → Real.exp 200 ≤ n ∧
      (2 / Real.pi ^ 2 - δ') * ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) ≤
        2 * ((idxSet n (1 / Real.log n) (Jn n)).card : ℝ) := by
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have hπ4 := Real.pi_lt_four
  set ε := δ' * Real.pi ^ 2 / 16 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.1 ((Real.isLittleO_log_id_atTop).bound hε0)
  refine ⟨Real.exp (max (max L0 (26 / δ')) 200), fun n hn => ?_⟩
  have hmax : max (max L0 (26 / δ')) 200 ≤ Real.log n := by
    have := Real.log_le_log (Real.exp_pos _) hn
    rwa [Real.log_exp] at this
  have hn200 : Real.exp 200 ≤ n :=
    le_trans (Real.exp_le_exp.2 (le_trans (le_max_right _ _) le_rfl)) hn
  refine ⟨hn200, ?_⟩
  have hL : 200 ≤ Real.log n := le_trans (le_max_right _ _) hmax
  have hL1 : L0 ≤ Real.log n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hmax
  have hL2 : 26 / δ' ≤ Real.log n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hmax
  set L := Real.log n with hLd
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hn200
  have hlogL : Real.log L ≤ ε * L := by
    have := hL0 L hL1
    simpa [abs_of_pos (show 0 < L by linarith), abs_of_nonneg (Real.log_nonneg (by linarith : (1:ℝ) ≤ L))] using this
  have hcard := card_lower hn200
  have hJ := Jn_le_n hn200
  set card : ℝ := ((idxSet n (1 / L) (Jn n)).card : ℝ) with hcd
  have hcard0 : 0 ≤ card := by positivity
  have hlogn1 : Real.log ((n : ℝ) + 1) ≤ L + 1 := by
    have : Real.log ((n : ℝ) + 1) = Real.log n + Real.log (1 + 1 / n) := by
      rw [← Real.log_mul hn0.ne' (by positivity)]; congr 1; field_simp
    rw [this]
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (n : ℝ) by positivity)
    have h1n : 1 / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn0]; have := Real.add_one_le_exp (200 : ℝ); linarith
    linarith
  have hlogpos : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith [hn0])
  rcases le_or_gt (2 / Real.pi ^ 2 - δ') 0 with hneg | hpos
  · have : (2 / Real.pi ^ 2 - δ') * ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) ≤ 0 := by
      have : 0 ≤ ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) := by positivity
      nlinarith
    linarith
  · -- main case
    have hLpos : 0 < L := by linarith
    have hη : 1 / L ≤ 1 := by rw [div_le_one hLpos]; linarith
    have hk : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    -- A ≥ L/2 - 2εL - 3/2
    have hA : (1 - 1 / L) * (L / 2 - 2 * Real.log L - 1) ≥ L / 2 - 2 * ε * L - 3 / 2 := by
      have h1 : (1 - 1 / L) * (L / 2 - 2 * ε * L - 1) ≤ (1 - 1 / L) * (L / 2 - 2 * Real.log L - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h2 : (1 - 1 / L) * (L / 2 - 2 * ε * L - 1) = L / 2 - 2 * ε * L - 3 / 2 + 2 * ε + 1 / L := by
        field_simp; ring
      have : 0 ≤ 1 / L := by positivity
      linarith
    have hB : (1 - 1 / L) / Real.pi * (L / 2 - 2 * Real.log L - 1) ≥
        (L / 2 - 2 * ε * L - 3 / 2) / Real.pi := by
      rw [div_mul_eq_mul_div, ge_iff_le]
      exact div_le_div_of_nonneg_right hA hπ.le
    have key : 2 * (((n : ℝ) + 1) / Real.pi * ((L / 2 - 2 * ε * L - 3 / 2) / Real.pi - 2 / 27) * 2) -
        4 * (n : ℝ) ≤ 2 * card := by
      have e : 2 * ((n : ℝ) + 1) / Real.pi = ((n : ℝ) + 1) / Real.pi * 2 := by ring
      rw [e] at hcard
      have h3 := mul_le_mul_of_nonneg_left
        (show (L / 2 - 2 * ε * L - 3 / 2) / Real.pi - 2 / 27 ≤
          (1 - 1 / L) / Real.pi * (L / 2 - 2 * Real.log L - 1) - 2 / 27 by linarith)
        (show 0 ≤ ((n : ℝ) + 1) / Real.pi * 2 by positivity)
      nlinarith
    -- numeric finish
    have hbd : (2 / Real.pi ^ 2 - δ') * ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) ≤
        (2 / Real.pi ^ 2 - δ') * ((n : ℝ) + 1) * (L + 1) := by
      have : 0 ≤ (2 / Real.pi ^ 2 - δ') * ((n : ℝ) + 1) := by positivity
      exact mul_le_mul_of_nonneg_left hlogn1 this
    have hnum : (2 / Real.pi ^ 2 - δ') * (L + 1) ≤
        ((L / 2 - 2 * ε * L - 3 / 2) / Real.pi - 2 / 27) * (4 / Real.pi) - 4 := by
      have hπ2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
      have a1 : 8 / Real.pi ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have a2 : 8 / (27 * Real.pi) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      have a3 : 26 ≤ δ' * L := by rwa [div_le_iff₀ hδ, mul_comm] at hL2
      have a4 : 1 / Real.pi ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have e1 : ((L / 2 - 2 * ε * L - 3 / 2) / Real.pi - 2 / 27) * (4 / Real.pi) =
          2 * (L / Real.pi ^ 2) - 8 * ε * L / Real.pi ^ 2 - 6 / Real.pi ^ 2 - 8 / (27 * Real.pi) := by
        field_simp; ring
      have e2 : 8 * ε * L / Real.pi ^ 2 = δ' * L / 2 := by rw [hε]; field_simp; ring
      have e3 : (2 / Real.pi ^ 2 - δ') * (L + 1) =
          2 * (L / Real.pi ^ 2) + 2 / Real.pi ^ 2 - δ' * L - δ' := by ring
      have e4 : 6 / Real.pi ^ 2 = 6 * (1 / Real.pi ^ 2) := by ring
      have e5 : 2 / Real.pi ^ 2 = 2 * (1 / Real.pi ^ 2) := by ring
      have e6 : 8 / Real.pi ^ 2 = 8 * (1 / Real.pi ^ 2) := by ring
      rw [e1, e2, e3]
      linarith
    have hfin := mul_le_mul_of_nonneg_left hnum hk.le
    have hn1 : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have eK : 2 * (((n : ℝ) + 1) / Real.pi * ((L / 2 - 2 * ε * L - 3 / 2) / Real.pi - 2 / 27) * 2) =
        ((n : ℝ) + 1) * (((L / 2 - 2 * ε * L - 3 / 2) / Real.pi - 2 / 27) * (4 / Real.pi)) := by ring
    have eF : (2 / Real.pi ^ 2 - δ') * ((n : ℝ) + 1) * (L + 1) =
        ((n : ℝ) + 1) * ((2 / Real.pi ^ 2 - δ') * (L + 1)) := by ring
    have eG : ((n : ℝ) + 1) * (((L / 2 - 2 * ε * L - 3 / 2) / Real.pi - 2 / 27) * (4 / Real.pi) - 4) =
        ((n : ℝ) + 1) * (((L / 2 - 2 * ε * L - 3 / 2) / Real.pi - 2 / 27) * (4 / Real.pi)) - 4 * ((n : ℝ) + 1) := by ring
    linarith

end

end KoiranRealTau
