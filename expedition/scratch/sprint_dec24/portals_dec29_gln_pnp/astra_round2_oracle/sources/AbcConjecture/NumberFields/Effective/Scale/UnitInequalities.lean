import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import AbcConjecture.NumberFields.Effective.Scale.Arithmetic

open scoped NNReal
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations

theorem rpow_one_div_twenty_pow {J : ℝ} (hJ : 0 ≤ J) (k : ℕ) :
    (J ^ (1 / 20 : ℝ)) ^ k = J ^ ((k : ℝ) / 20) := by
  rw [← Real.rpow_mul_natCast hJ]
  congr 1
  ring

theorem mul_pow_le_pow_of_chain {c q t w : ℝ} {a k : ℕ} (hc : c ≤ q) (hq : 1 ≤ q) (ha : a < 200)
    (ht : q ^ 200 ≤ t) (htw : t ≤ w) (hw : 1 ≤ w) (hk : k ≠ 0) : c * q ^ a ≤ w ^ k :=
  calc c * q ^ a ≤ q * q ^ a := mul_le_mul_of_nonneg_right hc (pow_nonneg (by linarith) a)
    _ = q ^ (a + 1) := by ring
    _ ≤ q ^ 200 := pow_le_pow_right₀ hq (by omega)
    _ ≤ t := ht
    _ ≤ w := htw
    _ ≤ w ^ k := le_self_pow₀ hw hk

theorem pow_le_pow_of_chain {q t w : ℝ} {a k : ℕ} (hq : 1 ≤ q) (ha : a ≤ 200)
    (ht : q ^ 200 ≤ t) (htw : t ≤ w) (hw : 1 ≤ w) (hk : k ≠ 0) : q ^ a ≤ w ^ k :=
  calc q ^ a ≤ q ^ 200 := pow_le_pow_right₀ hq ha
    _ ≤ t := ht
    _ ≤ w := htw
    _ ≤ w ^ k := le_self_pow₀ hw hk

theorem two_mul_le_two_mul_sq {n q : ℝ} (hn : n ≤ q) (hq : 1 ≤ q) : 2 * n ≤ (2 * q) ^ 2 := by nlinarith

theorem neg_sq_le_twenty_mul_neg {t : ℝ} (ht : 20 ≤ t) : -t ^ 2 ≤ 20 * -t := by nlinarith

theorem mul_sub_sq_le_twenty_mul_neg {n t : ℝ} (h : 11 * n + 20 ≤ t) (ht : 0 ≤ t) :
    n * (11 * t) - t ^ 2 ≤ 20 * -t := by nlinarith

theorem sq_add_le_cube {t : ℝ} (ht : 4000 ≤ t) : t ^ 2 + 11 * t ≤ t ^ 3 := by nlinarith

theorem two_lt_sq_of_twenty_le {J : ℝ} (h : 20 ≤ J) : 2 < J ^ 2 := by nlinarith

theorem numsOfPreOf : NumsOfPreOf := by
  intro _ pb A d n S b C J t Q hP
  obtain ⟨h4000, hlam, hlamu, htbu, hexp⟩ := pb S b C J t Q hP
  have hJ20 : (20 : ℝ) ≤ J := hP.big.J_ge
  have hJ0 : 0 ≤ J := by linarith
  have hJpos : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hu : J ^ (1 / 10 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 2 := by rw [rpow_one_div_twenty_pow hJ0]; norm_num
  have hv : J ^ (1 / 4 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 5 := by rw [rpow_one_div_twenty_pow hJ0]; norm_num
  have hD : J ^ (5 / 4 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 25 := by rw [rpow_one_div_twenty_pow hJ0]; norm_num
  have hpi : J ^ (-1 / 2 : ℝ) = ((J ^ (1 / 20 : ℝ)) ^ 10)⁻¹ := by
    rw [rpow_one_div_twenty_pow hJ0, ← Real.rpow_neg hJ0]; norm_num
  have hJw : J = (J ^ (1 / 20 : ℝ)) ^ 20 := by rw [rpow_one_div_twenty_pow hJ0]; norm_num
  have hw0 : 0 ≤ J ^ (1 / 20 : ℝ) := Real.rpow_nonneg hJ0 _
  have hρ : (⌊J ^ (1 / 10 : ℝ)⌋₊ : ℝ) ≤ J ^ (1 / 10 : ℝ) := Nat.floor_le (Real.rpow_nonneg hJ0 _)
  have hRm : (S.Rm : ℝ) ≤ J ^ (1 / 4 : ℝ) := by rw [hP.num.Rm]; exact Nat.floor_le (Real.rpow_nonneg hJ0 _)
  rw [hu] at hρ htbu hlamu
  rw [hv] at hRm
  generalize J ^ (1 / 20 : ℝ) = w at hu hv hD hpi hJw hw0 hρ hRm htbu hlamu
  have hq : (100 : ℝ) ≤ Q := by exact_mod_cast hP.Q_ge
  have hq1 : (1 : ℝ) ≤ Q := by linarith
  have hq0 : (0 : ℝ) < Q := by linarith
  have ht : (Q : ℝ) ^ 200 ≤ t := hP.t_ge
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hb : 20 ≤ b := hP.big.b_ge
  have ht50 : t ^ 50 ≤ w ^ 2 := (pow_le_pow_right₀ ht1 (by omega)).trans htbu
  have htw : t ≤ w := by
    have h2 : t ^ 2 ≤ w ^ 2 := (pow_le_pow_right₀ ht1 (by norm_num)).trans ht50
    exact (pow_le_pow_iff_left₀ ht0 hw0 (by norm_num)).1 h2
  have hw1 : 1 ≤ w := ht1.trans htw
  have hwpos : 0 < w := by linarith
  have hlam0 : (0 : ℝ) ≤ S.lam := S.lam.2
  have hlamw : (S.lam : ℝ) ≤ w ^ 2 :=
    (le_mul_of_one_le_right hlam0 (one_le_pow₀ ht1)).trans hlamu
  have hqJ : (Q : ℝ) ^ 200 ≤ J := by
    rw [hJw]; exact pow_le_pow_of_chain hq1 le_rfl ht htw hw1 (by norm_num)
  have hc₀ : S.c₀ ≤ t ^ 2 := hP.num.c₀
  have hc₀0 : 0 ≤ S.c₀ := S.hA.nonneg
  have hcR : S.c₀ * (S.Rm : ℝ) ^ 2 ≤ J := by
    have h1 : t ^ 2 ≤ w ^ 10 := (pow_le_pow_left₀ ht0 htw 2).trans (pow_le_pow_right₀ hw1 (by norm_num))
    calc S.c₀ * (S.Rm : ℝ) ^ 2 ≤ t ^ 2 * (w ^ 5) ^ 2 := by gcongr
      _ ≤ w ^ 10 * (w ^ 5) ^ 2 := by gcongr
      _ = J := by rw [hJw]; ring
  have hη : S.η = (J ^ 2)⁻¹ := by rw [hP.num.η, inv_pow]
  have hJ64 : (J ^ 2)⁻¹ * J ^ 6 = J ^ 4 := by
    rw [inv_mul_eq_div, div_eq_iff (by positivity)]; ring
  have hexp20 : Real.exp (20 * -t) ≤ (J⁻¹) ^ 20 := by
    rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hexp 20
  refine
    { Q_ge := hP.Q_ge
      n_pos := hP.n_pos
      n_le := hP.n_le
      J_ge := ?_
      lam_ge := ?_
      kap := ?_
      eX := ?_
      tr := ?_
      mg := ?_
      low := ?_
      lost := ?_
      room := ?_
      prob := ?_
      zs := ?_
      sizes := ?_
      win := ?_
      nodes := ?_ }
  ·
    show (Q : ℝ) ^ 60 ≤ J
    exact (pow_le_pow_right₀ hq1 (by norm_num)).trans hqJ
  ·
    show (Q : ℝ) ^ 60 ≤ (S.lam : ℝ)
    calc (Q : ℝ) ^ 60 ≤ (Q : ℝ) ^ 200 := pow_le_pow_right₀ hq1 (by norm_num)
      _ ≤ t := ht
      _ ≤ t ^ 20 := le_self_pow₀ ht1 (by norm_num)
      _ ≤ S.lam := hlam
  · obtain ⟨k1, k2, -, k4⟩ := hP.num.kap
    exact ⟨k1, k2, k4⟩
  ·
    show 0 ≤ S.eX ∧ S.eX * (Q : ℝ) ^ 2 ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60
    obtain ⟨e0, e1⟩ := hP.num.eX
    refine ⟨e0, ?_⟩
    have hn : (n : ℝ) ≤ Q := by exact_mod_cast hP.n_le
    have hs : √(2 * (n : ℝ)) ≤ 2 * Q := Real.sqrt_le_iff.2 ⟨by positivity, two_mul_le_two_mul_sq hn hq1⟩
    have h63 : 2 * (Q : ℝ) ^ 63 ≤ t ^ 2 :=
      mul_pow_le_pow_of_chain (by linarith) hq1 (by norm_num) ht le_rfl ht1 (by norm_num)
    calc S.eX * (Q : ℝ) ^ 2 ≤ (√(2 * (n : ℝ)) * S.lam / t ^ 2) * (Q : ℝ) ^ 2 := by gcongr
      _ ≤ (2 * Q * S.lam / t ^ 2) * (Q : ℝ) ^ 2 := by gcongr
      _ ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        calc 2 * (Q : ℝ) * S.lam * (Q : ℝ) ^ 2 * (Q : ℝ) ^ 60 = S.lam * (2 * (Q : ℝ) ^ 63) := by ring
          _ ≤ S.lam * t ^ 2 := mul_le_mul_of_nonneg_left h63 hlam0
  ·
    show S.tr ≤ 1 / (Q : ℝ) ^ 60 ∧ S.η ≤ 1 / (Q : ℝ) ^ 60
    have hq60 : (Q : ℝ) ^ 60 ≤ J ^ 2 :=
      ((pow_le_pow_right₀ hq1 (by norm_num)).trans hqJ).trans (le_self_pow₀ hJ1 (by norm_num))
    refine ⟨?_, ?_⟩
    · unfold Lev.tr
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h120 : 8 * (Q : ℝ) ^ 120 ≤ w ^ 35 :=
        mul_pow_le_pow_of_chain (by linarith) hq1 (by norm_num) ht htw hw1 (by norm_num)
      calc 8 * (S.Rm : ℝ) * S.η ≤ 8 * w ^ 5 * (J ^ 2)⁻¹ := by rw [hη]; gcongr
        _ = 8 * w ^ 5 / (w ^ 20) ^ 2 := by rw [hJw, div_eq_mul_inv]
        _ ≤ (1 / (Q : ℝ) ^ 60) ^ 2 := by
          rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          calc 8 * w ^ 5 * ((Q : ℝ) ^ 60) ^ 2 = w ^ 5 * (8 * (Q : ℝ) ^ 120) := by ring
            _ ≤ w ^ 5 * w ^ 35 := by gcongr
            _ = 1 * (w ^ 20) ^ 2 := by ring
    · rw [hη, one_div]
      exact inv_anti₀ (by positivity) hq60
  ·
    show 2 * S.c₀ * (S.Rm : ℝ) ^ 2 ≤ J / (Q : ℝ) ^ 60
    rw [le_div_iff₀ (by positivity)]
    have h61 : 2 * (Q : ℝ) ^ 60 ≤ t ^ 1 :=
      mul_pow_le_pow_of_chain (by linarith) hq1 (by norm_num) ht le_rfl ht1 (by norm_num)
    calc 2 * S.c₀ * (S.Rm : ℝ) ^ 2 * (Q : ℝ) ^ 60 = S.c₀ * (S.Rm : ℝ) ^ 2 * (2 * (Q : ℝ) ^ 60) := by ring
      _ ≤ t ^ 2 * (w ^ 5) ^ 2 * t ^ 1 := by gcongr
      _ = w ^ 10 * t ^ 3 := by ring
      _ ≤ w ^ 10 * w ^ 10 := by
        gcongr
        exact (pow_le_pow_left₀ ht0 htw 3).trans (pow_le_pow_right₀ hw1 (by norm_num))
      _ = J := by rw [hJw]; ring
  ·
    show Q ^ 60 * ⌊J ^ (1 / 10 : ℝ)⌋₊ ≤ S.Rm ∧ (Q : ℝ) ^ 60 * (⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) * J ^ 2 ≤ S.Dm ∧
      J ≤ J ^ 2 ∧ (S.lam : ℝ) ≤ (⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ)
    rw [hu]
    have h3 : (Q : ℝ) ^ 60 ≤ w ^ 3 := pow_le_pow_of_chain hq1 (by norm_num) ht htw hw1 (by norm_num)
    have h18 : (Q : ℝ) ^ 60 ≤ w ^ 18 := pow_le_pow_of_chain hq1 (by norm_num) ht htw hw1 (by norm_num)
    refine ⟨?_, ?_, le_self_pow₀ hJ1 (by norm_num), ?_⟩
    · rw [hP.num.Rm]
      apply Nat.le_floor
      push_cast
      rw [hv]
      calc (Q : ℝ) ^ 60 * (⌊w ^ 2⌋₊ : ℝ) ≤ w ^ 3 * w ^ 2 := by gcongr
        _ = w ^ 5 := by ring
    · rw [hP.num.Dm]
      calc (Q : ℝ) ^ 60 * (⌊w ^ 2⌋₊ : ℕ) * J ^ 2 ≤ (w ^ 18 * w ^ 2) * J ^ 2 := by gcongr
        _ = J * J ^ 2 := by rw [hJw]; ring
        _ = J ^ 3 := by ring
    · rw [hP.num.lam]
      have hc : ((⌈t ^ b⌉₊ : ℕ) : ℝ) ≤ w ^ 2 := hP.num.lam ▸ hlamw
      exact_mod_cast Nat.le_floor hc
  ·
    show 0 ≤ S.lost ∧ S.lost ≤ J ^ 6 ∧ (Q : ℝ) ^ 20 * J ^ 2 ≤ S.η * J ^ 6
    have hlost : S.lost = 4 * (J ^ 3 + S.c₀ * (S.Rm : ℝ) ^ 2) / (J ^ 2)⁻¹ := by
      unfold Lev.lost; rw [hP.num.Dm, hη]
    refine ⟨?_, ?_, ?_⟩
    · rw [hlost]
      exact div_nonneg (mul_nonneg (by norm_num) (add_nonneg (by positivity)
        (mul_nonneg hc₀0 (sq_nonneg _)))) (by positivity)
    · rw [hlost, div_le_iff₀ (by positivity), mul_comm (J ^ 6), hJ64]
      have hJ3 : J ≤ J ^ 3 := le_self_pow₀ hJ1 (by norm_num)
      calc 4 * (J ^ 3 + S.c₀ * (S.Rm : ℝ) ^ 2) ≤ 4 * (J ^ 3 + J ^ 3) := by gcongr; exact hcR.trans hJ3
        _ = 8 * J ^ 3 := by ring
        _ ≤ J * J ^ 3 := by gcongr; linarith
        _ = J ^ 4 := by ring
    · rw [hη, hJ64]
      have h20 : (Q : ℝ) ^ 20 ≤ J ^ 2 :=
        ((pow_le_pow_right₀ hq1 (by norm_num)).trans hqJ).trans (le_self_pow₀ hJ1 (by norm_num))
      calc (Q : ℝ) ^ 20 * J ^ 2 ≤ J ^ 2 * J ^ 2 := by gcongr
        _ = J ^ 4 := by ring
  ·
    show (Q : ℝ) ^ 60 * J ^ 6 < S.W.card
    have hcard : J ^ 9 / 2 ≤ S.W.card := hP.num.card
    have h60 : (Q : ℝ) ^ 60 ≤ J := (pow_le_pow_right₀ hq1 (by norm_num)).trans hqJ
    have h2 : 2 * J ^ 7 < J ^ 9 := by
      have hJ2 : (2 : ℝ) < J ^ 2 := two_lt_sq_of_twenty_le hJ20
      calc 2 * J ^ 7 < J ^ 2 * J ^ 7 := mul_lt_mul_of_pos_right hJ2 (by positivity)
        _ = J ^ 9 := by ring
    calc (Q : ℝ) ^ 60 * J ^ 6 ≤ J * J ^ 6 := by gcongr
      _ = J ^ 7 := by ring
      _ < J ^ 9 / 2 := by linarith
      _ ≤ S.W.card := hcard
  ·
    show 0 < J ^ (-1 / 2 : ℝ) ∧ (Q : ℝ) ^ 60 * Real.exp (-t ^ 2) ≤ J ^ (-1 / 2 : ℝ) ∧
      (Q : ℝ) ^ 60 * Real.exp (n * S.lP - t ^ 2) ≤ J ^ (-1 / 2 : ℝ)
    have hfin : (Q : ℝ) ^ 60 * Real.exp (20 * -t) ≤ J ^ (-1 / 2 : ℝ) := by
      have h390 : (Q : ℝ) ^ 60 ≤ w ^ 390 := pow_le_pow_of_chain hq1 (by norm_num) ht htw hw1 (by norm_num)
      have hwne : w ≠ 0 := hwpos.ne'
      calc (Q : ℝ) ^ 60 * Real.exp (20 * -t) ≤ w ^ 390 * ((w ^ 20)⁻¹) ^ 20 := by
            gcongr
            rw [← hJw]; exact hexp20
        _ = J ^ (-1 / 2 : ℝ) := by rw [hpi]; field_simp <;> ring
    refine ⟨Real.rpow_pos_of_pos hJpos _, ?_, ?_⟩
    · refine le_trans ?_ hfin
      gcongr
      exact neg_sq_le_twenty_mul_neg (by linarith)
    · refine le_trans ?_ hfin
      gcongr
      rw [hP.num.lP]
      exact mul_sub_sq_le_twenty_mul_neg hP.big.t_ge.2.1 ht0
  ·
    show 0 ≤ t ^ 2 ∧ 0 ≤ S.lP ∧ t ^ 2 + S.lP ≤ J / (Q : ℝ) ^ 60 ∧
      J / (Q : ℝ) ^ 12 + 2 * t ^ 2 ≤ lowestLevelSize J t Q ∧ lowestLevelSize J t Q ≤ 2 * (J / (Q : ℝ) ^ 12)
    have h4 : t ^ 4 ≤ J := by
      rw [hJw]
      exact (pow_le_pow_left₀ ht0 htw 4).trans (pow_le_pow_right₀ hw1 (by norm_num))
    have ht3 : t ^ 2 + 11 * t ≤ t ^ 3 := sq_add_le_cube h4000
    refine ⟨sq_nonneg t, by rw [hP.num.lP]; linarith, ?_, le_rfl, ?_⟩
    · rw [hP.num.lP, le_div_iff₀ (by positivity)]
      have h60 : (Q : ℝ) ^ 60 ≤ t := (pow_le_pow_right₀ hq1 (by norm_num)).trans ht
      calc (t ^ 2 + 11 * t) * (Q : ℝ) ^ 60 ≤ t ^ 3 * t := by gcongr
        _ = t ^ 4 := by ring
        _ ≤ J := h4
    · unfold lowestLevelSize
      have h12 : 2 * (Q : ℝ) ^ 12 ≤ t ^ 1 :=
        mul_pow_le_pow_of_chain (by linarith) hq1 (by norm_num) ht le_rfl ht1 (by norm_num)
      have h2t : 2 * t ^ 2 ≤ J / (Q : ℝ) ^ 12 := by
        rw [le_div_iff₀ (by positivity)]
        calc 2 * t ^ 2 * (Q : ℝ) ^ 12 = t ^ 2 * (2 * (Q : ℝ) ^ 12) := by ring
          _ ≤ t ^ 2 * t ^ 1 := by gcongr
          _ = t ^ 3 := by ring
          _ ≤ t ^ 4 := pow_le_pow_right₀ ht1 (by norm_num)
          _ ≤ J := h4
      linarith
  ·
    show t ^ 2 ∈ S.sizes ∧ ∀ i : ℕ, i ≤ Q ^ 13 + 1 → lowestLevelSize J t Q + i * (J / (Q : ℝ) ^ 13) ∈ S.sizes
    rw [hP.sizes]
    refine ⟨Finset.mem_insert_self _ _, fun i hi => Finset.mem_insert_of_mem ?_⟩
    exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩
  ·
    intro P hPW
    obtain ⟨p1, p2⟩ := hP.num.win P hPW
    refine ⟨?_, p2⟩
    show (S.lam : ℝ) ^ 3 ≤ ((P : ℕ) : ℝ)
    have hlJ : (S.lam : ℝ) ≤ J := by
      rw [hJw]; exact hlamw.trans (pow_le_pow_right₀ hw1 (by norm_num))
    calc (S.lam : ℝ) ^ 3 ≤ J ^ 3 := pow_le_pow_left₀ hlam0 hlJ 3
      _ ≤ J ^ 10 := pow_le_pow_right₀ hJ1 (by norm_num)
      _ ≤ _ := p1
  ·
    show 2 ≤ Q ^ 122 ∧ Q ^ 122 * ⌊t ^ (b + 16)⌋₊ ≤ ⌊J ^ (1 / 10 : ℝ)⌋₊ ∧
      ((Q ^ 122 : ℕ) : ℝ) * J ^ (5 / 4 : ℝ) ≤ J ^ 2
    rw [hu]
    refine ⟨?_, ?_, ?_⟩
    · have hQ : 100 ≤ Q := hP.Q_ge
      calc 2 ≤ Q := by omega
        _ ≤ Q ^ 122 := Nat.le_self_pow (by norm_num) Q
    · apply Nat.le_floor
      push_cast
      have h122 : (Q : ℝ) ^ 122 ≤ t := (pow_le_pow_right₀ hq1 (by norm_num)).trans ht
      calc (Q : ℝ) ^ 122 * (⌊t ^ (b + 16)⌋₊ : ℝ) ≤ t * t ^ (b + 16) := by
            gcongr
            exact Nat.floor_le (by positivity)
        _ = t ^ (b + 17) := by ring
        _ ≤ t ^ (b + 30) := pow_le_pow_right₀ ht1 (by omega)
        _ ≤ w ^ 2 := htbu
    · push_cast
      rw [hD, hJw]
      have h15 : (Q : ℝ) ^ 122 ≤ w ^ 15 := pow_le_pow_of_chain hq1 (by norm_num) ht htw hw1 (by norm_num)
      calc (Q : ℝ) ^ 122 * w ^ 25 ≤ w ^ 15 * w ^ 25 := by gcongr
        _ = (w ^ 20) ^ 2 := by ring

end AbcNumberFields.E.Scale
