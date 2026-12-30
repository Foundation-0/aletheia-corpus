import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights NumberField UniformInequality

namespace ScaleUnitInequalities

private theorem rpow_one_div_twenty_pow {J : ℝ} (hJ : 0 ≤ J) (k : ℕ) :
    (J ^ (1 / 20 : ℝ)) ^ k = J ^ ((k : ℝ) / 20) := by
  rw [← Real.rpow_mul_natCast hJ]
  congr 1
  ring

private theorem exists_twentieth_root {J : ℝ} (hJ : 0 ≤ J) :
    ∃ v : ℝ, 0 ≤ v ∧ J = v ^ 20 ∧ J ^ (1 / 10 : ℝ) = v ^ 2 ∧ J ^ (1 / 5 : ℝ) = v ^ 4 ∧
      J ^ (3 / 5 : ℝ) = v ^ 12 ∧ J ^ (5 / 4 : ℝ) = v ^ 25 := by
  refine ⟨J ^ (1 / 20 : ℝ), Real.rpow_nonneg hJ _, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [rpow_one_div_twenty_pow hJ] <;> norm_num

end ScaleUnitInequalities

set_option maxHeartbeats 400000 in
theorem ctxNumsOf : UnitInequalitiesOf := by
  intro hf pb A n S₀ S b C Q V U p j₀ J t G Ω hP
  obtain ⟨htl, hlt, -, ⟨hQVU, -, hΩU⟩, hmg, hlost0, hlost, htr, hcard, hRm, -, hnt⟩ := pb hP
  obtain ⟨hQleQpow, hn0, hnQ, hV8, hUt⟩ := hP.par.Q_ge
  obtain ⟨hc₀, hpmin, hlP, hlam, hκ, -, hDm, hη⟩ := hP.above.eq
  obtain ⟨-, -, -, hloss⟩ := hP.par.size
  have hJ20 : (20 : ℝ) ≤ J := hP.big.J_ge
  have hJ0 : 0 ≤ J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  obtain ⟨v, hv0, hJv, h10, h5, h35, h54⟩ := ScaleUnitInequalities.exists_twentieth_root hJ0
  have hq : (100 : ℝ) ≤ Q := by exact_mod_cast hQleQpow
  have hq1 : (1 : ℝ) ≤ Q := by linarith
  have hq0 : (0 : ℝ) < Q := by linarith
  have hqu : (Q : ℝ) ^ 100 ≤ U := by
    have hQU : Q ^ 100 ≤ U := (Nat.le_mul_of_pos_right _ (by omega)).trans hQVU
    exact_mod_cast hQU
  have hu : (100 : ℝ) ≤ U := hq.trans ((le_self_pow₀ hq1 (by norm_num)).trans hqu)
  have hu1 : (1 : ℝ) ≤ U := by linarith
  have hut : ∀ k ≤ 60, (U : ℝ) ^ k ≤ t := fun k hk => (pow_le_pow_right₀ hu1 hk).trans hUt
  have ht1 : 1 ≤ t := (one_le_pow₀ hu1).trans hUt
  have ht0 : 0 ≤ t := by linarith
  have hqt : ∀ k ≤ 300, (Q : ℝ) ^ k ≤ t := fun k hk =>
    calc (Q : ℝ) ^ k ≤ (Q : ℝ) ^ 300 := pow_le_pow_right₀ hq1 hk
      _ = ((Q : ℝ) ^ 100) ^ 3 := by ring
      _ ≤ (U : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hqu 3
      _ ≤ t := hut 3 (by norm_num)
  rw [h10] at hlt
  have hlam0 : (0 : ℝ) ≤ S.lam := S.lam.2
  have hlam1 : (1 : ℝ) ≤ S.lam := (one_le_pow₀ ht1).trans htl
  have htv2 : ∀ k ≤ 49, t ^ k ≤ v ^ 2 := fun k hk =>
    calc t ^ k ≤ t ^ 49 := pow_le_pow_right₀ ht1 hk
      _ = t ^ 20 * t ^ 29 := by ring
      _ ≤ S.lam * t ^ 29 := by gcongr
      _ ≤ v ^ 2 := hlt
  have hlamv : (S.lam : ℝ) ≤ v ^ 2 := (le_mul_of_one_le_right hlam0 (one_le_pow₀ ht1)).trans hlt
  have htv : t ≤ v := by
    have h2 : t ^ 2 ≤ v ^ 2 := htv2 2 (by norm_num)
    exact (pow_le_pow_iff_left₀ ht0 hv0 (by norm_num)).1 h2
  have hv1 : 1 ≤ v := ht1.trans htv
  have hvv : ∀ {a c : ℕ}, a ≤ c → v ^ a ≤ v ^ c := fun h => pow_le_pow_right₀ hv1 h
  have hqv : ∀ k ≤ 300, ∀ m ≠ 0, (Q : ℝ) ^ k ≤ v ^ m := fun k hk m hm =>
    ((hqt k hk).trans htv).trans (le_self_pow₀ hv1 hm)
  have htv1 : t ≤ v ^ 2 := by simpa using htv2 1 (by norm_num)
  have hv2J : v ^ 2 ≤ J := hJv ▸ hvv (by norm_num)
  have htJ : t ≤ J := htv1.trans hv2J
  have hlamJ : (S.lam : ℝ) ≤ J := hlamv.trans hv2J
  have hqJ : ∀ k ≤ 300, (Q : ℝ) ^ k ≤ J := fun k hk => (hqt k hk).trans htJ
  have hρ : (⌊v ^ 2⌋₊ : ℝ) ≤ v ^ 2 := Nat.floor_le (by positivity)
  have hρ0 : (0 : ℝ) ≤ ⌊v ^ 2⌋₊ := Nat.cast_nonneg _
  have hρL1 : 1 ≤ (U : ℝ) ^ 9 * S.lam := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu1) hlam1
  have hρL : ((mkLift S V U J t).ρ : ℝ) ≤ 2 * (U : ℝ) ^ 9 * S.lam := by
    have := Nat.ceil_lt_add_one (R := ℝ) (a := (U : ℝ) ^ 9 * S.lam) (by linarith)
    change ((⌈(U : ℝ) ^ 9 * S.lam⌉₊ : ℕ) : ℝ) ≤ _
    linarith
  have hρLpos : 1 ≤ (mkLift S V U J t).ρ := Nat.ceil_pos.2 (lt_of_lt_of_le one_pos hρL1)
  have hkρ : (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((mkLift S V U J t).ρ : ℝ)) ≤ v ^ 2 :=
    calc (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((mkLift S V U J t).ρ : ℝ))
          ≤ (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * (2 * (U : ℝ) ^ 9 * S.lam)) := by gcongr
      _ = S.lam * ((Q : ℝ) ^ 167 * (2 * (U : ℝ) ^ 9)) := by ring
      _ ≤ S.lam * (t * t) := by
          gcongr
          · exact hqt 167 (by norm_num)
          · calc 2 * (U : ℝ) ^ 9 ≤ U * (U : ℝ) ^ 9 := by gcongr; linarith
              _ = (U : ℝ) ^ 10 := by ring
              _ ≤ t := hut 10 (by norm_num)
      _ ≤ S.lam * t ^ 29 := by
          rw [← sq]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 (by norm_num)) hlam0
      _ ≤ v ^ 2 := hlt
  have hΩ : (Ω.r : ℝ) ≤ U := by exact_mod_cast hΩU
  obtain ⟨-, -, -, -, -, -, -, hfl0, -⟩ := hf (0 : 𝓞 A.F) 0
  have hflag0 : 0 ≤ flagLoss A.F n := by unfold flagLoss; positivity
  have hdiff0 : 0 ≤ differentSize A.F := hP.par.size.2.1
  have hflJ : (Q : ℝ) * fieldLoss A.F ≤ J :=
    calc (Q : ℝ) * fieldLoss A.F ≤ (Q : ℝ) ^ 100 * fieldLoss A.F := by
          gcongr; exact le_self_pow₀ hq1 (by norm_num)
      _ ≤ (Q : ℝ) ^ 100 * (differentSize A.F + fieldLoss A.F + flagLoss A.F n) := by
          gcongr; linarith
      _ ≤ J := hloss
  have hflQ : fieldLoss A.F ≤ J / Q := by
    rw [le_div_iff₀ hq0, mul_comm]; exact hflJ
  refine
    { Q_ge := hQleQpow
      n_pos := hn0
      n_le := hnQ
      J_ge := hqJ 60 (by norm_num)
      lam_ge := ?_
      kap := ?_
      tr := ?_
      mg := ?_
      low := ?_
      lost := ?_
      room := ?_
      prob := ?_
      zs := ?_
      win := ?_
      nodes := ?_
      slim := ?_
      field := ?_
      depth := hP.par.depth.2.2 }
  ·
    change (Q : ℝ) ^ 60 ≤ (S.lam : ℝ)
    exact (hqt 60 (by norm_num)).trans ((le_self_pow₀ ht1 (by norm_num)).trans htl)
  ·
    change (S.lam : ℝ) ^ 2 / 3 ≤ S.κ ∧ S.κ ≤ 2 / 5 * (S.lam : ℝ) ^ 2
    rw [hκ, hlam]
    obtain ⟨k1, k2, -, k4⟩ := hP.num.kap
    exact ⟨k1.trans k2, k4⟩
  ·
    change S.tr ≤ 1 / (Q : ℝ) ^ 60 ∧ S.η ≤ 1 / (Q : ℝ) ^ 60
    refine ⟨htr.trans (one_div_le_one_div_of_le (by positivity) (hqt 60 (by norm_num))), ?_⟩
    rw [hη, hP.num.η, inv_pow, one_div]
    exact inv_anti₀ (by positivity) ((hqJ 60 (by norm_num)).trans (le_self_pow₀ hJ1 (by norm_num)))
  ·
    change S.mg ≤ J / (Q : ℝ) ^ 60
    rw [h35] at hmg
    rw [le_div_iff₀ (by positivity)]
    have h8 : (Q : ℝ) ^ 60 ≤ v ^ 8 := hqv 60 (by norm_num) 8 (by norm_num)
    calc S.mg * (Q : ℝ) ^ 60 ≤ v ^ 12 * v ^ 8 := mul_le_mul hmg h8 (by positivity) (by positivity)
      _ = J := by rw [hJv]; ring
  ·
    change Q ^ 200 * ⌊J ^ (1 / 10 : ℝ)⌋₊ ≤ S.Rm ∧
      (Q : ℝ) ^ 200 * ((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ) * J ^ 2 ≤ S.Dm ∧ J ≤ J ^ 2 ∧
        (S.lam : ℝ) ≤ ((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ)
    rw [h10]
    have hQpowLeSq : (Q : ℝ) ^ 200 ≤ v ^ 2 := (hqt 200 (by norm_num)).trans htv1
    have h4 : (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) ≤ v ^ 4 :=
      calc (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) ≤ v ^ 2 * v ^ 2 := mul_le_mul hQpowLeSq hρ hρ0 (by positivity)
        _ = v ^ 4 := by ring
    refine ⟨?_, ?_, le_self_pow₀ hJ1 (by norm_num), ?_⟩
    · have : (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) ≤ S.Rm := h4.trans (h5 ▸ hRm)
      exact_mod_cast this
    · rw [hDm, hP.num.Dm]
      calc (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) * J ^ 2 ≤ v ^ 4 * J ^ 2 := by gcongr
        _ ≤ J * J ^ 2 := by gcongr; exact hJv ▸ hvv (by norm_num)
        _ = J ^ 3 := by ring
    · have hN : (S.lam : ℝ) = ((⌈t ^ b⌉₊ : ℕ) : ℝ) := by rw [hlam]; exact hP.num.lam
      rw [hN]
      exact_mod_cast Nat.le_floor (hN ▸ hlamv)
  ·
    change 0 ≤ S.lost ∧ (Q : ℝ) ^ 20 * S.lost ≤ J ^ 6 ∧
      (Q : ℝ) ^ 20 * (((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ) * J ^ 2) ≤ S.η * J ^ 6
    rw [h10, hη, hP.num.η]
    have h21 : 24 * (Q : ℝ) ^ 20 ≤ J :=
      calc 24 * (Q : ℝ) ^ 20 ≤ Q * (Q : ℝ) ^ 20 := by gcongr; linarith
        _ = (Q : ℝ) ^ 21 := by ring
        _ ≤ J := hqJ 21 (by norm_num)
    have h20 : (Q : ℝ) ^ 20 ≤ v ^ 2 :=
      (hqt 20 (by norm_num)).trans htv1
    refine ⟨hlost0, ?_, ?_⟩
    · calc (Q : ℝ) ^ 20 * S.lost ≤ (Q : ℝ) ^ 20 * (24 * J ^ 5) := by gcongr
        _ = (24 * (Q : ℝ) ^ 20) * J ^ 5 := by ring
        _ ≤ J * J ^ 5 := by gcongr
        _ = J ^ 6 := by ring
    · have hJ4 : J⁻¹ ^ 2 * J ^ 6 = J ^ 4 := by
        have : J ≠ 0 := by linarith
        field_simp
      rw [hJ4]
      calc (Q : ℝ) ^ 20 * ((⌊v ^ 2⌋₊ : ℝ) * J ^ 2) ≤ v ^ 2 * (v ^ 2 * J ^ 2) := by gcongr
        _ = v ^ 4 * J ^ 2 := by ring
        _ ≤ J ^ 2 * J ^ 2 := by
            gcongr; rw [hJv, ← pow_mul]; exact hvv (by norm_num)
        _ = J ^ 4 := by ring
  ·
    change (Q : ℝ) ^ 60 * J ^ 6 < S.card
    calc (Q : ℝ) ^ 60 * J ^ 6 ≤ J * J ^ 6 := by gcongr; exact hqJ 60 (by norm_num)
      _ = J ^ 7 := by ring
      _ < J ^ 8 := pow_lt_pow_right₀ (by linarith) (by norm_num)
      _ ≤ S.card := hcard
  ·
    change 0 < Real.exp (-10 * t) ∧
      (Q : ℝ) ^ 80 * 2 ^ Ω.r * Real.exp (n * S.lP - t ^ 2) ≤ Real.exp (-10 * t)
    rw [hlP, hP.num.lP]
    refine ⟨Real.exp_pos _, ?_⟩
    have hrt : (Ω.r : ℝ) ≤ t := by linarith [hut 1 (by norm_num), pow_one (U : ℝ)]
    have h2r : (2 : ℝ) ^ Ω.r ≤ Real.exp t :=
      calc (2 : ℝ) ^ Ω.r ≤ Real.exp 1 ^ Ω.r :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
        _ = Real.exp (Ω.r * 1) := (Real.exp_nat_mul 1 Ω.r).symm
        _ ≤ Real.exp t := Real.exp_le_exp.2 (by linarith)
    have hq80 : (Q : ℝ) ^ 80 ≤ Real.exp t :=
      (hqt 80 (by norm_num)).trans (by linarith [Real.add_one_le_exp t])
    have hlin : (n : ℝ) * (11 * t) - t ^ 2 ≤ -20 * t :=
      calc (n : ℝ) * (11 * t) - t ^ 2 = t * (11 * n - t) := by ring
        _ ≤ t * (-20) := mul_le_mul_of_nonneg_left (by linarith) ht0
        _ = -20 * t := by ring
    calc (Q : ℝ) ^ 80 * 2 ^ Ω.r * Real.exp (n * (11 * t) - t ^ 2)
          ≤ Real.exp t * Real.exp t * Real.exp (-20 * t) := by
          gcongr
      _ = Real.exp (-18 * t) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-10 * t) := Real.exp_le_exp.2 (by linarith)
  ·
    change 1 ≤ t ^ 2 ∧ 0 ≤ S.lP ∧ t ^ 2 + S.lP ≤ J / (Q : ℝ) ^ 60 ∧
      J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + 2 * 0 * (Ω.r : ℝ) ≤ J / (Q : ℝ) ^ 12 + 3 * t ^ 2 ∧
        J / (Q : ℝ) ^ 12 + 3 * t ^ 2 ≤ 2 * (J / (Q : ℝ) ^ 12) ∧ (0 : ℝ) ≤ 0
    rw [hlP, hP.num.lP]
    refine ⟨one_le_pow₀ ht1, by linarith, ?_, by simp, ?_, le_rfl⟩
    · rw [le_div_iff₀ (by positivity)]
      calc (t ^ 2 + 11 * t) * (Q : ℝ) ^ 60 ≤ (12 * t ^ 2) * (Q : ℝ) ^ 60 := by
            gcongr; linarith [le_self_pow₀ ht1 two_ne_zero]
        _ = t ^ 2 * (12 * (Q : ℝ) ^ 60) := by ring
        _ ≤ t ^ 2 * t := by
            gcongr
            calc 12 * (Q : ℝ) ^ 60 ≤ Q * (Q : ℝ) ^ 60 := by gcongr; linarith
              _ = (Q : ℝ) ^ 61 := by ring
              _ ≤ t := hqt 61 (by norm_num)
        _ = t ^ 3 := by ring
        _ ≤ J := (htv2 3 (by norm_num)).trans hv2J
    · have hkey : 3 * t ^ 2 ≤ J / (Q : ℝ) ^ 12 := by
        rw [le_div_iff₀ (by positivity)]
        calc 3 * t ^ 2 * (Q : ℝ) ^ 12 = t ^ 2 * (3 * (Q : ℝ) ^ 12) := by ring
          _ ≤ t ^ 2 * (Q * (Q : ℝ) ^ 12) := by gcongr; linarith
          _ = t ^ 2 * (Q : ℝ) ^ 13 := by ring
          _ ≤ t ^ 2 * t := by gcongr; exact hqt 13 (by norm_num)
          _ = t ^ 3 := by ring
          _ ≤ J := (htv2 3 (by norm_num)).trans hv2J
      linarith
  ·
    intro P hPW
    obtain ⟨p1, p2⟩ := hP.num.win P.1 (hP.above.mem P hPW)
    refine ⟨?_, p2⟩
    change (S.lam : ℝ) ^ 3 ≤ ((P.1 : ℕ) : ℝ)
    calc (S.lam : ℝ) ^ 3 ≤ J ^ 3 := pow_le_pow_left₀ hlam0 hlamJ 3
      _ ≤ J ^ 10 := pow_le_pow_right₀ hJ1 (by norm_num)
      _ ≤ _ := p1
  ·
    change Q ^ 122 ≤ Q ^ 122 ∧ Q ^ 122 * (Q ^ 45 * (mkLift S V U J t).ρ) ≤ ⌊J ^ (1 / 10 : ℝ)⌋₊ ∧
      ((Q ^ 122 : ℕ) : ℝ) * J ^ (5 / 4 : ℝ) ≤ J ^ 2 ∧ 2 * Q ^ 122 < S.pmin ∧
      ((Q ^ 122 : ℕ) : ℝ) ≤ Real.exp (t ^ 2) ∧
      curveMargin S.c₀ (Q ^ 122) (Q ^ 45 * (mkLift S V U J t).ρ) (Q ^ 122) ≤ J ∧
      20 * (((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ)) ^ 2 * J ≤ J ^ 2 ∧ ((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ) ≤ J
    rw [h10, h54]
    have hρJ : (⌊v ^ 2⌋₊ : ℝ) ≤ J := hρ.trans hv2J
    refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, hρJ⟩
    · apply Nat.le_floor
      push_cast
      exact hkρ
    · push_cast
      have h15 : (Q : ℝ) ^ 122 ≤ v ^ 15 := hqv 122 (by norm_num) 15 (by norm_num)
      calc (Q : ℝ) ^ 122 * v ^ 25 ≤ v ^ 15 * v ^ 25 := by gcongr
        _ = J ^ 2 := by rw [hJv]; ring
    · rw [hpmin]
      have hp : (2 * (Q : ℝ) ^ 122) < S₀.pmin :=
        calc 2 * (Q : ℝ) ^ 122 < Q * (Q : ℝ) ^ 122 := by gcongr; linarith
          _ = (Q : ℝ) ^ 123 := by ring
          _ ≤ J := hqJ 123 (by norm_num)
          _ ≤ J ^ 10 := le_self_pow₀ hJ1 (by norm_num)
          _ ≤ S₀.pmin := hP.num.pmin
      exact_mod_cast hp
    · push_cast
      calc (Q : ℝ) ^ 122 ≤ t := hqt 122 (by norm_num)
        _ ≤ t ^ 2 := le_self_pow₀ ht1 (by norm_num)
        _ ≤ Real.exp (t ^ 2) := by linarith [Real.add_one_le_exp (t ^ 2)]
    · rw [hc₀]
      unfold curveMargin
      push_cast
      have hX0 : (0 : ℝ) ≤ (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((mkLift S V U J t).ρ : ℝ)) := by
        positivity
      generalize (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((mkLift S V U J t).ρ : ℝ)) = X at hX0 hkρ ⊢
      have hc : 4000 * (Q : ℝ) ^ 122 ≤ v ^ 14 :=
        calc 4000 * (Q : ℝ) ^ 122 ≤ Q * Q * (Q : ℝ) ^ 122 := by gcongr; nlinarith
          _ = (Q : ℝ) ^ 124 := by ring
          _ ≤ v ^ 14 := hqv 124 (by norm_num) 14 (by norm_num)
      calc (2000 : ℝ) * X ^ 2 * Real.log (2 * (Q : ℝ) ^ 122 * X)
            ≤ 2000 * X ^ 2 * (2 * (Q : ℝ) ^ 122 * X) :=
            mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity)
        _ = (4000 * (Q : ℝ) ^ 122) * X ^ 3 := by ring
        _ ≤ v ^ 14 * (v ^ 2) ^ 3 := by gcongr
        _ = J := by rw [hJv]; ring
    · calc 20 * (⌊v ^ 2⌋₊ : ℝ) ^ 2 * J ≤ 20 * (v ^ 2) ^ 2 * J := by gcongr
        _ ≤ v ^ 20 * J := by
            gcongr
            calc 20 * (v ^ 2) ^ 2 ≤ v * v ^ 4 := by rw [← pow_mul]; gcongr; linarith
              _ = v ^ 5 := by ring
              _ ≤ v ^ 20 := hvv (by norm_num)
        _ = J ^ 2 := by rw [← hJv]; ring
  ·
    change Q ^ 45 * (mkLift S V U J t).ρ ≤ Q ^ 45 * (mkLift S V U J t).ρ ∧
      1 ≤ (mkLift S V U J t).ρ ∧ (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 * J ≤ J ^ (5 / 4 : ℝ) ∧
      6 * √(((Q ^ 45 * (mkLift S V U J t).ρ : ℕ) : ℝ)) ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60
    refine ⟨le_rfl, hρLpos, ?_, ?_⟩
    · rw [h54]
      have h4 : (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 ≤ v ^ 4 :=
        calc (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 ≤ t ^ 58 * (S.lam : ℝ) ^ 2 := by
              gcongr; exact (hqt 30 (by norm_num)).trans (le_self_pow₀ ht1 (by norm_num))
          _ = ((S.lam : ℝ) * t ^ 29) ^ 2 := by ring
          _ ≤ (v ^ 2) ^ 2 := by gcongr
          _ = v ^ 4 := by ring
      calc (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 * J ≤ v ^ 4 * v ^ 20 := by rw [hJv]; gcongr
        _ = v ^ 24 := by ring
        _ ≤ v ^ 25 := hvv (by norm_num)
    · push_cast
      have hq6 : (0 : ℝ) < 6 * (Q : ℝ) ^ 60 := by positivity
      have hs : √((Q : ℝ) ^ 45 * ((mkLift S V U J t).ρ : ℝ)) ≤
          (S.lam : ℝ) / (6 * (Q : ℝ) ^ 60) := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [div_pow, le_div_iff₀ (by positivity)]
        have h72 : 72 * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9 ≤ S.lam :=
          calc 72 * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9 ≤ Q * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9 := by
                gcongr; linarith
            _ = (Q : ℝ) ^ 166 * (U : ℝ) ^ 9 := by ring
            _ ≤ t * t := by gcongr; exacts [hqt 166 (by norm_num), hut 9 (by norm_num)]
            _ = t ^ 2 := by ring
            _ ≤ t ^ 20 := pow_le_pow_right₀ ht1 (by norm_num)
            _ ≤ S.lam := htl
        calc (Q : ℝ) ^ 45 * ((mkLift S V U J t).ρ : ℝ) * (6 * (Q : ℝ) ^ 60) ^ 2
              ≤ (Q : ℝ) ^ 45 * (2 * (U : ℝ) ^ 9 * S.lam) * (6 * (Q : ℝ) ^ 60) ^ 2 := by gcongr
          _ = S.lam * (72 * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9) := by ring
          _ ≤ S.lam * S.lam := by gcongr
          _ = (S.lam : ℝ) ^ 2 := by ring
      calc 6 * √((Q : ℝ) ^ 45 * ((mkLift S V U J t).ρ : ℝ))
            ≤ 6 * ((S.lam : ℝ) / (6 * (Q : ℝ) ^ 60)) := by gcongr
        _ = (S.lam : ℝ) / (Q : ℝ) ^ 60 := by field_simp
  ·
    change fieldLoss A.F ≤ J ∧ (Ω.r : ℝ) ≤ J / (Q : ℝ) ∧ ∀ I, lh (Ω.mon I) ≤ J / (Q : ℝ)
    refine ⟨hflQ.trans (div_le_self hJ0 hq1), ?_, fun I => (Ω.le I).trans hflQ⟩
    rw [le_div_iff₀ hq0]
    calc (Ω.r : ℝ) * Q ≤ U * U := by
          gcongr; exact_mod_cast (le_self_pow₀ hq1 (by norm_num)).trans hqu
      _ = (U : ℝ) ^ 2 := by ring
      _ ≤ J := (hut 2 (by norm_num)).trans htJ
end AbcNumberFields.DegreeFree.Layer.Bounded
