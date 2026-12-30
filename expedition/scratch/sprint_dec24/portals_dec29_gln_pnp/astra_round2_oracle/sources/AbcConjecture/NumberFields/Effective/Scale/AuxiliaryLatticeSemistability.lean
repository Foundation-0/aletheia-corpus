import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import AbcConjecture.NumberFields.Effective.Scale.Arithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact

theorem lt_two_pow_of_nat : ∀ x : ℕ, x < 2 ^ x
  | 0 => Nat.one_pos
  | x + 1 => by
    have h := lt_two_pow_of_nat x
    rw [pow_succ]
    linarith

theorem pow_nineteen_le_two_pow (Q : ℕ) : Q ^ 19 ≤ 2 ^ (19 * (Nat.log 2 Q + 1)) := by
  rw [pow_mul']
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by norm_num) Q).le 19

theorem two_pow_mul_two_le {Q : ℕ} (hQ : 16 ≤ Q) : 2 ^ (2 * (19 * (Nat.log 2 Q + 1))) * 2 ≤ Q ^ 50 := by
  have h1 : 2 ^ (Nat.log 2 Q + 1) ≤ 2 * Q := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have h2 : 2 ^ 39 ≤ Q ^ 12 := le_trans (by norm_num) (Nat.pow_le_pow_left hQ 12)
  have h3 : 2 * (19 * (Nat.log 2 Q + 1)) = (Nat.log 2 Q + 1) * 38 := by ring
  calc 2 ^ (2 * (19 * (Nat.log 2 Q + 1))) * 2 = (2 ^ (Nat.log 2 Q + 1)) ^ 38 * 2 := by
        rw [h3, pow_mul]
    _ ≤ (2 * Q) ^ 38 * 2 := Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left h1 38)
    _ = 2 ^ 39 * Q ^ 38 := by ring
    _ ≤ Q ^ 12 * Q ^ 38 := Nat.mul_le_mul_right _ h2
    _ = Q ^ 50 := by ring

theorem two_mul_le_of_log {Q : ℕ} (hQ : 1 ≤ Q) : 2 * (19 * (Nat.log 2 Q + 1)) ≤ 38 * Q := by
  have h : Nat.log 2 Q < Q := (lt_two_pow_of_nat _).trans_le (Nat.pow_log_le_self 2 (by omega))
  omega

theorem anchorTopOf : AnchorTopOf := by
  intro kits mildClosure latticeFacts anchorFree anchorSlope A d n ι _ _ K dep τ hN hS R q m hG
  unfold TopLaw
  intro y e hMid he hShaped
  have hML : MildLaws K := mildClosure K hN
  obtain ⟨hLad, -, -⟩ := latticeFacts K dep τ hN hS R q m hG
  obtain ⟨g, hoff, hdist⟩ := hLad
  obtain ⟨-, -, -, -, hSlopeTop, -, -, hShapedSym, -⟩ := kits.spread
  have hSym : Spread.Sym K.S R.I (g • y) e ((K.Q : ℝ) ^ 10 * K.μ + 1) := by
    have h := hShapedSym K.S R.I R.F g⁻¹ y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) 1 hShaped
      (anchorFree K dep τ hN hS R q m g hoff)
    rwa [inv_inv] at h
  have hk1 := pow_nineteen_le_two_pow K.Q
  have hk2 := two_pow_mul_two_le (le_trans (by norm_num) hN.Q_ge)
  have hk3 := two_mul_le_of_log (le_trans (by norm_num) hN.Q_ge)
  generalize 19 * (Nat.log 2 K.Q + 1) = k at hk1 hk2 hk3
  have hk1' : (K.Q : ℝ) ^ 19 ≤ 2 ^ k := by exact_mod_cast hk1
  have hk2' : (2 : ℝ) ^ (2 * k) * 2 ≤ (K.Q : ℝ) ^ 50 := by exact_mod_cast hk2
  have hk3' : ((2 * k : ℕ) : ℝ) ≤ 38 * K.Q := by exact_mod_cast hk3
  have hsqrt : Real.sqrt 2 ^ (2 * k) = 2 ^ k := by
    rw [pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hMv := hML.mv g y hMid.1
  have hMidg : K.Mid (g • y) := hMv.2.2.2.2 hMid
  have hY : 0 ≤ nrm y.ctr := nrm_nonneg _
  have hRm : 2 ^ (2 * k) * (K.Q ^ 10 * K.ρ) ≤ K.S.Rm :=
    calc 2 ^ (2 * k) * (K.Q ^ 10 * K.ρ) ≤ K.Q ^ 50 * (K.Q ^ 10 * K.ρ) :=
          Nat.mul_le_mul_right _ ((le_mul_of_one_le_right (Nat.zero_le _) (by norm_num)).trans hk2)
      _ = K.Q ^ 60 * K.ρ := by ring
      _ ≤ K.S.Rm := hN.low.1
  have hρ : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hN.one_le_rho
  have hX : K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    le_mul_of_one_le_left hN.D₀_pos.le (one_le_mul_of_one_le_of_one_le (hN.one_le_pow 10) hρ)
  have hc : 2 * K.S.c₀ * (K.S.Rm : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    ((hN.mg.trans (div_le_self hN.J_pos.le (hN.one_le_pow 60))).trans hN.low.2.2.1).trans hX
  have hDm : (2 : ℝ) ^ (2 * k) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + 2 * K.S.c₀ * (K.S.Rm : ℝ) ^ 2) ≤ K.S.Dm :=
    calc (2 : ℝ) ^ (2 * k) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + 2 * K.S.c₀ * (K.S.Rm : ℝ) ^ 2)
        ≤ (2 : ℝ) ^ (2 * k) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + (K.Q : ℝ) ^ 10 * K.ρ * K.D₀) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ((2 : ℝ) ^ (2 * k) * 2) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by ring
      _ ≤ (K.Q : ℝ) ^ 50 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) :=
          mul_le_mul_of_nonneg_right hk2' (by linarith [hN.D₀_pos])
      _ = (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ := by ring
      _ ≤ K.S.Dm := hN.low.2.1
  have hcard : (K.Q : ℝ) ^ 10 * K.μ + 1 + 2 * ((2 * k : ℕ) : ℝ) * K.S.lost < K.S.W.card := by
    apply hN.lt_card
    have e1 : (K.Q : ℝ) ^ 10 + 1 + 76 * K.Q ≤ (K.Q : ℝ) ^ 60 := by
      have a1 := hN.mul_pow_le (i := 1) (j := 10) (by norm_num)
      have a2 := hN.mul_pow_le (i := 10) (j := 60) (by norm_num)
      have a3 := hN.one_le_pow 10
      rw [pow_one] at a1
      linarith [hN.Q_pos]
    have e2 : 2 * ((2 * k : ℕ) : ℝ) * K.S.lost ≤ 2 * (38 * K.Q) * K.μ :=
      mul_le_mul (by linarith) hN.lost.2.1 hN.lost.1 (by positivity)
    have e3 := mul_le_mul_of_nonneg_right e1 hN.mu_nonneg
    linarith [hN.one_le_mu]
  have ha : 0 ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J :=
    mul_nonneg (mul_nonneg (hN.pow_pos' 8).le hN.lam_pos.le) hN.J_pos.le
  have ha' : 0 ≤ K.er 60 * K.J := mul_nonneg (hN.errorUnit_pos₂ 60).le hN.J_pos.le
  have hμ : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.J_pos.le (hN.pow_pos' 60).le
  have main : -TwistedHeight₂ d q (R.pt q m) (g • y) ≤
      ((K.Q : ℝ) ^ 8 * K.lam * K.J / Real.sqrt 2 ^ (2 * k) + 2 * (K.er 60 * K.J)) * nrm (g • y).ctr +
        4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.er 60 * K.J)) * (e + K.S.tr) +
        K.J / (K.Q : ℝ) ^ 60 :=
    hSlopeTop K.S R.I _ _ _ _ (anchorSlope K dep τ hN hS R q m hG) ha ha' hμ hN.lost.1 (2 * k) (g • y)
      (K.Q ^ 10 * K.ρ) _ e _ hMidg.1 hMidg.2.1 hMidg.2.2 hRm hDm hSym he hcard
  rw [hsqrt, hMv.2.1] at main
  have hvol : (A.pl q).vol (R.pt q m) = 0 := ((A.pl q).nu_ray_laws ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.y₀)).2.1
  have hvolg : (A.pl q).vol (g • R.pt q m) = 0 := (A.vol_smul q g _).1.trans hvol
  have hT1 : TwistedHeight₂ d q (g • R.pt q m) (g • y) = TwistedHeight₂ d q (R.pt q m) y :=
    (kits.exact.t1 A d q g (R.pt q m)).2.2.1 y hMid.1
  have hT2 := (kits.exact.t2 A d q (g • R.pt q m) (R.pt q m) hvolg hvol).2.1 (g • y)
  rw [hMv.2.1] at hT2
  have hlog : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have hmL : (m : ℝ) * Real.log (q : ℕ) ≤ K.L := hG.hi.trans (by linarith [hN.zs.1])
  have hLe : K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * K.er 11 * K.J := by
    have h1 := Ctx.Nums.L_mul_errorUnit (K := K) 0
    have h2 := hN.pow_mul_errorUnit (a := 2) (i := 11) (j := 13) rfl
    rw [Ctx.Nums.errorUnit_zero] at h1
    calc K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
      _ = 2 * ((K.Q : ℝ) ^ 2 * K.er 13) * K.J := by rw [h1]; ring
      _ = 2 * K.er 11 * K.J := by rw [h2]
  have hmove : Real.log (q : ℕ) * (nrm y.ctr * dist (g • R.pt q m) (R.pt q m)) ≤ 2 * K.er 11 * K.J * nrm y.ctr :=
    calc Real.log (q : ℕ) * (nrm y.ctr * dist (g • R.pt q m) (R.pt q m))
        ≤ Real.log (q : ℕ) * (nrm y.ctr * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hY) hlog
      _ = ((m : ℝ) * Real.log (q : ℕ)) * (2 * (K.Q : ℝ) ^ 2 * K.lam) * nrm y.ctr := by ring
      _ ≤ K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) * nrm y.ctr :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmL
            (mul_nonneg (by positivity) hN.lam_pos.le)) hY
      _ = 2 * K.er 11 * K.J * nrm y.ctr := by rw [hLe]
  have s1 : -TwistedHeight₂ d q (R.pt q m) y ≤ -TwistedHeight₂ d q (R.pt q m) (g • y) + 2 * K.er 11 * K.J * nrm y.ctr := by
    have := (abs_le.1 hT2).1
    rw [hT1] at this
    linarith
  have hQ0 : (K.Q : ℝ) ≠ 0 := hN.Q_pos.ne'
  have c0 : (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 ^ k ≤ K.er 11 * K.J :=
    calc (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 ^ k ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / (K.Q : ℝ) ^ 19 :=
          div_le_div_of_nonneg_left ha (hN.pow_pos' 19) hk1'
      _ = K.er 11 * K.J := by
          rw [Ctx.Nums.er_eq_lam_div_pow]
          field_simp
  have c1 : ((K.Q : ℝ) ^ 8 * K.lam * K.J / 2 ^ k + 2 * (K.er 60 * K.J) + 2 * K.er 11 * K.J) * nrm y.ctr ≤
      K.er 10 * K.J * nrm y.ctr := by
    apply mul_le_mul_of_nonneg_right _ hY
    have a1 := hN.hundred_mul_er_le_of_lt (i := 11) (j := 60) (by norm_num)
    have a2 := hN.hundred_mul_er_le_of_lt (i := 10) (j := 11) (by norm_num)
    have a3 : K.er 60 * K.J ≤ K.er 11 * K.J := mul_le_mul_of_nonneg_right (hN.er_anti_of_le (by norm_num)) hN.J_pos.le
    have a4 : 100 * (K.er 11 * K.J) ≤ K.er 10 * K.J := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right a2 hN.J_pos.le
    have a5 := hN.errorUnit_pos₂ 11
    nlinarith [hN.J_pos]
  have hB : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.er 60 * K.J)) ≤
      (K.Q : ℝ) ^ 11 * K.lam * K.J := by
    have hP : 0 < K.lam * K.J := mul_pos hN.lam_pos hN.J_pos
    have b1 : (K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.er 60 * K.J) ≤ 3 * (K.Q : ℝ) ^ 8 * (K.lam * K.J) := by
      have f1 : K.er 60 ≤ K.lam := (hN.er_anti_of_le (Nat.zero_le 60)).trans_eq Ctx.Nums.errorUnit_zero
      have f2 : K.er 60 * K.J ≤ K.lam * K.J := mul_le_mul_of_nonneg_right f1 hN.J_pos.le
      have f3 : K.lam * K.J ≤ (K.Q : ℝ) ^ 8 * (K.lam * K.J) := le_mul_of_one_le_left hP.le (hN.one_le_pow 8)
      linarith
    have b2 : 4 * ((2 * k : ℕ) : ℝ) ≤ 152 * K.Q := by linarith
    have b3 : 456 * (K.Q : ℝ) ^ 9 ≤ (K.Q : ℝ) ^ 11 := by
      have g1 := hN.mul_pow_le (i := 9) (j := 10) (by norm_num)
      have g2 := hN.mul_pow_le (i := 10) (j := 11) (by norm_num)
      have g3 := hN.pow_pos' 9
      linarith
    calc 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.er 60 * K.J))
        ≤ (152 * K.Q) * (3 * (K.Q : ℝ) ^ 8 * (K.lam * K.J)) :=
          mul_le_mul b2 b1 (by positivity) (by positivity)
      _ = 456 * (K.Q : ℝ) ^ 9 * (K.lam * K.J) := by ring
      _ ≤ (K.Q : ℝ) ^ 11 * (K.lam * K.J) := mul_le_mul_of_nonneg_right b3 hP.le
      _ = (K.Q : ℝ) ^ 11 * K.lam * K.J := by ring
  have hB0 : 0 ≤ 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.er 60 * K.J)) := by positivity
  have c2 := mul_le_mul_of_nonneg_right hB he
  have c3 : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.er 60 * K.J)) * K.S.tr ≤ K.er 49 * K.J :=
    calc 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.er 60 * K.J)) * K.S.tr
        ≤ 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.er 60 * K.J)) * (1 / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_left hN.tr.1 hB0
      _ ≤ (K.Q : ℝ) ^ 11 * K.lam * K.J * (1 / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_right hB (by positivity)
      _ = K.er 49 * K.J := by
          rw [Ctx.Nums.er_eq_lam_div_pow]
          field_simp
  have c4 : K.er 49 * K.J + K.J / (K.Q : ℝ) ^ 60 ≤ K.er 40 * K.J := by
    have f1 : K.J / (K.Q : ℝ) ^ 60 ≤ K.er 60 * K.J := by
      rw [Ctx.Nums.er_eq_lam_div_pow, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hN.J_pos.le hN.one_le_lam) (hN.pow_pos' 60).le
    have f2 : K.er 49 * K.J ≤ K.er 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.er_anti_of_le (by norm_num)) hN.J_pos.le
    have f3 : K.er 60 * K.J ≤ K.er 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.er_anti_of_le (by norm_num)) hN.J_pos.le
    have f4 : 100 * (K.er 41 * K.J) ≤ K.er 40 * K.J := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hN.hundred_mul_er_le_of_lt (by norm_num)) hN.J_pos.le
    have f5 : 0 ≤ K.er 41 * K.J := mul_nonneg (hN.errorUnit_pos₂ 41).le hN.J_pos.le
    linarith
  linarith [main, s1, c1, c2, c3, c4]

end AbcNumberFields.E.Scale
