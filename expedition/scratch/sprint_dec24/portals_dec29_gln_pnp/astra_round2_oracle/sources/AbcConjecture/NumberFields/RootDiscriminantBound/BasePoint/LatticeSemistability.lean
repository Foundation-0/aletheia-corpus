import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone

namespace AnchorTop

theorem pow_le_sqrt_two_pow {Q : ℝ} {j : ℕ} (hQ : 0 ≤ Q) (h : Q ^ 42 ≤ 2 ^ j) :
    Q ^ 21 ≤ √2 ^ j := by
  have e : (√2 ^ j) ^ 2 = 2 ^ j := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h' : (Q ^ 21) ^ 2 ≤ (√2 ^ j) ^ 2 := by
    rw [e, ← pow_mul]
    exact h
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h'

end AnchorTop

open AnchorTop in
theorem anchorTopOf : AnchorTopOf := by
  intro shapedFiltrationLawsOf slopeTop mildClosure latticeFacts anchorFree anchorSlope A n ι _ _ K dep τ
    hN hS R q m hG
  unfold TopLaw
  intro y e hMid he hShaped
  have hML : MildLaws K := mildClosure K hN
  obtain ⟨hLad, -, -⟩ := latticeFacts K dep τ hN hS R q m hG
  obtain ⟨g, hoff, hdist⟩ := hLad
  have hSym : K.S.Sym R.I (g • y) (2 * (nrm y.ctr + e)) e ((K.Q : ℝ) ^ 10 * K.μ + 1) :=
    (shapedFiltrationLawsOf K.S R.F).sym R.I g y e (10 * K.π) _ 1 hShaped
      (anchorFree K dep τ hN hS R q m g hoff)
  obtain ⟨hd1, hd2, hd3⟩ := hN.depth
  have hd1' : (K.Q : ℝ) ^ 42 ≤ 2 ^ K.j₀ := by exact_mod_cast hd1
  have hd2' : (2 : ℝ) ^ K.j₀ ≤ 2 * (K.Q : ℝ) ^ 42 := by exact_mod_cast hd2
  have hd3' : (K.j₀ : ℝ) ≤ (K.Q : ℝ) ^ 2 := by exact_mod_cast hd3
  have hs : (K.Q : ℝ) ^ 21 ≤ √2 ^ K.j₀ := pow_le_sqrt_two_pow hN.Q_pos.le hd1'
  have hs0 : 0 < √2 ^ K.j₀ := (hN.pow_pos' 21).trans_le hs
  have hMv := hML.mv g y hMid.1
  have hMidg : K.Mid (g • y) := hMv.2.2.2.2 hMid
  have hY : 0 ≤ nrm y.ctr := nrm_nonneg _
  have hδ : 0 ≤ 2 * (nrm y.ctr + e) := by positivity
  have hRm : 2 ^ K.j₀ * (K.Q ^ 10 * K.ρ) ≤ K.S.Rm := by
    have h2 : 2 * K.Q ^ 42 ≤ K.Q ^ 43 :=
      calc 2 * K.Q ^ 42 ≤ K.Q * K.Q ^ 42 := Nat.mul_le_mul_right _ (by have := hN.Q_ge; omega)
        _ = K.Q ^ 43 := by ring
    calc 2 ^ K.j₀ * (K.Q ^ 10 * K.ρ) ≤ K.Q ^ 43 * (K.Q ^ 10 * K.ρ) :=
          Nat.mul_le_mul_right _ (hd2.trans h2)
      _ = K.Q ^ 53 * K.ρ := by ring
      _ ≤ K.Q ^ 200 * K.ρ :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by have := hN.Q_ge; omega) (by norm_num))
      _ ≤ K.S.Rm := hN.low.1
  have hρ : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hN.one_le_rho
  have hX : K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    le_mul_of_one_le_left hN.D₀_pos.le (one_le_mul_of_one_le_of_one_le (hN.one_le_pow 10) hρ)
  have hmg : K.S.mg ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    ((hN.mg.trans (div_le_self hN.J_pos.le (hN.one_le_pow 60))).trans hN.low.2.2.1).trans hX
  have hmg0 : 0 ≤ K.S.mg := by
    have := K.S.laws.nonneg
    unfold Window.mg
    positivity
  have hDm : (2 : ℝ) ^ K.j₀ * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + K.S.mg) ≤ K.S.Dm := by
    have hX0 : 0 ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := hN.D₀_pos.le.trans hX
    have h4 : 4 * (K.Q : ℝ) ^ 42 ≤ (K.Q : ℝ) ^ 190 :=
      le_trans (by linarith [hN.pow_pos' 42]) (hN.mul_pow_le (i := 42) (j := 190) (by norm_num))
    calc (2 : ℝ) ^ K.j₀ * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + K.S.mg)
        ≤ (2 * (K.Q : ℝ) ^ 42) * (2 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀)) :=
          mul_le_mul hd2' (by linarith) (by linarith) (by positivity)
      _ = (4 * (K.Q : ℝ) ^ 42) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by ring
      _ ≤ (K.Q : ℝ) ^ 190 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := mul_le_mul_of_nonneg_right h4 hX0
      _ = (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ := by ring
      _ ≤ K.S.Dm := hN.low.2.1
  have hcard : (K.Q : ℝ) ^ 10 * K.μ + 1 + ((K.j₀ : ℝ) + 1) * K.S.lost < K.S.card := by
    apply hN.lt_card
    have e1 : (K.Q : ℝ) ^ 10 + 1 + ((K.Q : ℝ) ^ 2 + 1) ≤ (K.Q : ℝ) ^ 60 := by
      have a1 := hN.mul_pow_le (i := 2) (j := 10) (by norm_num)
      have a2 := hN.mul_pow_le (i := 10) (j := 60) (by norm_num)
      have a3 := hN.one_le_pow 2
      linarith
    have e2 : ((K.j₀ : ℝ) + 1) * K.S.lost ≤ ((K.Q : ℝ) ^ 2 + 1) * K.μ :=
      mul_le_mul (by linarith) hN.lost_le_mu hN.lost.1 (by positivity)
    have e3 := mul_le_mul_of_nonneg_right e1 hN.mu_nonneg
    linarith [hN.one_le_mu]
  have ha0 : 0 ≤ K.er 11 * K.J := mul_nonneg (hN.geomScale_pos 11).le hN.J_pos.le
  have ha1 : 0 ≤ (K.Q : ℝ) ^ 10 * K.lam * K.J :=
    mul_nonneg (mul_nonneg (hN.pow_pos' 10).le hN.lam_pos.le) hN.J_pos.le
  have ha' : 0 ≤ K.er 60 * K.J := mul_nonneg (hN.geomScale_pos 60).le hN.J_pos.le
  have hμ : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.J_pos.le (hN.pow_pos' 60).le
  have main := slopeTop K.S R.I _ _ _ _ _ _ (anchorSlope K dep τ hN hS R q m hG) ha0 ha1 ha' hμ
    K.j₀ (g • y) (K.Q ^ 10 * K.ρ) ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) (2 * (nrm y.ctr + e)) e _
    hMidg hRm hDm hSym hδ he hcard
  simp only [hMv.2.1] at main
  have hvol : (A.pl q).vol (R.pt q m) = 0 :=
    ((A.pl q).nu_ray_laws ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.y₀)).2.1
  have hvolg : (A.pl q).vol (g • R.pt q m) = 0 := (A.vol_smul q g _).1.trans hvol
  have hT1 : A.TwistedHeight q (g • R.pt q m) (g • y) = A.TwistedHeight q (R.pt q m) y :=
    (K.S.laws.twist.inv q g (R.pt q m)).2 y hMid.1
  have hT2 := (K.S.laws.twist.lip q (g • R.pt q m) (R.pt q m) hvolg hvol).2.1 (g • y)
  rw [hMv.2.1, hT1] at hT2
  have hlog : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have hmL : (m : ℝ) * Real.log (q : ℕ) ≤ K.L := hG.hi.trans (by linarith [hN.zs.1])
  have hLe : K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * K.er 11 * K.J := by
    have h1 := Ctx.Nums.L_mul_geomScale (K := K) 0
    have h2 := hN.pow_mul_geomScale (a := 2) (i := 11) (j := 13) rfl
    rw [Ctx.Nums.geomScale_zero] at h1
    calc K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
      _ = 2 * ((K.Q : ℝ) ^ 2 * K.er 13) * K.J := by rw [h1]; ring
      _ = 2 * K.er 11 * K.J := by rw [h2]
  have hmove : Real.log (q : ℕ) * (nrm y.ctr * dist (g • R.pt q m) (R.pt q m)) ≤
      2 * K.er 11 * K.J * nrm y.ctr :=
    calc Real.log (q : ℕ) * (nrm y.ctr * dist (g • R.pt q m) (R.pt q m))
        ≤ Real.log (q : ℕ) * (nrm y.ctr * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hY) hlog
      _ = ((m : ℝ) * Real.log (q : ℕ)) * (2 * (K.Q : ℝ) ^ 2 * K.lam) * nrm y.ctr := by ring
      _ ≤ K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) * nrm y.ctr :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmL
            (mul_nonneg (by positivity) hN.lam_pos.le)) hY
      _ = 2 * K.er 11 * K.J * nrm y.ctr := by rw [hLe]
  have s1 : -A.TwistedHeight q (R.pt q m) y ≤
      -A.TwistedHeight q (R.pt q m) (g • y) + 2 * K.er 11 * K.J * nrm y.ctr := by
    have := (abs_le.1 hT2).1
    linarith
  set P := (K.Q : ℝ) ^ 10 * K.lam * K.J with hP
  set s := √2 ^ K.j₀ with hs_def
  have hJY : 0 ≤ K.J * nrm y.ctr := mul_nonneg hN.J_pos.le hY
  have c0 : P / s ≤ K.er 11 * K.J :=
    calc P / s ≤ P / (K.Q : ℝ) ^ 21 := div_le_div_of_nonneg_left ha1 (hN.pow_pos' 21) hs
      _ = K.er 11 * K.J := by
          rw [hP, Ctx.Nums.geomScale_eq_div_pow]
          field_simp
  have c1 : (K.j₀ : ℝ) * (K.er 60 * K.J) * nrm y.ctr ≤ K.er 11 * K.J * nrm y.ctr := by
    have g1 : (K.j₀ : ℝ) * K.er 60 ≤ K.er 11 :=
      calc (K.j₀ : ℝ) * K.er 60 ≤ (K.Q : ℝ) ^ 2 * K.er 60 :=
            mul_le_mul_of_nonneg_right hd3' (hN.geomScale_pos 60).le
        _ = K.er 58 := hN.pow_mul_geomScale rfl
        _ ≤ K.er 11 := hN.geomScale_antitone (by norm_num)
    calc (K.j₀ : ℝ) * (K.er 60 * K.J) * nrm y.ctr = ((K.j₀ : ℝ) * K.er 60) * (K.J * nrm y.ctr) := by
          ring
      _ ≤ K.er 11 * (K.J * nrm y.ctr) := mul_le_mul_of_nonneg_right g1 hJY
      _ = K.er 11 * K.J * nrm y.ctr := by ring
  have c2 : P * (2 * (2 * (nrm y.ctr + e)) / s + 2 * (e + K.S.tr)) =
      4 * (P / s) * nrm y.ctr + (4 * (P / s) + 2 * P) * e + 2 * (P * K.S.tr) := by ring
  have c3 : 4 * (P / s) * nrm y.ctr ≤ 4 * (K.er 11 * K.J) * nrm y.ctr :=
    mul_le_mul_of_nonneg_right (by linarith) hY
  have hP11 : K.er 11 * K.J ≤ P := by
    rw [hP, Ctx.Nums.geomScale_eq_div_pow, div_mul_eq_mul_div]
    exact (div_le_self (mul_nonneg hN.lam_pos.le hN.J_pos.le) (hN.one_le_pow 11)).trans
      (by nlinarith [hN.one_le_pow 10, mul_pos hN.lam_pos hN.J_pos])
  have c4 : (4 * (P / s) + 2 * P) * e ≤ (K.Q : ℝ) ^ 11 * K.lam * K.J * e := by
    apply mul_le_mul_of_nonneg_right _ he
    have b1 := hN.mul_pow_le (i := 10) (j := 11) (by norm_num)
    have b2 : 100 * P ≤ (K.Q : ℝ) ^ 11 * K.lam * K.J := by
      rw [hP]
      have := mul_le_mul_of_nonneg_right b1 (mul_nonneg hN.lam_pos.le hN.J_pos.le)
      linarith
    linarith
  have c5 : P * K.S.tr ≤ K.er 50 * K.J :=
    calc P * K.S.tr ≤ P * (1 / (K.Q : ℝ) ^ 60) := mul_le_mul_of_nonneg_left hN.tr.1 ha1
      _ = K.er 50 * K.J := by
          rw [hP, Ctx.Nums.geomScale_eq_div_pow]
          field_simp
  have c6 : 8 * (K.er 11 * K.J) * nrm y.ctr ≤ K.er 10 * K.J * nrm y.ctr := by
    apply mul_le_mul_of_nonneg_right _ hY
    have := mul_le_mul_of_nonneg_right (hN.hundred_mul_geomScale_le (i := 10) (j := 11) (by norm_num)) hN.J_pos.le
    linarith [ha0]
  have c7 : 2 * (K.er 50 * K.J) + K.J / (K.Q : ℝ) ^ 60 ≤ K.er 40 * K.J := by
    have f1 : K.J / (K.Q : ℝ) ^ 60 ≤ K.er 60 * K.J := by
      rw [Ctx.Nums.geomScale_eq_div_pow, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hN.J_pos.le hN.one_le_lam)
        (hN.pow_pos' 60).le
    have f2 : K.er 50 * K.J ≤ K.er 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.geomScale_antitone (by norm_num)) hN.J_pos.le
    have f3 : K.er 60 * K.J ≤ K.er 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.geomScale_antitone (by norm_num)) hN.J_pos.le
    have f4 : 100 * (K.er 41 * K.J) ≤ K.er 40 * K.J := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hN.hundred_mul_geomScale_le (by norm_num)) hN.J_pos.le
    have f5 : 0 ≤ K.er 41 * K.J := mul_nonneg (hN.geomScale_pos 41).le hN.J_pos.le
    linarith
  rw [c2] at main
  linarith [main, s1, c1, c3, c4, c5, c6, c7]

end AbcNumberFields.DegreeFree.Layer.Bounded
