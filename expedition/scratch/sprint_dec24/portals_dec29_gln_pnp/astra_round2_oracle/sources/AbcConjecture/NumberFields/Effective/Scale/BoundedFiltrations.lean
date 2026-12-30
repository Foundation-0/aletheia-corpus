import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import AbcConjecture.NumberFields.Effective.Scale.Arithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone

variable {A : Arith} {d : Degree A} {n : ℕ}

theorem intLab_fil_ind (U : A.M.Sub Unit) : HarderNarasimhan.IsIntegerLabel (Fil.ind U : A.M.F) 1 := by
  refine ⟨fun a => ?_, Fil.ind_step_of_nonpos U (by norm_num), Fil.ind_step_of_one_lt U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [Fil.ind_step, h₀, h₁]

theorem D_natCast_smul (N : ℕ) (y : A.M.F) : d.D ((N : ℝ≥0) • y) = N * d.D y := by
  have e := d.D_smul (N : ℝ≥0) 0 y
  rw [Fil.addConst_zero] at e
  rw [e, NNReal.coe_natCast]

theorem neg_deg_step_le {y : A.M.F} {R : ℕ} (fy : A.Fin' y) (hy : HarderNarasimhan.IsIntegerLabel y R) (l : ℤ) :
    -d.deg (y.step l) ≤ d.D y := by
  have sum := d.Dnu_eq_sum (Arith.Twist.triv A) fy hy
  simp only [d.Dnu_triv, d.degTw_triv] at sum
  rw [sum, ← Finset.sum_neg_distrib]
  by_cases hl : l ∈ Finset.Ioc (-(R : ℤ)) R
  · exact Finset.single_le_sum (f := fun i : ℤ => -d.deg (y.step i))
      (fun i _ => neg_nonneg.2 (d.nonpos _ (fy.2 _))) hl
  · have zero : -d.deg (y.step l) = 0 := by
      rcases le_or_gt l (-(R : ℤ)) with hle | hgt
      · have mono := y.anti (show ((l : ℤ) : ℝ) ≤ -(R : ℝ) by exact_mod_cast hle)
        rw [hy.2.1] at mono
        rw [top_le_iff.1 mono, d.deg_top, neg_zero]
      · have hR : (R : ℤ) + 1 ≤ l := by
          by_contra hc
          exact hl (Finset.mem_Ioc.2 ⟨hgt, by omega⟩)
        have mono := y.anti (show (R : ℝ) + 1 ≤ ((l : ℤ) : ℝ) by exact_mod_cast hR)
        rw [hy.2.2] at mono
        rw [le_bot_iff.1 mono, d.deg_bot, neg_zero]
    rw [zero]
    exact Finset.sum_nonneg fun i _ => neg_nonneg.2 (d.nonpos _ (fy.2 _))

theorem D_box_le {C : ℝ} (hC : d.BoxLaw C) {y z : A.M.F} {R : ℕ} (hR : 1 ≤ R) (fy : A.Fin' y) (fz : A.Fin' z)
    (hy : HarderNarasimhan.IsIntegerLabel y R) (hz : HarderNarasimhan.IsIntegerLabel z R) :
    d.D (y ⊞₂ z) ≤ d.D y + d.D z + C * R * Real.log (2 * R / 1) := by
  have h := d.Dnu_box (Arith.Twist.triv A) hC one_pos (by exact_mod_cast hR) fy fz (mesh_iff_intLab.2 hy)
    (mesh_iff_intLab.2 hz)
  simpa only [d.Dnu_triv] using h

namespace Ctx.Nums
variable {K : Ctx d n} (h : K.Nums)
include h

theorem margin_le : K.S.c₀ * K.S.Rm * Real.log (2 * K.S.Rm / 1) ≤ K.D₀ := by
  have c0 : 0 ≤ K.S.c₀ := K.S.hA.nonneg
  have R1 : (1 : ℝ) ≤ K.S.Rm := by exact_mod_cast K.S.one_le
  have lg : Real.log (2 * K.S.Rm / 1) ≤ 2 * K.S.Rm := by
    rw [div_one]
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have J60 : K.J / (K.Q : ℝ) ^ 60 ≤ K.J := div_le_self h.J_pos.le (h.one_le_pow 60)
  calc K.S.c₀ * K.S.Rm * Real.log (2 * K.S.Rm / 1) ≤ K.S.c₀ * K.S.Rm * (2 * K.S.Rm) :=
        mul_le_mul_of_nonneg_left lg (mul_nonneg c0 (Nat.cast_nonneg _))
    _ = 2 * K.S.c₀ * (K.S.Rm : ℝ) ^ 2 := by ring
    _ ≤ K.D₀ := h.mg.trans (J60.trans h.low.2.2.1)

theorem isIntegerLabel_range_of_le {y : A.M.F} {c : ℕ} (hy : HarderNarasimhan.IsIntegerLabel y (c * K.ρ)) (hc : c ≤ K.Q ^ 60) : HarderNarasimhan.IsIntegerLabel y K.S.Rm :=
  hy.mono ((Nat.mul_le_mul_right _ hc).trans h.low.1)

theorem mul_baseHeight_le_maxHeight {c : ℕ} (hc : c ≤ K.Q ^ 60) : (c : ℝ) * K.D₀ ≤ K.S.Dm := by
  have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 60 := by exact_mod_cast hc
  have ρ1 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.one_le_rho
  calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 60 * K.D₀ := mul_le_mul_of_nonneg_right hc' h.D₀_pos.le
    _ ≤ (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.pow_pos' 60).le ρ1) h.D₀_pos.le
    _ ≤ K.S.Dm := h.low.2.1

theorem mildLaws : MildLaws K := by
  have D0 := h.D₀_pos
  have ρ0 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have ρ1 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.one_le_rho
  refine ⟨?low, ?mid, ?midLow, ?mono, ?mv, ?box, ?smul, ?slim, ?step, ?ind, ?zero⟩
  case low =>
    intro c y hy hc
    obtain ⟨fy, hI, hD⟩ := hy
    exact ⟨fy, h.isIntegerLabel_range_of_le hI hc, hD.trans (h.mul_baseHeight_le_maxHeight hc)⟩
  case mid =>
    intro c y hy hc
    obtain ⟨fy, hI, hD⟩ := hy
    have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 10 := by exact_mod_cast hc
    refine ⟨fy, hI.mono (Nat.mul_le_mul_right _ hc), hD.trans ?_⟩
    calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.D₀ := mul_le_mul_of_nonneg_right hc' D0.le
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.pow_pos' 10).le ρ1) D0.le
  case midLow =>
    intro y hy
    obtain ⟨fy, hI, hD⟩ := hy
    have q : K.Q ^ 10 ≤ K.Q ^ 60 := Nat.pow_le_pow_right (by have := h.Q_ge; omega) (by norm_num)
    refine ⟨fy, h.isIntegerLabel_range_of_le hI q, hD.trans ?_⟩
    calc (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.pow_le_pow (by norm_num)) ρ0) D0.le
      _ ≤ K.S.Dm := h.low.2.1
  case mono =>
    intro c c' y hy hcc
    obtain ⟨fy, hI, hD⟩ := hy
    exact ⟨fy, hI.mono (Nat.mul_le_mul_right _ hcc),
      hD.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcc) D0.le)⟩
  case mv =>
    intro g y fy
    have hD : d.D (g • y) = d.D y := d.D_mv g fy
    refine ⟨hD, TwistBound.norm_centered_move g y, fun c hy => ?_, fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨-, hI, hDy⟩ := hy
      exact ⟨fy.mv g, TameOperations.intLab_mv hI g, hD ▸ hDy⟩
    · obtain ⟨hI, hDy⟩ := hy
      exact ⟨TameOperations.intLab_mv hI g, hD ▸ hDy⟩
    · obtain ⟨-, hI, hDy⟩ := hy
      exact ⟨fy.mv g, TameOperations.intLab_mv hI g, hD ▸ hDy⟩
  case box =>
    intro c c' y y' hy hy' hcc
    obtain ⟨fy, hI, hD⟩ := hy
    obtain ⟨fy', hI', hD'⟩ := hy'
    have hc : c ≤ K.Q ^ 60 := le_trans (Nat.le_add_right _ _) hcc
    have hc' : c' ≤ K.Q ^ 60 := le_trans (Nat.le_add_left _ _) hcc
    have hB := D_box_le K.S.hA.box K.S.one_le fy fy' (h.isIntegerLabel_range_of_le hI hc) (h.isIntegerLabel_range_of_le hI' hc')
    refine ⟨fy.box fy', (hI.box hI').mono (by rw [← add_mul]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)), ?_⟩
    have mg := h.margin_le
    push_cast
    linarith
  case smul =>
    intro N c y hy
    obtain ⟨fy, hI, hD⟩ := hy
    refine ⟨fy.smul _, by rw [mul_assoc]; exact hI.smul N, ?_⟩
    rw [D_natCast_smul, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg N)
  case slim =>
    intro y fy hy
    obtain ⟨hI, hD⟩ := hy
    refine ⟨fy.smul _, (hI.smul K.k).mono (by rw [one_mul]; exact h.nodes.2.1), ?_⟩
    rw [Nat.cast_one, one_mul, D_natCast_smul]
    exact (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)).trans h.nodes.2.2
  case step =>
    intro c y l hy
    obtain ⟨fy, hI, hD⟩ := hy
    exact ⟨fy.2 l, (neg_deg_step_le fy hI l).trans hD⟩
  case ind =>
    intro N T x hT hdeg hN hx
    obtain ⟨fx, hIx, hDx⟩ := hx
    have fu : A.Fin' ((N : ℝ≥0) • Fil.ind T) := (Arith.Fin'.ind hT).smul _
    have hIu : HarderNarasimhan.IsIntegerLabel ((N : ℝ≥0) • Fil.ind T : A.M.F) (N * 1) := (intLab_fil_ind T).smul N
    have hN' : (N : ℝ) ≤ K.ρ := by exact_mod_cast hN
    have q9 : (0 : ℝ) ≤ (K.Q : ℝ) ^ 9 * K.D₀ := mul_nonneg (h.pow_pos' 9).le D0.le
    have hDu : d.D ((N : ℝ≥0) • Fil.ind T) ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by
      rw [D_natCast_smul, d.D_ind]
      calc (N : ℝ) * -d.deg T ≤ N * ((K.Q : ℝ) ^ 9 * K.D₀) := mul_le_mul_of_nonneg_left hdeg (Nat.cast_nonneg _)
        _ ≤ K.ρ * ((K.Q : ℝ) ^ 9 * K.D₀) := mul_le_mul_of_nonneg_right hN' q9
        _ = (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
    have q10 : (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.pow_le_pow (by norm_num)) ρ0) D0.le
    have hQ10 : 2 ≤ K.Q ^ 10 := le_trans (by norm_num) (h.nat_mul_pow_le (i := 0) (j := 10) (by norm_num))
    have hρ10 : K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.le_mul_of_pos_left _ (by omega)
    refine ⟨⟨fu, hIu.mono (by rw [mul_one]; exact hN.trans hρ10), hDu.trans q10⟩, ?_⟩
    have hq : (1 : ℕ) ≤ K.Q ^ 60 := h.nat_one_le_pow 60
    have hR60 : K.ρ ≤ K.S.Rm := le_trans (Nat.le_mul_of_pos_left _ hq) h.low.1
    have hB := D_box_le K.S.hA.box K.S.one_le fx fu (hIx.mono (by rw [one_mul]; exact hR60))
      (hIu.mono (by rw [mul_one]; exact hN.trans hR60))
    have two : 2 * K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.mul_le_mul_right _ hQ10
    refine ⟨fx.box fu, (hIx.box hIu).mono (by omega), ?_⟩
    have mg := h.margin_le
    have P1 : K.D₀ ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ :=
      le_mul_of_one_le_left D0.le (one_le_mul_of_one_le_of_one_le (h.one_le_pow 9) ρ1)
    have hscaleAbsorb : 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := by
      have e := h.mul_pow_le (i := 9) (j := 10) (by norm_num)
      calc 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) = 100 * (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
        _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e ρ0) D0.le
    rw [Nat.cast_one, one_mul] at hDx
    linarith
  case zero =>
    refine ⟨Arith.Fin'.zero, by rw [zero_mul]; exact HarderNarasimhan.IsIntegerLabel.zero, ?_⟩
    rw [d.D_zero, Nat.cast_zero, zero_mul]

end Ctx.Nums

theorem mildClosure : MildFiltrationsClosed := by
  intro A d n K h
  exact h.mildLaws

theorem mildClosureOf_holds₂ : MildClosureOf := fun _ => mildClosure

end AbcNumberFields.E.Scale
