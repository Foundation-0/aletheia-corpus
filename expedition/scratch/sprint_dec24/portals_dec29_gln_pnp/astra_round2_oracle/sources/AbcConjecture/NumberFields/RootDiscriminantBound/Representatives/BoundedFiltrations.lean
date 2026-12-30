import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone

namespace MildFiltrationsClosed

variable {A : Host} {n : ℕ}

theorem intLab_fil_ind (U : A.M.Sub Unit) : HarderNarasimhan.IsIntegerLabel (Fil.ind U : A.M.F) 1 := by
  refine ⟨fun a => ?_, Fil.ind_step_of_nonpos U (by norm_num),
    Fil.ind_step_of_one_lt U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [Fil.ind_step, h₀, h₁]

theorem D_natCast_smul (N : ℕ) (y : A.M.F) : A.D ((N : ℝ≥0) • y) = N * A.D y := by
  have e := A.D_smul (N : ℝ≥0) 0 y
  rw [Fil.addConst_zero] at e
  rw [e, NNReal.coe_natCast]

theorem norm_center_move (g : GG) (y : A.M.F) : nrm (A.toLeveledPartitionPartyModel.mv g y).ctr = nrm y.ctr := by
  have e : (A.toLeveledPartitionPartyModel.mv g y).ctr = A.toLeveledPartitionPartyModel.mv g y.ctr := by
    rw [Fil.ctr, A.toLeveledPartitionPartyModel.mean_mv]; rfl
  rw [e, HCone.nrm, HCone.nrm, ← (A.toLeveledPartitionPartyModel.isometry_mv g).dist_eq y.ctr 0,
    A.toLeveledPartitionPartyModel.mv_zero]

end MildFiltrationsClosed

namespace Ctx.Nums
variable {A : Host} {n : ℕ} {K : Ctx A n} (h : K.Nums)
include h

private theorem margin_le_D0 : K.S.mg ≤ K.D₀ :=
  h.mg.trans ((div_le_self h.J_pos.le (h.one_le_pow 60)).trans h.low.2.2.1)

private theorem low_of_mild {c : ℕ} {y : A.M.F} (hy : K.Mild c y) (hc : c ≤ K.Q ^ 200) :
    K.S.Low y := by
  obtain ⟨fy, hI, hD⟩ := hy
  have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 200 := by exact_mod_cast hc
  have ρ1 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.one_le_rho
  refine ⟨fy, hI.mono ((Nat.mul_le_mul_right _ hc).trans h.low.1), hD.trans ?_⟩
  calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.D₀ := mul_le_mul_of_nonneg_right hc' h.D₀_pos.le
    _ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.pow_pos' 200).le ρ1) h.D₀_pos.le
    _ ≤ K.S.Dm := h.low.2.1

private theorem low_of_mid {y : A.M.F} (hy : K.Mid y) : K.S.Low y := by
  obtain ⟨fy, hI, hD⟩ := hy
  have ρ0 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have q : K.Q ^ 10 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by have := h.Q_ge; omega) (by norm_num)
  refine ⟨fy, hI.mono ((Nat.mul_le_mul_right _ q).trans h.low.1), hD.trans ?_⟩
  calc (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.pow_le_pow (by norm_num)) ρ0)
          h.D₀_pos.le
    _ ≤ K.S.Dm := h.low.2.1

private theorem mildLaws (transfer : Transfer) : MildLaws K := by
  have D0 := h.D₀_pos
  have ρ0 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have ρ1 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.one_le_rho
  have mg := h.margin_le_D0
  refine ⟨fun c y hy hc => h.low_of_mild hy hc, ?mid, fun y hy => h.low_of_mid hy, ?mono, ?mv, ?box,
    ?smul, ?slim, ?step, ?ind, ?zero⟩
  case mid =>
    intro c y hy hc
    obtain ⟨fy, hI, hD⟩ := hy
    have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 10 := by exact_mod_cast hc
    refine ⟨fy, hI.mono (Nat.mul_le_mul_right _ hc), hD.trans ?_⟩
    calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.D₀ := mul_le_mul_of_nonneg_right hc' D0.le
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.pow_pos' 10).le ρ1) D0.le
  case mono =>
    intro c c' y hy hcc
    obtain ⟨fy, hI, hD⟩ := hy
    exact ⟨fy, hI.mono (Nat.mul_le_mul_right _ hcc),
      hD.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcc) D0.le)⟩
  case mv =>
    intro g y fy
    have hD : A.D (g • y) = A.D y := A.D_mv g fy
    refine ⟨hD, MildFiltrationsClosed.norm_center_move g y, fun c hy => ?_, fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨-, hI, hDy⟩ := hy
      exact ⟨fy.mv g, TameOperations.intLab_mv hI g, hD ▸ hDy⟩
    · obtain ⟨-, hI, hDy⟩ := hy
      exact ⟨fy.mv g, TameOperations.intLab_mv hI g, hD ▸ hDy⟩
    · obtain ⟨-, hI, hDy⟩ := hy
      exact ⟨fy.mv g, TameOperations.intLab_mv hI g, hD ▸ hDy⟩
  case box =>
    intro c c' y y' hy hy' hcc
    have q : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by have := h.Q_ge; omega) (by norm_num)
    have hc : c ≤ K.Q ^ 200 := by omega
    have hc' : c' ≤ K.Q ^ 200 := by omega
    have hB := (transfer K.S y y' (h.low_of_mild hy hc) (h.low_of_mild hy' hc')).1
    obtain ⟨fy, hI, hD⟩ := hy
    obtain ⟨fy', hI', hD'⟩ := hy'
    refine ⟨fy.box fy', (hI.box hI').mono ?_, ?_⟩
    · rw [← add_mul]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    push_cast
    linarith
  case smul =>
    intro N c y hy
    obtain ⟨fy, hI, hD⟩ := hy
    refine ⟨fy.smul _, by rw [mul_assoc]; exact hI.smul N, ?_⟩
    rw [MildFiltrationsClosed.D_natCast_smul, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg N)
  case slim =>
    intro y hy
    obtain ⟨fy, hI, hD⟩ := hy
    refine ⟨fy.smul _, (hI.smul K.k).mono (by rw [one_mul]; exact h.nodes.2.1), ?_⟩
    rw [Nat.cast_one, one_mul, MildFiltrationsClosed.D_natCast_smul]
    exact (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)).trans h.nodes.2.2.1
  case step =>
    intro c y l hy
    obtain ⟨fy, hI, hD⟩ := hy
    exact ⟨fy.2 l, (K.S.laws.box.step y _ l fy hI).trans hD⟩
  case ind =>
    intro N T x hT hdeg hN hx
    have hLx := h.low_of_mild hx (h.nat_one_le_pow 200)
    obtain ⟨fx, hIx, hDx⟩ := hx
    have fu : A.Fin' ((N : ℝ≥0) • Fil.ind T) := (Host.Fin'.ind hT).smul _
    have hIu : HarderNarasimhan.IsIntegerLabel ((N : ℝ≥0) • Fil.ind T : A.M.F) (N * 1) :=
      (MildFiltrationsClosed.intLab_fil_ind T).smul N
    have hN' : (N : ℝ) ≤ K.ρ := by exact_mod_cast hN
    have q9 : (0 : ℝ) ≤ (K.Q : ℝ) ^ 9 * K.D₀ := mul_nonneg (h.pow_pos' 9).le D0.le
    have hDu : A.D ((N : ℝ≥0) • Fil.ind T) ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by
      rw [MildFiltrationsClosed.D_natCast_smul, A.D_ind]
      calc (N : ℝ) * -A.deg T ≤ N * ((K.Q : ℝ) ^ 9 * K.D₀) :=
            mul_le_mul_of_nonneg_left hdeg (Nat.cast_nonneg _)
        _ ≤ K.ρ * ((K.Q : ℝ) ^ 9 * K.D₀) := mul_le_mul_of_nonneg_right hN' q9
        _ = (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
    have q10 : (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.pow_le_pow (by norm_num)) ρ0) D0.le
    have hQ10 : 2 ≤ K.Q ^ 10 :=
      le_trans (by norm_num) (h.nat_mul_pow_le (i := 0) (j := 10) (by norm_num))
    have hρ10 : K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.le_mul_of_pos_left _ (by omega)
    have hMu : K.Mid ((N : ℝ≥0) • Fil.ind T) :=
      ⟨fu, hIu.mono (by rw [mul_one]; exact hN.trans hρ10), hDu.trans q10⟩
    refine ⟨hMu, ?_⟩
    have hB := (transfer K.S x _ hLx (h.low_of_mid hMu)).1
    have two : 2 * K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.mul_le_mul_right _ hQ10
    refine ⟨fx.box fu, (hIx.box hIu).mono (by omega), ?_⟩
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
    refine ⟨Host.Fin'.zero, by rw [zero_mul]; exact HarderNarasimhan.IsIntegerLabel.zero, ?_⟩
    rw [A.D_zero, Nat.cast_zero, zero_mul]

end Ctx.Nums

theorem mildClosureOf_holds : MildClosureOf := fun transfer _ _ _ h => h.mildLaws transfer

end AbcNumberFields.DegreeFree.Layer.Bounded
