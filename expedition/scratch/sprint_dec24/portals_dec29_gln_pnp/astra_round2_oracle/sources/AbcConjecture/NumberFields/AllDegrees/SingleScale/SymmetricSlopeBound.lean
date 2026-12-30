import AbcConjecture.NumberFields.AllDegrees.SingleScale.Implications
import AbcConjecture.NumberFields.AllDegrees.SingleScale.UnitArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer
open AbcFoundations AbcFoundations.Heights HCone

namespace SlopeTop

private theorem center_boxSum_center {L : Type*} [RkLat L] (u v : Fil L) :
    u.ctr ⊞₂ v.ctr = (u ⊞₂ v).ctr := by
  rw [Fil.ctr, Fil.ctr, Fil.ctr, Fil.addConst_box, HCone.box_comm, Fil.addConst_box, HCone.box_comm,
    Fil.addConst_addConst, Fil.mean_box, neg_add_rev]

private theorem norm_centre_box_smul_le {A : Host} (g : GG) (y : A.M.F) :
    HCone.nrm (y ⊞₂ g • y).ctr ≤ 2 * HCone.nrm y.ctr := by
  have hg : dist (g • y).ctr 0 = dist y.ctr 0 := by
    change dist (A.toLeveledPartitionPartyModel.mv g y).ctr 0 = _
    rw [Fil.ctr, Fil.ctr, A.toLeveledPartitionPartyModel.mean_mv]
    change dist (A.toLeveledPartitionPartyModel.mv g (y.addConst (-y.mean))) 0 = _
    calc _ = dist (A.toLeveledPartitionPartyModel.mv g (y.addConst (-y.mean))) (A.toLeveledPartitionPartyModel.mv g 0) := by
          rw [A.toLeveledPartitionPartyModel.mv_zero]
      _ = _ := (A.toLeveledPartitionPartyModel.isometry_mv g).dist_eq _ _
  have hb := HCone.dist_box y.ctr (g • y).ctr 0 0
  rw [HCone.box_zero] at hb
  unfold HCone.nrm
  rw [← center_boxSum_center]
  linarith

private theorem two_sqrt_div (δ : ℝ) (j : ℕ) :
    2 * (√2 * δ) / √2 ^ j = 2 * (2 * δ / √2 ^ (j + 1)) := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : √2 ≠ 0 := by positivity
  have hq : √2 ^ j ≠ 0 := by positivity
  have e : 2 * δ / (√2 ^ j * √2) = √2 * δ / √2 ^ j := by
    rw [div_eq_div_iff (by positivity) hq]
    linear_combination (-(δ * √2 ^ j)) * hs
  rw [pow_succ, e]
  ring

end SlopeTop

open SlopeTop in
theorem slopeTopOf : SlopeTopOf := by
  intro hT hSD A n S I Φ j₀ h a₀ a₁ a' μ hΦ ha₀ ha₁ ha' hμ j
  have c0 : 0 ≤ S.c₀ := S.laws.nonneg
  have mg0 : 0 ≤ S.mg := by unfold Window.mg; positivity
  have tr0 : 0 ≤ S.tr := Real.sqrt_nonneg _
  induction j with
  | zero =>
    intro y ρ D δ e m hy hρ hD hsym hδ he hm
    obtain ⟨fy, ly, Dy⟩ := hy
    simp only [pow_zero, one_mul] at hρ hD
    push_cast at hm
    have low : S.Low y := ⟨fy, ly.mono hρ, by linarith⟩
    have hmove := (hSD S I y δ e m low hsym).2 (by linarith)
    have hε : 0 ≤ 2 * δ + 2 * e + S.tr := by linarith
    have hle := hΦ.le y _ low hε fun l => hmove (h l)
    have k1 : a₁ * (2 * δ + 2 * e + S.tr) ≤ a₁ * (2 * δ + 2 * (e + S.tr)) :=
      mul_le_mul_of_nonneg_left (by linarith) ha₁
    simp only [pow_zero, div_one, Nat.cast_zero, zero_mul, add_zero]
    linarith
  | succ j ih =>
    intro y ρ D δ e m hy hρ hD hsym hδ he hm
    obtain ⟨fy, ly, Dy⟩ := hy
    have D0 : 0 ≤ A.D y := A.D_nonneg fy
    have hρR : ρ ≤ S.Rm := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have hρ2 : 2 ^ j * (2 * ρ) ≤ S.Rm := by rw [← mul_assoc, ← pow_succ]; exact hρ
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have hD2 : 2 ^ j * ((2 * D + S.mg) + S.mg) ≤ S.Dm := by
      have e2 : (2 : ℝ) ^ j * ((2 * D + S.mg) + S.mg) = 2 ^ (j + 1) * (D + S.mg) := by ring
      rw [e2]; exact hD
    have hDm : D + S.mg ≤ S.Dm := by nlinarith
    have low : S.Low y := ⟨fy, ly.mono hρR, by linarith⟩
    obtain ⟨⟨g, hoff, hsym'⟩, -⟩ := hSD S I y δ e m low hsym
    have fg : A.Fin' (g • y) := fy.mv g
    have lg : HarderNarasimhan.IsIntegerLabel (g • y) ρ := Heights.TameOperations.intLab_mv ly g
    have Dg : A.D (g • y) = A.D y := A.D_mv g fy
    have lowg : S.Low (g • y) := ⟨fg, lg.mono hρR, by rw [Dg]; exact low.2.2⟩
    obtain ⟨hDz, -⟩ := hT S y (g • y) low lowg
    have hb := hΦ.box y (g • y) low lowg
    have hi := hΦ.inv g y hoff low
    have lz : HarderNarasimhan.IsIntegerLabel (y ⊞₂ g • y) (2 * ρ) := by rw [two_mul]; exact ly.box lg
    have Dz : A.D (y ⊞₂ g • y) ≤ 2 * D + S.mg := by linarith
    have he' : 0 ≤ 2 * e + S.tr := by linarith
    have hδ' : 0 ≤ √2 * δ := mul_nonneg (Real.sqrt_nonneg 2) hδ
    push_cast at hm ⊢
    have hm' : m + S.lost + ((j : ℝ) + 1) * S.lost < S.card := by linarith
    have IH := ih (y ⊞₂ g • y) (2 * ρ) (2 * D + S.mg) (√2 * δ) (2 * e + S.tr) (m + S.lost)
      ⟨fy.box fg, lz, Dz⟩ hρ2 hD2 hsym' hδ' he' hm'
    rw [two_sqrt_div] at IH
    set q := 2 * δ / √2 ^ (j + 1)
    set Y := HCone.nrm y.ctr
    have hY : 0 ≤ Y := HCone.nrm_nonneg _
    have hc : 0 ≤ a₀ + j * a' := add_nonneg ha₀ (mul_nonneg (Nat.cast_nonneg j) ha')
    have k1 : (a₀ + j * a') * HCone.nrm (y ⊞₂ g • y).ctr ≤ (a₀ + j * a') * (2 * Y) :=
      mul_le_mul_of_nonneg_left (norm_centre_box_smul_le g y) hc
    have k2 : 0 ≤ a' * Y := mul_nonneg ha' hY
    nlinarith

end AbcNumberFields.DegreeFree.Layer
