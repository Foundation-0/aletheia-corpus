import AbcConjecture.NumberFields.Effective.SymmetryLemma.StatementPrerequisites
import AbcConjecture.Foundations.Places.FiltrationHeights
import AbcConjecture.Foundations.Places.Words
import AbcConjecture.Foundations.Heights.TameOperations.RoundingAndShifts
import AbcConjecture.Foundations.HarderNarasimhan.DirectSum

open scoped NNReal BigOperators
namespace AbcNumberFields.E.Spread.SymmetryLemma.Top
open AbcNumberFields.E AbcNumberFields.E.Rep AbcNumberFields.E.Spread AbcFoundations AbcFoundations.Heights HCone

theorem symMono_of : SymMono_of := by
  intro _ _ A d n S I y e m e' m' h he hm
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans hm, fun P hP hPB => ?_⟩
  obtain ⟨Γ, E, w, hi, hf, hd⟩ := hq P hP hPB
  exact ⟨Γ, E, w, hi, hf, hd.trans he⟩

theorem slopeTop_of : SlopeTop_of := by
  intro _ _ _ hSD A d n S I Φ a a' μ hΦ ha ha' hμ hlost j
  have c0 : 0 ≤ S.c₀ := S.hA.nonneg
  have cR : 0 ≤ S.c₀ * (S.Rm : ℝ) ^ 2 := mul_nonneg c0 (sq_nonneg _)
  have htr : 0 ≤ S.tr := Real.sqrt_nonneg _
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs1 : 1 ≤ Real.sqrt 2 := by nlinarith
  have hs32 : Real.sqrt 2 ≤ 3 / 2 := by nlinarith
  induction j with
  | zero =>
    intro y ρ D e m fy ly hD hρ hDm _ _ _
    have hD0 := d.D_nonneg fy
    simp only [pow_zero, one_mul] at hρ hDm
    have low : S.Low y := ⟨fy, ly.mono hρ, by linarith⟩
    have h1 := hΦ.le y low
    have hY := nrm_nonneg y.ctr
    have h2 : 0 ≤ a' * nrm y.ctr := mul_nonneg ha' hY
    simp only [pow_zero, div_one, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    nlinarith
  | succ j ih =>
    intro y ρ D e m fy ly hD hρ hDm hsym he hm
    have hD0 := d.D_nonneg fy
    have hρR : ρ ≤ S.Rm := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have hρ2 : 2 ^ j * (2 * ρ) ≤ S.Rm := by rw [← mul_assoc, ← pow_succ]; exact hρ
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    rw [pow_succ] at hDm
    push_cast at hm ⊢
    have hjl : 0 ≤ (j : ℝ) * S.lost := mul_nonneg (Nat.cast_nonneg j) hlost
    have hDD : D + 2 * S.c₀ * (S.Rm : ℝ) ^ 2 ≤ S.Dm := by nlinarith
    have low : S.Low y := ⟨fy, ly.mono hρR, by linarith⟩
    have room : m + 2 * S.lost < S.W.card := by linarith
    obtain ⟨g, hoff, hnorm, hsym'⟩ := hSD S I y e m low hsym he room
    have fg : A.Fin' (g • y) := fy.mv g
    have lg : HarderNarasimhan.IsIntegerLabel (g • y) S.Rm := TameOperations.intLab_mv (ly.mono hρR) g
    have lg' : HarderNarasimhan.IsIntegerLabel (g • y) ρ := TameOperations.intLab_mv ly g
    have Dg : d.D (g • y) = d.D y := d.D_mv g fy
    have lowg : S.Low (g • y) := ⟨fg, lg, by rw [Dg]; exact low.2.2⟩
    have hb := hΦ.box y (g • y) low lowg
    have hi := hΦ.inv g y hoff low
    have fz : A.Fin' (y ⊞₂ g • y) := fy.box fg
    have lz : HarderNarasimhan.IsIntegerLabel (y ⊞₂ g • y) (2 * ρ) := by rw [two_mul]; exact ly.box lg'
    have hbox := TameOperations.D_box_le d c0 S.hA.box S.one_le fy fg (ly.mono hρR) lg
    have Dz : d.D (y ⊞₂ g • y) ≤ 2 * D + 2 * S.c₀ * (S.Rm : ℝ) ^ 2 := by linarith
    have hDm' : 2 ^ j * ((2 * D + 2 * S.c₀ * (S.Rm : ℝ) ^ 2) + 2 * S.c₀ * (S.Rm : ℝ) ^ 2) ≤ S.Dm := by linarith
    have he' : 0 ≤ 2 * e + S.tr := by linarith
    have room' : m + S.lost + 2 * (j : ℝ) * S.lost < S.W.card := by linarith
    have IH := ih (y ⊞₂ g • y) (2 * ρ) (2 * D + 2 * S.c₀ * (S.Rm : ℝ) ^ 2) (2 * e + S.tr) (m + S.lost)
      fz lz Dz hρ2 hDm' hsym' he' room'
    have hq1 : 1 ≤ Real.sqrt 2 ^ j := one_le_pow₀ hs1
    have hq0 : Real.sqrt 2 ^ j ≠ 0 := by positivity
    have hsne : Real.sqrt 2 ≠ 0 := by positivity
    have hT : a / Real.sqrt 2 ^ (j + 1) * Real.sqrt 2 = a / Real.sqrt 2 ^ j := by
      rw [pow_succ]; field_simp
    have htle : a / Real.sqrt 2 ^ j ≤ a := div_le_self ha hq1
    have ht0 : 0 ≤ a / Real.sqrt 2 ^ j := div_nonneg ha (by positivity)
    set t := a / Real.sqrt 2 ^ j with ht
    set T := a / Real.sqrt 2 ^ (j + 1) with hTdef
    set s := Real.sqrt 2 with hs
    set Y := nrm y.ctr with hYdef
    set Z := nrm (y ⊞₂ g • y).ctr with hZdef
    have hY : 0 ≤ Y := nrm_nonneg _
    have h2T : 2 * T = t * s := by linear_combination s * hT - T * hsq
    have hA : 0 ≤ t + 2 * a' := by linarith
    have hc : 0 ≤ 4 * e + S.tr := by linarith
    have k2 : (t + 2 * a') * Z ≤ (t + 2 * a') * (s * Y + (4 * e + S.tr)) :=
      mul_le_mul_of_nonneg_left hnorm hA
    have k3 : 2 * (T * Y) = t * (s * Y) := by linear_combination Y * h2T
    have k4 : a' * (s * Y) ≤ a' * (3 / 2 * Y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs32 hY) ha'
    have k5 : t * (4 * e + S.tr) ≤ a * (4 * e + S.tr) := mul_le_mul_of_nonneg_right htle hc
    have k6 : 0 ≤ (a + 2 * a') * (4 * e + 7 * S.tr) := mul_nonneg (by linarith) (by linarith)
    have k7 : 0 ≤ a' * Y := mul_nonneg ha' hY
    have k8 : 0 ≤ (j : ℝ) * (a + 2 * a') * (e + S.tr) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg j) (by linarith)) (by linarith)
    nlinarith

end AbcNumberFields.E.Spread.SymmetryLemma.Top
