import Erdos1183.TerminalTimePrice

/-! All row constraints except the four layout-specific margins.
The calibration and numerical reserves are uniform in the outcome. -/

namespace Erdos1183.World
open Finset Filter Growth Growth.Time Growth.Design Word Near.Schedule
open Erdos1183.Tree Erdos1183.Tree.Dyadic Erdos1183.Tree.Compare.Clock
open Terminal Terminal.Run
open scoped Classical
noncomputable section

variable {B H τ D C n i : ℕ} {F : Profile B} {A : Tree.Compare.Clock.Setup F}

theorem row_reserve (ha : Calibrated A D C) (H τ : ℕ) :
    ∀ᶠ n in atTop,
      (∀ z : Kit H, n^2 < z.book.D (idx n+2)) →
      (∀ z : Kit H, 2^wAt n*(2^wAt n*z.book.D (idx n-C)) ≤ 2^(A.lower n)) →
      Bits (Run.volume n) (stretch (idx n-C)/256) →
      (∀ i, idx n-C ≤ i → i ≤ idx n+3 →
        Reach i (Run.volume n) ∧ 64*wAt n ≤ stretch i ∧ 64*wAt n ≤ budget i/128 ∧
        Kit.defect i ≤ lead A n/1024) →
      RowRoom A D C H τ n := by
  have hi : Tendsto idx atTop atTop := lg_large.comp lg_large
  have hp : 0 < 512*divisor A := Nat.mul_pos (by decide) (Nat.succ_pos _)
  filter_upwards [eventually_ge_atTop 32,(lead.large A).eventually (eventually_ge_atTop (2^70)),
    hi.eventually (eventually_ge_atTop (H+τ+C+8)),price_scales A,row_gain τ C _ hp,
    lg_large.eventually (eventually_ge_atTop
      (demand F D + A.k + boxPeriod A.k + A.light.B + A.heavy.B))]
    with n hn hl ht hg hr he
  intro hd hs hx hm
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hg
  have hk : A.k ≤ Run.volume n := Run.volume.holds (by omega)
  have hq : boxPeriod A.k ≤ Run.volume n := Run.volume.holds (by omega)
  have hL : lead A n ≤ lg n := Nat.div_le_self _ _
  have hw : lead A n/4 ≤ Run.volume n := Run.volume.holds (by omega)
  have hb : bill D (F.c+3) n ≤ Run.volume n := by
    unfold Run.volume
    rw [sq]
    have hk : demand F D ≤ lg n := by omega
    exact Nat.mul_le_mul_right (lg n+1) (hk.trans (Nat.le_succ _))
  exact ⟨ha,hn,hl,by omega,by omega,by omega,h₂,h₁,square_margin ha (by omega),
    (Nat.mul_le_mul (Nat.mul_le_mul hk hk) hw).trans (Run.volume.cube (by omega)),
    hb,h₃,h₄,h₅,h₅.sub hk,h₅.sub hq,by omega,by omega,h₆,h₇,hd,hs,hx,hm,hr⟩

end
end Erdos1183.World
