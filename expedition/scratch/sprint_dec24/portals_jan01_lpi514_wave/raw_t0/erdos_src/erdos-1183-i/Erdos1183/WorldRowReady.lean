import Erdos1183.WorldRowMask
import Erdos1183.TerminalReserve
import Erdos1183.WorldOutcome

/-! One lower threshold suffices for all finite support sets, all
ambient lengths and every kit at the given height. -/
namespace Erdos1183.World
open Finset Law Near.Schedule Growth Growth.Time Growth.Design Word Filter
open Erdos1183.Tree Erdos1183.Tree.Compare.Clock Erdos1183.Tree.Dyadic
open Terminal.Run
open scoped Classical
noncomputable section

variable {H B τ C D L N n : ℕ} {F : Profile B} {A : Setup F} {P : World}
variable {S U : Finset ℕ} {Ω : Type} [Fintype Ω] {μ : Law Ω} {E : Set Ω} {X : Ω → Finset ℕ}

theorem row_ready (ha : Calibrated A D C) (H τ : ℕ) :
    ∀ᶠ n in atTop, RowRoom A D C H τ n := by
  filter_upwards [row_reserve ha H τ,row_width H,row_start ha H,row_room C,row_mask C A]
    with n hr hw hs hh hm
  exact hr hw hs hh hm

theorem uniform_trials (ha : Calibrated A D C)
    (h : ∀ (n : ℕ) (P : World), RowRoom A D C P.H P.B n → AllTrials A P C D n) :
    ReadyForTrials A C D := by
  intro H τ
  filter_upwards [row_ready ha H τ] with n hn
  intro P hH hτ
  subst H τ
  exact h n P hn

end
end Erdos1183.World
