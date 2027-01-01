import Erdos1183.WorldLongRows
import Erdos1183.TerminalRowRoom

/-! A single exceptional event covers every remote grid height.
There is no union over the potentially very long ambient interval. -/
namespace Erdos1183.World
open Finset Law Near.Schedule Growth Growth.Time Growth.Design Word Filter
open Erdos1183.Tree Erdos1183.Tree.Compare.Clock Erdos1183.Tree.Dyadic
open Terminal.Run
open scoped Classical
noncomputable section

variable {H B τ C D L N n : ℕ} {F : Profile B} {A : Setup F} {P : World}
variable {S U : Finset ℕ} {Ω : Type} [Fintype Ω] {μ : Law Ω} {E : Set Ω} {X : Ω → Finset ℕ}

open Terminal
variable {i a d e g l r j s V K : ℕ} {Y : Finset ℕ}

variable {T : Recipe.Tuning}
variable (h : Trial A P S U N C n μ E X) (z : RowRoom A D C P.H P.B n)

namespace Trial
include z

theorem grid_pay :
    Terminal.Run.bill D (F.c+3) n + 1 ≤ (A.heavy.B*lg n+1)/2 := by
  let t := demand F D
  have ht : 1 ≤ t := by unfold t demand;omega
  have hl : 1 ≤ lg n := (show 1 ≤ lg 32 by decide).trans (lg_mono z.large)
  have hk : 64*t*lg n ≤ A.heavy.B*lg n := Nat.mul_le_mul_right _ z.cal.heavy
  rw [mul_assoc] at hk
  have hu : t ≤ t*lg n := Nat.le_mul_of_pos_right _ hl
  change t*(lg n+1)+1 ≤ _
  rw [mul_add,mul_one]
  omega

include h

theorem grid_caps :
    Costs μ E (Terminal.Run.bill D (F.c+3) n) (allowance F n)
      (fun ω => ∀ d ≥ P.book.D (idx n-C), RowBound (X ω) d (A.heavy.B*lg n)) := by
  have hl : 1 ≤ lg n := (show 1 ≤ lg 32 by decide).trans (lg_mono z.large)
  have hs : 0 < A.heavy.B*lg n := Nat.mul_pos A.heavy.capRatio hl
  have hm := Run.volume.length z.heavy
  have hf : FairRange P.kit U P.top (idx n-C) (A.heavy.B*lg n) :=
    ⟨z.active,(z.fair h).top,(z.fair h).inside,z.room.sub (by omega)⟩
  have hu : Run.volume n ≤ rowLimit n :=
    (Nat.le_mul_of_pos_left _ (show 0 < Run.volume n by unfold Run.volume;positivity)).trans
      (Run.volume.square (by have := h.t.first;omega))
  refine (h.caps hf (P.ready _ z.early).back hs (by omega) (grid_pay z)).raise ?_
  refine (Nat.pow_le_pow_left h.box.size 2).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right z.npos (show (F.c+3)*2 ≤ 200*(F.c+3)+200 by omega)

end Trial
end
end Erdos1183.World
