import Erdos1183.WorldGridInterval
import Erdos1183.WorldGridCost

/-! Grid checks for the closing scale at every height. The ceiling
on the row step is not required here. -/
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
include h z

theorem grid :
    Costs μ E (Terminal.Run.bill D (F.c+3) n) (allowance F n)
      (fun ω => ∀ i ≥ A.lower n, h.t.stop.recipe.GridTests i (uAt n) A.heavy.V
        (P.kit.book.W P.top (exacted (epoch P.B (idx n-C)))) (X ω)) := by
  refine (h.grid_caps z).imply ?_
  intro ω hω hc i hi
  exact Recipe.gridTests_of_all (P := h.t.stop.recipe)
    (fun d hd => (h.plots ω hω d hd).2) hc (grid_margin z h.t.heavy hi)

end Trial
end
end Erdos1183.World
