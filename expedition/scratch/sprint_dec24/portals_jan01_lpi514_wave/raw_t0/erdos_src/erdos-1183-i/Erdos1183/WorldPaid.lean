import Erdos1183.WorldVotes
import Erdos1183.TerminalInvoice
/-! Simultaneous primitive prices for a common vote. The chosen
colour footprint can depend on the outcome. -/
namespace Erdos1183.World
open Finset Law Near Near.Schedule Growth Growth.Time Growth.Design Word Filter
open Erdos1183.Tree Erdos1183.Tree.Compare.Clock Erdos1183.Tree.Dyadic
open scoped Classical
noncomputable section

variable {H B τ C L N U i n t : ℕ} {v : Kit H} {F : Profile B} {A : Setup F}

open Terminal.Run Terminal.Run.Recipe.Tuning
variable {C₀ : ℕ} {b : Bool} {P : World} {S : Finset ℕ}

namespace Supply
variable (s : Supply H τ C N U) {E : Set s.z.sample} {X : s.z.sample → Finset ℕ}
  (ht : idx (N+1)+3 ≤ U) (hr : VoteRoom s.P.B C₀ n) (hn : n ≤ N+1)
  (he : ∀ a ∈ E, ∀ x ∈ X a, s.word a x = b)

variable {f : Flavor} {D : ℕ}

include ht hr hn he in
theorem paid (hi : ValidFlavor s.P C₀ f i n) :
    Paid s.z.law E X s.P (supportAt N) i f := by
  cases f with
  | mixed => exact s.mixed_vote ht hr hn he hi
  | anchor => exact s.anchor_vote ht hr hn he hi
  | seed => exact s.seed_vote hr hn he hi

include ht in
theorem colour_paid (h : Thresholds A v τ C₀ L) :
    ∀ n ≥ L, n ≤ N+1 → ∀ b f i, ValidFlavor s.P C₀ f i n →
      Paid s.z.law Set.univ (fun a => colour (s.word a) b 0 (N+1)) s.P (supportAt N) i f := by
  intro n hl hh b f i hi
  exact s.paid ht ((s.thresholds_at h).vote _ hl) hh
    (b := b) (fun _ _ _ hx => (mem_filter.mp hx).2) hi

end Supply
end
end Erdos1183.World
