import Erdos1183.WorldThresholds
import Erdos1183.BarrierMixed
import Erdos1183.BarrierSeed
import Erdos1183.BarrierBatch

/-! Joint terminal prices under the same law as the local and
sparse tests. Each collection may use its own common colour. -/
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

include hr hn he

theorem seed_vote (hi : ValidFlavor s.P C₀ .seed i n) :
    PaySeed s.z.law E X s.P (supportAt N) i := by
  change i = seedEpoch s.P.B (idx n) at hi
  subst i
  exact Barrier.pay_seed s.z s.ready.soft (epoch_gt ..) (seed_bound hr hn s.tree) he (epoch_idem ..)

include ht

theorem mixed_vote (hi : ValidFlavor s.P C₀ .mixed i n) :
    PayMixed s.z.law E X s.P (supportAt N) i := by
  change i = idx n-C₀ at hi
  subst i
  have hh : idx n-C₀ < s.P.day (s.t+1) :=
    ((Nat.sub_le ..).trans (Nat.le_add_right _ 3)).trans_lt
      (vote_bound hn (ht.trans_lt s.last))
  exact Barrier.pay_mixed s.z s.ready.soft hr.mixed hh he hr.cost

theorem anchor_vote (hi : ValidFlavor s.P C₀ .anchor i n) :
    PayAnchors s.z.law E X s.P (supportAt N) i := by
  change idx n-C₀ ≤ i ∧ i ≤ idx n+3 at hi
  exact Barrier.pay_anchors s.z s.ready.soft (hr.mixed.trans_le hi.1)
    (hi.2.trans_lt (vote_bound hn (ht.trans_lt s.last))) he

end Supply
end
end Erdos1183.World
