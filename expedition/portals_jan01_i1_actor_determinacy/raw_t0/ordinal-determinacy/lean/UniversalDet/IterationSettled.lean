import UniversalDet.IterationStages
import UniversalDet.IterationStepCases

/-! The unique value of the row bound at an actual stage. Its level
statement is simultaneous over all generics, with monotonicity and
agreement with the preceding successful ordinal kept explicitly. -/
namespace UniversalDet.Stages
noncomputable section
open ZFSet Iteration Forcing Order
variable {M H I P R t K Y X : Z} {α : Type} {S : Series} {i j σ κ : Ord}

structure Settled (M H P R t : Z) (S : Series) (i κ : Ord) : Prop where
  mem : κ.toZFSet ∈ M
  chose : StepOrdinal M H i.toZFSet P R t κ.toZFSet
  unique : ∀ K ∈ M, StepOrdinal M H i.toZFSet P R t K → K = κ.toZFSet
  level : ∀ G, Generic M P R G → Rows.Level (extension M G) κ
  above : ∀ j < i, (S j).γ ≤ κ
  adj : ∀ j, j+1 = i → (S j).δ = κ

structure Success (M : Z) (S : Series) (i : Ord) (t : Z) (d : Data) : Prop where
  ctx : Row.Context M d.P d.R d.γ d.δ
  top : IsTop d.P d.R t
  terms : d.U ∈ M
  reservoir : Row.Reservoir M d.P d.R t d.δ.toZFSet d.U
  choice : Seed.Chosen M d.P d.R t d.γ.toZFSet d.δ.toZFSet
  level : ∀ G, Generic M d.P d.R G → Rows.Level (extension M G) d.γ
  above : ∀ j < i, (S j).γ ≤ d.γ
  adj : ∀ j, j+1 = i → (S j).δ = d.γ
  advances : d.γ < d.δ

theorem branch (i : Ord) : i = 0 ∨ (∃ b : Ord, b+1 = i) ∨ IsSuccLimit i := by
  induction i using Ordinal.limitRecOn with
  | zero => exact .inl rfl
  | add_one b _ => exact .inr (.inl ⟨b,rfl⟩)
  | limit b lim _ => exact .inr (.inr lim)

end
end UniversalDet.Stages

namespace UniversalDet.Iteration.Frame
open ZFSet Forcing Search.Code
noncomputable section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {M H G F : Z}
    {C : Coding M T} {a : Alphabet C} {S : Stages.Series} {i j : Ord} {g : Set P}

open Stages Order
variable {t : P} {σ κ : Ord}
namespace Staged
variable (d : Staged a S H) (e : Levels C S)

include d

theorem start (dc : Forcing.DC M) (h0 : T.endPt = 0) (z : Z) :
    ∃ κ, Stages.Settled M H C.poset a.relation z S T.endPt κ := by
  obtain ⟨κ,⟨n,_⟩,_⟩ := first_level d.ctx.model dc
  refine ⟨κ,n.mem,(step_first d.ctx d.table h0).mpr ((Rows.next_iff n.mem).mpr n),
    ?_,fun _ g => d.first dc h0 n g,?_,?_⟩
  · intro K hk h
    have test := (step_first d.ctx d.table h0).mp h
    have eq := (Listing.ordinal_iff.mp test.1).toZFSet_rank_eq
    rw [← eq] at test ⊢
    have u := (Rows.next_iff (d.ctx.model.rankOrdinal hk)).mp test
    exact congrArg Ordinal.toZFSet (Rows.next_unique u n)
  · intro j hj
    exact (not_lt_of_ge bot_le (hj.trans_eq h0)).elim
  · intro j hj
    exact (not_lt_of_ge bot_le ((lt_succ j).trans_eq (hj.trans h0))).elim

variable (top : ∀ i < T.endPt, T.read t i = ∅)
include top e

theorem follow (hi : i+1 = T.endPt)
    (choice : Seed.Chosen M (S i).P (S i).R (C.code t) (S i).γ.toZFSet (S i).δ.toZFSet) :
    Stages.Settled M H C.poset a.relation (C.code t) S T.endPt (S i).δ := by
  have lt := (lt_succ i).trans_eq hi
  refine ⟨(d.ctx.ctx _ lt).high,(step_successor d.ctx d.table hi).mpr rfl,
    fun _ _ h => (step_successor d.ctx d.table hi).mp h,
    fun _ g => (d.successor e top hi choice g).2,?_,?_⟩
  · intro j hj
    obtain ⟨G,gen⟩ := d.exists_filter t
    have ji : j ≤ i := lt_succ_iff.mp (hj.trans_eq hi.symm)
    exact (e.increasing j i ji lt).trans (d.successor e top hi choice gen).1.le
  · intro j hj
    have eq : j = i := succ_injective (hj.trans hi.symm)
    rw [eq]

theorem at_limit (lim : IsSuccLimit T.endPt) :
    ∃ κ, Stages.Settled M H C.poset a.relation (C.code t) S T.endPt κ := by
  have pos : 0 < T.endPt := bot_lt_iff_ne_bot.mpr (isSuccLimit_iff_of_orderBot.mp lim).1
  obtain ⟨σ,ub,hs⟩ := d.sup pos
  obtain ⟨K,⟨hk,k⟩,uniq⟩ := d.decision e top pos ub hs
  obtain ⟨G,gen⟩ := d.exists_filter t
  have eq := (Rows.decision_ordinal d.base (groundTop d.pres a top)
    (d.homogeneous e top) gen hs hk k).toZFSet_rank_eq
  have hi := d.ctx.model.rankOrdinal hk
  have dec : Rows.Decision M C.poset a.relation (C.code t) σ.toZFSet K.rank.toZFSet :=
    by rwa [eq]
  refine ⟨K.rank,hi,(step_limit d.ctx d.table lim ub hs).mpr dec,
    fun Y hy l => (uniq Y ⟨hy,(step_limit d.ctx d.table lim ub hs).mp l⟩).trans eq.symm,
    fun _ g => (d.limit e top pos ub hs hi dec g).2,?_,?_⟩
  · intro j hj
    exact (ub.1 ⟨j,hj,rfl⟩).trans (d.limit e top pos ub hs hi dec gen).1
  · intro j hj
    exact ((lim.succ_lt ((lt_succ j).trans_eq hj)).ne hj).elim

theorem settled (dc : Forcing.DC M)
    (prev : ∀ j, j+1 = T.endPt →
      Seed.Chosen M (S j).P (S j).R (C.code t) (S j).γ.toZFSet (S j).δ.toZFSet) :
    ∃ κ, Stages.Settled M H C.poset a.relation (C.code t) S T.endPt κ := by
  rcases Stages.branch T.endPt with z|⟨j,hj⟩|lim
  · exact d.start dc z _
  · exact ⟨_,d.follow e top hj (prev j hj)⟩
  · exact d.at_limit e top lim

end Staged

end
end UniversalDet.Iteration.Frame
