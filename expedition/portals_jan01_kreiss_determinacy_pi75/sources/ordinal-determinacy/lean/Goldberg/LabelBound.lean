import Goldberg.ChartCodes

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}
variable {h k : Z → Z}
variable {M N O : Z}
variable {r' s' t' u' : Z → Z}
variable {E : Z → Z → Z → Prop} {φ : Form (Fin 2)} {dd : Dictionary}
open Foundations Construct
variable {α β : Type} {d' : α → Z} {T' : Z}
variable {key : TruthKey}

def ordinalRank (x : Z) := x.rank.toZFSet

theorem ordinalRank_fn (m : ModelsZF D) : Fn D ordinalRank := by
  refine ⟨fun _ h => m.rankOrdinal (h ()),?_⟩
  obtain ⟨φ,h⟩ := Iteration.rank_is
    (Sum.inl (some ()) : Option Unit ⊕ Empty) (Sum.inl none)
  refine ⟨Empty,inferInstance,Empty.elim,fun i => i.elim,φ,?_⟩
  intro v t
  have l : InModel D (Sum.elim v (Empty.elim : Empty → Z)) := by
    rintro (i|i)
    · exact t i
    exact i.elim
  exact (h D m.trans (fun _ => False) _ l).trans (Iteration.rankIs_iff m (t (some ())) (t none))

theorem levels_filled (a : M.IsTransitive) (i : x ∈ ordinalRank M) :
    ∃ y ∈ M, ordinalRank y = x := by
  obtain ⟨α,b,rfl⟩ := Ordinal.mem_toZFSet_iff.mp i
  suffices ∀ z, z ∈ M → α ≤ ZFSet.rank z → ∃ y ∈ M, ordinalRank y = α.toZFSet by
    obtain ⟨_,p,q⟩ := lt_rank_iff.mp b
    exact this _ p q
  intro z
  induction z using ZFSet.mem_wf.induction with
  | h z ih =>
    intro j r
    rcases r.eq_or_lt with e|l
    · exact ⟨_,j,congrArg Ordinal.toZFSet e.symm⟩
    obtain ⟨_,p,q⟩ := lt_rank_iff.mp l
    exact ih _ p (a _ j p) q

theorem FullBook.rank_small (o : FullBook D φ dd key z R M G) (m : ModelsZF D)
    (t : Theta D T) : ordinalRank M ∈ T := by
  apply CutRanks.image_lt m t (isOrdinal_toZFSet _)
  intro _
  have g := o.graph
  have f : Fn D (fun x => ordinalRank (ev G x)) := (ordinalRank_fn m).use (by model)
  apply image_fn m (m.power _ m.omega_mem) f
  · exact fun _ a => Ordinal.toZFSet_mem_toZFSet_iff.mpr (rank_lt_of_mem (o.val a))
  intro y i
  obtain ⟨x,j,rfl⟩ := levels_filled o.read.first.trans i
  obtain ⟨_,a,rfl⟩ := o.allValues _ j
  exact ⟨_,a,rfl⟩

theorem FullBook.weights (o : FullBook D φ dd key z R M G) (m : ModelsZF D)
    (t : Theta D T) (s : T ⊆ L) :
    ∃ H ∈ D, Decreases (Cantor D) R L H := by
  have g := o.graph
  have f : Fn D (fun x => ordinalRank (ev G x)) := (ordinalRank_fn m).use (by model)
  refine ⟨_,graph_mem (X := Cantor D) m (m.power _ m.omega_mem) (q := fun x => ordinalRank (ev G x)) f,?_,?_⟩
  · intro x a
    rw [ev_graph a]
    exact s (t.2.1.mem_trans (Ordinal.toZFSet_mem_toZFSet_iff.mpr
      (rank_lt_of_mem (o.val a))) (o.rank_small m t))
  intro x i y j e
  rw [ev_graph i,ev_graph j]
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (rank_lt_of_mem ((o.data _ i _ j).mp e))

end
end VerificationMaster.Goldberg
