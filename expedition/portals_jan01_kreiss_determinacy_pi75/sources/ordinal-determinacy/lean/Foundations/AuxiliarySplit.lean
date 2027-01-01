import Foundations.AuxiliaryRun

/-! The projection dichotomy now reduces to the case of an
ordinal-ranked initial position. No policy assumption is needed. -/
namespace UniversalDet.Foundations.Auxiliary
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion
variable {M I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
open Descriptive
variable {D' : tree (Letter X × Letter Y)}

abbrev initialLabel (M K : Z) (D : tree (Letter X × Letter Y)) :=
  upper M K (nodes D) (edgesOf M D) root

abbrev emptyHistory (K : Z) := posZ ([] : List (Letter K))

def Ranked (M K : Z) (D : tree (Letter X × Letter Y)) :=
  ∃ F, Game M K X (initialLabel M K D) F ∧
    ∃ a, a.IsOrdinal ∧ pair (pair (Positions M K) (emptyHistory K)) a ∈ F

theorem Game.ranked (d : Game M K X (initialLabel M K D') F)
    (i : emptyHistory K ∈ openSet M K X (initialLabel M K D')) : Ranked M K D' := by
  obtain ⟨_,_,h⟩ := Inference.bounded d.model.1 d.deriv i
  exact ⟨_,d,_,(d.inside (state d []).property h).1,h⟩

theorem Game.avoid (unb : UnboundedSupercompacts M) (sc : SupercompactIn M δ)
    (col : Collapsed M δ E) (hy : Y ∈ M) (ht : treeZ D' ∈ M)
    (d : Game M (rankIn M δ) X (initialLabel M (rankIn M δ) D') F)
    (o : emptyHistory (rankIn M δ) ∉ openSet M (rankIn M δ) X (initialLabel M (rankIn M δ) D')) :
    (worldGames E X).Can .first (fun x => ¬ Projects D' (Tracks E _) x) := by
  obtain ⟨ans,reply,next,h,a,H,b,g⟩ := d.control
  apply Stretch.avoid d.model unb sc col d.alphabet hy ht d.board d.relation _ (state d []) a b g
  · intro x r v c
    let w := fun n => ans (packed (r n) (v n))
    have u : Valid d x r v w := ⟨fun n => (h.play o c n).1,fun n => (c.2 n).1,
      fun n => (h.policy _ _ (h.play o c n).2 (c.2 n).1).1⟩
    exact ⟨_,u.run⟩
  intro r
  obtain ⟨v,i,t⟩ := d.total _ r.property
  exact ⟨⟨v,i⟩,t⟩

theorem split (m : ModelsZFC M) (unb : UnboundedSupercompacts M) (sc : SupercompactIn M δ)
    (col : Collapsed M δ E) (hx : X ∈ rankIn M δ) (ne : X.Nonempty)
    (hy : Y ∈ M) (ht : treeZ D' ∈ M) :
    Ranked M (rankIn M δ) D' ∨
    (worldGames E X).Can .first (fun x => ¬ Projects D' (Tracks E _) x) := by
  have k := Magidor.cut m.1 sc
  have l := m.1.rank_mem sc.2.1.1
  obtain ⟨_,f⟩ := tree_system m.1 l k (Preserve.low hx) hy ht
  obtain ⟨_,d⟩ := game m unb sc hx ne (f.up (root_in D')) sep_subset
  exact or_iff_not_imp_left.mpr fun s => d.avoid unb sc col hy ht (fun i => s (d.ranked i))

end
end UniversalDet.Foundations.Auxiliary
