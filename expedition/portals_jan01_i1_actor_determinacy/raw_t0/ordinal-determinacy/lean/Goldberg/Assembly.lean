import Goldberg.CommonRank

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

namespace Growing
variable (gr : Growing D J K A)
include gr

theorem descending (c : ∀ p ∈ A, ∀ q ∈ A, Compatible p q) :
    ∃ H ∈ D, Decreases (terrain J A) (dataSet J A) K H := by
  have m := gr.model
  refine ⟨_,graph_mem m (q := fun x => firstIn (readings K A x)) (terrain_old m gr.ground gr.old) (least_reading_fn m gr.height gr.old),
    ?_,?_⟩
  · intro x a
    rw [ev_graph a]
    exact (mem_sep.mp (gr.read a).1).1
  intro x u y v e
  rw [ev_graph u,ev_graph v]
  obtain ⟨_,p,a,i,l⟩ := mem_sep.mp (gr.read u).1
  obtain ⟨_,q,b,j⟩ := mem_sep.mp v
  obtain ⟨r,h,t,z⟩ := gr.moves _ a _ b
  have w := gr.observed_at c h (t.1 i) (z j)
  have f := (gr.forms _ h).2.2
  have d := f.2 _ (t.1 i) _ (z j) (w.mp e)
  rw [← t.2.2 _ i,l] at d
  have s := (gr.read v).2 _ (mem_sep.mpr ⟨f.1 _ (z j),_,h,z j,rfl⟩)
  rcases (gr.ord.mem (mem_sep.mp (gr.read v).1).1).mem_trichotomous
    (gr.ord.mem (f.1 _ (z j))) with b|b|b
  · exact (gr.ord.mem (mem_sep.mp (gr.read u).1).1).mem_trans b d
  · rwa [b]
  exact (mem_irrefl _ (s b)).elim

theorem every_tuple {n : ℕ} {f : Fin n → Z} (t : InModel (terrain J A) f) :
    ∃ p ∈ A, InModel (region p) f := by
  induction n with
  | zero =>
    obtain ⟨_,a⟩ := gr.has
    exact ⟨_,a,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨p,h,u⟩ := ih (f := f ∘ Fin.castSucc) (fun i => t _)
    obtain ⟨_,q,j,e⟩ := mem_sep.mp (t (Fin.last n))
    obtain ⟨r,b,v,w⟩ := gr.moves _ h _ j
    refine ⟨_,b,?_⟩
    intro i
    induction i using Fin.lastCases with
    | last => exact w e
    | cast j => exact v.1 (u j)

theorem assemble (c : ∀ p ∈ A, ∀ q ∈ A, Compatible p q) :
    Assembled D J K A (terrain J A) (dataSet J A) := by
  have m := gr.model
  refine ⟨terrain_old m gr.ground gr.old,sep_subset,dataSet_old m gr.ground gr.old,?_,
    gr.descending c,?_⟩
  · intro z t
    obtain ⟨_,p,h,b⟩ := mem_sep.mp t
    obtain ⟨x,u,y,v,rfl⟩ := mem_prod.mp ((gr.forms _ h).2.1 b)
    exact pair_mem_prod.mpr ⟨gr.covers h u,gr.covers h v⟩
  intro n f e
  obtain ⟨_,h,u⟩ := gr.every_tuple e
  exact ⟨_,h,u,gr.covers h,fun _ a _ b => gr.observed_at c h a b⟩
end Growing

end
end VerificationMaster.Goldberg
