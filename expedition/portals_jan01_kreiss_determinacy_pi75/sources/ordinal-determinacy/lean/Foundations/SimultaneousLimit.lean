import Foundations.SimultaneousWalk

/-! All slots are eventually served. If a slot was served before
its entry was seen, coherence of the tables identifies that entry.
Frozen supports ensure every answer still works at the limit. -/
namespace UniversalDet.Foundations.Simultaneous
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Poveda

theorem limiting {u Y : ℕ → Z} (l : ∀ n, Y n ⊆ Y (n+1))
    (h : ∀ n, EndExtends (Y n) (u n) (u (n+1))) (i : ℕ) :
    EndExtends (Y i) (u i) (⋃₀ ZFSet.range u) := by
  refine ⟨fun _ k => chain_iff.mpr ⟨_,k⟩,?_⟩
  intro X x y z k t
  obtain ⟨j,r⟩ := chain_iff.mp k
  rcases le_total j i with v|v
  · exact chain_mono (fun n _ => (h n).1 _) v r
  have e : EndExtends (Y i) (u i) (u j) := by
    clear r
    induction v with
    | refl => exact ⟨fun _ t => t,fun _ _ _ _ t _ => t⟩
    | @step j a ih =>
      exact ih.trans ⟨(h j).1,fun _ f q => (h j).2 _ f (chain_mono l a q)⟩
  exact e.2 _ x y _ r t

theorem keep (m : ModelsZF M) (sk : SupercompactIn M κ)
    (t : Supports (rankIn M κ) a) (e : EndExtends X a b)
    (hp : pair Y A ∈ space M κ) (y : Y ∈ X) (c : Captures M a (pair Y A)) :
    Captures M b (pair Y A) := by
  obtain ⟨j,k⟩ := (captures_iff m hp).mp c
  obtain ⟨i,r⟩ := positive_of_pair m hp
  exact (captures_iff m hp).mpr ⟨e.1 _ j,by
    rwa [e.agree (t _ j _ i _ (r.small (Magidor.cut m sk) i) rfl) y]⟩

variable (l : Plan M κ W S E T)
include l

theorem Plan.limit (sk : SupercompactIn M κ)
    (ha : a ∈ T) (hx : X ∈ S) (x : X ∈ a) :
    ∃ b ∈ T, EndExtends X a b ∧ ∀ D ∈ b, D ∈ E → ∃ q ∈ D, Captures M b q := by
  have m := l.stage.model.1
  obtain ⟨G,hg,g,_⟩ := (empty_rows W).grow m l.stage.member (l.stable.domain ha)
    (by simp) m.empty
  obtain ⟨u,Y,F,h,h',k,z,v⟩ := l.walk (encode m l.support ha hx x hg g)
  have e := limiting (fun n => (z n).1) (fun n => (z n).2.2)
  have st := read_step (k 0)
  have r := l.stable.closed _ h (fun i => (h' i).1) (fun n _ => (z n).2.2.1 _)
  refine ⟨_,r,st.2.2.trans ⟨(e 0).1,fun _ t y => (e 0).2 _ t (st.1 y)⟩,?_⟩
  intro D d de
  obtain ⟨n,hn⟩ := chain_iff.mp d
  obtain ⟨i,hi,t⟩ := (h' n).2.2.covers _ hn
  obtain ⟨j,_,_,_,_,_,_,p,H,_,q,b⟩ := v _ hi
  obtain ⟨rfl,rfl,rfl⟩ := state_inj (named p)
  have mono : ∀ n, F n ⊆ F (n+1) := fun n => (z n).2.1
  have eq := (h' (max j n)).2.2.unique (chain_mono mono (le_max_left j n) q)
    (chain_mono mono (le_max_right j n) t)
  subst H
  obtain ⟨p,k',c,A,y,B,_,rfl⟩ := b de
  exact ⟨_,k',keep m sk (l.regular _ (h' j).1).2.2.1 (e j) (l.subset _ de k') y c⟩

end
end UniversalDet.Foundations.Simultaneous
