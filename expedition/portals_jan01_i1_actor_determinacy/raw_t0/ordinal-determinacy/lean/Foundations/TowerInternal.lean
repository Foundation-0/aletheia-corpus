import Foundations.TowerEdges

/-! A transitive bound on the values is enough to compute the entire
membership closure below a representative. The frozen labelling
recursion inside M[g] therefore computes its actual collapsed value. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
variable {f h l : Rep M κ}

namespace Founded
variable (w : Founded M κ g)
open Foundation

theorem bounded_child (hb : B ∈ M) (t : B.IsTransitive) (n : B.Nonempty)
    (p : f.Into B) (k : Belongs g l f) :
    ∃ h : Rep M κ, h.Into B ∧ Belongs g h f ∧ w.value h = w.value l := by
  obtain ⟨h,q,e⟩ := l.bounded w.model.1 hb n
  have u : Same g h l := Event.mono k (fun _ a z =>
    e _ a (t _ (p.get w.model.1 a) z))
  exact ⟨_,q,u.symm.left w.toRun k,w.same u⟩

theorem label (hb : B ∈ M) (t : B.IsTransitive) (n : B.Nonempty)
    (p : f.Into B) : w.value f ∈ extension M g ∧
      Label (extension M g) (roster M κ B) (diagram M κ g B) f.code (w.value f) := by
  let S := roster M κ B
  let R := diagram M κ g B
  let W := extension M g
  have m := w.model.1
  have v : ModelsZF W := w.forcing.zf w.gen
  have hs : S ∈ W := w.forcing.ground w.gen (roster_mem m w.card hb)
  have hr := w.toRun.diagram_mem hb
  induction f using w.wf.induction with
  | h f ih =>
    have a := p.mem m w.card
    have z : f.code ∈ Good W S R := by
      apply good_of_children v hs hr a
      intro y hy e
      obtain ⟨l,rfl,q⟩ := roster_rep m hy
      exact good_iff.mpr ⟨hy,_,ih _ ((w.toRun.edge p q).mp e) q⟩
    obtain ⟨_,x,hx,u⟩ := good_iff.mp z
    have eq : x = w.value f := by
      ext y
      constructor
      · intro hy
        obtain ⟨b,hb,e,r⟩ := u.prev a hx hy
        obtain ⟨l,rfl,q⟩ := roster_rep m hb
        have k := (w.toRun.edge p q).mp e
        obtain ⟨i,j⟩ := ih _ k q
        exact w.value_iff.mpr ⟨_,k,Label.unique v hb i (v.trans _ hx hy) j r⟩
      intro hy
      obtain ⟨l,k,rfl⟩ := w.value_iff.mp hy
      obtain ⟨h,q,r,e⟩ := w.bounded_child hb t n p k
      have c := q.mem m w.card
      obtain ⟨d,hd,b⟩ := u.next a hx c ((w.toRun.edge p q).mpr r)
      obtain ⟨i,j⟩ := ih _ r q
      rwa [← e,Label.unique v c i (v.trans _ hx hd) j b]
    exact eq ▸ And.intro hx u

theorem internal : w.target ⊆ extension M g := by
  intro x hx
  obtain ⟨f,rfl⟩ := w.target_iff.mp hx
  obtain ⟨B,hb,t,hf,e⟩ := w.model.1.bound f.member w.model.1.empty
  have n : B.Nonempty := ⟨_,e⟩
  obtain ⟨h,r,k⟩ := f.bounded w.model.1 hb n
  have u : Same g h f := w.toRun.always (fun _ a =>
    k _ a (snd_in t (t _ hf (f.entry w.model.1 a))))
  rw [← w.same u]
  exact (w.label hb t n r).1

end Founded
end
end UniversalDet.Foundations.Tower
