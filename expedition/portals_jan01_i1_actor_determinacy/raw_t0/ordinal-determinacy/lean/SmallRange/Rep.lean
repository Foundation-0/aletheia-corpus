import SmallRange.Bound

namespace VerificationMaster.SmallRange
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Foundations
variable {M D N I K A B S R X Y F G U u v s t a b z x y i j : Z} {κ α β : Ord} {ι : Type}
open Classical
set_option maxHeartbeats 1000000

open Limit.Packing

structure Rep (M I K : Z) (F : Z) : Prop where
  old : F ∈ M
  fn : IsFunc I M F
  few : Few M K (im I (ev F))

theorem Rep.read (w : Frame M I K U) (h : Rep M I K F) : Fn M (ev F) :=
  Tm.app w.model (Tm.const h.old) (Tm.var ())

theorem Rep.image (w : Frame M I K U) (h : Rep M I K F) :
    im I (ev F) ∈ M := im_mem w.model w.dom (h.read w)

theorem Rep.at (h : Rep M I K F) (e : i ∈ I) : ev F i ∈ M := value h.fn e

theorem Rep.into (h : Rep M I K F) (t : ∀ i ∈ I, ev F i ∈ X) : IsFunc I X F := by
  refine ⟨?_,h.fn.2⟩
  intro z a
  obtain ⟨i,b,y,_,rfl⟩ := mem_prod.mp (h.fn.1 a)
  rw [← ev_eq (isFunc_iff.mp h.fn).2.1 a]
  exact pair_mem_prod.mpr ⟨b,t _ b⟩

theorem Frame.graph (w : Frame M I K U) {f : Z → Z} (c : Fn M f)
    (l : Few M K (im I f)) : Rep M I K (graphOn I f) := by
  have q : im I (ev (graphOn I f)) = im I f := by
    ext x
    simp only [im_iff]
    apply exists_congr
    intro i
    apply and_congr_right
    intro a
    rw [ev_graph a]
  exact ⟨graph_mem w.model w.dom c,
    graph_fn fun _ a => c.val (w.model.trans _ w.dom a),q.symm ▸ l⟩

def con (I x : Z) := graphOn I fun _ => x

theorem at_con (h : i ∈ I) : ev (con I x) i = x := ev_graph h

theorem Frame.constant (w : Frame M I K U) (h : x ∈ M) : Rep M I K (con I x) := by
  refine w.graph (Tm.const h) ((w.one h).mono ?_)
  intro y a
  obtain ⟨_,_,rfl⟩ := im_iff.mp a
  exact mem_singleton.mpr rfl

theorem Frame.paired (w : Frame M I K U) (f : Rep M I K F) (g : Rep M I K G) :
    Rep M I K (graphOn I (fun i => pair (ev F i) (ev G i))) := by
  refine w.graph (Tm.ordered w.model (f.read w) (g.read w))
    ((w.product (f.image w) (g.image w) f.few g.few).mono ?_)
  intro y a
  obtain ⟨i,t,rfl⟩ := im_iff.mp a
  exact pair_mem_prod.mpr ⟨im_iff.mpr ⟨i,t,rfl⟩,im_iff.mpr ⟨i,t,rfl⟩⟩

theorem Frame.factors (w : Frame M I K U) (f : Rep M I K F) {q : Z → Z} (h : Fn M q)
    (l : ∀ i ∈ I, ∀ j ∈ I, ev F i = ev F j → q i = q j) :
    Rep M I K (graphOn I q) := by
  have m := w.model
  have im' := w.dom
  have v := f.read w
  have u := f.image w
  have t := im_mem m im' h
  let R := im I (fun i => pair (ev F i) (q i))
  have a : R ∈ M := im_mem m im' (Tm.ordered m v h)
  have b {x y : Z} : pair x y ∈ R → ∃ i ∈ I, ev F i = x ∧ q i = y := by
    intro k
    obtain ⟨i,j,k⟩ := im_iff.mp k
    exact ⟨i,j,pair_inj.mp k⟩
  have r : Lists M (im I (ev F)) (im I q) := by
    refine ⟨R,a,?_,?_⟩
    · intro x y z d e
      obtain ⟨i,p,s,rfl⟩ := b d
      obtain ⟨j,u,t,rfl⟩ := b e
      exact l i p j u (s.trans t.symm)
    intro x k
    obtain ⟨i,p,rfl⟩ := im_iff.mp k
    exact ⟨_,im_iff.mpr ⟨i,p,rfl⟩,im_iff.mpr ⟨i,p,rfl⟩⟩
  apply w.graph h
  rcases f.few with e|⟨b,e,p⟩
  · exact .inl e
  exact .inr ⟨b,e,p.chain r m (m.trans _ w.index e) u t⟩

theorem Frame.tuple (w : Frame M I K U) [Fintype ι] (a : ι → Z)
    (u : ∀ i, Rep M I K (a i)) :
    ∃ F, Rep M I K F ∧ ∀ i ∈ I, ∀ j ∈ I, ev F i = ev F j →
      (fun k => ev (a k) i) = (fun k => ev (a k) j) := by
  have v (s : Finset ι) : ∃ F, Rep M I K F ∧
      ∀ i ∈ I, ∀ j ∈ I, ev F i = ev F j → ∀ k ∈ s, ev (a k) i = ev (a k) j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_,w.constant w.model.empty,by simp⟩
    | @insert k s _ ih =>
      obtain ⟨F,f,h⟩ := ih
      refine ⟨_,w.paired (u k) f,?_⟩
      intro i l j b e y t
      rw [ev_graph l,ev_graph b,pair_inj] at e
      rcases Finset.mem_insert.mp t with rfl|a
      · exact e.1
      exact h i l j b e.2 y a
  obtain ⟨F,f,g⟩ := v Finset.univ
  exact ⟨_,f,fun i l j b e => funext fun k => g i l j b e k (Finset.mem_univ _)⟩

end
end VerificationMaster.SmallRange
