import Literature.Pullback
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Pullback


theorem bounded (m : ModelsZF D) (a : Unary D) :
    ∃ J ∈ D, J.IsOrdinal ∧ ∃ f, Fn D f ∧ (∀ x ∈ Cantor D, f x ∈ J) ∧
      ∀ x, (a x).IsOrdinal → f x = a x := by
  let f := fun x => if (a x).IsOrdinal then a x else ∅
  have e := m.empty
  have t := a.code
  have g : Fn D f := by unfold f; uniform
  have o (x : Z) : (f x).IsOrdinal := by
    unfold f
    split
    · assumption
    exact isOrdinal_empty
  let l := fun x => insert (f x) (f x)
  have r : Fn D l := by unfold l; uniform
  have old := im_mem m (cantor_mem m) r
  refine ⟨_,m.union _ old,union_ord ?_,f,g,?_,fun x y => by simp only [f,y,ite_true]⟩
  · intro x hx
    obtain ⟨u,_,rfl⟩ := im_iff.mp hx
    exact isOrdinal_succ (o u)
  exact fun _ b => mem_sUnion.mpr ⟨_,im_iff.mpr ⟨_,b,rfl⟩,mem_insert _ _⟩

theorem lift (m : ModelsZF D) (u : IsMeasure D I U) (p : P ∈ D)
    (f : IsFunc (Cantor D) I P) (g : Generic D U P G)
    (hj : J ∈ D) (o : J.IsOrdinal) {r : Z → Z} (v : Fn D r)
    (w : ∀ x ∈ Cantor D, r x ∈ J) :
    ∃ H ∈ D, IsFunc I J H ∧ AE G fun x => r x = ev H (ev P x) := by
  have hi := dom u
  let E := (pos D U P).sep fun A =>
    ∃ H ∈ D, IsFunc I J H ∧ ∀ x ∈ A, r x = ev H (ev P x)
  have e : E ∈ D := by
    apply Rel.sep m (pos_old m u.internal p)
    uniform
  have d : Search.Code.Dense (fun x => x ∈ pos D U P) (fun a b => a ⊆ b) E := by
    refine ⟨fun _ a => (mem_sep.mp a).1,?_,?_⟩
    · intro A a
      obtain ⟨b,c⟩ := mem_sep.mp a
      obtain ⟨_,z⟩ := u.nonempty c
      obtain ⟨y,t,_⟩ := im_iff.mp z
      obtain ⟨old,sub⟩ := mem_powers.mp b
      obtain ⟨H,k,h,Y,q,l,m',s⟩ := Sparse.extract m hi p f hj o b ⟨y,t⟩
        (graph_mem m old v) (graph_fn fun _ b => w _ (sub b))
      refine ⟨Y,mem_sep.mpr ⟨mem_sep.mpr ⟨q,m' ▸ c⟩,H,k,h,?_⟩,l⟩
      intro x hx
      rw [← s x hx,ev_graph (l hx)]
    intro Y q Z' k l
    obtain ⟨H,b,h,t⟩ := (mem_sep.mp q).2
    exact mem_sep.mpr ⟨k,H,b,h,fun _ a => t _ (l a)⟩
  obtain ⟨A,a,k⟩ := g.meet E e d
  obtain ⟨H,b,h,t⟩ := (mem_sep.mp k).2
  exact ⟨H,b,h,A,a,t⟩

theorem ordinal_factor (m : ModelsZF D) (u : IsMeasure D I U) (p : P ∈ D)
    (f : IsFunc (Cantor D) I P) (g : Generic D U P G) :
    ∃ hp : Fn D (ev P),
      (∀ x y : Unary D, (Same U x y ↔ Same G (pre x hp) (pre y hp)) ∧
        (Boundary.Belongs U x y ↔ Boundary.Belongs G (pre x hp) (pre y hp))) ∧
      (∀ x (hx : x ∈ D), Same G (pre (Unary.ground hx) hp) (Unary.ground hx)) ∧
      ∀ a : Unary D, (AE G fun x => (a x).IsOrdinal) →
        ∃ b : Unary D, (∀ i ∈ I, (b i).IsOrdinal) ∧ Same G a (pre b hp) := by
  obtain ⟨hp,b,c⟩ := commute m u p g
  refine ⟨hp,b,c,?_⟩
  intro a h
  obtain ⟨J,hj,o,r,v,w,q⟩ := bounded m a
  obtain ⟨H,l,k,t⟩ := lift m u p f g hj o v w
  refine ⟨⟨ev H,by model⟩,fun _ e => o.mem (value k e),?_⟩
  obtain ⟨X,y,z⟩ := h
  obtain ⟨Y,u,b⟩ := t
  obtain ⟨_,t,x,d⟩ := g.directed _ y _ u
  exact ⟨_,t,fun _ e => (q _ (z _ (x e))).symm.trans (b _ (d e))⟩

end Pullback

end
end UniversalDet.Literature
