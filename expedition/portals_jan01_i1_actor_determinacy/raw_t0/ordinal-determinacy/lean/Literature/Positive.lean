import Literature.Onto
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Pullback


structure Source (D I U P G : Z) : Prop where
  zf : ModelsZF D
  base : IsMeasure D I U
  old : P ∈ D
  fn : IsFunc (Cantor D) I P
  gen : Generic D U P G

namespace Source
variable (h : Source D I U P G)
include h

theorem parts (a : A ∈ G) : A ∈ D ∧ A ⊆ Cantor D :=
  mem_powers.mp (mem_sep.mp (h.gen.cond A a)).1

theorem hits (a : A ∈ G) : A.Nonempty := by
  obtain ⟨_,k⟩ := h.base.nonempty (mem_sep.mp (h.gen.cond _ a)).2
  obtain ⟨_,e,_⟩ := im_iff.mp k
  exact ⟨_,e⟩

theorem up (a : A ∈ G) (b : X ∈ powers D (Cantor D)) (s : A ⊆ X) : X ∈ G := by
  have m := h.zf
  have d := h.old
  refine h.gen.upward _ a _ (mem_sep.mpr ⟨b,?_⟩) s
  have old := im_mem (f := ev P) m (mem_powers.mp b).1 (by model)
  refine h.base.upward _ (mem_sep.mp (h.gen.cond _ a)).2 _ (mem_powers.mpr ⟨old,?_⟩) ?_
  · intro i t
    obtain ⟨x,u,rfl⟩ := im_iff.mp t
    exact value h.fn ((mem_powers.mp b).2 u)
  intro i t
  obtain ⟨x,u,rfl⟩ := im_iff.mp t
  exact im_iff.mpr ⟨_,s u,rfl⟩

theorem both (a : A ∈ G) (b : X ∈ G) : ∃ x ∈ A, x ∈ X := by
  obtain ⟨Y,y,s,t⟩ := h.gen.directed _ a _ b
  obtain ⟨_,e⟩ := h.hits y
  exact ⟨_,s e,t e⟩

theorem decide (a : s ∈ CountableIn D (powers D (Cantor D))) :
    ∃ B ∈ G, (∀ y ∈ B, ∀ X ∈ s, y ∈ X) ∨ ∃ X ∈ s, ∀ y ∈ B, y ∉ X := by
  have m := h.zf
  have u := h.base
  have v := h.old
  have l := (countable_parts a).1
  let E := (pos D U P).sep fun B =>
    (∀ y ∈ B, ∀ X ∈ s, y ∈ X) ∨ ∃ X ∈ s, ∀ y ∈ B, y ∉ X
  have old : E ∈ D := Rel.sep m (pos_old m u.internal v) (by model)
  have e : Search.Code.Dense (fun x => x ∈ pos D U P) (fun a b => a ⊆ b) E := by
    refine ⟨fun _ b => (mem_sep.mp b).1,?_,?_⟩
    · intro A r
      by_cases b : ∃ X ∈ s, A \ X ∈ pos D U P
      · obtain ⟨X,y,z⟩ := b
        exact ⟨_,mem_sep.mpr ⟨z,.inr ⟨_,y,fun _ e => (mem_sdiff.mp e).2⟩⟩,
          fun _ t => (mem_sdiff.mp t).1⟩
      have d := mem_powers.mp (mem_sep.mp r).1
      have k := d.1
      have w := AE.count m u a (P := fun X i => ∀ y ∈ A, ev P y = i → y ∈ X)
        (by model) fun X t => by
          have q := m.difference k (m.trans _ l t)
          have j : A \ X ∈ powers D (Cantor D) :=
            mem_powers.mpr ⟨q,fun _ y => d.2 (mem_sdiff.mp y).1⟩
          have u' : ¬ AE U (fun i => i ∈ im (A \ X) (ev P)) := by
            intro y
            refine b ⟨_,t,mem_sep.mpr ⟨j,y.to_mem u (mem_powers.mpr
              ⟨im_mem m q (by model),?_⟩)⟩⟩
            intro i s
            obtain ⟨x,c,rfl⟩ := im_iff.mp s
            exact value h.fn ((mem_powers.mp j).2 c)
          have i := im_mem m q (f := ev P) (by model)
          refine (AE.other u' m u (by model)).mono u ?_
          intro i _ no y e r
          exact Classical.byContradiction fun z => no (im_iff.mpr ⟨_,mem_sdiff.mpr ⟨e,z⟩,r⟩)
      obtain ⟨X,c,y⟩ := w
      obtain ⟨Y,z,q,e⟩ := refine m u v r c
      exact ⟨_,mem_sep.mpr ⟨z,.inl fun _ t _ j => y _ (e _ t) _ j _ (q t) rfl⟩,q⟩
    intro Y y X x t
    refine mem_sep.mpr ⟨x,?_⟩
    rcases (mem_sep.mp y).2 with p|⟨_,r,k⟩
    · exact .inl fun _ a => p _ (t a)
    exact .inr ⟨_,r,fun _ a => k _ (t a)⟩
  obtain ⟨_,z,r⟩ := h.gen.meet _ old e
  exact ⟨_,z,(mem_sep.mp r).2⟩

theorem ultra : Ultra D (Cantor D) (powers D (Cantor D)) G := by
  have m := h.zf
  have a := cantor_mem m
  have b := m.power _ a
  refine ⟨fun _ r => mem_powers.mpr (h.parts r),?_,?_,fun _ t _ e => h.up t e,?_,?_,?_⟩
  · obtain ⟨_,t⟩ := h.gen.nonempty
    exact h.up t (mem_powers.mpr ⟨a,fun _ e => e⟩) (h.parts t).2
  · intro w
    obtain ⟨_,z⟩ := h.hits w
    exact notMem_empty _ z
  · intro X x Y y
    obtain ⟨_,t,r,s⟩ := h.gen.directed _ x _ y
    exact h.up t (mem_powers.mpr ⟨m.intersection (h.parts x).1 (h.parts y).1,
      fun _ w => (h.parts x).2 (mem_inter.mp w).1⟩) (fun _ w => mem_inter.mpr ⟨r w,s w⟩)
  · intro X x
    obtain ⟨_,d,l⟩ := h.decide (adjoin_countable m b (empty_small m) x)
    rcases l with w|⟨z,k,u⟩
    · exact .inl (h.up d x fun _ e => w _ e _ (mem_insert _ _))
    have z' : z = X := (mem_insert_iff.mp k).resolve_right (notMem_empty _)
    subst z
    exact .inr (h.up d (mem_powers.mpr ⟨m.difference a (mem_powers.mp x).1,
      fun _ e => (mem_sdiff.mp e).1⟩) fun _ e => mem_sdiff.mpr ⟨(h.parts d).2 e,u _ e⟩)
  intro x p e
  have q := fun n => mem_powers.mpr (h.parts (e n))
  obtain ⟨Y,y,r⟩ := h.decide (range_small m b p q)
  rcases r with w|⟨z,k,u⟩
  · refine h.up y (mem_powers.mpr ⟨meet_mem m a b p q,sep_subset⟩) ?_
    intro z t
    exact mem_sep.mpr ⟨(h.parts y).2 t,fun n => w _ t _ (mem_range.mpr ⟨n,rfl⟩)⟩
  obtain ⟨n,rfl⟩ := mem_range.mp k
  obtain ⟨_,d,k⟩ := h.both y (e n)
  exact (u _ d k).elim

end Source

end Pullback

end
end UniversalDet.Literature
