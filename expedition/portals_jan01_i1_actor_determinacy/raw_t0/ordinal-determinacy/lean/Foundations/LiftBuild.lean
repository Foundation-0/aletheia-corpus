import Foundations.LiftFounded

/-! The collapse, the evaluation graph on the representatives and
the induced elementary embedding all belong to the enclosing model. -/
namespace UniversalDet.Foundations.Lift
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}

structure Built (M Q I R J : Z) (j : Z → Z) (D : Z) (l : Z → Z) : Prop where
  values : Values Q I R J j D (fun f => l f.code)
  model : ModelsZFC M
  src : Q ∈ M
  support : J ∈ M
  target : D ∈ M
  graph : graphOn (terms Q I J) l ∈ M

theorem build (m : ModelsZFC M) (d : Scale Q I R J j)
    (i : Q ∈ M) (h : J ∈ M) (g : graphOn (ambient Q I) j ∈ M)
    (q : Lift.Closed M Q) (s : Lift.Closed M J) : ∃ D l, Built M Q I R J j D l := by
  obtain ⟨D,l,c⟩ := Lift.collapse m (terms_mem m.1 i d.lo h) (rel_mem m.1 i d.lo h g)
    (d.founded m.1 g q s)
  refine ⟨_,_,⟨d,?_,?_⟩,m,i,h,c.target,c.graph⟩
  · intro x
    rw [c.range]
    constructor
    · rintro ⟨_,a,rfl⟩
      obtain ⟨f,rfl⟩ := point_of a
      exact ⟨_,rfl⟩
    exact fun ⟨f,r⟩ => ⟨_,f.mem,r⟩
  intro f x
  rw [c.members _ f.mem]
  constructor
  · rintro ⟨_,a,t,rfl⟩
    obtain ⟨k,rfl⟩ := point_of a
    exact ⟨k,(d.rel_iff m.1 g k f).mp t,rfl⟩
  exact fun ⟨k,t,e⟩ => ⟨_,k.mem,(d.rel_iff m.1 g k f).mpr t,e⟩

def constGraph : Forcing.Binary (Fin 4) := fun W v x y =>
  ∃ f ∈ v 0, (∀ a ∈ v 1, pair a x ∈ f) ∧ (∀ z ∈ f, ∃ a ∈ v 1, z = pair a x) ∧
    ∃ p ∈ W, p = pair f (v 2) ∧ pair p y ∈ v 3

theorem const_code : Forcing.Definable constGraph := by
  intro β i x y
  unfold constGraph
  firstOrder

namespace Built
variable {l : Z → Z} (bld : Built M Q I R J j D l)
include bld

theorem shift_mem : graphOn Q bld.values.shift ∈ M := by
  have m := bld.model.1
  let G := graphOn (terms Q I J) l
  let v := ![Q,I,omegaZ,G]
  have a := m.trans _ bld.src bld.values.lo
  have e : graphOn Q bld.values.shift = Tower.relation constGraph M v Q D := by
    ext p
    constructor
    · intro r
      obtain ⟨x,h,rfl⟩ := mem_graphOn.mp r
      let f := Term.const bld.values.source.1 bld.values.lo h
      let t := on f bld.values.cod.1
      have k : t.code ∈ M := m.trans _ (terms_mem m bld.src bld.values.lo bld.support) t.mem
      refine relation_iff.mpr ⟨h,bld.values.elementary.maps h,_,f.member,
        fun _ i => pair_mem_prod.mpr ⟨i,mem_singleton.mpr rfl⟩,?_,
        _,k,rfl,pair_graphOn.mpr ⟨t.mem,bld.values.shift_eq h⟩⟩
      intro z u
      obtain ⟨_,i,_,s,rfl⟩ := mem_prod.mp u
      obtain rfl := mem_singleton.mp s
      exact ⟨_,i,rfl⟩
    intro r
    obtain ⟨x,h,y,_,rfl,f,_,s,t,_,_,rfl,z⟩ := (mem_sep.mp r).2
    have k : f = (Term.const bld.values.source.1 bld.values.lo h).graph := by
      ext w
      constructor
      · intro u
        obtain ⟨_,i,rfl⟩ := t _ u
        exact pair_mem_prod.mpr ⟨i,mem_singleton.mpr rfl⟩
      intro u
      obtain ⟨_,i,_,a,rfl⟩ := mem_prod.mp u
      obtain rfl := mem_singleton.mp a
      exact s _ i
    subst f
    exact pair_graphOn.mpr ⟨h,(pair_graphOn.mp z).2.trans (bld.values.shift_eq h).symm⟩
  rw [e]
  exact relation_mem m const_code (by
    intro n; fin_cases n; exact bld.src; exact a; exact m.omega_mem; exact bld.graph) bld.src bld.target

end Built
end
end UniversalDet.Foundations.Lift
