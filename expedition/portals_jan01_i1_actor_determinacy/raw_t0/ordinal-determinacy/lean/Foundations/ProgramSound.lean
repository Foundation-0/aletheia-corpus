import Foundations.ProgramCollapse

/-! An accepted shift graph is the elementary map taking each
source element to the value of its constant term. -/
namespace UniversalDet.Foundations.Program
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}
variable {α' β' : Type}
open Lift
variable {l : Z → Z}

theorem const_iff (d : Built P Q I R J j D l) (h : x ∈ Q) :
    constGraph P ![Q,I,omegaZ,graphOn (terms Q I J) l] x y ↔ d.values.shift x = y := by
  let b := d.values
  let g := Term.const b.source.1 b.lo h
  let p := Lift.on g b.cod.1
  have z : d.values.shift x = l p.code := b.shift_eq h
  constructor
  · rintro ⟨f,_,s,t,_,_,rfl,a⟩
    have e : f = g.graph := by
      ext w
      constructor
      · intro i
        obtain ⟨_,v,rfl⟩ := t _ i
        exact pair_mem_prod.mpr ⟨v,mem_singleton.mpr rfl⟩
      intro i
      obtain ⟨_,v,_,u,rfl⟩ := mem_prod.mp i
      obtain rfl := mem_singleton.mp u
      exact s _ v
    subst f
    exact z.trans (pair_graphOn.mp a).2.symm
  intro e
  have k := d.model.1.trans _ (terms_mem d.model.1 d.src b.lo d.support) p.mem
  refine ⟨_,g.member,fun _ i => pair_mem_prod.mpr ⟨i,mem_singleton.mpr rfl⟩,?_,
    _,k,rfl,pair_graphOn.mpr ⟨p.mem,e.symm.trans z⟩⟩
  intro w i
  obtain ⟨_,v,_,u,rfl⟩ := mem_prod.mp i
  obtain rfl := mem_singleton.mp u
  exact ⟨_,v,rfl⟩

theorem check_of (d : Built P Q I R J j D l) (g : graphOn (ambient Q I) j ∈ P) :
    Check P omegaZ Q I J (graphOn (ambient Q I) j) D (graphOn Q d.values.shift) := by
  have t := terms_mem d.model.1 d.src d.values.lo d.support
  exact ⟨_,t,_,d.graph,(terms_iff d.model.1 d.src d.values.lo d.support t).mpr rfl,
    collapse_of d g,(Copy.encode d.values.elementary).1,
    fun _ h _ _ a => pair_graphOn.mpr ⟨h,((const_iff d h).mp a).symm⟩⟩

theorem sound (m : ModelsZFC P) (d : Scale Q I R J j)
    (q : Q ∈ P) (z : J ∈ P) (a : D ∈ P) (g : graphOn (ambient Q I) j ∈ P)
    (h : Check P omegaZ Q I J (graphOn (ambient Q I) j) D S) :
    ∃ l, ∃ b : Built P Q I R J j D l, S = graphOn Q b.values.shift := by
  obtain ⟨_,t,_,b,u,v,r,w⟩ := h
  obtain rfl := (terms_iff m.1 q d.lo z t).mp u
  obtain ⟨_,rfl,f⟩ := decode_collapse m d q z a g b v
  have k (x) (i : x ∈ Q) := w _ i _ (f.values.elementary.maps i) ((const_iff f i).mpr rfl)
  refine ⟨_,f,?_⟩
  ext y
  constructor
  · intro i
    obtain ⟨_,l,_,_,rfl⟩ := mem_prod.mp (r.1 i)
    exact pair_graphOn.mpr ⟨l,isFunc_unique r i (k _ l)⟩
  intro i
  obtain ⟨_,l,rfl⟩ := mem_graphOn.mp i
  exact k _ l

end
end UniversalDet.Foundations.Program
