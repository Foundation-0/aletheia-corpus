import Foundations.ProgramWitness

/-! The hypotheses at a shift request. The host supplies the
elementary action at a lower level K. The shift itself is computed
over P and remains closed under sequences from M. -/
namespace UniversalDet.Foundations.Program
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}
variable {α' β' : Type}

structure World (M P Q : Z) : Prop where
  mem : Q ∈ P
  model : ModelsZFC Q
  closed : Lift.Closed M Q

structure Demand (M P Q R K I A J B : Z) : Prop where
  base : Base M P
  src : World M P Q
  host : World M P R
  hi : K ∈ R
  deep : Band.Deep R K
  lo : I ∈ Q
  target : J ∈ K
  left : A ∈ K
  right : B ∈ K
  dom : Level omegaZ I
  cod : Lift.Rich R J
  same : ambient Q I = ambient R I
  action : Stretch.Maps K omegaZ I A J B

namespace Demand
variable (d : Demand M P Q R K I A J B)
include d

theorem member : K ∈ P := d.base.inner.1.trans _ d.host.mem d.hi
theorem small : I ∈ K := d.deep.model.1.trans _ d.target d.action.1

theorem prepare (w : Witness K omegaZ I A J B G) :
    ∃ j, G = graphOn (ambient Q I) j ∧ Lift.Scale Q I R J j ∧ j A = B := by
  obtain ⟨j,e,h,r,t,l⟩ := w.read d.deep.model.1 d.small d.left d.target d.right
    d.dom.trans d.cod.level.trans
  have m := d.host.model.1
  rw [d.deep.power m d.hi d.small,← d.same] at e h
  rw [d.deep.power m d.hi d.target] at h
  exact ⟨_,e,⟨d.src.model,m,d.lo,m.trans _ d.hi d.target,d.dom,d.cod.level,h,t,r⟩,l⟩

theorem source_closed : Lift.Closed P Q :=
  fun _ h => d.src.closed _ (d.base.outer.1.trans _ d.base.domain h)

theorem target_closed : Lift.Closed M J :=
  d.cod.compose (d.host.model.1.trans _ d.hi d.target) d.host.model.1 d.host.closed

theorem compute (g : G ∈ K) (w : Witness K omegaZ I A J B G) :
    ∃ D ∈ P, ∃ S ∈ P, Check P omegaZ Q I J G D S := by
  obtain ⟨_,rfl,s,_⟩ := d.prepare w
  have t := d.base.inner.1.trans _ d.member
  obtain ⟨_,_,a⟩ := Lift.build d.base.inner s d.src.mem (t d.target) (t g)
    d.source_closed (fun _ h => d.target_closed _ (d.base.outer.1.trans _ d.base.domain h))
  exact ⟨_,a.target,_,a.shift_mem,check_of a (t g)⟩

theorem valid (g : G ∈ K) (w : Witness K omegaZ I A J B G)
    (x : D ∈ P) (p : Check P omegaZ Q I J G D S) :
    World M P D ∧ ∃ k, S = graphOn Q k ∧ Band.Move M Q R D I J k ∧ k A = B := by
  obtain ⟨_,rfl,s,u⟩ := d.prepare w
  have t := d.base.inner.1.trans _ d.member
  obtain ⟨_,v,rfl⟩ := sound d.base.inner s d.src.mem (t d.target) x (t g) p
  have m := d.base.outer.1
  have a : A ∈ ambient Q I := by
    rw [d.same]
    exact small_mem (d.host.model.1.trans _ d.hi d.left) (fun _ b => d.action.2.1 _ b)
  have y := v.closed d.source_closed (fun _ h => d.target_closed _ (m.trans _ d.base.domain h))
  have c : Lift.Closed M D := fun _ h i =>
    y _ (d.base.closed _ h (fun n => d.base.inner.1.trans _ x (i n))) i
  let e := v.values
  refine ⟨⟨x,e.model,c⟩,_,rfl,⟨⟨m.trans _ d.base.domain x,e.model,c,e.elementary,
    m.trans _ d.base.domain v.shift_mem,fun _ i => e.fixed_low i,e.support,e.trace_power⟩,?_⟩,
    (e.agree a).trans u⟩
  exact ⟨d.src.model,d.host.model,e.model,d.lo,d.action.1,s.hi,d.dom,d.cod,d.same,
    e.elementary,Copy.congr s.elem (fun _ i => (e.agree i).symm),
    (Copy.graph_eq (fun _ i => e.agree i)).symm ▸ d.host.model.1.trans _ d.hi g,
    fun _ i => e.fixed_low i,e.support,Band.generated e⟩

end Demand
end
end UniversalDet.Foundations.Program
