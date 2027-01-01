import SieveInventory
import TransportSums

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Boundary TA Search.Code Search.Code.Small Measure
variable {I J U V Q T H R L G F : Z}

variable {s : Step W I U} {t : Step W J V} {a b c d : Pt W}
def represents (s : Step W I U) (a : Pt W) (F : Z) :=
  ∃ r : Unary W, s.Represents a r ∧ F = graphOn s.support r.val

theorem intoPoint (m : ModelsZF W) (h : Sieve.rep (Sieve.inside W) s.support F) :
    ∃ a, represents s a F := by
  obtain ⟨K,p⟩ := (rep_iff m).mp h
  have hw := p.graph
  let r : Unary W := ⟨ev F,by model⟩
  obtain ⟨a,k⟩ := s.unpack m r
  exact ⟨a,r,k,function_eq p.fn⟩

theorem intoGraph (m : ModelsZF W) (s : Step W I U) (a : Pt W) :
    ∃ F, represents s a F := by
  obtain ⟨r,h⟩ := s.pack m a
  exact ⟨_,r,h,rfl⟩

theorem represents.rep (m : ModelsZF W) (h : represents s a F) :
    Sieve.rep (Sieve.inside W) s.support F := by
  obtain ⟨r,_,rfl⟩ := h
  exact graph_rep (r.graph m (s.support_old m))

theorem modulo_iff (m : ModelsZF W) (u : IsMeasure W I U) (a b : Unary W)
    (R : Z → Z → Prop) (p : Pred W (fun i => R (a i) (b i))) :
    Sieve.modulo I U (graphOn I a.val) (graphOn I b.val) R ↔
      AE U (fun i => R (a i) (b i)) := by
  apply event m u p
  intro i hi
  simp [at_iff,pair_graphOn,hi]

theorem repTransport (m : ModelsZF W) (h : represents s a F) (k : represents s c G) :
    (Sieve.equivRep s.support s.sum F G ↔ s.eq a c) ∧
    (Sieve.memberRep s.support s.sum F G ↔ s.mem a c) := by
  obtain ⟨r,ha,rfl⟩ := h
  obtain ⟨q,hc,rfl⟩ := k
  have z := s.transport m ha hc
  exact ⟨(modulo_iff m (s.sum_measure m) r q Eq (Tm.eq r.code q.code)).trans z.1.symm,
    (modulo_iff m (s.sum_measure m) r q (· ∈ ·) (Tm.mem r.code q.code)).trans z.2.symm⟩

theorem constantPoint (m : ModelsZF W) (s : Step W I U) (h : x ∈ W)
    (u : Sieve.constant (Sieve.inside W) s.support F x) : represents s (Pt.const h) F := by
  refine ⟨Unary.ground h,fun _ _ _ _ => rfl,?_⟩
  obtain ⟨L,r⟩ := (rep_iff m).mp u.1
  ext p
  constructor
  · intro hp
    obtain ⟨i,hi,y,_,rfl⟩ := mem_prod.mp (r.fn.1 hp)
    exact pair_graphOn.mpr ⟨hi,(r.fn.2 _ hi).unique hp (at_iff.mp (u.2 i hi))⟩
  · intro hp
    obtain ⟨i,hi,rfl⟩ := mem_graphOn.mp hp
    exact at_iff.mp (u.2 i hi)

theorem common (m : ModelsZF W) :
    Sieve.overConstants (Sieve.inside W) s.support s.sum t.support t.sum ↔ Nonempty (Over s t) := by
  constructor
  · rintro ⟨R,ok,fo,ba,same,gr⟩
    refine ⟨⟨fun a b => ∃ F G, represents s a F ∧ represents t b G ∧ R F G,?_,?_,?_,?_,?_⟩⟩
    · intro a
      obtain ⟨F,h⟩ := intoGraph m s a
      obtain ⟨G,u⟩ := fo F (h.rep m)
      obtain ⟨b,k⟩ := intoPoint m (s := t) (ok F G u).2
      exact ⟨b,F,G,h,k,u⟩
    · intro b
      obtain ⟨G,k⟩ := intoGraph m t b
      obtain ⟨F,u⟩ := ba G (k.rep m)
      obtain ⟨a,h⟩ := intoPoint m (s := s) (ok F G u).1
      exact ⟨a,F,G,h,k,u⟩
    · rintro a b c d ⟨F,G,r,p,l⟩ ⟨H,L,o,q,n⟩
      exact (repTransport m r o).1.symm.trans (((same _ _ _ _ l n).1).trans (repTransport m p q).1)
    · rintro a b c d ⟨F,G,r,p,l⟩ ⟨H,L,o,q,n⟩
      exact (repTransport m r o).2.symm.trans (((same _ _ _ _ l n).2).trans (repTransport m p q).2)
    · intro x hx
      obtain ⟨F,G,u,v,r⟩ := gr x hx
      exact ⟨F,G,constantPoint m s hx u,constantPoint m t hx v,r⟩
  · rintro ⟨e⟩
    refine ⟨fun F G => ∃ a b, represents s a F ∧ represents t b G ∧ e.link a b,?_,?_,?_,?_,?_⟩
    · rintro F G ⟨_,_,h,k,_⟩
      exact ⟨h.rep m,k.rep m⟩
    · intro F hf
      obtain ⟨a,h⟩ := intoPoint m (s := s) hf
      obtain ⟨b,l⟩ := e.forth a
      obtain ⟨G,k⟩ := intoGraph m t b
      exact ⟨G,a,b,h,k,l⟩
    · intro G hg
      obtain ⟨b,k⟩ := intoPoint m (s := t) hg
      obtain ⟨a,l⟩ := e.back b
      obtain ⟨F,h⟩ := intoGraph m s a
      exact ⟨F,a,b,h,k,l⟩
    · rintro F G H L ⟨a,b,r,p,l⟩ ⟨c,d,o,q,n⟩
      have x := repTransport m r o
      have y := repTransport m p q
      exact ⟨x.1.trans ((e.eq l n).trans y.1.symm),x.2.trans ((e.mem l n).trans y.2.symm)⟩
    · intro x hx
      have z (K : Z) (hk : K ∈ W) :
          Sieve.constant (Sieve.inside W) K (graphOn K (fun _ => x)) x :=
        ⟨graph_rep ((Unary.ground hx).graph m hk),fun _ h => at_iff.mpr (pair_graphOn.mpr ⟨h,rfl⟩)⟩
      have u := z _ (s.support_old m)
      have v := z _ (t.support_old m)
      exact ⟨_,_,u,v,_,_,constantPoint m s hx u,constantPoint m t hx v,e.ground hx⟩

theorem compare_iff (m : ModelsZF W) (u : IsMeasure W I U) (v : IsMeasure W J V) :
    Sieve.compare (Sieve.inside W) I J U V ↔ Boundary.Square W I J U V := by
  constructor
  · rintro ⟨X,H,Y,G,p,q,r⟩
    obtain ⟨s,rfl,rfl⟩ := sum_into m u p
    obtain ⟨t,rfl,rfl⟩ := sum_into m v q
    exact square_of_test m u v (diagram_test m ⟨s,t,(common m).mp r⟩)
  · intro k
    obtain ⟨s,t,g⟩ := k.to_internal m
    exact ⟨_,_,_,_,sum_of m s,sum_of m t,(common m).mpr g⟩

theorem ua_iff (m : ModelsZF W) : Sieve.UA (Sieve.inside W) ↔ OrdinalUA W := by
  constructor
  · intro h X hx o U V u v
    exact (compare_iff m u v).mp (h X (ord_iff.mpr ⟨hx,o⟩) _ _
      ((measure_iff m).mpr u) ((measure_iff m).mpr v))
  · intro h X o U V u v
    exact (compare_iff m ((measure_iff m).mp u) ((measure_iff m).mp v)).mpr
      (h X o.1 (ord_iff.mp o).2 U V ((measure_iff m).mp u) ((measure_iff m).mp v))

end
end SieveTransport
