import Foundations.DenseTransfer

/-! Change between two countable atomless forcings in the same transitive
ZF world. Both translations are recoverable in the opposite extension. -/
namespace UniversalDet.Foundations
noncomputable section
open ZFSet Search.Code Search.Code.Collapse Forcing Limit.Packing
variable {M P Q F L G H p q : Z} {w : List Bool}

def refineBoth (Q p q : Z) := Q.sep fun r =>
  conflict Q p r ∨ conflict Q q r ∨ (below p r ∧ below q r)

theorem refine_mem (m : ModelsZF M) (hc : Q ∈ M) (hp : p ∈ Q) (hq : q ∈ Q) :
    refineBoth Q p q ∈ M := by
  have c : Expressible (fun _ (v : Option (Fin 3) → Z) =>
    conflict (v (some 0)) (v (some 1)) (v none) ∨ conflict (v (some 0)) (v (some 2)) (v none) ∨
      (below (v (some 1)) (v none) ∧ below (v (some 2)) (v none))) := by
    unfold conflict below; firstOrder
  exact c.sep m hc ![Q,p,q]
    (by intro i; fin_cases i; exact hc; exact m.trans _ hc hp; exact m.trans _ hc hq)

theorem refine_dense (Q p q : Z) : ∀ r ∈ Q, ∃ x ∈ refineBoth Q p q, r ⊆ x := by
  intro r hr
  by_cases no : Apart Q p r
  · exact ⟨r,mem_sep.mpr ⟨hr,.inl (conflict_iff.mpr no)⟩,fun _ z => z⟩
  obtain ⟨s,hs,sp,sr⟩ := not_not.mp no
  by_cases bad : Apart Q q s
  · exact ⟨s,mem_sep.mpr ⟨hs,.inr (.inl (conflict_iff.mpr bad))⟩,sr⟩
  obtain ⟨t,ht,tq,ts⟩ := not_not.mp bad
  exact ⟨t,mem_sep.mpr ⟨ht,.inr (.inr ⟨fun _ z => ts (sp z),fun _ z => tq z⟩)⟩,
    fun _ z => ts (sr z)⟩

theorem maximal (m : ModelsZF M) (hm : P ∈ M) (gen : RevGen M P G) (h : RevGen M P H)
    (sub : G ⊆ H) : G = H := by
  ext p
  refine ⟨fun k => sub k,?_⟩
  intro hp
  have pc := h.cond _ hp
  let E := P.sep (below p)
  have he : E ∈ M := by
    have c : Expressible (fun _ (v : Option (Fin 1) → Z) =>
      below (v (some 0)) (v none)) := by unfold below; firstOrder
    exact c.sep m hm (fun _ => p) (fun _ => m.trans _ hm pc)
  have hits : ∃ r ∈ G, r ∈ E := by
    apply revMeet m hm gen he sep_subset
    intro q hq
    obtain ⟨r,hr,l,k⟩ := together h hp (sub hq)
    exact ⟨r,mem_sep.mpr ⟨h.cond _ hr,fun _ z => l z⟩,k⟩
  obtain ⟨r,hr,k⟩ := hits
  exact up gen hr pc (fun _ z => (mem_sep.mp k).2 _ z)

namespace Listing
variable (a : Listing M P F) (b : Listing M Q L)
include a b

theorem generic (gen : RevGen M P G) : RevGen M Q (transport M P Q F L G) := by
  have cond := fun p (k : p ∈ transport M P Q F L G) => ((a.pushed b).mp k).1
  obtain ⟨p,hp,_⟩ := a.transport_meet b gen b.carrier (fun _ h => h)
    (fun q hq => ⟨q,hq,fun _ z => z⟩)
  refine ⟨⟨p,hp⟩,cond,?_,?_,?_⟩
  · intro x hx y hy l
    obtain ⟨_,w,h,i⟩ := (a.pushed b).mp hx
    refine (a.pushed b).mpr ⟨hy,w,h,?_⟩
    intro r hr k
    exact i _ hr (conflict_iff.mpr (((conflict_iff.mp k).symm.refine (reverse_mem.mp l).2.2).symm))
  · intro x hx y hy
    have h := refine_mem b.model b.carrier (cond _ hx) (cond _ hy)
    obtain ⟨r,hr,k⟩ := a.transport_meet b gen h sep_subset (refine_dense _ _ _)
    have no (z) (hz : z ∈ transport M P Q F L G) : ¬ conflict Q z r :=
      fun bad => a.consistent b gen hz hr (conflict_iff.mp bad)
    obtain ⟨u,v⟩ := ((mem_sep.mp k).2.resolve_left (no _ hx)).resolve_left (no _ hy)
    exact ⟨r,hr,reverse_mem.mpr ⟨cond _ hr,cond _ hx,fun _ z => u _ z⟩,
      reverse_mem.mpr ⟨cond _ hr,cond _ hy,fun _ z => v _ z⟩⟩
  intro D hd dense
  apply a.transport_meet b gen hd (fun _ k => dense.1 _ k)
  intro q hq
  obtain ⟨r,hr,l⟩ := dense.2.1 _ hq
  exact ⟨r,hr,(reverse_mem.mp l).2.2⟩

theorem carries (gen : RevGen M P G) (h : Hits G (node P F w)) :
    Hits (transport M P Q F L G) (node Q L w) := by
  have c := a.generic b gen
  apply (revBase b.model b.carrier).meet c (b.atNode w).inside
  intro p hp
  obtain ⟨pq,v,k,i⟩ := (a.pushed b).mp hp
  obtain ⟨r,u,t⟩ := a.overlap gen h k Q L
  obtain ⟨z,hz⟩ := (b.atNode r).inhabited
  obtain ⟨q,hq,l,j⟩ := imposed i (t hz)
  exact ⟨q,(b.atNode w).lower _ (u hz) _ hq j,reverse_mem.mpr ⟨hq,pq,l⟩⟩

theorem roundtrip (gen : RevGen M P G) :
    G = transport M Q P L F (transport M P Q F L G) := by
  apply maximal a.model a.carrier gen (b.generic a (a.generic b gen))
  intro p hp
  obtain ⟨w,h,i⟩ := a.locate gen hp
  exact (b.pushed a).mpr ⟨gen.cond _ hp,w,a.carries b gen h,i⟩

theorem same_world (gen : RevGen M P G) :
    extension M G = extension M (transport M P Q F L G) := by
  have d := revBase a.model a.carrier
  have e := revBase b.model b.carrier
  have k := a.generic b gen
  have h := b.transport_mem a k
  rw [← a.roundtrip b gen] at h
  have f := extension_inside (e.zf k) (e.ground k) h
  have l := extension_inside (d.zf gen) (d.ground gen) (a.transport_mem b gen)
  exact ZFSet.ext fun _ => ⟨fun z => f z,fun z => l z⟩
end Listing

theorem change_order (m : ModelsZF M) (hp : P ∈ M) (hq : Q ∈ M)
    (cp : Lists M omegaZ P) (cq : Lists M omegaZ Q)
    (ap : Atomless P) (aq : Atomless Q) (ne : Q.Nonempty)
    (gen : RevGen M P G) : ∃ H, RevGen M Q H ∧ extension M G = extension M H := by
  obtain ⟨F,hf,u,f⟩ := cp
  obtain ⟨L,hl,v,l⟩ := cq
  obtain ⟨p,k⟩ := gen.nonempty
  have a : Listing M P F := ⟨m,hp,⟨_,gen.cond _ k⟩,ap,hf,u,f⟩
  have b : Listing M Q L := ⟨m,hq,ne,aq,hl,v,l⟩
  exact ⟨_,a.generic b gen,a.same_world b gen⟩

end
end UniversalDet.Foundations
