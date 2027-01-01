import Foundations.Quotient

/-! Products presented by union on disjoint supports, ordered by reverse
inclusion. The proof uses the actual generic filters on both sides. -/
namespace UniversalDet.Foundations
noncomputable section
open ZFSet Search.Code Search.Code.Collapse Forcing Iteration
variable {Q A B M G g h D p q r : Z}

abbrev RevGen (M Q G : Z) := Generic M Q (reverse Q) G

theorem revBase (m : ModelsZF M) (hq : Q ∈ M) : Base M Q (reverse Q) :=
  ⟨m,reverse_order m hq⟩

theorem up (gen : RevGen M Q G) (hp : p ∈ G) (hq : q ∈ Q) (l : q ⊆ p) : q ∈ G :=
  gen.upward _ hp _ hq (reverse_mem.mpr ⟨gen.cond _ hp,hq,l⟩)

theorem together (gen : RevGen M Q G) (hp : p ∈ G) (hq : q ∈ G) :
    ∃ r ∈ G, p ⊆ r ∧ q ⊆ r := by
  obtain ⟨r,hr,l,k⟩ := gen.directed _ hp _ hq
  exact ⟨r,hr,(reverse_mem.mp l).2.2,(reverse_mem.mp k).2.2⟩

theorem revMeet (m : ModelsZF M) (hq : Q ∈ M) (gen : RevGen M Q G) (hd : D ∈ M)
    (sub : D ⊆ Q) (dense : ∀ p ∈ G, ∃ q ∈ D, p ⊆ q) : ∃ q ∈ G, q ∈ D := by
  apply (revBase m hq).meet gen hd
  intro p hp
  obtain ⟨q,hq',l⟩ := dense p hp
  exact ⟨q,hq',reverse_mem.mpr ⟨sub hq',gen.cond _ hp,l⟩⟩

structure Split (Q A B : Z) : Prop where
  left : A ⊆ Q
  right : B ⊆ Q
  separate : ∀ p ∈ A, ∀ q ∈ B, ∀ z ∈ p, z ∉ q
  join : ∀ p ∈ A, ∀ q ∈ B, p ∪ q ∈ Q
  parts : ∀ r ∈ Q, ∃ p ∈ A, ∃ q ∈ B, r = p ∪ q

theorem union_swap (p q : Z) : p ∪ q = q ∪ p :=
  ZFSet.ext fun _ => mem_union.trans (or_comm.trans mem_union.symm)

namespace Split
variable (s : Split Q A B)
include s

theorem swap : Split Q B A := by
  refine ⟨s.right,s.left,fun _ h _ k _ z u => s.separate _ k _ h _ u z,?_,?_⟩
  · intro p hp q hq
    rw [union_swap]
    exact s.join _ hq _ hp
  intro r hr
  obtain ⟨p,hp,q,hq,rfl⟩ := s.parts _ hr
  exact ⟨_,hq,_,hp,union_swap _ _⟩

theorem project (_hp : p ∈ A) (hq : q ∈ B) (hr : r ∈ A) (le : r ⊆ p ∪ q) :
    r ⊆ p := fun _ k => (mem_union.mp (le k)).resolve_right (s.separate _ hr _ hq _ k)

theorem projection : Projection Q (reverse Q) A (reverse A) := by
  refine ⟨s.left,fun _ a _ b h => reverse_mem.mpr ⟨s.left a,s.left b,(reverse_mem.mp h).2.2⟩,?_⟩
  intro z hz
  obtain ⟨p,hp,q,hq,rfl⟩ := s.parts _ hz
  refine ⟨p,hp,reverse_mem.mpr ⟨hz,s.left hp,fun _ k => mem_union.mpr (.inl k)⟩,
    fun _ hr h => reverse_mem.mpr ⟨hp,hr,s.project hp hq hr (reverse_mem.mp h).2.2⟩,?_⟩
  intro r hr le
  have both := s.join _ hr _ hq
  exact ⟨_,both,reverse_mem.mpr ⟨both,hz,fun _ k => mem_union.mpr
    ((mem_union.mp k).imp_left (fun t => (reverse_mem.mp le).2.2 t))⟩,
    reverse_mem.mpr ⟨both,s.left hr,fun _ k => mem_union.mpr (.inl k)⟩⟩

theorem first (m : ModelsZF M) (hm : Q ∈ M) (gen : RevGen M Q G) : RevGen M A (G ∩ A) :=
  s.projection.generic m.trans m.sep (reverse_order m hm) (fun _ k => k) gen

theorem decompose (gen : RevGen M Q G) (hr : r ∈ G) :
    ∃ p ∈ G ∩ A, ∃ q ∈ G ∩ B, r = p ∪ q := by
  obtain ⟨p,hp,q,hq,rfl⟩ := s.parts _ (gen.cond _ hr)
  exact ⟨p,mem_inter.mpr ⟨up gen hr (s.left hp) (fun _ k => mem_union.mpr (.inl k)),hp⟩,
    q,mem_inter.mpr ⟨up gen hr (s.right hq) (fun _ k => mem_union.mpr (.inr k)),hq⟩,rfl⟩

/-- A dense set named over the first factor is met by the second. -/
theorem second (m : ModelsZF M) (hm : Q ∈ M) (ha : A ∈ M) (hb : B ∈ M)
    (gen : RevGen M Q G) : RevGen (extension M (G ∩ A)) B (G ∩ B) := by
  have pre := s.first m hm gen
  have h := s.swap.first m hm gen
  refine ⟨h.nonempty,h.cond,h.upward,h.directed,?_⟩
  intro D hd dense
  obtain ⟨T,ht,read,_⟩ := positive_table (revBase m ha) pre hd hb
  let E := Q.sep fun r => ∃ p ∈ A, ∃ q ∈ B,
    (∀ z ∈ p, z ∈ r) ∧ (∀ z ∈ q, z ∈ r) ∧ pair q p ∈ T
  have he : E ∈ M := by
    have c : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      ∃ p ∈ v (some 0), ∃ q ∈ v (some 1), (∀ z ∈ p, z ∈ v none) ∧
        (∀ z ∈ q, z ∈ v none) ∧ pair q p ∈ v (some 2)) := by firstOrder
    exact c.sep m hm ![A,B,T] (by intro i; fin_cases i; exact ha; exact hb; exact ht)
  have hits : ∃ r ∈ G, r ∈ E := by
    apply revMeet m hm gen he sep_subset
    intro r hr
    obtain ⟨p,hp,q,hq,rfl⟩ := s.decompose gen hr
    obtain ⟨v,hv,l⟩ := dense.2.1 _ (h.cond _ hq)
    have vb := dense.1 _ hv
    obtain ⟨u,hu,k⟩ := (read _ vb).mp hv
    obtain ⟨w,hw,wp,wu⟩ := together pre hp hu
    have wa := pre.cond _ hw
    refine ⟨w ∪ v,mem_sep.mpr ⟨s.join _ wa _ vb,u,pre.cond _ hu,v,vb,
      fun _ t => mem_union.mpr (.inl (wu t)),fun _ t => mem_union.mpr (.inr t),k⟩,?_⟩
    intro z hz
    exact mem_union.mpr ((mem_union.mp hz).imp (fun t => wp t) (fun t => (reverse_mem.mp l).2.2 t))
  obtain ⟨r,hr,e⟩ := hits
  obtain ⟨p,hp,q,hq,x,y,k⟩ := (mem_sep.mp e).2
  exact ⟨q,mem_inter.mpr ⟨up gen hr (s.right hq) (fun _ z => y _ z),hq⟩,
    (read _ hq).mpr ⟨p,mem_inter.mpr ⟨up gen hr (s.left hp) (fun _ z => x _ z),hp⟩,k⟩⟩

end Split
end
end UniversalDet.Foundations
