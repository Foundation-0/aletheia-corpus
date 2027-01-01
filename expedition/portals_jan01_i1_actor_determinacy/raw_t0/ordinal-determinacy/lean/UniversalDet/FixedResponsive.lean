import UniversalDet.FixedControl

/-!
# Closing a trace at a higher tower

On the seed, all required witnesses can be taken to be images of old
choices for individual requests. In particular the pair that records
a positive decision belongs to the trace.
-/
namespace UniversalDet.Fixed
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration
variable {M D P R q t U V A B C E F L w z a X Y : Z}

def Responsive (P R q U V w E z : Z) :=
  Suitable U V w z ∧ q ∈ z ∧
    ∀ a ∈ z, a ∈ V → ∀ t ∈ z, t ∈ P → relates R t q →
      ∃ r ∈ z, r ∈ P ∧ relates R r t ∧ ∃ b ∈ z, b ∈ V ∧ Included a b ∧
        pair r b ∈ E ∧ pair r b ∈ z

theorem Responsive.requests (h : Responsive P R q U V w E z) :
    Local P R q V z (E ∩ z) := by
  intro a za ha t zt ht tq
  obtain ⟨r,zr,hr,rt,b,zb,hb,l,e⟩ := h.2.2 _ za ha _ zt ht tq
  exact ⟨_,zr,hr,rt,_,zb,hb,l,mem_inter.mpr e⟩

theorem responsive_code {α : Type} (p r q u v w e z : α) :
    Expressible (fun _ (s : α → Z) =>
      Responsive (s p) (s r) (s q) (s u) (s v) (s w) (s e) (s z)) := by
  unfold Responsive Suitable Included relates
  firstOrder

theorem incl_up (m : ModelsZF M) (j : Image M) {b : Z}
    (ha : a ∈ M) (hb : b ∈ M) (inc : Included a b) :
    Included (j.map a) (j.map b) := by
  have code : Expressible (fun _ (v : Fin 2 → Z) => Included (v 0) (v 1)) := by
    unfold Included
    firstOrder
  exact (code.transfer j.elem m.trans j.trans ![a,b]
    (by intro i; fin_cases i; exact ha; exact hb)).mp inc

structure Wide (P U V X : Z) : Prop where
  pos : P ⊆ X
  alphabet : U ⊆ X
  sets : V ⊆ X
  pairs : prod P V ⊆ X

theorem responsive_seed (m : ModelsZF M) (j : Image M) (b : Base M P R)
    (hq : q ∈ P) (hu : U ∈ M) (hv : V ∈ M) (hx : X ∈ M) (he : E ∈ M)
    (h : Wide P U V X) (v : V = CountableIn M U)
    (dense : ∀ a ∈ V, ∀ s ∈ P, relates R s q →
      ∃ r ∈ P, relates R r s ∧ ∃ d ∈ V, Included a d ∧ pair r d ∈ E) :
    Responsive (j.map P) (j.map R) (j.map q) (j.map U) (j.map V) (j.map ∅)
      (j.map E) (imageSupport j.map X) := by
  let I := imageSupport j.map X
  have pt {x : Z} (k : x ∈ X) : j.map x ∈ I := mem_range.mpr ⟨⟨x,k⟩,rfl⟩
  have point (x : Letter X) := m.trans _ hx x.property
  have em : (∅ : Z) ∈ V := v.symm ▸ empty_count m
  refine ⟨⟨pt (h.sets em),?_,?_⟩,pt (h.pos hq),?_⟩
  · rintro _ k l
    obtain ⟨x,rfl⟩ := mem_range.mp k
    have hv' := (j.elem.mem (point x) hv).mpr l
    have cx : x.val ∈ CountableIn M U := v ▸ hv'
    rw [countable_image m j cx]
    intro y hy
    obtain ⟨a,rfl⟩ := mem_range.mp hy
    exact pt (h.alphabet ((countable_parts cx).2 a.property))
  · intro a za va y zy uy
    obtain ⟨x,rfl⟩ := mem_range.mp za
    obtain ⟨t,rfl⟩ := mem_range.mp zy
    have cx : x.val ∈ CountableIn M U := v ▸ (j.elem.mem (point x) hv).mpr va
    have ht := (j.elem.mem (point t) hu).mpr uy
    have ad : insert t.val x.val ∈ V := v.symm ▸ adjoin_countable m hu cx ht
    have member := m.trans _ hv ad
    exact ⟨_,pt (h.sets ad),(j.elem.mem member hv).mp ad,
      (j.elem.mem (point t) member).mp (mem_insert _ _),
      incl_up m j (point x) member (fun _ k => mem_insert_of_mem _ k)⟩
  intro a za va s zs ps sq
  obtain ⟨x,rfl⟩ := mem_range.mp za
  obtain ⟨t,rfl⟩ := mem_range.mp zs
  have av := (j.elem.mem (point x) hv).mpr va
  have tp := (j.elem.mem (point t) b.order.conditions).mpr ps
  have tq : relates R t.val q := by
    have ent := m.ordered (point t) (b.point hq)
    apply (j.elem.mem ent b.order.order).mpr
    rw [j.elem.ordered m.trans j.trans (point t) (b.point hq) ent]
    exact sq
  obtain ⟨r,pr,rt,d,vd,l,e⟩ := dense _ av _ tp tq
  have md := m.trans _ hv vd
  refine ⟨_,pt (h.pos pr),(j.elem.mem (b.point pr) b.order.conditions).mp pr,
    j.elem.entry m.trans j.trans b.order.order rt,_,pt (h.sets vd),
    (j.elem.mem md hv).mp vd,incl_up m j (point x) md l,
    j.elem.entry m.trans j.trans he e,?_⟩
  rw [← j.elem.ordered m.trans j.trans (b.point pr) md (m.ordered (b.point pr) md)]
  exact pt (h.pairs (pair_mem_prod.mpr ⟨pr,vd⟩))

end
end UniversalDet.Fixed
