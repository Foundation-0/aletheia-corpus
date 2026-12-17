import Conjectures.Asides.Xkcd2529Planar

/-! # Count crossing pairs, then delete one edge of each pair -/

namespace MarbleWalk.Drawing
open Finset
open scoped Classical
noncomputable section

def crossings (E : Finset Edge) := (E ×ˢ E).filter fun t => Cross t.1 t.2

variable {S : Finset Pt} {E : Finset Edge} {e f d u : Edge}

theorem mem_cross {t : Edge × Edge} :
    t ∈ crossings E ↔ t.1 ∈ E ∧ t.2 ∈ E ∧ Cross t.1 t.2 := by
  simp only [crossings,mem_filter,mem_product,and_assoc]

theorem Cross.disjoint (h : Cross e f) (he : Valid S e) (hf : Valid S f) :
    e.a ≠ f.a ∧ e.a ≠ f.b ∧ e.b ≠ f.a ∧ e.b ≠ f.b := by
  obtain ⟨hg,x,hx,hy,heq⟩ := h
  refine ⟨fun a => ?_,fun a => ?_,fun a => ?_,fun a => ?_⟩
  · exact hg (two_points heq (x := x) (y := e.a.1)
      (show e.y e.a.1 = f.y e.a.1 by rw [he.start,a,hf.start]) hx.1.ne')
  · exact hx.1.not_ge (by rw [a];exact hy.2.le)
  · exact hy.1.not_ge (by rw [← a];exact hx.2.le)
  · exact hg (two_points heq (x := x) (y := e.b.1)
      (show e.y e.b.1 = f.y e.b.1 by rw [he.finish,a,hf.finish]) hx.2.ne)

theorem crossing_unique (h : Cross e f) (k : Cross d u)
    (he : Valid S e) (hf : Valid S f) (hd : Valid S d) (hu : Valid S u)
    (a : e.g = d.g) (b : f.g = u.g) : e = d ∧ f = u := by
  obtain ⟨h₁,x,xe,xf,hx⟩ := h
  obtain ⟨_,y,yd,yu,hy⟩ := k
  have eq : x = y := by
    by_contra hn
    apply h₁ (two_points hx _ hn)
    rw [a,b]
    exact hy
  subst y
  exact ⟨same_edge he hd a (xe.1.trans yd.2) (yd.1.trans xe.2),
    same_edge hf hu b (xf.1.trans yu.2) (yu.1.trans xf.2)⟩

theorem crossing_bound {L : Finset Graph} (h : ∀ e ∈ E, Valid S e)
    (hl : ∀ e ∈ E, e.g ∈ L) : (crossings E).card ≤ L.card^2 := by
  rw [sq,← card_product]
  refine card_le_card_of_injOn (fun p : Edge × Edge => (p.1.g,p.2.g)) ?_ ?_
  · intro p hp
    obtain ⟨a,b,_⟩ := mem_cross.mp hp
    exact mem_product.mpr ⟨hl _ a,hl _ b⟩
  intro p hp q hq eq
  obtain ⟨a,b,c⟩ := mem_cross.mp hp
  obtain ⟨d,e,f⟩ := mem_cross.mp hq
  exact Prod.ext_iff.mpr (crossing_unique c f (h _ a) (h _ b) (h _ d) (h _ e)
    (congrArg Prod.fst eq) (congrArg Prod.snd eq))

theorem delete_bound (h : ∀ e ∈ E, Valid S e) :
    2*E.card ≤ 6*S.card + (crossings E).card := by
  let F := (crossings E).filter fun p => p.1.g.1 < p.2.g.1
  let G := (crossings E).filter fun p => ¬p.1.g.1 < p.2.g.1
  have le : F.card ≤ G.card := by
    refine card_le_card_of_injOn Prod.swap ?_ (fun _ _ _ _ eq => Prod.swap_injective eq)
    intro p hp
    obtain ⟨hp,lt⟩ := mem_filter.mp hp
    obtain ⟨a,b,c⟩ := mem_cross.mp hp
    exact mem_filter.mpr ⟨mem_cross.mpr ⟨b,a,c.symm⟩,not_lt.mpr lt.le⟩
  have sum : F.card + G.card = (crossings E).card :=
    card_filter_add_card_filter_not ..
  let D := F.image Prod.fst
  have ok : Plane S (E \ D) := by
    refine ⟨fun e he => h _ (mem_sdiff.mp he).1,?_⟩
    intro e he f hf g
    obtain ⟨he,he'⟩ := mem_sdiff.mp he
    obtain ⟨hf,hf'⟩ := mem_sdiff.mp hf
    rcases lt_or_gt_of_ne g.slope with lt|gt
    · exact he' (mem_image.mpr ⟨(e,f),mem_filter.mpr ⟨mem_cross.mpr ⟨he,hf,g⟩,lt⟩,rfl⟩)
    exact hf' (mem_image.mpr ⟨(f,e),mem_filter.mpr ⟨mem_cross.mpr ⟨hf,he,g.symm⟩,gt⟩,rfl⟩)
  have p := planar ok
  have hd : D.card ≤ F.card := card_image_le
  have a : E.card ≤ (E \ D).card + D.card := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro e he
    by_cases he' : e ∈ D
    · exact mem_union_right _ he'
    exact mem_union_left _ (mem_sdiff.mpr ⟨he,he'⟩)
  omega

end
end MarbleWalk.Drawing
