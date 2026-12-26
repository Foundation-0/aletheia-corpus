import Conjectures.Asides.Xkcd2529Wedge
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-! # A finite counting proof of the planar bound

For each right endpoint keep the edge of minimum slope. Charge every
other incoming edge to the last vertex of a wedge and one bit telling
whether that vertex lies on the lower side. Each charge is unique.
-/

namespace MarbleWalk.Drawing
open Finset
open scoped Classical
noncomputable section

variable {S : Finset Pt} {E : Finset Edge} {e f d u : Edge} {v : Pt}

theorem Wedge.unique (h : Wedge S E e f v) (k : Wedge S E d u v)
    (H : Plane S E) (hbit : e.y v.1 = v.2 ↔ d.y v.1 = v.2) : e = d := by
  have left : e.y v.1 < f.y v.1 :=
    (order_tip (H.valid _ h.lo) (H.valid _ h.hi) h.tip h.near.1).mpr h.slope
  have right : d.y v.1 < u.y v.1 :=
    (order_tip (H.valid _ k.lo) (H.valid _ k.hi) k.tip k.near.1).mpr k.slope
  have hov : e.y v.1 < u.y v.1 ∧ d.y v.1 < f.y v.1 := by
    rcases h.near.2.1.eq_or_lt with he|he
    · have hd := hbit.mp he
      exact ⟨he.trans_lt (hd.symm.trans_lt right),hd.trans_lt (he.symm.trans_lt left)⟩
    have hd := lt_of_le_of_ne k.near.2.1 (mt hbit.mpr he.ne)
    exact ⟨he.trans_le k.near.2.2,hd.trans_le h.near.2.2⟩
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min h.near.1 k.near.1)
  obtain ⟨he,hd⟩ := lt_min_iff.mp hx'
  obtain ⟨ea,fa⟩ := h.starts H
  obtain ⟨da,ua⟩ := k.starts H
  have e₁ := stay_lt H h.lo k.hi ea ua he (by rw [k.tip];exact hd) hx hov.1
  have e₂ := stay_lt H k.lo h.hi da fa hd (by rw [h.tip];exact he) hx hov.2
  have i : e.inside x := ⟨ea.trans_lt hx,he⟩
  have j : d.inside x := ⟨da.trans_lt hx,hd⟩
  rcases lt_trichotomy (e.y x) (d.y x) with g|g|g
  · exact (h.empty H k.lo hx he j g e₂).elim
  · exact plane_eq H h.lo k.lo i j g
  · exact (k.empty H h.lo hx hd i g e₁).elim

def first (E : Finset Edge) (e : Edge) :=
  ∀ f ∈ E, f.b = e.b → e.g.1 ≤ f.g.1

theorem first_unique (H : Plane S E) (he : e ∈ E) (hd : d ∈ E)
    (h : first E e) (k : first E d) (eq : e.b = d.b) : e = d := by
  have he' := H.valid _ he
  have hd' := H.valid _ hd
  have hs := le_antisymm (h d hd eq.symm) (k e he eq)
  have hg : e.g = d.g := same_slope (x := e.b.1) (by
    change e.y e.b.1 = d.y e.b.1
    rw [he'.finish,eq,hd'.finish]) hs
  exact same_edge he' hd' hg (by rw [← eq];exact he'.lt) (by rw [eq];exact hd'.lt)

abbrev Ticket (S : Finset Pt) := ↥S ⊕ (↥S × Bool)

def label (S : Finset Pt) (E : Finset Edge) (e : Edge) : Ticket S → Prop
  | .inl p => e.b = p.val ∧ first E e
  | .inr (p,b) => (decide (e.y p.val.1 = p.val.2) = b) ∧ ∃ f, Wedge S E e f p.val

theorem ticket (H : Plane S E) (he : e ∈ E) : ∃ t, label S E e t := by
  by_cases hf : first E e
  · exact ⟨.inl ⟨e.b,(H.valid _ he).right⟩,rfl,hf⟩
  unfold first at hf
  push Not at hf
  obtain ⟨d,hd,ht,hs⟩ := hf
  let U := E.filter fun f => f.b = e.b ∧ f.g.1 < e.g.1
  have hn : U.Nonempty := ⟨d,mem_filter.mpr ⟨hd,ht,hs⟩⟩
  obtain ⟨f,hf,hm⟩ := exists_max_image U (fun t => t.g.1) hn
  obtain ⟨hf,hf',hsl⟩ := mem_filter.mp hf
  have a : Adjacent E e f :=
    ⟨he,hf,hf',hsl,fun d hd ht hi hl => hi.not_ge (hm d (mem_filter.mpr ⟨hd,ht,hl⟩))⟩
  obtain ⟨v,hv⟩ := make_wedge a H
  exact ⟨.inr (⟨v,hv.member⟩,decide (e.y v.1 = v.2)),rfl,f,hv⟩

theorem planar (H : Plane S E) : E.card ≤ 3*S.card := by
  choose t ht using fun e : ↥E => ticket H e.property
  have h : Function.Injective t := by
    intro e d h
    have he := ht e
    have hd := ht d
    rw [h] at he
    apply Subtype.ext
    cases h' : t d with
    | inl p =>
      rw [h'] at he hd
      exact first_unique H e.property d.property he.2 hd.2 (he.1.trans hd.1.symm)
    | inr w =>
      obtain ⟨p,b⟩ := w
      rw [h'] at he hd
      obtain ⟨he,f,hf⟩ := he
      obtain ⟨hd,u,hu⟩ := hd
      exact hf.unique hu H (by simpa using he.trans hd.symm)
  have hu := Fintype.card_le_of_injective t h
  simp only [Ticket,Fintype.card_coe,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool] at hu
  omega

end
end MarbleWalk.Drawing
