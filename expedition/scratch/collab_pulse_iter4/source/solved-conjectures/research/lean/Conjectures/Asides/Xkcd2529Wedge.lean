import Conjectures.Asides.Xkcd2529Drawing
import Mathlib.Data.Finset.Max

/-! # The sector between neighboring incoming edges

Charge the pair to the last vertex in its closed sector before the
common endpoint. No edge can run strictly between the two sides after
that vertex in a drawing without crossings.
-/

namespace MarbleWalk.Drawing
open Finset
open scoped Classical
noncomputable section

structure Adjacent (E : Finset Edge) (e f : Edge) : Prop where
  lo : e ∈ E
  hi : f ∈ E
  tip : f.b = e.b
  slope : f.g.1 < e.g.1
  none : ∀ d ∈ E, d.b = e.b → f.g.1 < d.g.1 → d.g.1 < e.g.1 → False

def between (e f : Edge) (p : Pt) :=
  p.1 < e.b.1 ∧ e.y p.1 ≤ p.2 ∧ p.2 ≤ f.y p.1

structure Wedge (S : Finset Pt) (E : Finset Edge) (e f : Edge) (v : Pt)
    : Prop extends Adjacent E e f where
  member : v ∈ S
  near : between e f v
  last : ∀ p ∈ S, between e f p → p.1 ≤ v.1

variable {S : Finset Pt} {E : Finset Edge} {e f d : Edge} {v : Pt} {x : ℝ}

theorem order_tip (he : Valid S e) (hf : Valid S f) (ht : f.b = e.b) (hx : x < e.b.1) :
    e.y x < f.y x ↔ f.g.1 < e.g.1 := by
  have h : e.y e.b.1 = f.y e.b.1 := by rw [he.finish,← ht,hf.finish]
  have := sub_pos.mpr hx
  unfold Edge.y val at *
  rw [← sub_pos]
  have eq : f.g.1*x + f.g.2 - (e.g.1*x+e.g.2) =
      (e.g.1-f.g.1)*(e.b.1-x) := by linarith
  rw [eq,mul_pos_iff_of_pos_right this,sub_pos]

theorem make_wedge (h : Adjacent E e f) (H : Plane S E) : ∃ v, Wedge S E e f v := by
  have he := H.valid _ h.lo
  have hn : (S.filter (between e f)).Nonempty :=
    ⟨e.a,mem_filter.mpr ⟨he.left,he.lt,he.start.le,
      he.start.symm.le.trans ((order_tip he (H.valid _ h.hi) h.tip he.lt).mpr h.slope).le⟩⟩
  obtain ⟨v,hv,hm⟩ := exists_max_image _ Prod.fst hn
  exact ⟨v,h,(mem_filter.mp hv).1,(mem_filter.mp hv).2,
    fun p hp hp' => hm p (mem_filter.mpr ⟨hp,hp'⟩)⟩

theorem Wedge.starts (h : Wedge S E e f v) (H : Plane S E) :
    e.a.1 ≤ v.1 ∧ f.a.1 ≤ v.1 := by
  have he := H.valid _ h.lo
  have hf := H.valid _ h.hi
  have ht := h.tip
  have hx : f.a.1 < e.b.1 := ht ▸ hf.lt
  constructor
  · exact h.last _ he.left ⟨he.lt,he.start.le,
      he.start.symm.le.trans ((order_tip he hf ht he.lt).mpr h.slope).le⟩
  exact h.last _ hf.left ⟨hx,((order_tip he hf ht hx).mpr h.slope).le.trans hf.start.le,
    hf.start.symm.le⟩

theorem Wedge.empty (h : Wedge S E e f v) (H : Plane S E) (hd : d ∈ E)
    (hx : v.1 < x) (hy : x < e.b.1) (hi : d.inside x)
    (h₁ : e.y x < d.y x) (h₂ : d.y x < f.y x) : False := by
  have he := H.valid _ h.lo
  have hf := H.valid _ h.hi
  have hd' := H.valid _ hd
  have ea := (h.starts H).1.trans hx.le
  have fa := (h.starts H).2.trans hx.le
  have eq := congrArg Prod.fst h.tip
  by_cases hb : d.b.1 < e.b.1
  · have a := stay_le H h.lo hd ea hi.1.le hb.le le_rfl hi.2 h₁
    have b := stay_le H hd h.hi hi.1.le fa le_rfl (hb.le.trans eq.symm.le) hi.2 h₂
    exact (hx.trans hi.2).not_ge (h.last d.b hd'.right
      ⟨hb,a.trans hd'.finish.le,hd'.finish.symm.le.trans b⟩)
  have hb' := not_lt.mp hb
  have a := stay_le H h.lo hd ea hi.1.le le_rfl hb' hy h₁
  have b := stay_le H hd h.hi hi.1.le fa hb' eq.symm.le hy h₂
  have e₁ : d.y e.b.1 = e.b.2 := le_antisymm
    (b.trans (by rw [← h.tip,hf.finish])) (he.finish.symm.le.trans a)
  have ex : e.b.1 = d.b.1 := hb'.eq_or_lt.resolve_right fun hlt =>
    hd'.clear _ he.right ⟨hi.1.trans hy,hlt⟩ e₁
  have et : d.b = e.b := Prod.ext ex.symm (by rw [← hd'.finish,← ex,e₁])
  exact h.none _ hd et ((order_tip hd' hf (h.tip.trans et.symm) hi.2).mp h₂)
    ((order_tip he hd' et hy).mp h₁)

end
end MarbleWalk.Drawing
