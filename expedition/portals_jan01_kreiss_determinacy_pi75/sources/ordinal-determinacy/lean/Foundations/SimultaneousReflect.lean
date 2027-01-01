import Foundations.SubtowerHeight

/-! Reflect the one-step capture property, with a prescribed set
among the supports that remain frozen. -/
namespace UniversalDet.Foundations.Simultaneous
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Poveda

variable {w : Focus M κ η ζ}

theorem ready_back (w : Focus M κ η ζ) (hl : L ∈ rankIn M η)
    (hc : c ∈ rankIn M η) (r : Ready (w.j L) (w.j c)) : Ready L c := by
  have z : w.j ∅ = ∅ := by simpa [natZ] using w.nat 0
  refine ⟨(w.e.mem w.d.empty hc).mpr (by rw [z]; exact r.1),?_,?_⟩
  · intro p hp
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp hp
    obtain ⟨a,b⟩ := mem_inter.mp hx
    obtain ⟨i,j⟩ := mem_inter.mp hy
    have xm := w.d.trans _ hc a
    have ym := w.d.trans _ hc i
    have pm := w.d.ordered xm ym
    have t := r.2.1 (pair_mem_prod.mpr ⟨mem_inter.mpr
      ⟨(w.e.mem xm hc).mp a,(w.e.mem xm hl).mp b⟩,
      mem_inter.mpr ⟨(w.e.mem ym hc).mp i,(w.e.mem ym hl).mp j⟩⟩)
    rw [← w.e.ordered w.d.trans w.v.trans xm ym pm] at t
    exact mem_inter.mpr ⟨(w.e.mem pm hc).mpr (mem_inter.mp t).1,
      (w.e.mem pm hl).mpr (mem_inter.mp t).2⟩
  intro f hf u x hx y hy p
  have fm := w.d.trans _ hc hf
  have xm := w.d.trans _ hc hx
  have ym := w.d.trans _ hl hy
  have v : UniqueValues (w.j f) :=
    (Search.Code.Collapse.unique_expressible (0 : Fin 1) |>.transfer w.e w.d.trans w.v.trans
      (fun _ => f) (fun _ => fm)).mp u
  exact (w.e.mem ym hc).mpr (r.2.2 _ ((w.e.mem fm hc).mp hf) v _
    ((w.e.mem xm hc).mp hx) _ ((w.e.mem ym hl).mp hy) (w.e.entry w.d.trans w.v.trans fm p))

theorem freeze (w : Focus M κ η ζ) (hl : L ∈ rankIn M η)
    (e : w.j L = rankIn M κ) (k : ModelsZF (rankIn M κ)) :
    L.IsTransitive ∧ (∅ : Z) ∈ L ∧ prod L L ⊆ L ∧
      ∀ x ∈ L, w.j x = x := by
  have t := rankIn_trans w.m.trans κ
  have z : w.j ∅ = ∅ := by simpa [natZ] using w.nat 0
  refine ⟨?_,(w.e.mem w.d.empty hl).mpr ?_,?_,?_⟩
  · intro x hx y hy
    have a := w.d.trans _ hl hx
    have b := w.d.trans _ a hy
    have l := (w.e.mem a hl).mp hx
    rw [e] at l
    exact (w.e.mem b hl).mpr (by rw [e]; exact t _ l ((w.e.mem b a).mp hy))
  · rw [e,z]
    exact k.empty
  · intro p hp
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp hp
    have a := w.d.trans _ hl hx
    have b := w.d.trans _ hl hy
    have l := (w.e.mem a hl).mp hx
    have r := (w.e.mem b hl).mp hy
    rw [e] at l r
    have i := w.d.ordered a b
    apply (w.e.mem i hl).mpr
    rw [w.e.ordered w.d.trans w.v.trans a b i,e]
    exact k.ordered l r
  intro x hx
  have i := w.d.trans _ hl hx
  exact w.back _ i (by rw [← e]; exact (w.e.mem i hl).mp hx)

end
end UniversalDet.Foundations.Simultaneous
