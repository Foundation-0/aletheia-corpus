import Erdos1183.TerminalStretch

/-! Filling the light interval and bounding what remains at
each endpoint after thinning its long column. -/
namespace Erdos1183.Terminal
open Finset Tree
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {wt : α → ℕ} {S : Finset ℕ}
variable {d Q T A M N a e R : ℕ} {B U C V G H X Y I : Finset α}

def Light (wt : α → ℕ) (e T : ℕ) (X : Finset α) : Prop :=
  ∀ x ∈ X, e ∣ wt x ∧ wt x ≤ T*e

omit [PartialOrder α] [Fintype α] [DecidableEq α] in
theorem Light.gap (hl : Light wt e T X) (hw : ∀ x, 0 < wt x) : Gap wt e X := by
  intro x hx
  obtain ⟨k,hk⟩ := (hl x hx).1
  have hp := hw x
  rcases k with _|_|k
  · simp [hk] at hp
  · exact .inl (by simpa using hk)
  right
  rw [hk,Nat.mul_comm 2]
  exact Nat.mul_le_mul_left _ (by omega)

theorem Light.span (hl : Light wt e T (U \ B)) (h : Anchor wt S B U a e R)
    (hv : Valid B U) (he : 0 < e) (ht : T ≤ R) :
    ∃ k, weight wt U = weight wt B + k*e ∧ row (a + weight wt B) e (k+R) ⊆ S := by
  obtain ⟨k,hk,hr⟩ := h.light hv he (fun x hx => (hl x hx).1)
    (fun x hx => (hl x hx).2.trans (Nat.mul_le_mul_right e ht))
  have := weight_sdiff_add wt hv.sub
  exact ⟨k,by omega,hr⟩

structure Near (wt : α → ℕ) (C V G : Finset α) (e T A M : ℕ) : Prop where
  valid : Valid C V
  light : Light wt e T (V \ C)
  flat : Flat wt e G
  inside : G ⊆ V \ C
  large : A ≤ G.card + M
  rem : weight wt ((V \ C) \ G) ≤ M*e

theorem Near.base (hn : Near wt C V G e T A M) (hh : H ⊆ G) :
    weight wt (floorBox C H \ C) ≤ M*e := by
  refine (weight_mono wt ?_).trans hn.rem
  intro x hx
  obtain ⟨hm,hc⟩ := mem_sdiff.mp hx
  obtain ⟨z,hz,hxz⟩ := mem_predSet.mp ((mem_union.mp hm).resolve_left hc)
  have hv := hn.valid.hi hxz.le (mem_sdiff.mp (hn.inside (hh hz))).1
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hv,hc⟩,fun h => hxz.ne (hn.flat.anti h (hh hz) hxz.le)⟩

theorem Near.tip (hn : Near wt C V G e T A M) (hh : H ⊆ G) :
    weight wt (V \ ceilBox V H) ≤ M*e + H.card*e := by
  let X := V \ ceilBox V H
  have hh' : H ⊆ X := fun x hx => mem_sdiff.mpr
    ⟨(mem_sdiff.mp (hn.inside (hh hx))).1,fun h => (mem_sdiff.mp h).2 (sub_upSet hx)⟩
  have hs : X \ H ⊆ (V \ C) \ G := by
    intro x hx
    obtain ⟨hy,hhx⟩ := mem_sdiff.mp hx
    obtain ⟨hv,he⟩ := mem_sdiff.mp hy
    have hu : x ∈ upSet H := by
      by_contra h
      exact he (mem_sdiff.mpr ⟨hv,h⟩)
    obtain ⟨y,hy,hyx⟩ := mem_upSet.mp hu
    have hc : x ∉ C := fun hc => (mem_sdiff.mp (hn.inside (hh hy))).2 (hn.valid.lo hyx hc)
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hv,hc⟩,fun h =>
      hhx ((hn.flat.anti (hh hy) h hyx) ▸ hy)⟩
  rw [← weight_sdiff_add wt hh',(hn.flat.sub hh).weight_eq]
  exact Nat.add_le_add_right ((weight_mono wt hs).trans hn.rem) _

end Erdos1183.Terminal
