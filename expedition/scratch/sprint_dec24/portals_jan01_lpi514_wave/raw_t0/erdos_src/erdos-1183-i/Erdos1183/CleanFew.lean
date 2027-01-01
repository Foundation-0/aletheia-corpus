import Erdos1183.CleanMargin
import Erdos1183.Few

/-!
Adapters from arbitrary finite candidate sets and slow-word counts
to the arithmetic channel. A fixed slow word may determine the
positions of the five prescribed old hits.
-/
namespace Erdos1183
open Finset
open scoped Classical
noncomputable section

namespace Row.Few

variable {α β : Type*} {T : Finset α} {f : α → β} {B : ℕ} {v : ℝ}

theorem charged_sum (h : Few T f B) (w : α → ℝ) (hv : 0 ≤ v)
    (hs : ∀ S ⊆ T, Fixed S f → ∑ x ∈ S, w x ≤ v) :
    ∑ x ∈ T, w x ≤ B*v := by
  obtain ⟨D,hc,hd⟩ := h
  rw [← sum_fiberwise_of_maps_to hd w]
  refine (sum_le_sum (g := fun _ => v) ?_).trans ?_
  · intro b _
    refine hs _ (filter_subset _ _) ?_
    exact fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hv

theorem determines (h : Few T f B) (hf : Set.InjOn f ↑T) : T.card ≤ B :=
  (card_image_of_injOn hf).symm.le.trans h.card

end Row.Few

namespace Fast.Channel
open Row
variable {α β : Type*} {T : Finset α} {z : α → ℕ × ℕ} {f : α → β}
  {B s : ℕ} {C : Channel}

def coarseLoss (C : Channel) := C.period*C.period * Fintype.card C.Class

def oldFive (C : Channel) (s : ℕ) (z : α → ℕ × ℕ) (T : Finset α) :=
  ∃ t : Fin 5 → Fin s, StrictMono t ∧ ∀ j, Fixed T (fun x => C.literal s (z x) (t j))

theorem Valid.five_few (h : C.Valid) (hh : C.oldFive s z T) :
    Few T (fun x => C.withIndex s (z x)) (C.fiveLoss s) := by
  obtain ⟨t,ht,hf⟩ := hh
  have ha : ∀ j, C.Anchored (t j) (T.image z) := by
    intro j _ hx _ hy
    obtain ⟨x,hmx,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hmy,rfl⟩ := mem_image.mp hy
    exact hf j x hmx y hmy
  exact ⟨_,h.five t ht _ ha,fun x hx => mem_image_of_mem _ (mem_image_of_mem _ hx)⟩

theorem Valid.coarse_few (h : C.Valid) (s : ℕ) (z : α → ℕ × ℕ) (T : Finset α) :
    Few T (fun x => C.withIndex s (z x)) C.coarseLoss := by
  have hm (a : α → ℕ) : Few T (fun x => a x % C.period) C.period :=
    ⟨range C.period,(card_range _).le,fun _ _ => mem_range.mpr (Nat.mod_lt _ h.positive)⟩
  have hd : Few T (fun x => C.index (z x).2) (Fintype.card C.Class) :=
    ⟨univ,(card_univ).le,fun _ _ => mem_univ _⟩
  refine (((hm (fun x => (z x).1)).pair (hm (fun x => (z x).2))).pair hd).of_fibers ?_
  intro x _ y _ he
  obtain ⟨hq,hi⟩ := Prod.mk.inj he
  obtain ⟨hn,hd⟩ := Prod.mk.inj hq
  refine Prod.ext ?_ hi
  funext i
  exact h.cyclic (Nat.ModEq.add hn (Nat.ModEq.mul_left i.val hd))

theorem Valid.five_count (h : C.Valid) (hf : Few T f B)
    (hs : ∀ S ⊆ T, Fixed S f → C.oldFive s z S)
    (hi : Set.InjOn (fun x => (f x,C.withIndex s (z x))) ↑T) :
    T.card ≤ B*C.fiveLoss s := by
  have hc : Few T (fun x => (f x,C.withIndex s (z x))) (B*C.fiveLoss s) := by
    refine hf.after ?_
    intro S hS hfix
    refine (h.five_few (hs S hS hfix)).of_fibers ?_
    exact fun _ hx _ hy he => Prod.ext (hfix _ hx _ hy) he
  exact hc.determines hi

theorem Valid.coarse_count (h : C.Valid) (hf : Few T f B)
    (hi : Set.InjOn (fun x => (f x,C.withIndex s (z x))) ↑T) :
    T.card ≤ B*C.coarseLoss :=
  (hf.pair (h.coarse_few s z T)).determines hi

end Fast.Channel
end
end Erdos1183
