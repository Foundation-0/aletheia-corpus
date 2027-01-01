import Erdos1183.WorldJoin
import Erdos1183.WorldSeal

/-! A new sign uses the entire refined alphabet and one bit per name.
Earlier address labels, mask prices and old hits are left unchanged. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {ι Y : Type*} {x y : ℕ}
variable {A B D U V : ℕ} {α Ξ : Type*} {R : α → Record}
namespace Pins
variable {p : Pins ι Y} {r : Record} {b₀ : Bank ι} {o : Y}
  {read : (ι → Bool) → Record} {v : ι} {f f' : ι → Bool}

def anchor {β : Type*} [DecidableEq β] {S : Finset ℕ} {k : ℕ → β} :
    World.Keys S k → ℕ
  | none => 0
  | some v => (mem_image.mp v.property).choose

theorem anchor_eq {β : Type*} [DecidableEq β] {k : ℕ → β} (hx : x ∈ S) :
    k (anchor (entry S k x)) = k x := by
  rw [entry,dite_eq_left hx,anchor]
  exact (mem_image.mp (mem_image_of_mem k hx)).choose_spec.2

def extend (p : Pins ι Y) (P : World) (S : Finset ℕ) (i : ℕ) : Pins (ι ⊕ P.Signs S i) Y where
  field := Sum.elim p.field (fun _ => .sign i)
  home := Sum.elim p.home anchor
  sign j x := if j = i then .inr (entry S (P.refined i) x) else .inl (p.sign j x)
  trial u l x := .inl (p.trial u l x)
  bits u x := (p.bits u x).map (injL _)
  hit := p.hit
  cost := p.cost

theorem Valid.extend (h : p.Valid P S A B i U V) :
    (p.extend P S i).Valid P S A B (i+1) U V := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro j hj hu x hx
    by_cases he : j = i
    · subst j
      simp only [mark, Pins.extend,ite_true,Sum.elim_inr]
      exact ⟨trivial,anchor_eq hx⟩
    simp only [mark,Pins.extend,ite_eq_right he,Sum.elim_inl]
    exact h.signs.tag _ hj (by omega) _ hx
  · intro j hj hu x hx y hy he
    by_cases he' : j = i
    · subst j
      simp only [Pins.extend,ite_true,(entry_eq hx hy).mpr he]
    simp only [Pins.extend,ite_eq_right he',h.signs.eq _ hj (by omega) _ hx _ hy he]
  · exact fun u hu ht l hl x hx => h.trials.tag u hu ht l hl x hx
  · exact fun u hu ht l hl x hx y hy he => congrArg Sum.inl (h.trials.eq u hu ht l hl x hx y hy he)
  · intro u hu ht x hx k hk
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hk
    exact h.masks.tag _ hu ht _ hx _ hz
  intro u hu ht x hx y hy he
  obtain ⟨hb,hh⟩ := h.masks.eq _ hu ht _ hx _ hy he
  exact ⟨congrArg (Finset.map (injL _)) hb,hh⟩

theorem Decoded.extend (h : p.Decoded P S A B i U V r o b₀ read) (hi : A ≤ i) :
    (p.extend P S i).Decoded P S A B (i+1) U V r o (b₀.join (World.fair _))
      (fun f => P.addSign S i (read (Bank.left f)) (Bank.right f)) := by
  refine ⟨fun f => (addSign_before hi).trans (h.earlier _),?_,?_,?_,?_,?_,?_⟩
  · intro f j hj hu x hx
    by_cases he : j = i
    · subst j
      simp only [addSign_new,Pins.extend,ite_true,Bank.right]
    simp only [addSign_old he,h.sign _ _ hj (by omega) _ hx,Pins.extend,ite_eq_right he,Bank.left]
  · intro j hj hu x hx
    by_cases he : j = i
    · subst j
      simp only [Pins.extend,ite_true]
      rfl
    simp only [Pins.extend,ite_eq_right he]
    exact h.fair _ hj (by omega) _ hx
  · exact fun f u hu ht l hl x hx => h.trial (Bank.left f) _ hu ht _ hl _ hx
  · exact fun u hu ht l hl x hx => h.rate _ hu ht _ hl _ hx
  · intro f u hu ht x hx
    change (read (Bank.left f)).super _ _ = _
    rw [h.cover _ _ hu ht _ hx]
    simp only [admits,Pins.extend,pass_L]
  intro u hu ht x hx
  simp only [Pins.extend,price_L]
  exact h.price _ hu ht _ hx

end Pins
end World
end
end Erdos1183
