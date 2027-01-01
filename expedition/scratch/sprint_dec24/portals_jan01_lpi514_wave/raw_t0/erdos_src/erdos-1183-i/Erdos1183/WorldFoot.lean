import Erdos1183.WorldPorts

/-! A label at a physical address determines every site at which
it can be read. The initial word omits all signs of its own height
and all ordinary trials at or after birth. -/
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

variable [Fintype ι]

def footprint (p : Pins ι Y) (P : World) (x : ℕ) :=
  univ.filter fun v => (p.field v).Same P (p.home v) x

def earlier (P : World) (i : ℕ) : Field → Prop
  | .sign j => j ≠ i
  | .trial t _ => t < epoch P.B i
  | .mask _ => True

def support (p : Pins ι Y) (P : World) (i x : ℕ) :=
  (p.footprint P x).filter fun v => earlier P i (p.field v)

theorem marked {a : Field} (h : p.mark P v a x) : v ∈ p.footprint P x :=
  mem_filter.mpr ⟨mem_univ _,h.1.symm ▸ h.2⟩

theorem tagged {a : Field} (h : p.mark P v a x) (hx : v ∈ p.footprint P y) :
    a.Same P x y := by
  have h₁ := (mem_filter.mp hx).2
  rw [h.1] at h₁
  have h₂ := h.2
  cases a <;> simp only [Field.Same] at h₁ h₂ ⊢ <;> exact h₂.symm.trans h₁

theorem reads {a : Field} (h : p.mark P v a x) (he : earlier P i a) :
    v ∈ p.support P i x := mem_filter.mpr ⟨marked h,h.1.symm ▸ he⟩

theorem ignores {a : Field} (h : p.mark P v a x) (he : ¬ earlier P i a) :
    v ∉ p.support P i y := fun hv => he (h.1 ▸ (mem_filter.mp hv).2)

omit [Fintype ι] in
theorem Decoded.before (h : p.Decoded P S A B D U V r o b₀ read) :
    (read f).before A B = (read f').before A B := (h.earlier f).trans (h.earlier f').symm

omit [Fintype ι] in
theorem Decoded.old_sign (h : p.Decoded P S A B D U V r o b₀ read) (hi : i < A) :
    (read f).signBit i x = (read f').signBit i x := by
  simpa only [Record.before,ite_eq_left hi] using
    congrArg (fun w : Record => w.signBit i x) (h.before (f := f) (f' := f'))

omit [Fintype ι] in
theorem Decoded.old_super (h : p.Decoded P S A B D U V r o b₀ read) (hi : i < B) :
    (read f).super i x = (read f').super i x := by
  simpa only [Record.before,ite_eq_left hi] using
    congrArg (fun w : Record => w.super i x) (h.before (f := f) (f' := f'))

omit [Fintype ι] in
theorem Decoded.old_trial (h : p.Decoded P S A B D U V r o b₀ read) (hi : i < B) :
    (read f).trial i l x = (read f').trial i l x := by
  simpa only [Record.before,ite_eq_left hi] using
    congrArg (fun w : Record => w.trial i l x) (h.before (f := f) (f' := f'))

end Pins
end World
end
end Erdos1183
