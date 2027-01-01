import Erdos1183.WorldFoot
import Erdos1183.WorldKeep

/-! Determine the input with one sign deleted from the retained
observations. The equality is valid on every seed, even off support. -/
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

def unsigned (r : Record) (P : World) (i x : ℕ) :=
  ((r.base x ^^ blend ((Ico (P.B+1) (assign (epoch P.B i))).erase i)
    (fun j => r.signBit j x)) ^^ blend (Ico (P.B+1) (epoch P.B i)) (fun j => r.edit P j x))

theorem restore (r : Record) (P : World) (hi : P.B < i) (x : ℕ) :
    r.incoming P i x = (unsigned r P i x ^^ r.signBit i x) := by
  let I := Ico (P.B+1) (assign (epoch P.B i))
  have hm : i ∈ I := mem_Ico.mpr ⟨hi,(assigned_here ..).trans_le (assign_mono (P.ahead _ hi))⟩
  have hu : I.erase i ∪ {i} = I := by rw [union_singleton,insert_erase hm]
  have he := blend_union (I := I.erase i) (K := {i}) (by simp) (fun j => r.signBit j x)
  rw [hu,blend_one] at he
  unfold Record.incoming Record.shift unsigned
  rw [show blend (Ico (P.B+1) (assign (epoch P.B i))) (fun j => r.signBit j x) = _ from he]
  have ha (a b c d : Bool) : (a ^^ (b ^^ c) ^^ d) = (a ^^ b ^^ d ^^ c) := by
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  exact ha .. 

variable [Fintype ι] (hd : p.Decoded P S A B D U V r o b₀ read)
    (hv : p.Valid P S A B D U V) (hx : x ∈ S)
    (he : ∀ v ∈ p.support P i x, f v = f' v)

include hd hv hx he

theorem sign_eq (hj : j < D) (hne : j ≠ i) :
    (read f).signBit j x = (read f').signBit j x := by
  rcases lt_or_ge j A with ha|ha
  · exact hd.old_sign ha
  rw [hd.sign _ _ ha hj _ hx,hd.sign _ _ ha hj _ hx]
  exact he _ (reads (hv.signs.tag _ ha hj _ hx) hne)

theorem cover_eq (hu : P.B < u) (ht : u < V) :
    (read f).super (epoch P.B u) x = (read f').super (epoch P.B u) x := by
  rcases lt_or_ge u B with hb|hb
  · exact hd.old_super ((epoch_le hu).trans_lt hb)
  rw [hd.cover _ _ hb ht _ hx,hd.cover _ _ hb ht _ hx]
  have hp : f ∈ passes (p.bits u x) ↔ f' ∈ passes (p.bits u x) :=
    forall_congr' fun k => forall_congr' fun hk =>
      iff_of_eq (congrArg (· = true) (he _ (reads (hv.masks.tag _ hb ht _ hx k hk) trivial)))
  simp only [admits,hp]

theorem trial_eq (hu : u < U) (ht : u < epoch P.B i) (hl : l ≤ group u) :
    (read f).trial u l x = (read f').trial u l x := by
  rcases lt_or_ge u B with hb|hb
  · exact hd.old_trial hb
  rw [hd.trial _ _ hb hu _ hl _ hx,hd.trial _ _ hb hu _ hl _ hx]
  exact he _ (reads (hv.trials.tag _ hb hu _ hl _ hx) ht)

theorem masks_eq (hu : P.B < u) (ht : u < epoch P.B i)
    (h₁ : u < U) (h₂ : u < V) (hl : l ≤ group u) :
    (read f).mask P u x l = (read f').mask P u x l := by
  induction l with
  | zero => rw [Record.mask,Record.mask,cover_eq hd hv hx he hu h₂,trial_eq hd hv hx he h₁ ht hl]
  | succ l ih => rw [Record.mask,Record.mask,ih (Nat.le_of_succ_le hl),trial_eq hd hv hx he h₁ ht hl]

end Pins
end World
end
end Erdos1183
