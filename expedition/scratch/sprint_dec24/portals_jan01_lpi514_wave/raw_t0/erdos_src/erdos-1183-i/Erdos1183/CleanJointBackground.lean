import Erdos1183.CleanJointKeys

/-!
Everything except the chosen sign and final edit is frozen. In
particular each question of eligibility for the terminal trial is
itself independent of the renewed values.
-/
namespace Erdos1183.World.Scan
open Finset Law Near Near.Schedule Growth Growth.Time Word
open scoped Classical
noncomputable section

variable {P : World} {S H K : Finset ℕ} {A B D U i J g x y u l k : ℕ}
    {Y ι : Type*} {p : Pins ι Y} {r : Record} {a : Y} {b : Bank ι}
    {read : (ι → Bool) → Record} {f f' : ι → Bool} {v : ι} {w : ℕ → Bool}

def stable (p : Pins ι Y) (i J : ℕ) (f f' : ι → Bool) :=
  ∀ v, p.field v ≠ .sign i → p.field v ≠ .trial J (group J) → f v = f' v

def background (P : World) (i J g U x : ℕ) (r : Record) :=
  (r.base x ^^ blend ((Ico (P.B+1) g).erase i) (fun j => r.signBit j x)) ^^
    blend ((Ico (P.B+1) U).erase J) (fun j => r.edit P j x)

def pending (P : World) (J x : ℕ) (r : Record) := r.mask P J x (group J-1)

theorem pending_last (r : Record) :
    r.edit P J x = (pending P J x r && r.trial J (group J) x) := by
  unfold Record.edit pending
  cases hh : group J with
  | zero => exact False.elim ((group_pos J).ne' hh)
  | succ k => rfl

namespace Combined
variable (h : Combined P S H K A B D U i J g)
include h

theorem split (r : Record) :
    r.shift P g U x = (background P i J g U x r ^^ r.signBit i x ^^ r.edit P J x) := by
  have hm : J ∈ Ico (P.B+1) U := mem_Ico.mpr ⟨h.young,h.bound⟩
  have hu : (Ico (P.B+1) U).erase J ∪ {J} = Ico (P.B+1) U := by
    rw [union_singleton,insert_erase hm]
  have he := blend_union (I := (Ico (P.B+1) U).erase J) (K := {J}) (by simp)
    (fun u => r.edit P u x)
  rw [hu,blend_one] at he
  rw [restore _ h.high h.seen,unsigned,he,background]
  have hb (a b c d : Bool) : (a ^^ (b ^^ c) ^^ d) = (a ^^ b ^^ d ^^ c) := by
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  exact hb ..

variable [Fintype ι] (hd : p.Decoded P S A B D U U r a b read)
    (hv : p.Valid P S A B D U U) (hx : x ∈ H) (he : stable p i J f f')
include he

theorem support : ∀ v ∈ p.support P i x, f v = f' v := by
  intro v hv
  have hv' := (mem_filter.mp hv).2
  apply he
  · intro eq
    rw [eq] at hv'
    exact hv' rfl
  intro eq
  rw [eq] at hv'
  exact h.time.ge.not_gt hv'

include hd hv hx

theorem unchanged (hu : P.B < u) (ht : u < U)
    (hl : l ≤ group u) (hn : u ≠ J ∨ l < group J) :
    (read f).mask P u x l = (read f').mask P u x l := by
  have hc := Pins.cover_eq hd hv (h.legal hx) (h.support he) hu ht
  have hz (k : ℕ) (hk : k ≤ l) : (read f).trial u k x = (read f').trial u k x := by
    rcases lt_or_ge u B with ho|ho
    · exact hd.old_trial ho
    have hf := hk.trans hl
    rw [hd.trial _ _ ho ht _ hf _ (h.legal hx),hd.trial _ _ ho ht _ hf _ (h.legal hx)]
    apply he
    · rw [(hv.trials.tag u ho ht _ hf x (h.legal hx)).1]
      simp
    rw [(hv.trials.tag u ho ht _ hf x (h.legal hx)).1]
    intro eq
    obtain ⟨hu',hk'⟩ := Field.trial.inj eq
    rcases hn with hn|hn
    · exact hn hu'
    omega
  clear hn hl
  induction l with
  | zero => rw [Record.mask,Record.mask,hc,hz _ le_rfl]
  | succ l ih =>
    rw [Record.mask,Record.mask,ih (fun k hk => hz k (Nat.le_succ_of_le hk)),hz _ le_rfl]

theorem still :
    background P i J g U x (read f) = background P i J g U x (read f') := by
  have hb : (read f).base x = (read f').base x :=
    by simpa only [Record.before] using congrArg (fun w : Record => w.base x) (hd.before (f := f) (f' := f'))
  refine congrArg₂ Bool.xor (congrArg₂ Bool.xor hb (blend_congr ?_)) (blend_congr ?_)
  · intro j hj
    obtain ⟨hn,hj⟩ := mem_erase.mp hj
    exact Pins.sign_eq hd hv (h.legal hx) (h.support he) ((mem_Ico.mp hj).2.trans_le h.stop) hn
  intro u hu
  obtain ⟨hn,hu⟩ := mem_erase.mp hu
  exact h.unchanged hd hv hx he (mem_Ico.mp hu).1 (mem_Ico.mp hu).2 le_rfl (.inl hn)

theorem unchanged_pending :
    pending P J x (read f) = pending P J x (read f') :=
  h.unchanged hd hv hx he h.young h.bound (Nat.sub_le _ _) (.inr (by have := group_pos J; omega))

end Combined

end
end Erdos1183.World.Scan
