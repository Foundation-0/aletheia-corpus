import Erdos1183.WorldCover

/-! Remove exactly one sign layer from the tested bit. Holding
everything else fixed is valid even for the last assigned output. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {A B D U V x y : ℕ}
variable {α : Type} [Fintype α] {R : α → Record} {μ ν : Law α} {c d : ℝ}
variable {e p : ℕ}
namespace Scan
variable {ι Y Ξ : Type*} {H I : Finset ℕ} {g u x y : ℕ}
    {v : ι} {a : Y} {p : Pins ι Y} {r : Record} {b : Bank ι}
    {read : (ι → Bool) → Record} {f f' : ι → Bool}
    {w : ℕ → Bool}

structure Span (P : World) (i g A B D : ℕ) : Prop where
  high : P.B < i
  start : A ≤ i
  early : B ≤ i
  seen : i < g
  stop : g ≤ D

def test (P : World) (i g U : ℕ) (H I : Finset ℕ) (w : ℕ → Bool) (r : Record) :=
  ∀ x ∈ H, r.shift P g U x = w x ∨ ∃ u ∈ I, r.mask P u x (group i) = true

def unsigned (P : World) (i g U x : ℕ) (r : Record) :=
  (r.base x ^^ blend ((Ico (P.B+1) g).erase i) (fun j => r.signBit j x)) ^^
    blend (Ico (P.B+1) U) (fun j => r.edit P j x)

theorem restore (r : Record) (hi : P.B < i) (hg : i < g) (x : ℕ) :
    r.shift P g U x = (unsigned P i g U x r ^^ r.signBit i x) := by
  have hm : i ∈ Ico (P.B+1) g := mem_Ico.mpr ⟨hi,hg⟩
  have hu : (Ico (P.B+1) g).erase i ∪ {i} = Ico (P.B+1) g := by
    rw [union_singleton,insert_erase hm]
  have he := blend_union (I := (Ico (P.B+1) g).erase i) (K := {i}) (by simp) (fun j => r.signBit j x)
  rw [hu,blend_one] at he
  unfold Record.shift unsigned
  rw [he]
  have ha (a b c d : Bool) : (a ^^ (b ^^ c) ^^ d) = (a ^^ b ^^ d ^^ c) := by
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  exact ha ..

variable [Fintype ι] (hd : p.Decoded P S A B D U U r a b read)
    (hv : p.Valid P S A B D U U) (hx : x ∈ S)
    (he : ∀ v, p.field v ≠ .sign i → f v = f' v)
include hd hv hx he

theorem same_mask (hu : P.B < u) (ht : u < U) (hl : l ≤ group u) :
    (read f).mask P u x l = (read f').mask P u x l := by
  have hc := Pins.cover_eq hd hv hx (i := i) (f := f) (f' := f') (fun v hv' =>
      he v fun eq => by
        have hh := (mem_filter.mp hv').2
        rw [eq] at hh
        exact hh rfl) hu ht
  have hz (k : ℕ) (hk : k ≤ group u) :
      (read f).trial u k x = (read f').trial u k x := by
    rcases lt_or_ge u B with h|h
    · exact hd.old_trial h
    rw [hd.trial _ _ h ht _ hk _ hx,hd.trial _ _ h ht _ hk _ hx]
    apply he
    rw [(hv.trials.tag u h ht _ hk x hx).1]
    simp
  induction l with
  | zero => rw [Record.mask,Record.mask,hc,hz _ hl]
  | succ l ih => rw [Record.mask,Record.mask,ih (Nat.le_of_succ_le hl),hz _ hl]

theorem same_unsigned (hg : g ≤ D) :
    unsigned P i g U x (read f) = unsigned P i g U x (read f') := by
  have hb : (read f).base x = (read f').base x :=
    by simpa only [Record.before] using congrArg (fun w : Record => w.base x) (hd.before (f := f) (f' := f'))
  refine congrArg₂ Bool.xor (congrArg₂ Bool.xor hb (blend_congr ?_)) (blend_congr ?_)
  · intro j hj
    obtain ⟨hn,hj⟩ := mem_erase.mp hj
    apply Pins.sign_eq hd hv hx _ ((mem_Ico.mp hj).2.trans_le hg) hn
    intro v hv'
    apply he
    intro eq
    have hh := (mem_filter.mp hv').2
    rw [eq] at hh
    exact hh rfl
  intro u hu
  exact same_mask hd hv hx he (mem_Ico.mp hu).1 (mem_Ico.mp hu).2 le_rfl

end Scan
end World
end
end Erdos1183
