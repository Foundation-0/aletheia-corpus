import Erdos1183.WorldHeld

/-! The guard and margin use only the input at birth and older
physical entries through the tested cutoff. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {α : Type*} {R : α → Record} {g : Near.Schedule.Slot}
  {z q : P.Item S L}

variable {w : (P.task J S L R).Space} {r s : Record}
namespace Record

theorem Holds.keep {z : Ticket} (hh : r.Holds P z t)
    (hs : Scale (epoch P.B z.1.i) z.1.i z.1.n (budget z.1.i))
    (hw : ∀ j : Fin z.1.n, s.incoming P z.1.i (z.1.point j) = r.incoming P z.1.i (z.1.point j))
    (hc : ∀ u, epoch P.B z.1.i ≤ u → u < t → ∀ l ≤ group u, ∀ j : Fin z.1.n,
      s.gates P u l (z.1.point j) = r.gates P u l (z.1.point j)) :
    s.Holds P z t := by
  have hp : (s.flat P z.1).Imports (r.flat P z.1) (epoch P.B z.1.i) t := by
    refine ⟨funext (fun j => (hw j).symm),rfl,?_,fun _ h₁ h₂ _ _ hl => hc _ h₁ h₂ _ hl⟩
    intro u hl ht j
    exact (iff_of_eq (congrArg (· = true) (hc u hl ht 0 (Nat.zero_le _) j))).trans
      (and_iff_right (mem_univ _)).symm
  exact hp.held hs hh

theorem Holds.same {z : Ticket} (hh : r.Holds P z t)
    (hs : Scale (epoch P.B z.1.i) z.1.i z.1.n (budget z.1.i))
    (he : ∀ j : Fin z.1.n, s.site (z.1.point j) = r.site (z.1.point j)) :
    s.Holds P z t := by
  apply hh.keep hs (fun j => Same.input (he j) P z.1.i)
  intro u _ _ l _ j
  rw [gates,gates,Same.cover (he j),Same.trial (he j)]

theorem keep_mask {x : ℕ} (ha : s.super (epoch P.B u) x = r.super (epoch P.B u) x)
    (hb : ∀ l, s.trial u l x = r.trial u l x) : s.mask P u x l = r.mask P u x l := by
  induction l with
  | zero => rw [mask,mask,ha,hb]
  | succ l ih => rw [mask,mask,ih,hb]

theorem Holds.later_sign {z : Ticket} (hh : r.Holds P z t)
    (hs : Scale (epoch P.B z.1.i) z.1.i z.1.n (budget z.1.i))
    (i : ℕ) (hi : assign (epoch P.B z.1.i) ≤ i) (g : ℕ → Bool) :
    ({r with signBit := Function.update r.signBit i g}:Record).Holds P z t := by
  refine hh.keep (s := {r with signBit := Function.update r.signBit i g}) hs ?_ (fun _ _ _ _ _ _ => rfl)
  intro j
  refine congrArg₂ Bool.xor (congrArg₂ Bool.xor rfl (blend_congr ?_)) (blend_congr fun _ _ => keep_mask rfl (fun _ => rfl))
  intro u hu
  exact congrFun (Function.update_of_ne (((mem_Ico.mp hu).2.trans_le hi).ne) g r.signBit) _

end Record
end World
end
end Erdos1183
