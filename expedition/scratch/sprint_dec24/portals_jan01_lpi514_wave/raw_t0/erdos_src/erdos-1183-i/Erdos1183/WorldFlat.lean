import Erdos1183.WorldView
import Erdos1183.CleanReindex

/-! A canonical row with site indices for its keys. The zero level
already includes its supermask, at every earlier epoch. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {ι Y : Type*} {x y : ℕ}
namespace Record
variable (r : Record) (P : World) (q : Ray)

def gates (t l x : ℕ) :=
  (if l = 0 then r.super (epoch P.B t) x else true) && r.trial t l x

def row (w : ℕ → Bool) (q : Ray) : Near.Word q.n := fun j => w (q.point j)

def flat : Epoch q.n (fun _ _ => Fin q.n) where
  word := row (r.incoming P q.i) q
  Z := univ
  key _ _ := id
  table t l := row (r.gates P t l) q

def Holds (r : Record) (P : World) (z : Ticket) (t : ℕ) : Prop :=
  (r.flat P z.1).Held (epoch P.B z.1.i) z.1.i (budget z.1.i) (Ticket.target z) t

theorem through (j : Fin q.n) :
    j ∈ ((r.flat P q).masks u).through l ↔ r.mask P u (q.point j) l = true := by
  induction l with
  | zero =>
    rw [Epoch.through_iff]
    simp [Record.flat,row,gates,mask]
  | succ l ih =>
    rw [Masks.through_succ,mem_inter,ih,mask,Bool.and_eq_true_iff]
    change (_ ∧ j ∈ draw id (row (r.gates P u (l+1)) q)) ↔ _
    simp [draw,row,gates]

def bandWord (i t : ℕ) := r.shift P (assign (epoch P.B i)) t

theorem next_word (hu : P.B < u) (x : ℕ) :
    r.bandWord P i (u+1) x = (r.bandWord P i u x ^^ r.edit P u x) := by
  unfold bandWord shift
  rw [blend_step hu]
  exact (Bool.xor_assoc ..).symm

theorem action (hu : P.B < u) :
    (r.flat P q).applyEdits u (row (r.bandWord P q.i u) q) n =
      row (r.bandWord P q.i (u+n)) q := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    have he : Near.flip (row (r.bandWord P q.i u) q) ((r.flat P q).edit u) =
        row (r.bandWord P q.i (u+1)) q := by
      funext j
      simp only [Near.flip,Epoch.edit,through,row,next_word r P hu,edit]
      cases r.mask P u (q.point j) (group u) <;> simp
    rw [Epoch.applyEdits,he,ih (hu.trans (Nat.lt_succ_self _)),show u+1+n = u+(n+1) by omega]

theorem output_at (ht : epoch P.B q.i ≤ t) :
    (r.flat P q).output (epoch P.B q.i) (t-epoch P.B q.i) =
      row (r.bandWord P q.i t) q := by
  have hh := r.action P q (n := t-epoch P.B q.i) (epoch_gt P.B q.i)
  rw [Nat.add_sub_of_le ht] at hh
  exact hh

end Record
end World
end
end Erdos1183
