import Erdos1183.WorldBlend
import Erdos1183.WorldDraw

/-! Position-indexed records allow a change of the local alphabet
at any boundary. A record is only read on the indicated finite
positions and levels. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}

structure Record where
  base : ℕ → Bool
  signBit : ℕ → ℕ → Bool
  super : ℕ → ℕ → Bool
  trial : ℕ → ℕ → ℕ → Bool

namespace Record
variable (r : Record)

def mask (r : Record) (P : World) (t : ℕ) (x : ℕ) : ℕ → Bool
  | 0 => r.super (epoch P.B t) x && r.trial t 0 x
  | l+1 => r.mask P t x l && r.trial t (l+1) x

def edit (P : World) (t x : ℕ) := r.mask P t x (group t)

def shift (P : World) (g t x : ℕ) :=
  (r.base x ^^ blend (Ico (P.B+1) g) (fun j => r.signBit j x)) ^^
    blend (Ico (P.B+1) t) (fun j => r.edit P j x)

def pre (P : World) (i : ℕ) := r.shift P i (sign P.B i)
def incoming (P : World) (i : ℕ) := r.shift P (assign (epoch P.B i)) (epoch P.B i)
def output (P : World) (J : ℕ) := r.shift P (assign J) (nextEpoch J)

structure Legal (P : World) (S : Finset ℕ) : Prop where
  initial : ∀ x ∈ S, ∀ y ∈ S, P.baseName x = P.baseName y → r.base x = r.base y
  signs : ∀ i, ∀ x ∈ S, ∀ y ∈ S, P.refined i x = P.refined i y → r.signBit i x = r.signBit i y
  super : ∀ J, ∀ x ∈ S, ∀ y ∈ S, P.phase.name J 0 x = P.phase.name J 0 y →
    r.super J x = r.super J y
  trials : ∀ t l, ∀ x ∈ S, ∀ y ∈ S, P.phase.name t l x = P.phase.name t l y →
    r.trial t l x = r.trial t l y

theorem mask_eq {x y : ℕ} (hs : r.super (epoch P.B t) x = r.super (epoch P.B t) y)
    (he : ∀ k ≤ l, r.trial t k x = r.trial t k y) : r.mask P t x l = r.mask P t y l := by
  induction l with
  | zero => rw [mask,mask,hs,he _ le_rfl]
  | succ l ih =>
    rw [mask,mask,ih (fun k hk => he k (Nat.le_succ_of_le hk)),he _ le_rfl]

theorem mask_super {x : ℕ} (h : r.mask P t x l = true) :
    r.super (epoch P.B t) x = true := by
  induction l with
  | zero => exact (Bool.and_eq_true_iff.mp h).1
  | succ l ih => exact ih (Bool.and_eq_true_iff.mp h).1

theorem mask_trial {x : ℕ} (h : r.mask P t x l = true) (hk : k ≤ l) :
    r.trial t k x = true := by
  induction l, hk using Nat.le_induction with
  | base => cases k <;> exact (Bool.and_eq_true_iff.mp h).2
  | succ l _ ih => exact ih (Bool.and_eq_true_iff.mp h).1
end Record
end World
end
end Erdos1183
