import Erdos1183.CleanLidClock

/-!
The finite set of all active dyadic roots at each epoch,
including the root of every band needing late protection.
-/
namespace Erdos1183.Near.Remote
open Finset Growth Growth.Time
open scoped Classical
noncomputable section

variable {B C i A J n : ℕ}

def members (B C J : ℕ) := (range (J+1)).filter fun A =>
  root A = A ∧ B < 2*A ∧ remoteStart A ≤ J ∧ J ≤ 2^(C*A)

abbrev Groups (B C J : ℕ) := ↥(members B C J)

theorem mem_groups (g : Groups B C J) :
    root g.val = g.val ∧ B < 2*g.val ∧ remoteStart g.val ≤ J ∧ J ≤ 2^(C*g.val) :=
  (mem_filter.mp g.property).2

theorem activeRoot (hi : B < i) (hl : begins B (root i) ≤ J) (hu : J ≤ 2^(C*root i)) :
    root i ∈ members B C J := by
  have ht := (begins_low ..).trans hl
  have hs : 3*root i ≤ remoteStart (root i) := Nat.le_mul_of_pos_right _ (by positivity)
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),root_eq i,hi.trans (root_high i),ht,hu⟩

namespace Calendar
variable (c : Calendar B C)

def groups (n : ℕ) : Dyadic (Groups B C (first B n)) (first B n) n where
  band g := g.val
  distinct := by
    intro g h he
    exact Subtype.ext ((mem_groups g).1.symm.trans
      ((congrArg (fun x => (2:ℕ)^x) he).trans (mem_groups h).1))
  ready g := c.ready _ (mem_groups g).2.1 _ (mem_groups g).2.2.1
    (mem_groups g).2.2.2 _ (index B n)

theorem group (hi : B < i) (hl : begins B (root i) ≤ first B n)
    (hu : first B n ≤ 2^(C*root i)) :
    ∃ g, (c.groups n).band g = root i :=
  ⟨⟨_,activeRoot hi hl hu⟩,rfl⟩

theorem late (hi : B < i) (hl : horizon i < first B n)
    (hu : first B n ≤ 2^(C*root i)) :
    ∃ g, (c.groups n).band g ≤ i ∧ i < 2*(c.groups n).band g := by
  obtain ⟨g,hg⟩ := c.group hi ((c.begins_safe hi).trans hl.le) hu
  exact ⟨g,hg.symm ▸ root_low (Nat.zero_lt_of_lt hi),hg.symm ▸ root_high i⟩

theorem old (g : Groups B C (first B n)) :
    previous B ((c.groups n).band g) < first B n :=
  (previous_high (mem_groups g).2.1).trans_le (mem_groups g).2.2.1

theorem recent (g : Groups B C (first B n)) :
    previous B ((c.groups n).band g) ≤ horizon ((c.groups n).band g) :=
  ((previous_high (mem_groups g).2.1).le.trans (begins_low ..)).trans
    (c.before (mem_groups g).2.1)

end Calendar
end
end Erdos1183.Near.Remote
