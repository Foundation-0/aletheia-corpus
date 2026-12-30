import Door29.Torus

/-! # Finite certificates for nested parabolic subgroups
Columns of a representative are encoded in radix 16, with offset 8.
Each edge stores the new representative and, for a loop, a generator
of the preceding subgroup. The closed matrix identities, descent to the
identity and all edge involutions are verified by kernel reduction.
-/
namespace Door21.Torus.Chain
open Frame
open Roots (cartanE6 cartanE7 cartanE8)
set_option maxHeartbeats 500000000
set_option maxRecDepth 8192

/-- Iterate finite tests without building a new dependent predicate at each step. -/
def checkAll (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => p k && checkAll p k

theorem checkAll_iff (p : Nat → Bool) (m : Nat) :
    checkAll p m = true ↔ ∀ j < m, p j = true := by
  induction m with
  | zero => simp [checkAll]
  | succ m ih =>
    rw [checkAll,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨a,b⟩ j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
      · exact b _ h
      · rw [h,a]
    · exact fun h => ⟨h m (by omega),fun j hj => h j (by omega)⟩

local instance (priority := high) fastFin {m : Nat} [NeZero m] (P : Fin m → Prop)
    [DecidablePred P] : Decidable (∀ i, P i) :=
  decidable_of_iff (checkAll (fun k => decide (P (Fin.ofNat m k))) m = true) (by
    rw [checkAll_iff]
    constructor
    · intro h i
      have he : Fin.ofNat m i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      have hh := of_decide_eq_true (h _ i.isLt)
      rwa [he] at hh
    · exact fun h k _ => decide_eq_true (h _))




def mat6_1 (j : Fin 2) : Mat 6 :=
  let w : Nat := (if j.val < 1 then 13287527352650126499709339618541806161528969 else 13287527352650126499709339618823281138239623)
  fun d e => ((w / 16^(6*d.val + e.val) % 16 : Nat) : Int) - 8
def edge6_1 (i : Fin 6) (j : Fin 2) : Nat :=
  let w : Nat := (if j.val < 1 then 1 else 0)
  w / 2048^i.val % 2048

theorem step6_1 : ChainStep (rows 6 cartanE6) 0 mat6_1
    (fun i j => Fin.ofNat 2 (edge6_1 i j % 256))
    (fun i j => Fin.ofNat 6 (edge6_1 i j / 256)) := by
  decide +kernel


end Door21.Torus.Chain
