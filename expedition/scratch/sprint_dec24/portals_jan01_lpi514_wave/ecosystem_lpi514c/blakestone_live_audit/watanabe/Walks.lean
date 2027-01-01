import Std

/-!
Walk comparison behind (15) of rings.md, using only the standard library.
ways m n x counts n-step walks from x to 0 with every position in (-m,m).
The statements concern positive radii. At length 0 only x=0 contributes.
-/
namespace RingWalk

def ways (m : Nat) : Nat → Int → Nat
  | 0, x => if x = 0 then 1 else 0
  | n+1, x =>
    if -(m : Int) < x ∧ x < (m : Int)
    then ways m n (x-1) + ways m n (x+1)
    else 0

theorem inclusion {m l : Nat} (ml : m ≤ l) (n : Nat) (x : Int) :
    ways m n x ≤ ways l n x := by
  induction n generalizing x with
  | zero => simp [ways]
  | succ n ih =>
    rw [ways,ways]
    split
    · rename_i h
      rw [if_pos (by omega)]
      exact Nat.add_le_add (ih _) (ih _)
    · exact Nat.zero_le _

theorem unreachable (m n : Nat) (x : Int) (far : x > n ∨ x < -(n : Int)) :
    ways m n x = 0 := by
  induction n generalizing x with
  | zero => rw [ways, if_neg (by omega)]
  | succ n ih =>
    rw [ways]
    split
    · rw [ih (x-1) (by omega), ih (x+1) (by omega)]
    · rfl

theorem unchanged {m l : Nat} (ml : m ≤ l) (n : Nat) (x : Int)
    (left : (n : Int) - x < 2 * (m : Int))
    (right : (n : Int) + x < 2 * (m : Int)) :
    ways m n x = ways l n x := by
  induction n generalizing x with
  | zero => simp [ways]
  | succ n ih =>
    by_cases h : -(m : Int) < x ∧ x < (m : Int)
    · rw [ways, if_pos h, ways, if_pos (by omega)]
      rw [ih (x-1) (by omega) (by omega), ih (x+1) (by omega) (by omega)]
    · rw [unreachable m _ x (by omega), unreachable l _ x (by omega)]

theorem excursions {l : Nat} (hl : 1 < l) (k : Nat) :
    0 < ways l (2*k) 0 := by
  induction k with
  | zero => simp [ways]
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega, ways, if_pos (by omega)]
    rw [ways.eq_2 l (0+1) (2*k), if_pos (by omega)]
    rw [show (0:Int)+1-1 = 0 by decide]
    omega

theorem returnPath {l : Nat} (hl : 1 < l) (k x : Nat) (hx : x < l) :
    0 < ways l (2*k+x) x := by
  induction x with
  | zero => simpa using excursions hl k
  | succ x ih =>
    rw [show 2*k+(x+1) = 2*k+x+1 by omega, ways, if_pos (by omega)]
    rw [show ((x+1:Nat):Int)-1 = x by omega]
    specialize ih (by omega)
    omega

theorem hitBoundary {m l : Nat} (hm : 0 < m) (ml : m < l)
    (k d : Nat) (hd : d ≤ m) :
    ways m (2*k+m+d) ((m:Int)-d) < ways l (2*k+m+d) ((m:Int)-d) := by
  induction d with
  | zero =>
    simp only [Nat.add_zero, Int.ofNat_zero, Int.sub_zero]
    have h : ways m (2*k+m) m = 0 := by
      rw [show 2*k+m = 2*k+m-1+1 by omega, ways, if_neg (by omega)]
    rw [h]
    exact returnPath (by omega) k m ml
  | succ d ih =>
    rw [show 2*k+m+(d+1) = 2*k+m+d+1 by omega]
    rw [ways, if_pos (by omega), ways, if_pos (by omega)]
    rw [show (m:Int) - ((d+1:Nat):Int) + 1 = (m:Int)-d by omega]
    exact Nat.add_lt_add_of_le_of_lt (inclusion (Nat.le_of_lt ml) _ _) (ih (by omega))

def bridges (m k : Nat) := ways m (2*k) 0

theorem threshold {m l : Nat} (hm : 0 < m) (ml : m < l) (k : Nat) :
    (k < m → bridges m k = bridges l k) ∧
    (m ≤ k → bridges m k < bridges l k) := by
  unfold bridges
  constructor
  · intro h
    exact unchanged (Nat.le_of_lt ml) _ _ (by omega) (by omega)
  · intro h
    have a := hitBoundary hm ml (k-m) m (Nat.le_refl _)
    rw [show 2*(k-m)+m+m = 2*k by omega, Int.sub_self] at a
    exact a

#print axioms threshold
end RingWalk
