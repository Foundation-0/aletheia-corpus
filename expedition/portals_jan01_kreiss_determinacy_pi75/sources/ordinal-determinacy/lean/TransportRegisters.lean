import SieveInventory
import TransportMachine

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Boundary TA Search.Code Search.Code.Small Measure
variable {I J U V Q T H R L G F : Z}


namespace RM
open Sieve (Instr Run)

open Cmd
variable {r i j k t a b n : ℕ} {v w z : State}

def clear (r : ℕ) : Cmd := loop r skip
def drain (r i : ℕ) : Cmd := loop r (add i)
def dup (r i j : ℕ) : Cmd := loop r (add i ;; add j)
def copy (i j k : ℕ) : Cmd := clear j ;; clear k ;; dup i j k ;; drain k i
def mov (i j : ℕ) := clear j ;; drain i j
def dec (r : ℕ) := branch r skip skip
def minus (r i : ℕ) : Cmd := loop i (dec r)

theorem clean (x : Z) (v : State) (r : ℕ) : Exec x (clear r) v (set v r 0) := by
  generalize h : v r = n
  induction n generalizing v with
  | zero =>
    have k : set v r 0 = v := by funext i; unfold set; split <;> subst_vars <;> simp_all
    rw [k]
    exact .stop h
  | succ n ih =>
    have l := ih (down v r) (by simp [down,h])
    have e : set (down v r) r 0 = set v r 0 := by funext i; simp [set,down]; split <;> simp_all
    exact .more (by omega) (.skip _) (e ▸ l)

theorem transfer (x : Z) (v : State) (ne : i ≠ j) :
    Exec x (drain i j) v (set (set v i 0) j (v j + v i)) := by
  generalize h : v i = n
  induction n generalizing v with
  | zero =>
    have k : set (set v i 0) j (v j + 0) = v := by
      funext a; simp only [set]; split_ifs <;> subst_vars <;> simp_all
    rw [k]
    exact .stop h
  | succ n ih =>
    have l := ih (up (down v i) j) (by simp [up,down,ne,h])
    apply Exec.more (by omega) (.add _ _)
    convert l using 1 <;> try rfl
    funext a
    simp only [set,up,down]
    split_ifs <;> subst_vars <;> simp_all; omega

theorem duplicate (x : Z) (v : State) (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
    Exec x (dup i j k) v (set (set (set v i 0) j (v j + v i)) k (v k + v i)) := by
  generalize h : v i = n
  induction n generalizing v with
  | zero =>
    have eq : set (set (set v i 0) j (v j + 0)) k (v k + 0) = v := by
      funext t; simp only [set]; split_ifs <;> subst_vars <;> simp_all
    rw [eq]
    exact .stop h
  | succ n ih =>
    have l := ih (up (up (down v i) j) k) (by simp [up,down,a,b,h])
    apply Exec.more (by omega) (.cat (.add _ _) (.add _ _))
    convert l using 1 <;> try rfl
    funext t
    simp only [set,up,down]
    split_ifs <;> subst_vars <;> simp_all <;> omega

theorem copied (x : Z) (v : State) (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
    Exec x (copy i j k) v (set (set v j (v i)) k 0) := by
  have g := Exec.cat (clean x v j) (.cat (clean x _ k)
    (.cat (duplicate x _ a b c) (transfer x _ b.symm)))
  change Exec x (copy i j k) _ _ at g
  convert g using 1
  funext t
  simp [set, a,b,c]
  split_ifs <;> subst_vars <;> simp_all

theorem moved (x : Z) (v : State) (a : i ≠ j) :
    Exec x (mov i j) v (set (set v i 0) j (v i)) := by
  have g := Exec.cat (clean x v j) (transfer x _ a)
  unfold mov
  convert g using 1
  funext t
  simp only [set]
  split_ifs <;> subst_vars <;> simp_all

theorem decrement (x : Z) (v : State) (i : ℕ) : Exec x (dec i) v (down v i) := by
  by_cases h : 0 < v i
  · exact .pos h (.skip _)
  have e : down v i = v := by funext j; unfold down; split <;> subst_vars <;> omega
  rw [e]
  exact .zero (by omega) (.skip _)

theorem subtract (x : Z) (v : State) (a : i ≠ j) :
    Exec x (minus i j) v (set (set v j 0) i (v i - v j)) := by
  generalize h : v j = n
  induction n generalizing v with
  | zero =>
    have e : set (set v j 0) i (v i - 0) = v := by
      funext t; simp only [set]; split_ifs <;> subst_vars <;> simp_all
    rw [e]
    exact .stop h
  | succ n ih =>
    have l := ih (down (down v j) i) (by simp [down,a.symm,h])
    apply Exec.more (by omega) (decrement _ _ _)
    convert l using 1 <;> try rfl
    funext t
    simp [set,down,a]
    split_ifs <;> subst_vars <;> simp_all; omega

end RM


end
end SieveTransport
