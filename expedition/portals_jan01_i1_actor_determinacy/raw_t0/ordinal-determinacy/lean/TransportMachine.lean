import SieveInventory
import TransportMartin

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Boundary TA Search.Code Search.Code.Small Measure
variable {I J U V Q T H R L G F : Z}


namespace RM
open Sieve (Instr Run)

abbrev State := ℕ → ℕ
def set (s : State) (r n : ℕ) : State := fun i => if i = r then n else s i
@[simp] theorem here (s : State) (r n : ℕ) : set s r n r = n := by simp [set]
theorem other {i r : ℕ} (s : State) (n : ℕ) (ne : i ≠ r) : set s r n i = s i := ite_eq_right ne
def up (v : State) (r : ℕ) := fun i => if i = r then v i + 1 else v i
def down (v : State) (r : ℕ) := fun i => if i = r then v i - 1 else v i

inductive Cmd
  | add (r : ℕ)
  | test (r : ℕ) (yes no : Cmd)
  | branch (r : ℕ) (pos zero : Cmd)
  | cat (a b : Cmd)
  | loop (r : ℕ) (body : Cmd)
  | skip

infixr:60 " ;; " => Cmd.cat

inductive Exec (x : Z) : Cmd → State → State → Prop
  | add (v : State) (r : ℕ) : Exec x (.add r) v (up v r)
  | cat {a b v w z} : Exec x a v w → Exec x b w z → Exec x (a ;; b) v z
  | skip (v : State) : Exec x .skip v v
  | test {r v w a b} : Exec x (if bit x (v r) = 1 then a else b) v w →
      Exec x (.test r a b) v w
  | pos {r v w a b} : 0 < v r → Exec x a (down v r) w → Exec x (.branch r a b) v w
  | zero {r v w a b} : v r = 0 → Exec x b v w → Exec x (.branch r a b) v w
  | stop {r c v} : v r = 0 → Exec x (.loop r c) v v
  | more {r c v w z} : 0 < v r → Exec x c (down v r) w →
      Exec x (.loop r c) w z → Exec x (.loop r c) v z

def size : Cmd → ℕ
  | .skip => 2
  | .add _ => 1
  | .test _ a b | .branch _ a b => 1 + size a + size b
  | .cat a b => size a + size b
  | .loop _ c => 1 + size c

def code : Cmd → ℕ → ℕ → List Instr
  | .skip, p, t => [.dec 0 (p+1) t, .inc 0 t]
  | .add r, _, t => [.inc r t]
  | .branch r a b, p, t =>
    .dec r (p+1) (p+1+size a) :: (code a (p+1) t ++ code b (p+1+size a) t)
  | .test r a b, p, t =>
    .ask r (p+1) (p+1+size a) :: (code a (p+1) t ++ code b (p+1+size a) t)
  | .cat a b, p, t => code a p (p+size a) ++ code b (p+size a) t
  | .loop r c, p, t => .dec r (p+1) t :: code c (p+1) p

theorem length (c : Cmd) (p t : ℕ) : (code c p t).length = size c := by
  induction c generalizing p t <;> simp_all [code,size] <;> omega

def At (e : List Instr) (p : ℕ) (a : List Instr) :=
  ∀ i, ∀ u, a[i]? = some u → e[p+i]? = some u
theorem first {e p a t} (h : At e p (a::t)) : e[p]? = some a := h 0 a rfl
theorem rest {e p a t} (h : At e p (a::t)) : At e (p+1) t := by
  intro i u v
  rw [Nat.add_assoc,Nat.add_comm 1]
  exact h (i+1) u v
theorem split {e p a b} (h : At e p (a++b)) : At e p a ∧ At e (p+a.length) b := by
  constructor
  · intro i u v
    apply h
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp v).choose]
    exact v
  · intro i u v
    rw [Nat.add_assoc]
    apply h
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    exact v

theorem compile {c : Cmd} {v w : State} (run : Exec x c v w)
    {e : List Instr} {p t n : ℕ} (h : At e p (code c p t)) (endRun : Run (Real.stream x) e t w n) :
    Run (Real.stream x) e p v n := by
  induction run generalizing p t with
  | add => exact .inc (first h) endRun
  | cat _ _ a b =>
    obtain ⟨i,j⟩ := split h
    rw [length] at j
    exact a i (b j endRun)
  | @skip v =>
    by_cases k : 0 < v 0
    · apply Run.pos (first h) k
      apply Run.inc (first (rest h))
      have eq : up (down v 0) 0 = v := by
        funext i
        by_cases l : i = 0
        · subst i; simp [up,down]; omega
        · simp [up,down,l]
      exact show Run _ _ _ (up (down v 0) 0) _ from eq.symm ▸ endRun
    · exact .zero (first h) (by omega) endRun
  | test _ ih =>
    obtain ⟨a,b⟩ := split (rest h)
    rw [length] at b
    apply Run.ask (first h) ((Real.query _ _ _).mpr rfl)
    split <;> rename_i k
    · rw [ite_eq_left k] at ih; exact ih a endRun
    · rw [ite_eq_right k] at ih; exact ih b endRun
  | pos k _ ih => exact .pos (first h) k (ih (split (rest h)).1 endRun)
  | zero k _ ih =>
    have a := (split (rest h)).2
    rw [length] at a
    exact .zero (first h) k (ih a endRun)
  | stop k => exact .zero (first h) k endRun
  | more k _ _ a b => exact .pos (first h) k (a (rest h) (b h endRun))

end RM


end
end SieveTransport
