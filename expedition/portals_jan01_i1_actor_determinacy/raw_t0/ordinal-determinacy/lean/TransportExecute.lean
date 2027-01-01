import SieveInventory
import TransportRecursive

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Boundary TA Search.Code Search.Code.Small Measure
variable {I J U V Q T H L G F : Z}


namespace RM
open Sieve (Instr Run)

variable {u d : ℕ → ℕ} {e : List Instr} {p m n : ℕ}

def act (y : Z) : Instr → ℕ → ℕ
  | .halt,m => Nat.pair 0 (get 0 m)
  | .inc r t,m => Nat.pair 1 (Nat.pair t (put r (get r m + 1) m))
  | .dec r a b,m => Nat.pair 1 (if get r m = 0 then Nat.pair b m
      else Nat.pair a (put r (get r m).pred m))
  | .ask r a b,m => Nat.pair 1 (Nat.pair (if bit y (get r m) = 1 then a else b) m)

def fetch : List Instr → ℕ → Instr
  | [],_ => .halt
  | h::_,0 => h
  | _::t,n+1 => fetch t n

theorem fetch_at {l : Instr} (h : e[p]? = some l) : fetch e p = l := by
  induction e generalizing p with
  | nil => simp at h
  | cons a s ih =>
    cases p with
    | zero => exact Option.some.inj h
    | succ p => exact ih h

def tick (y : Z) (e : List Instr) (s : ℕ) := act y (fetch e s.unpair.1) s.unpair.2
def step (y : Z) (e : List Instr) (s : ℕ) := (tick y e s).unpair.2
def tag (y : Z) (e : List Instr) (s : ℕ) := (tick y e s).unpair.1

theorem actR (h : R y d) (l : Instr) : R y (fun i => act y l (d i)) := by
  cases l with
  | halt => exact (R.const y 0).pair (getR h 0)
  | inc r t => exact (R.const y 1).pair ((R.const y t).pair (putR h (getR h r).succ r))
  | dec r a b =>
    exact (R.const y 1).pair (R.cond 0 (getR h r) ((R.const y b).pair h)
      ((R.const y a).pair (putR h (getR h r).pred r)))
  | ask r a b =>
    exact (R.const y 1).pair ((R.cond 1 (getR h r).ask (R.const y a) (R.const y b)).pair h)

theorem fetchR (h : R y u) (g : R y d) (e : List Instr) :
    R y (fun i => act y (fetch e (u i)) (d i)) := by
  induction e generalizing u with
  | nil => exact actR g .halt
  | cons a t ih =>
    have q := R.cond 0 h (actR g a) (ih h.pred)
    apply Nat.RecursiveIn.of_eq_tot q
    intro i
    apply Part.mem_some_iff.mpr
    dsimp only
    cases u i <;> simp [fetch]

theorem tickR (y : Z) (e : List Instr) : R y (tick y e) :=
  fetchR (R.identity y).left (R.identity y).right e

def Represents (v : State) (m : ℕ) := ∀ i, get i m = v i
theorem Represents.change {v : State} (h : Represents v m) (r n : ℕ) :
    Represents (set v r n) (put r n m) := by
  intro i
  rw [get_put,h,set]

def Stops (y : Z) (e : List Instr) (s n : ℕ) :=
  ∃ t : ℕ, tick y e ((step y e)^[t] s) = Nat.pair 0 n ∧
    ∀ j < t, tag y e ((step y e)^[j] s) = 1

theorem next {s z : ℕ} (a : tick y e s = Nat.pair 1 z) (b : Stops y e z n) :
    Stops y e s n := by
  obtain ⟨t,d,k⟩ := b
  have h : step y e s = z := by rw [step,a,Nat.unpair_pair]
  refine ⟨t+1,by rw [Function.iterate_succ_apply,h,d],?_⟩
  intro j l
  cases j with
  | zero => rw [Function.iterate_zero_apply,tag,a,Nat.unpair_pair]
  | succ j => rw [Function.iterate_succ_apply,h]; exact k j (by omega)

theorem execute {v : State} (h : Run (Real.stream y) e p v n) (t : Represents v m) :
    Stops y e (Nat.pair p m) n := by
  induction h generalizing m with
  | halt l =>
    refine ⟨0,?_,by intro j h; omega⟩
    rw [Function.iterate_zero_apply,tick,Nat.unpair_pair,fetch_at l,act,t 0]
  | @inc i v r p b a _ ih =>
    apply next (z := Nat.pair p (put r (v r + 1) m))
    · rw [tick,Nat.unpair_pair,fetch_at a,act,t r]
    apply ih
    intro j
    rw [get_put,t j]
    dsimp only
    split <;> subst_vars <;> rfl
  | @pos i v r p q b a k _ ih =>
    apply next (z := Nat.pair p (put r (v r).pred m))
    · rw [tick,Nat.unpair_pair,fetch_at a,act,t r,ite_eq_right k.ne']
    apply ih
    intro j
    rw [get_put,t j]
    dsimp only
    split <;> subst_vars <;> rfl
  | zero l z _ ih =>
    apply next _ (ih t)
    rw [tick,Nat.unpair_pair,fetch_at l,act,t,z,ite_eq_left rfl]
  | ask l z _ ih =>
    apply next _ (ih t)
    rw [tick,Nat.unpair_pair,fetch_at l,act,t,(Real.query _ _ _).mp z]
end RM


end
end SieveTransport
