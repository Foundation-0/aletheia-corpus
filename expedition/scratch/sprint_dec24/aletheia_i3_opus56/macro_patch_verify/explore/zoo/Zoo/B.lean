namespace ZooB
structure S (α : Type) [Add α] where
  a : α
  b : Nat
  pos : b > 0
structure Hyp (n : Nat) : Prop where
  lo : n > 10
  hi : n < 5
class Law (α : Type) extends Add α where
  comm : ∀ x y : α, x + y = y + x
inductive T | leaf (n : Nat) | node (l r : T) deriving Repr, BEq, DecidableEq, Hashable, Inhabited
inductive Rose | mk (n : Nat) (l : List Rose)
inductive C | red | green | blue deriving Repr, DecidableEq, BEq, Ord, ReflBEq, LawfulBEq
inductive Ev : Nat → Prop | zero : Ev 0 | step (n : Nat) (h : Ev n) : Ev (n + 2)
mutual
inductive EvM : Nat → Prop | zero : EvM 0 | s (n) : OdM n → EvM (n+1)
inductive OdM : Nat → Prop | s (n) : EvM n → OdM (n+1)
end
def size : T → Nat | .leaf n => n | .node l r => size l + size r
def ov : Nat → Nat → Nat | 0, _ => 1 | _, 0 => 2 | n, m => n + m
def two : Nat → Nat | 0 => 7 | 1 => 8 | _ => 9
def wf (n : Nat) : Nat := if h : n < 2 then n else wf (n / 2)
termination_by n
decreasing_by omega
def gcd' (a b : Nat) : Nat := if h : b = 0 then a else gcd' b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (by omega)
def dead (n : Nat) (h : n < 5) : Fin 5 := if h2 : n > 10 then ⟨n + 100, by omega⟩ else ⟨n, h⟩
def vac (n : Nat) (h1 : n > 10) (h2 : n < 5) : { x : Nat // x = n + 1 } := ⟨n, by omega⟩
theorem szp : size (.node (.leaf 1) (.leaf 2)) = 3 := by simp [size]
theorem ovp (n : Nat) : ov (n+1) 0 = 2 := by simp [ov]
theorem ovp2 (n : Nat) : ov (n+1) (n+1) = 2*n+2 := by simp [ov]; omega
theorem twp : two 5 = 9 := by simp [two]
theorem twu (n : Nat) : two (n+2) = 9 := by unfold two; rfl
theorem wfp : wf 1 = 1 := by unfold wf; simp
theorem wfs : wf 1 = 1 := by simp [wf]
theorem ind (t : T) : size t = size t := by induction t using size.induct <;> rfl
theorem find (n m : Nat) : ov n m > 0 ∨ True := by fun_cases ov n m <;> simp
theorem evi (n : Nat) (h : Ev n) : n % 2 = 0 := by induction h with | zero => rfl | step n h ih => omega
theorem evr : ∀ n, Ev n → n % 2 = 0 | _, .zero => rfl | _, .step n h => by have := evr n h; omega
theorem spl (x : Option Nat) : (match x with | none => 0 | some n => n) ≥ 0 := by split <;> simp
theorem lists (l : List Nat) : (l.map id).length = l.length := by simp [List.map, List.length]
theorem inje (n m : Nat) (h : T.leaf n = T.leaf m) : n = m := by injection h
theorem hp (n : Nat) (h : n > 3) : ∃ f : Fin 10, f.val = 3 := ⟨⟨3, by omega⟩, rfl⟩
@[ext] structure P where
  x : Nat
  y : Nat
@[simp] theorem simpiff (p : Prop) (h : p) : (p ∧ True) = p := by simp
@[simp] theorem simpp (n : Nat) (h : n > 0) : (n != 0) = true := by simp; omega
theorem useS (n : Nat) (h : n > 0) : (n != 0) = true := by simp [h]
instance : Std.Commutative (α := Nat) (fun a b => a + b) := ⟨Nat.add_comm⟩
instance (n : Nat) [h : NeZero n] : Nonempty (Fin n) := ⟨⟨0, by have := h.out; omega⟩⟩
theorem find2 (t : T) : size t = size t := by fun_induction size t <;> rfl
def anon : Fin 5 → Fin 6 := fun ⟨n, h⟩ => ⟨n, by omega⟩
private def pf (n : Nat) (h : n > 3) : Fin n := ⟨2, by omega⟩
example (n : Nat) (h : n > 3) : n > 2 := by omega
theorem whr (n : Nat) (h : n > 3) : n > 1 := helper n h where
  helper (m : Nat) (hm : m > 3) : m > 1 := by omega
theorem letr (n : Nat) (h : n > 3) : n > 1 := by
  let rec go (m : Nat) (hm : m > 3) : m > 1 := by omega
  exact go n h
opaque op : Nat → Nat
theorem gr (a b : Nat) (h : a = b) (h' : b = 3) : a = 3 := by grind
theorem bvd (x y : BitVec 8) : x + y = y + x := by exact BitVec.add_comm x y
theorem cond (n : Nat) : (if n = 0 then 1 else 2) > 0 := by split <;> decide
theorem dead2 (n : Nat) (h1 : n > 10) (h2 : n < 20) : n ≠ 5 := by
  intro h; subst h; exact absurd h1 (by decide)
end ZooB
