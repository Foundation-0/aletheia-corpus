import Init

/- Mixed Hamming spaces. The two entries of a profile count all changes
   and changes in ternary positions, respectively. -/
namespace Mixed
set_option linter.unusedSimpArgs false

private theorem distrib (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem assoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ b, Nat.mul_add]

private theorem leftComm (a b c : Nat) : a*(b*c) = b*(a*c) := by
  rw [← assoc, Nat.mul_comm a, assoc]

private theorem subBack {a b : Nat} (h : b ≤ a) : a-b+b = a := by
  induction h with
  | refl => rw [Nat.sub_self,Nat.zero_add]
  | @step n h ih =>
    have p : n.succ-b = (n-b).succ := by
      obtain ⟨k,hk⟩ := Nat.le.dest h
      subst n
      clear ih h
      induction b with
      | zero => rfl
      | succ b hb => rw [Nat.succ_add,Nat.succ_sub_succ,Nat.succ_sub_succ]; exact hb
    rw [p,Nat.succ_add,ih]

private theorem cancel {x y z : Nat} (h : x + z ≤ y + z) : x ≤ y := by
  induction z with
  | zero => exact h
  | succ z ih => exact ih (Nat.le_of_succ_le_succ h)

private theorem cancelEq {x y z : Nat} (h : x + z = y + z) : x = y :=
  Nat.le_antisymm (cancel (Nat.le_of_eq h)) (cancel (Nat.le_of_eq h.symm))

private theorem minus {a b c : Nat} (h : a+b ≤ c) : a ≤ c-b := by
  apply cancel (z := b)
  rw [subBack (Nat.le_trans (Nat.le_add_left b a) h)]
  exact h

private theorem subLe (a b : Nat) : a-b ≤ a := by
  induction b with
  | zero => exact Nat.le_refl _
  | succ b ih =>
    rw [Nat.sub_succ]
    cases h : a-b with
    | zero => exact Nat.zero_le _
    | succ k => rw [h] at ih; exact Nat.le_of_lt ih

private theorem addFlip (a b c : Nat) : a+(b+c)=b+(a+c) := Nat.add_left_comm _ _ _

local macro "arrange" : tactic => `(tactic|
  (try simp only [-eq_self, Nat.add_zero,Nat.zero_add,Nat.add_assoc,Nat.add_comm,
          Nat.add_left_comm,Nat.mul_zero,Nat.zero_mul,Nat.mul_one,Nat.one_mul,
          distrib,Nat.mul_add,assoc,Nat.mul_comm,leftComm])
  <;> first | rfl | exact Nat.le_refl _ | assumption)

private def total {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  match xs with
  | [] => 0
  | x::ys => f x + total ys f

variable {α β : Type}

private theorem mapSum (xs : List α) (g : α → β) (f : β → Nat) :
    total (xs.map g) f = total xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,total,total,ih]

private theorem appendSum (xs ys : List α) (f : α → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => rw [List.nil_append,total,Nat.zero_add]
  | cons x xs ih => rw [List.cons_append,total,total,ih,Nat.add_assoc]

private theorem addSum (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [total,ih,total,total]; arrange

private theorem scale (xs : List α) (k : Nat) (f : α → Nat) :
    total xs (fun x => k * f x) = k * total xs f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [total,ih,total,Nat.mul_add]

private theorem scaleR (xs : List α) (k : Nat) (f : α → Nat) :
    total xs (fun x => f x * k) = total xs f * k := by
  induction xs with
  | nil => exact (Nat.zero_mul k).symm
  | cons x xs ih => rw [total,ih,total,distrib]

private theorem constant (xs : List α) (k : Nat) :
    total xs (fun _ => k) = xs.length * k := by
  induction xs with
  | nil => exact (Nat.zero_mul k).symm
  | cons x xs ih => rw [total,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

private theorem mono (xs : List α) {f g : α → Nat} (h : ∀ x, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (h x) ih

private theorem same (xs : List α) {f g : α → Nat} (h : ∀ x, f x = g x) :
    total xs f = total xs g :=
  Nat.le_antisymm (mono xs (fun x => Nat.le_of_eq (h x)))
    (mono xs (fun x => Nat.le_of_eq (h x).symm))

private theorem swap (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => exact (constant ys 0).symm
  | cons x xs ih =>
    change total ys (f x) + _ = total ys (fun y => f x y + total xs (fun z => f z y))
    rw [ih,addSum]

inductive Shape where
  | endPt
  | two (s : Shape)
  | three (s : Shape)

inductive Digit where
  | a | b | c

open Shape Digit

def Word : Shape → Type
  | endPt => Unit
  | two s => Bool × Word s
  | three s => Digit × Word s

def deg : Shape → Nat
  | endPt => 0
  | two s => deg s + 1
  | three s => deg s + 2

def size : Shape → Nat
  | endPt => 1
  | two s => size s * 2
  | three s => size s * 3

private def diff2 : Bool → Bool → Nat
  | true, true | false, false => 0
  | _, _ => 1

private def diff3 : Digit → Digit → Nat
  | a,a | b,b | c,c => 0
  | _, _ => 1

def dist : (s : Shape) → Word s → Word s → Nat
  | endPt, _, _ => 0
  | two s, (i,x), (j,y) => dist s x y + diff2 i j
  | three s, (i,x), (j,y) => dist s x y + diff3 i j

def ternary : (s : Shape) → Word s → Word s → Nat
  | endPt, _, _ => 0
  | two s, (_,x), (_,y) => ternary s x y
  | three s, (i,x), (j,y) => ternary s x y + diff3 i j

private def points : (s : Shape) → List (Word s)
  | endPt => [()]
  | two s => (points s).map (Prod.mk false) ++ (points s).map (Prod.mk true)
  | three s => (points s).map (Prod.mk a) ++ (points s).map (Prod.mk b) ++ (points s).map (Prod.mk c)

private def near : (s : Shape) → Word s → List (Word s)
  | endPt, _ => []
  | two s, (i,x) => (!i,x) :: (near s x).map (Prod.mk i)
  | three s, (a,x) => (b,x) :: (c,x) :: (near s x).map (Prod.mk a)
  | three s, (b,x) => (c,x) :: (a,x) :: (near s x).map (Prod.mk b)
  | three s, (c,x) => (a,x) :: (b,x) :: (near s x).map (Prod.mk c)

private theorem pointCount (s : Shape) : (points s).length = size s := by
  induction s with
  | endPt => rfl
  | two s ih | three s ih =>
    simp only [-eq_self,Word,points,List.length_append,List.length_map,ih,size,
        Nat.mul_succ,Nat.mul_zero,Nat.zero_add]
    rfl

private theorem degree (s : Shape) (x : Word s) : (near s x).length = deg s := by
  induction s with
  | endPt => rfl
  | two s ih | three s ih =>
    obtain ⟨i,y⟩ := x
    cases i <;> simp only [-eq_self,Word,near,List.length_cons,List.length_map,ih,deg] <;> rfl

#print axioms points
#print axioms near
#print axioms points.eq_2
#print axioms Word.eq_2
#print axioms List.length_map
#print axioms List.length_append
#print axioms deg
#print axioms size
#print axioms dist
#print axioms total
#print axioms mapSum
#print axioms constant
#print axioms swap
#print axioms Word
#print axioms deg.eq_2
#print axioms Nat.mul_succ
