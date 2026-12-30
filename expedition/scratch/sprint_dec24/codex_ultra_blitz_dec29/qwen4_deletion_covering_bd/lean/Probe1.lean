import Init

-- Test 1: decide on forall/exists over Fin inline
example : (∀ i : Fin 3, i.val < 3) := by decide
example : (∃ i : Fin 3, i.val = 2) := by decide
example : ¬ (∃ i : Fin 3, i.val = 5) := by decide

-- Test 2: List.finRange
#eval List.finRange 4
#check List.finRange

-- Test 3: List.all / List.any existence
#check List.all
#check List.any

-- Test 4: Nat bitwise
#eval (5 >>> 1) % 2
#eval (0b1011 >>> 2) % 2

-- Test 5: custom Decidable instance on a def
def MyProp (n : Nat) : Prop := ∀ i : Fin n, i.val < n

instance (n : Nat) : Decidable (MyProp n) :=
  inferInstanceAs (Decidable (∀ i : Fin n, i.val < n))

example : MyProp 5 := by decide

-- Test 6: DecidableEq for Fin k → Bool via forall
def funcEq {k : Nat} (f g : Fin k → Bool) : Bool :=
  (List.finRange k).all (fun i => f i == g i)

instance (k : Nat) : DecidableEq (Fin k → Bool) :=
  fun f g =>
    if h : ∀ i : Fin k, f i = g i then
      isTrue (funext h)
    else
      isFalse (fun heq => h (fun i => congrFun heq i))

example : (fun _ : Fin 3 => true) = (fun _ : Fin 3 => true) := by decide
example : ¬ ((fun _ : Fin 3 => true) = (fun _ : Fin 3 => false)) := by decide
