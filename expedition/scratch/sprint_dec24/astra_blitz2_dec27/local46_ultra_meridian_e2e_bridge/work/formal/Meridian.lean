import Init

/-! All scores are natural numbers. For finite sets of dyadic scores, use
one common positive scale and one common offset for both score tables.
Scale the error radius without the offset. -/

namespace Meridian

section Routing

variable {State Token Action Out : Type}

/-- Both estimates refer to the same state, token and action. -/
def Within (ε : Nat) (score approx : State → Token → Action → Nat) : Prop :=
  ∀ s t a, score s t a ≤ approx s t a + ε ∧ approx s t a ≤ score s t a + ε

/-- The reference action must win even against a rival given twice the error budget. -/
def Separated (ε : Nat) (score : State → Token → Action → Nat)
    (reference : State → Token → Action) : Prop :=
  ∀ s t a, a ≠ reference s t → score s t a + 2 * ε < score s t (reference s t)

def Maximal (score : State → Token → Action → Nat)
    (route : State → Token → Action) : Prop :=
  ∀ s t a, score s t a ≤ score s t (route s t)

/-- The conclusion holds for any tie rule used by the quantised selector. -/
theorem stable_action [DecidableEq Action]
    {ε : Nat} {score approx : State → Token → Action → Nat}
    {reference route : State → Token → Action}
    (margin : Separated ε score reference) (bounded : Within ε score approx)
    (best : Maximal approx route) (s : State) (t : Token) :
    route s t = reference s t := by
  cases decEq (route s t) (reference s t) with
  | isTrue h => exact h
  | isFalse h =>
    have hle : score s t (reference s t) ≤ score s t (route s t) + 2 * ε := by
      calc
        _ ≤ approx s t (reference s t) + ε := (bounded s t _).1
        _ ≤ approx s t (route s t) + ε := Nat.add_le_add_right (best s t _) ε
        _ ≤ score s t (route s t) + ε + ε := Nat.add_le_add_right (bounded s t _).2 ε
        _ = _ := by rw [Nat.two_mul, Nat.add_assoc]
    exact False.elim (Nat.not_lt_of_ge hle (margin s t _ h))

/-- One step emits an arbitrary value, which may itself be a list of bits. -/
def run (step : State → Action → State × Out) (route : State → Token → Action)
    (s : State) (xs : List Token) : State × List Out :=
  match xs with
  | [] => (s, [])
  | t :: ts =>
    let (next, y) := step s (route s t)
    let (final, ys) := run step route next ts
    (final, y :: ys)

theorem run_congr {reference route : State → Token → Action}
    (same : ∀ s t, route s t = reference s t) (step : State → Action → State × Out)
    (s : State) (xs : List Token) :
    run step route s xs = run step reference s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons t ts ih =>
    rw [run, run, same s t]
    exact congrArg (fun p : State × List Out => (p.1, (step s (reference s t)).2 :: p.2))
      (ih (step s (reference s t)).1)

/-- Equality of the final state and the entire trace, for every word including the empty word. -/
theorem router_margin_sound [DecidableEq Action]
    {ε : Nat} {score approx : State → Token → Action → Nat}
    {reference route : State → Token → Action}
    (margin : Separated ε score reference) (bounded : Within ε score approx)
    (best : Maximal approx route) (step : State → Action → State × Out)
    (s : State) (xs : List Token) :
    run step route s xs = run step reference s xs := by
  exact run_congr (stable_action margin bounded best) step s xs

end Routing

namespace Witness

/-- The first true token alone experiences an error. The suffix is all false. -/
def scores (tie : Bool) (_ : Bool) (token action : Bool) : Nat :=
  if token then
    if action then (if tie then 2 else 1) else 0
  else
    if action then 0 else 3

def rounded (_ : Bool) (token action : Bool) : Nat :=
  if token then 1 else if action then 0 else 3

def choose (f : Bool → Bool → Bool → Nat) (s t : Bool) : Bool :=
  decide (f s t false < f s t true)

def parity (s a : Bool) : Bool × Bool := (s ^^ a, s ^^ a)

theorem finite_witness (tie : Bool) :
    Within 1 (scores tie) rounded ∧
    Maximal (scores tie) (choose (scores tie)) ∧ Maximal rounded (choose rounded) ∧
    (∀ s a, scores tie s false a = rounded s false a) ∧
    (∀ s, scores tie s true true = scores tie s true false + (if tie then 2 else 1) ∧
      scores tie s true true ≤ scores tie s true false + 2 * 1 ∧
      choose (scores tie) s true = true ∧ choose rounded s true = false) := by
  unfold Within Maximal
  cases tie <;> decide

theorem zero_suffix (f : Bool → Bool → Bool → Nat)
    (hz : ∀ s, choose f s false = false) (s : Bool) (n : Nat) :
    run parity (choose f) s (List.replicate n false) = (s, List.replicate n s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, run, hz, List.replicate_succ]
    cases s
    · exact congrArg (fun p : Bool × List Bool => (p.1, false :: p.2)) ih
    · exact congrArg (fun p : Bool × List Bool => (p.1, true :: p.2)) ih

/-- One perturbed decision changes every output bit at every positive depth. -/
theorem divergence (tie : Bool) (n : Nat) :
    run parity (choose (scores tie)) false (true :: List.replicate n false) =
      (true, List.replicate (n+1) true) ∧
    run parity (choose rounded) false (true :: List.replicate n false) =
      (false, List.replicate (n+1) false) := by
  constructor
  · rw [run, List.replicate_succ (n := n) (a := true)]
    have h := zero_suffix (scores tie) (fun _ => rfl) true n
    cases tie <;> exact congrArg (fun p : Bool × List Bool => (p.1, true :: p.2)) h
  · rw [run, List.replicate_succ (n := n) (a := false)]
    exact congrArg (fun p : Bool × List Bool => (p.1, false :: p.2))
      (zero_suffix rounded (fun _ => rfl) false n)

end Witness

#print axioms stable_action
#print axioms run_congr
#print axioms router_margin_sound
#print axioms Witness.finite_witness
#print axioms Witness.zero_suffix
#print axioms Witness.divergence

namespace Scan

/-- An ordered action of block summaries. Commutativity is never assumed. -/
structure Family (S A : Type) where
  step : S → A → S
  merge : A → A → A
  law : ∀ s a b, step s (merge a b) = step (step s a) b

variable {S A : Type}

/-- Sequential execution of indices 0 through k-1. -/
def serial (F : Family S A) (f : Nat → A) (initial : S) : Nat → S
  | 0 => initial
  | k+1 => F.step (serial F f initial k) (f k)

/-- One up sweep computes the block summary. One down sweep sends an
incoming state to both children. The lookup gives each prefix by its
absolute end index. We count one level per merge or state update. -/
structure Plan (S A : Type) where
  summary : A
  lookup : S → Nat → S
  up : Nat
  down : Nat

def leaf (F : Family S A) (i : Nat) (a : A) : Plan S A :=
  ⟨a, fun s k => if k ≤ i then s else F.step s a, 0, 1⟩

def join (F : Family S A) (mid : Nat) (left right : Plan S A) : Plan S A :=
  ⟨F.merge left.summary right.summary,
   fun s k => if k ≤ mid then left.lookup s k else right.lookup (F.step s left.summary) k,
   max left.up right.up + 1, max left.down right.down + 1⟩

/-- Build a balanced block of width 2^d. The caller may pad f arbitrarily
beyond the word length. No valid prefix depends on the padding. -/
def tree (F : Family S A) (f : Nat → A) : Nat → Nat → Plan S A
  | 0, i => leaf F i (f i)
  | d+1, i => join F (i + 2^d) (tree F f d i) (tree F f d (i + 2^d))

theorem block_end (i d : Nat) : i + 2^(d+1) = i + 2^d + 2^d := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.add_assoc]

theorem summary_sound (F : Family S A) (f : Nat → A) (s : S) (d i : Nat) :
    F.step (serial F f s i) (tree F f d i).summary = serial F f s (i + 2^d) := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    rw [tree, block_end]
    exact (F.law _ _ _).trans (by rw [ih i, ih (i + 2^d)])

theorem lookup_sound (F : Family S A) (f : Nat → A) (s : S) (d i k : Nat)
    (lo : i ≤ k) (hi : k ≤ i + 2^d) :
    (tree F f d i).lookup (serial F f s i) k = serial F f s k := by
  induction d generalizing i with
  | zero =>
    change (if k ≤ i then serial F f s i else F.step (serial F f s i) (f i)) = _
    cases Nat.lt_or_ge i k with
    | inl h =>
      rw [ite_eq_right (Nat.not_le_of_gt h)]
      exact congrArg (serial F f s) (Nat.le_antisymm h hi)
    | inr h =>
      rw [ite_eq_left h]
      exact congrArg (serial F f s) (Nat.le_antisymm lo h)
  | succ d ih =>
    rw [block_end] at hi
    rw [tree]
    unfold join
    dsimp only
    cases Nat.lt_or_ge (i + 2^d) k with
    | inl h =>
      rw [ite_eq_right (Nat.not_le_of_gt h), summary_sound]
      exact ih _ (Nat.le_of_lt h) hi
    | inr h =>
      rw [ite_eq_left h]
      exact ih _ lo h

/-- Least depth of a complete binary tree covering n tokens, zero for n = 0. -/
def levels : Nat → Nat
  | 0 => 0
  | n+1 => if n+1 ≤ 2^(levels n) then levels n else levels n + 1

theorem levels_ceil_log (n : Nat) :
    n ≤ 2^(levels n) ∧ ∀ j : Nat, n ≤ 2^j → levels n ≤ j := by
  induction n with
  | zero => exact ⟨Nat.zero_le _, fun j _ => Nat.zero_le j⟩
  | succ n ih =>
    rw [levels]
    cases Nat.lt_or_ge (2^(levels n)) (n+1) with
    | inl h =>
      rw [ite_eq_right (Nat.not_le_of_gt h)]
      constructor
      · rw [Nat.pow_succ, Nat.mul_two]
        exact Nat.add_le_add ih.1 (Nat.pow_pos (by decide))
      · intro j hj
        apply Nat.lt_of_not_le
        intro hle
        exact Nat.not_le_of_gt h (Nat.le_trans hj (Nat.pow_le_pow_right (by decide) hle))
    | inr h =>
      rw [ite_eq_left h]
      exact ⟨h, fun j hj => ih.2 j (Nat.le_trans (Nat.le_succ n) hj)⟩

theorem tree_levels (F : Family S A) (f : Nat → A) (d i : Nat) :
    (tree F f d i).up = d ∧ (tree F f d i).down = d+1 := by
  induction d generalizing i with
  | zero => exact ⟨rfl, rfl⟩
  | succ d ih =>
    rw [tree]
    unfold join
    dsimp only
    rw [(ih i).1, (ih (i + 2^d)).1, (ih i).2, (ih (i + 2^d)).2,
      Nat.max_eq_right (Nat.le_refl _), Nat.max_eq_right (Nat.le_refl _)]
    exact ⟨rfl, rfl⟩

def scan (F : Family S A) (f : Nat → A) (n : Nat) := tree F f (levels n) 0

theorem parallel_depth (F : Family S A) (f : Nat → A) (n : Nat) :
    (scan F f n).up + (scan F f n).down = 2 * levels n + 1 := by
  unfold scan
  have h := tree_levels F f (levels n) 0
  rw [h.1, h.2, Nat.two_mul, Nat.add_assoc]

theorem all_prefixes (F : Family S A) (f : Nat → A) (s : S) (n k : Nat)
    (hk : k ≤ n) : (scan F f n).lookup s k = serial F f s k := by
  have h : k ≤ 0 + 2^(levels n) := by
    rw [Nat.zero_add]
    exact Nat.le_trans hk (levels_ceil_log n).1
  exact lookup_sound F f s (levels n) 0 k (Nat.zero_le k) h

#print axioms block_end
#print axioms summary_sound
#print axioms lookup_sound
#print axioms levels_ceil_log
#print axioms tree_levels
#print axioms parallel_depth
#print axioms all_prefixes

/-- Associativity as observed by every initial state. -/
theorem associative_action (F : Family S A) (s : S) (a b c : A) :
    F.step s (F.merge (F.merge a b) c) = F.step s (F.merge a (F.merge b c)) := by
  rw [F.law, F.law, F.law, F.law]

/-- A context independent router admits parallel evaluation. The decoder
maps an action index to a member of the fixed primitive library. -/
theorem routed_prefix {Token Action : Type} [DecidableEq Action]
    {ε : Nat} {score approx : Unit → Token → Action → Nat}
    {reference route : Unit → Token → Action}
    (margin : Separated ε score reference) (bounded : Within ε score approx)
    (best : Maximal approx route) (F : Family S A) (decode : Action → A)
    (tokens : Nat → Token) (s : S) (n k : Nat) (hk : k ≤ n) :
    (scan F (fun j => decode (route () (tokens j))) n).lookup s k =
      serial F (fun j => decode (reference () (tokens j))) s k := by
  rw [all_prefixes F _ _ _ _ hk]
  clear hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [serial, serial, ih, stable_action margin bounded best]

/-- A pointer block is a table of destinations, composed in encounter order. -/
def maps (X : Type) : Family X (X → X) where
  step x f := f x
  merge f g x := g (f x)
  law _ _ _ := rfl

theorem pointer_prefix {m : Nat} (f : Nat → Fin m → Fin m) (s : Fin m) (n k : Nat)
    (hk : k ≤ n) :
    (scan (maps (Fin m)) f n).lookup s k = serial (maps (Fin m)) f s k :=
  all_prefixes _ _ _ _ _ hk

/-- An element of the permutation group on five points. -/
structure Perm5 where
  forward : Fin 5 → Fin 5
  inverse : Fin 5 → Fin 5
  left : ∀ x, inverse (forward x) = x
  right : ∀ x, forward (inverse x) = x

def s5 : Family (Fin 5) Perm5 where
  step x p := p.forward x
  merge p q := {
    forward := fun x => q.forward (p.forward x)
    inverse := fun x => p.inverse (q.inverse x)
    left := fun x => (congrArg p.inverse (q.left _)).trans (p.left x)
    right := fun x => (congrArg q.forward (p.right _)).trans (q.right x)
  }
  law _ _ _ := rfl

/-- Testing all five starting points recovers the full permutation. -/
theorem permutation_prefix (f : Nat → Perm5) (x : Fin 5) (n k : Nat) (hk : k ≤ n) :
    (scan s5 f n).lookup x k = serial s5 f x k :=
  all_prefixes _ _ _ _ _ hk

def parity : Family Bool Bool := ⟨Bool.xor, Bool.xor, fun s a b => (Bool.xor_assoc s a b).symm⟩

abbrev Boundary := Bool × Bool × Bool × Bool

def add (a b : Boundary) : Boundary :=
  (a.1 ^^ b.1, a.2.1 ^^ b.2.1, a.2.2.1 ^^ b.2.2.1, a.2.2.2 ^^ b.2.2.2)

def boundary : Family Boundary Boundary where
  step := add
  merge := add
  law s a b := by
    unfold add
    dsimp only
    rw [Bool.xor_assoc, Bool.xor_assoc, Bool.xor_assoc, Bool.xor_assoc]

theorem boundary_prefix (f : Nat → Boundary) (s : Boundary) (n k : Nat) (hk : k ≤ n) :
    (scan boundary f n).lookup s k = serial boundary f s k :=
  all_prefixes _ _ _ _ _ hk

/-- Each column is a transition table on the two possible input carries. -/
def carry (digits : Fin 10 × Fin 10) (cin : Bool) : Bool :=
  decide (10 ≤ digits.1.val + digits.2.val + (if cin then 1 else 0))

theorem carry_prefix (f : Nat → Fin 10 × Fin 10) (n k : Nat) (hk : k ≤ n) :
    (scan (maps Bool) (fun j => carry (f j)) n).lookup false k =
      serial (maps Bool) (fun j => carry (f j)) false k :=
  all_prefixes _ _ _ _ _ hk

#print axioms associative_action
#print axioms routed_prefix
#print axioms pointer_prefix
#print axioms permutation_prefix
#print axioms boundary_prefix
#print axioms carry_prefix

end Scan

namespace Table

abbrev Row := Nat × List Nat
abbrev Result := Option (Nat × Nat × Bool)

/-- Score, earliest winning index and a unique maximum flag. -/
def insert (x : Nat) : Result → Result
  | none => some (x, 0, true)
  | some (m, j, b) =>
    if x < m then some (m, j + 1, b) else some (x, 0, decide (m < x))

def rank : List Nat → Result
  | [] => none
  | x :: xs => insert x (rank xs)

def valid (xs : List Nat) : Result → Prop
  | none => xs = []
  | some (m, i, b) =>
    ∃ h : i < xs.length, xs[i] = m ∧
    ∀ j (hj : j < xs.length), xs[j] ≤ m ∧ (b = true → j ≠ i → xs[j] < m)

theorem rank_valid (xs : List Nat) : valid xs (rank xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [rank]
    cases he : rank xs with
    | none =>
      rw [he] at ih
      change xs = [] at ih
      subst xs
      refine ⟨Nat.zero_lt_succ _, rfl, ?_⟩
      intro j hj
      have hz : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
      subst j
      exact ⟨Nat.le_refl x, fun _ h => False.elim (h rfl)⟩
    | some p =>
      obtain ⟨m, i, b⟩ := p
      rw [he] at ih
      obtain ⟨hi, hm, hu⟩ := ih
      rw [insert]
      cases Nat.lt_or_ge x m with
      | inl h =>
        rw [ite_eq_left h]
        refine ⟨Nat.succ_lt_succ hi, hm, ?_⟩
        intro j hj
        cases j with
        | zero => exact ⟨Nat.le_of_lt h, fun _ _ => h⟩
        | succ j =>
          have u := hu j (Nat.lt_of_succ_lt_succ hj)
          exact ⟨u.1, fun hb hn => u.2 hb (fun eq => hn (congrArg Nat.succ eq))⟩
      | inr h =>
        rw [ite_eq_right (Nat.not_lt_of_ge h)]
        refine ⟨Nat.zero_lt_succ _, rfl, ?_⟩
        intro j hj
        cases j with
        | zero => exact ⟨Nat.le_refl x, fun _ hn => False.elim (hn rfl)⟩
        | succ j =>
          have u := hu j (Nat.lt_of_succ_lt_succ hj)
          exact ⟨Nat.le_trans u.1 h, fun hb _ => Nat.lt_of_le_of_lt u.1 (of_decide_eq_true hb)⟩

def chosen (scores : List Nat) : Nat :=
  match rank scores with
  | none => 0
  | some (_, i, _) => i

def accepts (row : Row) : Bool :=
  match rank row.2 with
  | some (_, i, true) => decide (i = row.1)
  | some (_, _, false) => false
  | none => false

def check : List Row → Bool
  | [] => true
  | row :: rows => accepts row && check rows

theorem strict_winner (row : Row) (h : accepts row = true) :
    chosen row.2 = row.1 ∧
    ∃ p : row.1 < row.2.length,
      ∀ j (hj : j < row.2.length), j ≠ row.1 → row.2[j] < row.2[row.1] := by
  have hv := rank_valid row.2
  unfold accepts at h
  unfold chosen
  cases he : rank row.2 with
  | none =>
    rw [he] at h
    contradiction
  | some p =>
    obtain ⟨m, i, b⟩ := p
    rw [he] at h hv
    cases b with
    | false => contradiction
    | true =>
      have eq : i = row.1 := of_decide_eq_true h
      subst i
      obtain ⟨hi, hm, hu⟩ := hv
      refine ⟨rfl, hi, ?_⟩
      intro j hj hn
      rw [hm]
      exact (hu j hj).2 rfl hn

theorem check_at (rows : List Row) (h : check rows = true) (t : Fin rows.length) :
    accepts (rows.get t) = true := by
  induction rows with
  | nil => exact False.elim (Nat.not_lt_zero _ t.isLt)
  | cons row rows ih =>
    rw [check] at h
    cases hr : accepts row with
    | false =>
      rw [hr] at h
      contradiction
    | true =>
      rw [hr] at h
      obtain ⟨i, hi⟩ := t
      cases i with
      | zero => exact hr
      | succ j => exact ih h ⟨j, Nat.lt_of_succ_lt_succ hi⟩

/-- The chosen route reads only the scores. Reference indices enter the
checker and specification, never the selector. Tokens index table rows. -/
theorem sound {State Out : Type} (rows : List Row) (h : check rows = true)
    (step : State → Nat → State × Out) (init : State) (xs : List (Fin rows.length)) :
    run step (fun _ t => chosen (rows.get t).2) init xs =
      run step (fun _ t => (rows.get t).1) init xs :=
  run_congr (fun _ t => (strict_winner _ (check_at rows h t)).1) step init xs

example : check [(1, [2, 5, 3]), (0, [9, 4])] = true := by decide
example : check [(0, [1, 1])] = false := by decide
example : check [(1, [2, 1])] = false := by decide
example : check [(2, [1, 2])] = false := by decide
example : check [(0, [])] = false := by decide

#print axioms rank_valid
#print axioms strict_winner
#print axioms check_at
#print axioms sound

end Table
end Meridian
