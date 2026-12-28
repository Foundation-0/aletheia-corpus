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

def rounded (tie : Bool) (_ : Bool) (token action : Bool) : Nat :=
  if token then (if action && !tie then 0 else 1) else if action then 0 else 3

def choose (f : Bool → Bool → Bool → Nat) (s t : Bool) : Bool :=
  decide (f s t false < f s t true)

def parity (s a : Bool) : Bool × Bool := (s ^^ a, s ^^ a)

theorem finite_witness (tie : Bool) :
    Within 1 (scores tie) (rounded tie) ∧
    Maximal (scores tie) (choose (scores tie)) ∧ Maximal (rounded tie) (choose (rounded tie)) ∧
    (∀ s a, scores tie s false a = rounded tie s false a) ∧
    (∀ s, rounded false s true true < rounded false s true false) ∧
    (∀ s, scores tie s true true = scores tie s true false + (if tie then 2 else 1) ∧
      scores tie s true true ≤ scores tie s true false + 2 * 1 ∧
      choose (scores tie) s true = true ∧ choose (rounded tie) s true = false) := by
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
    run parity (choose (rounded tie)) false (true :: List.replicate n false) =
      (false, List.replicate (n+1) false) := by
  constructor
  · rw [run, List.replicate_succ (n := n) (a := true)]
    have h := zero_suffix (scores tie) (fun _ => rfl) true n
    cases tie <;> exact congrArg (fun p : Bool × List Bool => (p.1, true :: p.2)) h
  · rw [run, List.replicate_succ (n := n) (a := false)]
    have h := zero_suffix (rounded tie) (fun _ => rfl) false n
    cases tie <;> exact congrArg (fun p : Bool × List Bool => (p.1, false :: p.2)) h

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

namespace Images
set_option maxRecDepth 4096
set_option maxHeartbeats 10000000
noncomputable def t0s0b0 : List Meridian.Table.Row := [
(8, [4497624772014302, 4496647434057708, 4496658724790545, 4498322772680961, 4497097046724511, 4497287580093481, 4498142594212541, 4500919929549149, 4500171339853893, 4511811682597986, 4496517620143947, 4497516359528089, 4497824762767849]),
(0, [4512585682255570, 4497939376976405, 4495905208457998, 4497128713223561, 4499829859117510, 4498867737017751, 4496003099673708, 4496440101067203, 4497718627852311, 4496938472628174, 4501419007951116, 4497663808847851, 4497996458400841]),
(0, [4512637595768947, 4497122253993116, 4498840783541957, 4495576939009758, 4497562833857089, 4500361887519759, 4498451638912280, 4498759623233107, 4497723513255867, 4497454078120715, 4496723196057579, 4497429003960944, 4500016231556131]),
(5, [4499370917266716, 4497588728827169, 4498095285246184, 4496830016851565, 4500923922166521, 4512727675781282, 4501993092279066, 4497572991838814, 4497770987368665, 4497859061350436, 4496731258086555, 4497301293108912, 4498488594440377]),
(11, [4498577598057592, 4498203811760039, 4496328457659127, 4496633265351318, 4497847103765362, 4497492418879695, 4497747770671903, 4497150081202050, 4499010017859712, 4497200681762791, 4501668305824820, 4512605339275512, 4501087553188376]),
(0, [4512717586684073, 4497343376881001, 4496496947938735, 4499518293438695, 4498815725494682, 4498944476908510, 4496318531346191, 4496995084965785, 4497517376066819, 4497448154241925, 4498934941360060, 4497111614719391, 4500923534580796]),
(0, [4511997647112524, 4497022013154745, 4496311092852800, 4496334453932964, 4499228409042469, 4496510392399834, 4499956478696202, 4495924873948099, 4498194240570564, 4496300417710336, 4498669838650142, 4496284857349333, 4496175289352438]),
(3, [4498057474920889, 4500490036872932, 4500083649444177, 4512153108728558, 4496686777220673, 4496382542608335, 4499286582291252, 4497363736387561, 4497211314542535, 4497640923623299, 4497684252684807, 4497223547470387, 4497133482411665]),
(0, [4512721567375151, 4498352725830036, 4496539790406083, 4499806243907930, 4497681970650533, 4497290115280172, 4496077837221034, 4496816069531020, 4500886989219444, 4498702873761817, 4497861501320387, 4499556823497376, 4497958708012703]),
(6, [4498537198928106, 4496931949868270, 4499508303659671, 4498898267417843, 4499322749767618, 4501500658693890, 4512251131934094, 4497484460233324, 4497534132318576, 4496813799266872, 4497550764373723, 4497836656024296, 4496828794125758]),
(7, [4498265313907442, 4497802625288157, 4498060373762796, 4497285919353661, 4498744713684648, 4497475847069965, 4496398410370568, 4512812606769200, 4501298561434732, 4501932005413432, 4500591602269974, 4496746398682245, 4497350402078677]),
(12, [4499582941374583, 4496302899000241, 4498723290463042, 4496865242254735, 4496839510031218, 4497940800295079, 4497240220463370, 4497577712915614, 4497213495286233, 4497384011216633, 4500595178903926, 4501400041316334, 4512445397562521]),
(2, [4498189920303918, 4500761196171349, 4512209385493053, 4501039608313930, 4497172581850756, 4497148669952497, 4496442110601900, 4497095526876607, 4496771232279925, 4496785576161336, 4497199566829382, 4496603369654971, 4497816698431783]),
(8, [4497967743546040, 4496249546795076, 4497020241723336, 4497022922516248, 4497106246152891, 4497455659585902, 4497363104383895, 4499887355128028, 4511826677640613, 4499363645612062, 4496473128199528, 4499646448877525, 4496889198205750]),
(0, [4512771753830112, 4497410801723285, 4496892378418284, 4496225922250057, 4500870821230289, 4497570700474354, 4496839075977807, 4496485988502650, 4497385647755856, 4497675054961656, 4500681539720041, 4497486909890203, 4499380716100625]),
(4, [4497993107169029, 4497375340521113, 4496949500322119, 4497111803430412, 4512135602786611, 4500121324440478, 4499357637109385, 4495720135431077, 4497299438594114, 4497286046121681, 4499533405715745, 4496967329752162, 4497980923001817]),
(1, [4497699746835854, 4511980991257018, 4500298778625898, 4500394063612686, 4497018671304486, 4497052849952592, 4496831317463371, 4496991002504102, 4495737196033621, 4496519773186811, 4496088322855578, 4497352809890117, 4496297045547422]),
(0, [4513002967048667, 4496180879684935, 4498312608564658, 4501155014806625, 4497158571979717, 4500597103847007, 4500534146685945, 4498237098666053, 4497982182113056, 4497912751067825, 4496399148269465, 4498476158611889, 4497360981729955]),
(10, [4497658783404650, 4496191824930732, 4496541140817391, 4497046810087586, 4496330794305517, 4496805806999480, 4497103780327261, 4498422905779807, 4496106349315630, 4496766160026776, 4511978100758033, 4500196191993070, 4500901499401598]),
(0, [4513160347674190, 4498258062112802, 4499533953126602, 4496026842442708, 4498265069893964, 4496680296806556, 4498275827851351, 4497944849266031, 4496188589798911, 4497904636022048, 4498377846724941, 4502609872535313, 4499189548136196])]
theorem t0s0b0_ok : Meridian.Table.check t0s0b0 = true := by decide
#print axioms t0s0b0_ok
