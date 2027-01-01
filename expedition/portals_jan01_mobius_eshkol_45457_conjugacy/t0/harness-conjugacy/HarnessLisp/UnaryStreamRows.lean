import HarnessLisp.UnaryReserve
import HarnessLisp.UnaryStream

/-! The input state is the position of a lazy continuation. The state
    returned by that continuation is encoded by a finite chain. Both
    quantities are invariant under every simultaneous unary renaming. -/
namespace HarnessLisp.Unary.Stream
open DataFlow RichTree RichTree.X TreeOrder Protocol Reserve

variable {U : Graph} {R : Run}

private theorem count_unique (u : Godel U) {q s t : X} (a : Count U q s) (b : Count U q t) :
    s = t := by
  induction a generalizing t with
  | zero h =>
    cases b with
    | zero => rfl
    | step hit ne _ => exact False.elim (ne (unique u hit h))
  | step h ne _ ih =>
    cases b with
    | zero hit => exact False.elim (ne (unique u h hit))
    | step hit _ rest =>
      cases unique u h hit
      exact congrArg next (ih rest)

/-- Each self-application decrements the count. At zero the same
    program returns its own index. Injectivity excludes early stops. -/
private theorem counter (L : Bank) :
    ∃ c : X → X, Total c ∧ ∀ {d U}, Ready L d U → ∀ t, Count U (c (cell d t)) t := by
  -- The payload is (header,(d,t)).
  have data := Total.fst.comp .snd
  have h := Total.fst.comp .fst
  have dec := Total.pair (data.comp .fst) ((data.comp .snd).comp previous)
  have mk := (Total.pair (data.comp .fst) (.pair h (.pair h dec))).comp L.make
  obtain ⟨k, rule⟩ := L.compile (.total mk)
  have code := (Total.pair .fst (.pair (.lit k) (.pair (.lit k) .copy))).comp L.make
  refine ⟨_, code, ?_⟩
  intro d U ready t
  let c := fun t => L.addr d k (cell k (cell d t))
  have step (x : X) : U (c x) (c x) (c (prev x)) :=
    (rule ready (cell k (cell d x)) (c x) _).mpr rfl
  change Count U (c t) t
  obtain ⟨n, rfl⟩ := covers t
  induction n with
  | zero => exact .zero (step nil)
  | succ n ih =>
    have run := step (next (enum n))
    rw [prev_next] at run
    refine .step run ?_ ih
    intro eq
    have bad := (X.cell.inj (X.cell.inj (L.inject eq)).2).2
    exact Nat.succ_ne_self n (injective bad.symm)

/-- Compute a result only at the selected position. A malformed
    output of a data program cannot represent a successful call. -/
private theorem result (r : DataFlow.Effective R) (L : Bank) {j c : X → X}
    (tj : Total j) (tc : Total c) :
    ∃ k, ∀ {d U}, Ready L d U → ∀ p s x a w,
      U (L.addr d k (cell d (cell p (cell s x)))) a w ↔
        ∃ y t, R s p x y t ∧ j (cell d (cell y (c (cell d t)))) = w := by
  obtain ⟨F, hf, law⟩ := r
  have eval := Program.comp (.total (Total.fst.comp .snd)) hf
  have kept := Program.pair (.total (.comp .fst .fst)) eval
  have tag := (Total.pair .fst (.comp .snd .snd)).comp tc
  have pack := (Total.pair .fst (.pair (.comp .snd .fst) tag)).comp tj
  obtain ⟨k, code⟩ := L.compile (.comp kept (.branch .snd (.base .stop) (.total pack)))
  refine ⟨k, ?_⟩
  intro d U ready p s x a w
  rw [code ready]
  simp only [l, DataFlow.r, exists_eq_left']
  constructor
  · rintro ⟨_, ⟨_, z, rfl, hit, rfl⟩, ok⟩
    cases z with
    | nil =>
      simp only [if_true] at ok
      cases ok
    | cell y t =>
      simp only [reduceCtorEq, if_false] at ok
      exact ⟨y, t, (law ..).mpr hit, ok⟩
  · rintro ⟨y, t, hit, rfl⟩
    refine ⟨_, ⟨_, _, rfl, (law ..).mp hit, rfl⟩, ?_⟩
    simp only [reduceCtorEq, if_false]

private def node (L : Bank) (d m p s x : X) :=
  L.addr d m (cell m (cell d (cell p (cell s x))))

private def head (L : Bank) (d k p s x : X) := L.addr d k (cell d (cell p (cell s x)))

/-- At each position generate two indices. The first computes that
    position's result. The second lazily generates the next node. -/
private theorem nodes (L : Bank) (k : X) :
    ∃ m, ∀ {d U}, Ready L d U → ∀ p s x,
      Split U (node L d m p s x) (head L d k p s x) (node L d m p (next s) x) := by
  obtain ⟨sel, select⟩ := L.selector
  -- Input is ((m,(d,(p,(s,x)))),z) with z the current node.
  have m := Total.fst.comp .fst
  have data := Total.fst.comp .snd
  have d := data.comp .fst
  have call := data.comp .snd
  have args := call.comp .snd
  have nx := Total.pair ((args.comp .fst).comp TreeOrder.step) (args.comp .snd)
  have payload := Total.pair m (.pair d (.pair (call.comp .fst) nx))
  have rest := (Total.pair d (.pair m payload)).comp L.make
  have here := (Total.pair d (.pair (.lit k) data)).comp L.make
  have make := (Total.pair d (.pair (.lit sel) (.pair .snd (.pair here rest)))).comp L.make
  obtain ⟨m, law⟩ := L.compile (.total make)
  refine ⟨m, ?_⟩
  intro d U ready p s x
  let z := node L d m p s x
  exact ⟨_, (law ready (cell m (cell d (cell p (cell s x)))) z _).mpr rfl,
    select ready z (head L d k p s x) (node L d m p (next s) x)⟩

private theorem at_zero (u : Godel U) {z k m w : X} (split : Split U z k m) :
    At U z nil w ↔ U k k w := by
  refine ⟨?_, At.zero split⟩
  intro e
  generalize eq : nil = s at e
  cases e with
  | zero pair hit =>
    cases (split_unique u split pair).1
    exact hit
  | @step _ _ _ i _ _ _ =>
    obtain ⟨_, _, bad⟩ := next_cell i
    cases eq.trans bad

private theorem at_next (u : Godel U) {z k m s w : X} (split : Split U z k m) :
    At U z (next s) w ↔ At U m s w := by
  refine ⟨?_, At.step split⟩
  intro e
  generalize eq : next s = i at e
  cases e with
  | zero =>
    obtain ⟨_, _, bad⟩ := next_cell s
    cases eq.symm.trans bad
  | step pair rest =>
    cases (split_unique u split pair).2
    have same := congrArg prev eq
    simp only [prev_next] at same
    cases same
    exact rest

/-- Skip exactly as many nodes as the state number dictates. No
    preceding continuation needs to terminate. -/
theorem emits (r : DataFlow.Effective R) (L : Bank) : Emits run R L := by
  obtain ⟨j, tj, pair⟩ := L.builder
  obtain ⟨c, tc, length⟩ := counter L
  obtain ⟨k, resultAt⟩ := result r L tj tc
  obtain ⟨m, split⟩ := nodes L k
  have data := Total.pair .fst (.pair (.comp .snd .fst) (.pair (.lit nil) (.comp .snd .snd)))
  have start := (Total.pair .fst (.pair (.lit m) (.pair (.lit m) data))).comp L.make
  refine ⟨_, start, ?_⟩
  intro d U ready p x first s y t
  have walk (n i : Nat) (w : X) :
      At U (node L d m p (enum i) x) (enum n) w ↔
        let a := head L d k p (enum (i+n)) x
        U a a w := by
    induction n generalizing i with
    | zero => exact at_zero ready.1 (split ready ..)
    | succ n ih =>
      rw [show i + (n+1) = i+1+n by omega, enum_succ, at_next ready.1 (split ready ..)]
      exact ih (i+1)
  have access (w : X) : At U (node L d m p nil x) s w ↔
      ∃ a b, R s p x a b ∧ j (cell d (cell a (c (cell d b)))) = w := by
    obtain ⟨n, rfl⟩ := covers s
    have h := walk n 0 w
    rw [Nat.zero_add] at h
    exact h.trans (resultAt ready p (enum n) x _ w)
  constructor
  · rintro ⟨z, w, q, hit, atPos, vals, count⟩
    obtain rfl := (first z).mp hit
    obtain ⟨a, b, call, rfl⟩ := (access w).mp atPos
    obtain ⟨rfl, rfl⟩ := split_unique ready.1 vals (pair ready a (c (cell d b)))
    cases count_unique ready.1 count (length ready b)
    exact call
  · exact fun hit => ⟨_, _, _, (first _).mpr rfl, (access _).mpr ⟨y, t, hit, rfl⟩,
      pair ready y (c (cell d t)), length ready t⟩

end HarnessLisp.Unary.Stream
