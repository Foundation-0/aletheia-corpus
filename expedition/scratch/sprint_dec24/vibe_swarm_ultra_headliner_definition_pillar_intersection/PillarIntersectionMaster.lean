import Init

/-! X can be an admissible subtype or a quotient. The observations are arbitrary.
The comparison hypotheses must be proved for the actual aggregation used. -/
namespace PillarIntersection

universe u v w

structure Data (X : Type u) (A : Type v) (V : Type w) where
  rank : X → X → Nat → Nat
  floor : X → X → Nat → A
  places : X → X → Nat → V
  collect : V → A
  budget : X → X → Nat → A

variable {X : Type u} {A : Type v} {V : Type w}
variable (d : Data X A V) (R : A → A → Prop)

def P1 : Prop := ∀ x y, x ≠ y → ∀ N : Nat, ∃ n, N ≤ n ∧ 0 < d.rank x y n

def P2 : Prop := ∀ x y n, 0 < d.rank x y n →
  R (d.floor x y n) (d.collect (d.places x y n))

def P3 : Prop := ∀ x y n, 0 < d.rank x y n →
  R (d.collect (d.places x y n)) (d.budget x y n)

def P4 : Prop := ∀ x y, x ≠ y → ∃ N : Nat, ∀ n, N ≤ n →
  ¬ R (d.floor x y n) (d.budget x y n)

def Unique (S : Type u) : Prop := ∀ x y : S, x = y

/-- Even without extraction, a separated pair becomes invisible above a cutoff. -/
theorem extinction (chain : ∀ a b c, R a b → R b c → R a c)
    (low : P2 d R) (up : P3 d R) (gap : P4 d R) (x y : X) (h : x ≠ y) :
    ∃ N : Nat, ∀ n, N ≤ n → d.rank x y n = 0 := by
  obtain ⟨N, g⟩ := gap x y h
  refine ⟨N, fun n hn => Nat.eq_zero_of_not_pos ?_⟩
  intro active
  exact g n hn (chain _ _ _ (low x y n active) (up x y n active))

theorem noDistinct (chain : ∀ a b c, R a b → R b c → R a c)
    (detect : P1 d) (low : P2 d R) (up : P3 d R) (gap : P4 d R) :
    ∀ x y : X, x ≠ y → False := by
  intro x y h
  obtain ⟨N, vanish⟩ := extinction d R chain low up gap x y h
  obtain ⟨n, hn, pos⟩ := detect x y h N
  exact Nat.ne_of_gt pos (vanish n hn)

/-- Equality needs only stability of equality under double negation. -/
theorem master (stable : ∀ x y : X, (x ≠ y → False) → x = y)
    (chain : ∀ a b c, R a b → R b c → R a c)
    (detect : P1 d) (low : P2 d R) (up : P3 d R) (gap : P4 d R) :
    Unique X :=
  fun x y => stable x y (noDistinct d R chain detect low up gap x y)

theorem masterDecidable [DecidableEq X] (chain : ∀ a b c, R a b → R b c → R a c)
    (detect : P1 d) (low : P2 d R) (up : P3 d R) (gap : P4 d R) :
    Unique X := by
  apply master d R _ chain detect low up gap
  intro x y nn
  exact Decidable.byContradiction nn

namespace Tests

def table (r f e b : Nat) : Data Bool Nat (Nat × Nat) where
  rank x y _ := if x = y then 0 else r
  floor _ _ _ := f
  places _ _ _ := (e, 0)
  collect z := z.1 + z.2
  budget _ _ _ := b

theorem two : ¬ Unique Bool := fun h => Bool.noConfusion (h true false)

theorem seen (f e b : Nat) : P1 (table 1 f e b) := by
  intro x y h N
  refine ⟨N, Nat.le_refl N, ?_⟩
  change 0 < (if x = y then 0 else 1)
  rw [ite_eq_right h]
  exact Nat.zero_lt_succ 0

theorem separated (r e : Nat) : P4 (table r 1 e 0) Nat.le :=
  fun _ _ _ => ⟨0, fun _ _ => Nat.not_succ_le_zero 0⟩

theorem dropOne :
    ¬ P1 (table 0 1 0 0) ∧ P2 (table 0 1 0 0) Nat.le ∧
    P3 (table 0 1 0 0) Nat.le ∧ P4 (table 0 1 0 0) Nat.le ∧ ¬ Unique Bool := by
  have dead (x y : Bool) (n : Nat) : (table 0 1 0 0).rank x y n = 0 := by
    cases x <;> cases y <;> rfl
  refine ⟨?_, ?_, fun _ _ _ _ => Nat.le_refl 0, separated 0 0, two⟩
  · intro test
    obtain ⟨n, _, h⟩ := test true false (by decide) 0
    exact Nat.ne_of_gt h (dead true false n)
  · intro x y n h
    exact False.elim (Nat.ne_of_gt h (dead x y n))

/-- This second failure of extraction exercises both bounds at scale zero. -/
def delayed : Data Bool Nat (Nat × Nat) where
  rank x y n := if n = 0 then (table 1 1 1 1).rank x y n else 0
  floor _ _ _ := 1
  places _ _ _ := (1, 0)
  collect z := z.1 + z.2
  budget _ _ n := if n = 0 then 1 else 0

theorem dropOneDelayed :
    0 < delayed.rank true false 0 ∧ ¬ P1 delayed ∧ P2 delayed Nat.le ∧
    P3 delayed Nat.le ∧ P4 delayed Nat.le ∧ ¬ Unique Bool := by
  have late (x y : Bool) (n : Nat) (hn : 1 ≤ n) : delayed.rank x y n = 0 := by
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hn)
    | succ k => rfl
  refine ⟨Nat.zero_lt_succ _, ?_, fun _ _ _ _ => Nat.le_refl 1, ?_, ?_, two⟩
  · intro test
    obtain ⟨n, hn, h⟩ := test true false (by decide) 1
    exact Nat.ne_of_gt h (late true false n hn)
  · intro x y n h
    cases n with
    | zero => exact Nat.le_refl 1
    | succ k => exact False.elim (Nat.ne_of_gt h rfl)
  · intro x y _
    refine ⟨1, ?_⟩
    intro n hn
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hn)
    | succ k => exact Nat.not_succ_le_zero 0

theorem dropTwo :
    P1 (table 1 1 0 0) ∧ ¬ P2 (table 1 1 0 0) Nat.le ∧
    P3 (table 1 1 0 0) Nat.le ∧ P4 (table 1 1 0 0) Nat.le ∧ ¬ Unique Bool :=
  ⟨seen 1 0 0, fun h => Nat.not_succ_le_zero 0 (h true false 0 (Nat.zero_lt_succ 0)),
   fun _ _ _ _ => Nat.le_refl 0, separated 1 0, two⟩

theorem dropThree :
    P1 (table 1 1 1 0) ∧ P2 (table 1 1 1 0) Nat.le ∧
    ¬ (P3 (table 1 1 1 0) Nat.le) ∧ P4 (table 1 1 1 0) Nat.le ∧ ¬ Unique Bool :=
  ⟨seen 1 1 0, fun _ _ _ _ => Nat.le_refl 1,
   fun h => Nat.not_succ_le_zero 0 (h true false 0 (Nat.zero_lt_succ 0)),
   separated 1 1, two⟩

theorem dropFour :
    P1 (table 1 1 1 1) ∧ P2 (table 1 1 1 1) Nat.le ∧
    P3 (table 1 1 1 1) Nat.le ∧ ¬ P4 (table 1 1 1 1) Nat.le ∧ ¬ Unique Bool := by
  refine ⟨seen 1 1 1, fun _ _ _ _ => Nat.le_refl 1,
    fun _ _ _ _ => Nat.le_refl 1, ?_, two⟩
  intro test
  obtain ⟨N, g⟩ := test true false (by decide)
  exact g N (Nat.le_refl N) (Nat.le_refl 1)

end Tests

/-- A conserved pullback forbids loss even if the map is not injective. -/
theorem noConservedLift {Y : Type w} (T : X → X) (U : Y → Y) (i : X → Y)
    (E : X → A) (H : Y → A) (moves : ∀ x, i (T x) = U (i x))
    (reads : ∀ x, H (i x) = E x) (keeps : ∀ y, H (U y) = H y) :
    ¬ ∃ x, E (T x) ≠ E x := by
  rintro ⟨x, loss⟩
  exact loss ((reads (T x)).symm.trans
    ((congrArg H (moves x)).trans ((keeps (i x)).trans (reads x))))

/-- Already a non-increasing left inverse on the observed range is impossible
    at a point of strict loss. No ambient surjectivity assumption is needed. -/
theorem reversibleDissipativeSplit {Y : Type w} (T : X → X) (U : Y → Y)
    (i : X → Y) (E : X → A) (H : Y → A)
    (moves : ∀ x, i (T x) = U (i x)) (reads : ∀ x, H (i x) = E x)
    (loss : ∃ x, ¬ R (E x) (E (T x))) :
    ¬ ∃ S : Y → Y, (∀ x, S (U (i x)) = i x) ∧ (∀ y, R (H (S y)) (H y)) := by
  obtain ⟨x, h⟩ := loss
  rintro ⟨S, undo, bound⟩
  apply h
  have b := bound (U (i x))
  rw [undo x, reads x, ← moves x, reads (T x)] at b
  exact b

end PillarIntersection
