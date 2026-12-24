/-
Aletheia SOP-27 / CS-37 Formal Verification:
Retrodictive Future-Back Inversion & Recursive "Why?" Peeling to Physical Bedrock.

Pure-`Init` Lean `4.36.0` formalization with:
  - Zero external packages / zero Mathlib
  - Zero `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `grind`, `simp`, `dsimp`, `omega`
  - Literal `[]` axioms across EVERY public theorem (zero `Classical.choice`,
    zero `propext`, zero `Quot.sound`)

Scope note: This module formally verifies the discrete stopping-gate, queue-admission,
and self-directed peeling invariants of SOP-27:
  1. Monotone diminishing-returns stop criterion: whenever marginal buildable/falsifiable
     primitive count hits `0` OR any of the 4 physical/mathematical bedrock walls
     (`KolmogorovRice`, `ShannonRateDistortion`, `LandauerThermal`, `GodelLawvere`)
     is reached, `shouldContinuePeeling = false`, and non-increasing subsequent layers
     stay halted.
  2. Strict falsifiability preservation (Law 4): `preregisterBuildable` admits ONLY
     concrete `.BuildableFalsifiable` items carrying falsifiability, matched null, and
     preregistration hash — zero `.UnfalsifiableMetaphysics`, `.Tautology`, or
     `.PhysicalBedrockWall` items can enter the buildable queue.
  3. Self-directed recursion soundness & finite termination: Layer `n + 1` must peel
     at least `1` assumption retained by Layer `n` (`next.retainedAssumptions < prev.retainedAssumptions`),
     cannot step past a halted layer, and any valid cascade starting with `R` retained
     assumptions has at most `R` peeling steps (`rest.length ≤ l0.retainedAssumptions`).
-/

namespace Sop27RecursiveWhyGate

/-! ## Part 1: Constructive `Nat` Helper Lemmas (Literal `[]` Axioms) -/

private theorem nat_le_refl_pure (n : Nat) : n ≤ n := Nat.le.refl

private theorem nat_le_trans_pure {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction h2 with
  | refl => exact h1
  | step _ ih => exact Nat.le.step ih

private theorem nat_zero_le_pure : ∀ n : Nat, 0 ≤ n
  | 0 => Nat.le.refl
  | n + 1 => Nat.le.step (nat_zero_le_pure n)

private theorem nat_le_zero_eq_pure {n : Nat} (h : n ≤ 0) : n = 0 := by
  cases h
  rfl

private theorem nat_succ_le_succ_pure {a b : Nat} (h : a ≤ b) : a + 1 ≤ b + 1 := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact Nat.le.step ih

private theorem nat_le_of_succ_le_succ_pure {a b : Nat} (h : a + 1 ≤ b + 1) : a ≤ b := by
  cases h with
  | refl => exact Nat.le.refl
  | step h' => exact nat_le_trans_pure (Nat.le.step Nat.le.refl) h'

private theorem nat_add_le_add_left_pure (k : Nat) {a b : Nat} (h : a ≤ b) : k + a ≤ k + b := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact Nat.le.step ih

private theorem nat_le_add_right_pure (a : Nat) : ∀ b : Nat, a ≤ a + b
  | 0 => Nat.le.refl
  | b + 1 => Nat.le.step (nat_le_add_right_pure a b)

private theorem nat_add_succ_eq_succ_add (a b : Nat) : a + (b + 1) = (a + b) + 1 := rfl

private theorem nat_lt_of_add_pos_pure {r p prev : Nat}
    (hp : 1 ≤ p) (heq : r + p = prev) : r + 1 ≤ prev := by
  have h1 : r + 1 ≤ r + p := nat_add_le_add_left_pure r hp
  rw [heq] at h1
  exact h1

private theorem nat_list_mem_append_elim {α : Type} {x : α} :
    ∀ {xs ys : List α}, x ∈ xs ++ ys → x ∈ xs ∨ x ∈ ys
  | [], _, h => Or.inr h
  | a :: as, ys, h => by
      cases h with
      | head => exact Or.inl (List.Mem.head as)
      | tail _ htail =>
          cases nat_list_mem_append_elim htail with
          | inl hxs => exact Or.inl (List.Mem.tail a hxs)
          | inr hys => exact Or.inr hys

/-! ## Part 2: Core SOP-27 Types, Bedrock Walls, and Admission Predicates -/

/-- Fundamental physical or mathematical bedrock walls terminating recursive peeling. -/
inductive BedrockWall where
  | None
  | KolmogorovRice
  | ShannonRateDistortion
  | LandauerThermal
  | GodelLawvere
  deriving Repr, DecidableEq

/-- Returns `true` iff a layer encountered one of the 4 fundamental bedrock walls. -/
def BedrockWall.isWall : BedrockWall → Bool
  | .None => false
  | .KolmogorovRice => true
  | .ShannonRateDistortion => true
  | .LandauerThermal => true
  | .GodelLawvere => true

/-- Epistemic classification of a candidate claim produced during recursive "Why?" peeling. -/
inductive ClaimKind where
  | BuildableFalsifiable
  | PhysicalBedrockWall
  | UnfalsifiableMetaphysics
  | Tautology
  deriving Repr, DecidableEq

/-- A single candidate hypothesis or observation emitted at a peeling layer. -/
structure HypothesisItem where
  id : Nat
  kind : ClaimKind
  isFalsifiable : Bool
  hasMatchedNull : Bool
  hasPreregHash : Bool
  peeledFromLayer : Nat
  deriving Repr, DecidableEq

/-- Decidable admission check for entering the preregistered buildable engineering queue. -/
def HypothesisItem.isBuildableFalsifiable (h : HypothesisItem) : Bool :=
  match h.kind with
  | .BuildableFalsifiable =>
      match h.isFalsifiable with
      | false => false
      | true =>
          match h.hasMatchedNull with
          | false => false
          | true => h.hasPreregHash
  | .PhysicalBedrockWall => false
  | .UnfalsifiableMetaphysics => false
  | .Tautology => false

/-- Propositional Law-4 acceptance invariant for the preregistered buildable queue. -/
def QueueAccepted (h : HypothesisItem) : Prop :=
  h.kind = .BuildableFalsifiable ∧
  h.isFalsifiable = true ∧
  h.hasMatchedNull = true ∧
  h.hasPreregHash = true

/-- Count of strictly buildable, falsifiable, null-matched, preregistered items in a layer. -/
def countBuildable : List HypothesisItem → Nat
  | [] => 0
  | h :: hs =>
      match h.isBuildableFalsifiable with
      | true => countBuildable hs + 1
      | false => countBuildable hs

/-- Filter producing the preregistered buildable queue from a layer's candidate items. -/
def preregisterBuildable : List HypothesisItem → List HypothesisItem
  | [] => []
  | h :: hs =>
      match h.isBuildableFalsifiable with
      | true => h :: preregisterBuildable hs
      | false => preregisterBuildable hs

/-- One layer in a recursive child's "Why?" peeling cascade (L1, L2, ..., LK). -/
structure PeelLayer where
  depth : Nat
  retainedAssumptions : Nat
  peeledAssumptions : Nat
  items : List HypothesisItem
  wallHit : BedrockWall
  deriving Repr, DecidableEq

/-- Diminishing-returns stop gate: continue peeling ONLY when marginal buildable yield > 0
    AND no physical/mathematical bedrock wall has been reached. -/
def shouldContinuePeeling (layer : PeelLayer) : Bool :=
  match countBuildable layer.items with
  | 0 => false
  | _ + 1 =>
      match layer.wallHit.isWall with
      | true => false
      | false => true

/-- Diminishing-returns monotonicity between an earlier layer `l1` and a deeper layer `l2`:
    marginal buildable primitives do not increase, and once a bedrock wall is hit it stays hit. -/
def CascadeMonotone (l1 l2 : PeelLayer) : Prop :=
  countBuildable l2.items ≤ countBuildable l1.items ∧
  (l1.wallHit.isWall = true → l2.wallHit.isWall = true)

/-- Predicate stating that every item in `items` is non-buildable (metaphysics, tautology,
    or physical bedrock wall rather than a concrete buildable/falsifiable unlock). -/
def AllNonBuildableKind : List HypothesisItem → Prop
  | [] => True
  | h :: hs =>
      (h.kind = .UnfalsifiableMetaphysics ∨ h.kind = .Tautology ∨ h.kind = .PhysicalBedrockWall) ∧
      AllNonBuildableKind hs

/-! ## Part 3: Diminishing-Returns Stop Gate Theorems -/

/-- Whenever marginal buildable primitive count hits `0`, peeling stops deterministically. -/
theorem sop27_stop_on_zero_buildable (layer : PeelLayer)
    (hzero : countBuildable layer.items = 0) :
    shouldContinuePeeling layer = false := by
  unfold shouldContinuePeeling
  rw [hzero]

/-- Whenever ANY physical/mathematical bedrock wall (`≠ .None`) is reached, peeling stops. -/
theorem sop27_stop_on_bedrock_wall (layer : PeelLayer)
    (hwall : layer.wallHit ≠ .None) :
    shouldContinuePeeling layer = false := by
  unfold shouldContinuePeeling
  cases countBuildable layer.items with
  | zero => rfl
  | succ _ =>
      cases hw : layer.wallHit with
      | None => exact False.elim (hwall hw)
      | KolmogorovRice => rfl
      | ShannonRateDistortion => rfl
      | LandauerThermal => rfl
      | GodelLawvere => rfl

/-- Explicit halt certification across all four canonical physical/mathematical bedrock walls. -/
theorem sop27_all_four_bedrock_walls_halt (layer : PeelLayer) :
    shouldContinuePeeling { layer with wallHit := .KolmogorovRice } = false ∧
    shouldContinuePeeling { layer with wallHit := .ShannonRateDistortion } = false ∧
    shouldContinuePeeling { layer with wallHit := .LandauerThermal } = false ∧
    shouldContinuePeeling { layer with wallHit := .GodelLawvere } = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact sop27_stop_on_bedrock_wall { layer with wallHit := .KolmogorovRice } (fun h => by cases h)
  · exact sop27_stop_on_bedrock_wall { layer with wallHit := .ShannonRateDistortion } (fun h => by cases h)
  · exact sop27_stop_on_bedrock_wall { layer with wallHit := .LandauerThermal } (fun h => by cases h)
  · exact sop27_stop_on_bedrock_wall { layer with wallHit := .GodelLawvere } (fun h => by cases h)

/-- Exact characterization of continuation: `shouldContinuePeeling = true` iff
    at least `1` buildable/falsifiable primitive exists AND `wallHit = .None`. -/
theorem sop27_continue_iff_positive_and_no_wall (layer : PeelLayer) :
    shouldContinuePeeling layer = true ↔
    (1 ≤ countBuildable layer.items ∧ layer.wallHit = .None) := by
  constructor
  · intro hcont
    unfold shouldContinuePeeling at hcont
    cases hc : countBuildable layer.items with
    | zero =>
        rw [hc] at hcont
        cases hcont
    | succ n =>
        rw [hc] at hcont
        cases hw : layer.wallHit with
        | None =>
            exact ⟨nat_succ_le_succ_pure (nat_zero_le_pure n), rfl⟩
        | KolmogorovRice =>
            rw [hw] at hcont
            cases hcont
        | ShannonRateDistortion =>
            rw [hw] at hcont
            cases hcont
        | LandauerThermal =>
            rw [hw] at hcont
            cases hcont
        | GodelLawvere =>
            rw [hw] at hcont
            cases hcont
  · intro hcond
    rcases hcond with ⟨hpos, hnone⟩
    unfold shouldContinuePeeling
    cases hc : countBuildable layer.items with
    | zero =>
        rw [hc] at hpos
        cases hpos
    | succ _ =>
        rw [hnone]
        rfl

/-- Monotone diminishing-returns persistence: once a layer halts (`shouldContinuePeeling l1 = false`),
    any monotone subsequent layer `l2` (`CascadeMonotone l1 l2`) MUST also halt. -/
theorem sop27_monotone_diminishing_returns_stop (l1 l2 : PeelLayer)
    (hmono : CascadeMonotone l1 l2)
    (hstop : shouldContinuePeeling l1 = false) :
    shouldContinuePeeling l2 = false := by
  rcases hmono with ⟨hle, hwall_mono⟩
  unfold shouldContinuePeeling at hstop
  cases hc1 : countBuildable l1.items with
  | zero =>
      rw [hc1] at hle
      have hc2 : countBuildable l2.items = 0 := nat_le_zero_eq_pure hle
      exact sop27_stop_on_zero_buildable l2 hc2
  | succ _ =>
      rw [hc1] at hstop
      cases hw1 : l1.wallHit.isWall with
      | false =>
          rw [hw1] at hstop
          cases hstop
      | true =>
          have hw2 : l2.wallHit.isWall = true := hwall_mono hw1
          unfold shouldContinuePeeling
          cases countBuildable l2.items with
          | zero => rfl
          | succ _ =>
              rw [hw2]

private theorem countBuildable_zero_of_all_nonbuildable :
    ∀ items : List HypothesisItem, AllNonBuildableKind items → countBuildable items = 0
  | [], _ => rfl
  | h :: hs, hall => by
      rcases hall with ⟨hk, hrest⟩
      have hbf : h.isBuildableFalsifiable = false := by
        unfold HypothesisItem.isBuildableFalsifiable
        cases hk with
        | inl hm => rw [hm]
        | inr hrt =>
            cases hrt with
            | inl ht => rw [ht]
            | inr hw => rw [hw]
      unfold countBuildable
      rw [hbf]
      exact countBuildable_zero_of_all_nonbuildable hs hrest

/-- Any layer emitting only unfalsifiable metaphysics, tautologies, or bedrock wall notes
    yields `countBuildable = 0` and deterministically halts peeling. -/
theorem sop27_metaphysics_only_layer_halts (layer : PeelLayer)
    (hnon : AllNonBuildableKind layer.items) :
    countBuildable layer.items = 0 ∧ shouldContinuePeeling layer = false := by
  have hz : countBuildable layer.items = 0 :=
    countBuildable_zero_of_all_nonbuildable layer.items hnon
  exact ⟨hz, sop27_stop_on_zero_buildable layer hz⟩

/-! ## Part 4: Strict Falsifiability Preservation & Buildable Queue Admission (Law 4) -/

/-- Unfalsifiable metaphysics is provably excluded from the preregistered buildable queue. -/
theorem sop27_unfalsifiable_metaphysics_rejected (h : HypothesisItem)
    (hm : h.kind = .UnfalsifiableMetaphysics) :
    ¬ QueueAccepted h ∧ h.isBuildableFalsifiable = false := by
  constructor
  · intro hacc
    rcases hacc with ⟨hk, _⟩
    rw [hm] at hk
    cases hk
  · unfold HypothesisItem.isBuildableFalsifiable
    rw [hm]

/-- Pure tautologies are provably excluded from the preregistered buildable queue. -/
theorem sop27_tautology_rejected (h : HypothesisItem)
    (ht : h.kind = .Tautology) :
    ¬ QueueAccepted h ∧ h.isBuildableFalsifiable = false := by
  constructor
  · intro hacc
    rcases hacc with ⟨hk, _⟩
    rw [ht] at hk
    cases hk
  · unfold HypothesisItem.isBuildableFalsifiable
    rw [ht]

/-- Physical bedrock wall statements are logged as obstructions, never queued as buildable unlocks. -/
theorem sop27_bedrock_wall_item_not_queued (h : HypothesisItem)
    (hw : h.kind = .PhysicalBedrockWall) :
    ¬ QueueAccepted h ∧ h.isBuildableFalsifiable = false := by
  constructor
  · intro hacc
    rcases hacc with ⟨hk, _⟩
    rw [hw] at hk
    cases hk
  · unfold HypothesisItem.isBuildableFalsifiable
    rw [hw]

/-- Even a buildable-kind item lacking falsifiability, a matched null, or a preregistration hash
    is rejected from the buildable queue. -/
theorem sop27_missing_falsifier_or_null_or_prereg_rejected (h : HypothesisItem)
    (hmiss : h.isFalsifiable = false ∨ h.hasMatchedNull = false ∨ h.hasPreregHash = false) :
    ¬ QueueAccepted h ∧ h.isBuildableFalsifiable = false := by
  constructor
  · intro hacc
    rcases hacc with ⟨_, hf, hn, hp⟩
    cases hmiss with
    | inl hff => rw [hff] at hf; cases hf
    | inr hrest =>
        cases hrest with
        | inl hnf => rw [hnf] at hn; cases hn
        | inr hpf => rw [hpf] at hp; cases hp
  · unfold HypothesisItem.isBuildableFalsifiable
    cases h.kind with
    | PhysicalBedrockWall => rfl
    | UnfalsifiableMetaphysics => rfl
    | Tautology => rfl
    | BuildableFalsifiable =>
        cases hmiss with
        | inl hff => rw [hff]
        | inr hrest =>
            cases hrest with
            | inl hnf =>
                rw [hnf]
                cases h.isFalsifiable <;> rfl
            | inr hpf =>
                rw [hpf]
                cases h.isFalsifiable <;> cases h.hasMatchedNull <;> rfl

/-- Exact equivalence between propositional `QueueAccepted` and executable `isBuildableFalsifiable`. -/
theorem sop27_accepted_iff_buildable_bool (h : HypothesisItem) :
    QueueAccepted h ↔ h.isBuildableFalsifiable = true := by
  constructor
  · intro hacc
    rcases hacc with ⟨hk, hf, hn, hp⟩
    unfold HypothesisItem.isBuildableFalsifiable
    rw [hk, hf, hn, hp]
  · intro hbool
    unfold HypothesisItem.isBuildableFalsifiable at hbool
    cases hk : h.kind with
    | PhysicalBedrockWall => rw [hk] at hbool; cases hbool
    | UnfalsifiableMetaphysics => rw [hk] at hbool; cases hbool
    | Tautology => rw [hk] at hbool; cases hbool
    | BuildableFalsifiable =>
        rw [hk] at hbool
        cases hf : h.isFalsifiable with
        | false => rw [hf] at hbool; cases hbool
        | true =>
            rw [hf] at hbool
            cases hn : h.hasMatchedNull with
            | false => rw [hn] at hbool; cases hbool
            | true =>
                rw [hn] at hbool
                cases hp : h.hasPreregHash with
                | false => rw [hp] at hbool; cases hbool
                | true => exact ⟨hk, hf, hn, hp⟩

/-- Every element in `preregisterBuildable items` strictly satisfies `QueueAccepted`. -/
theorem sop27_preregister_queue_strictly_falsifiable :
    ∀ (items : List HypothesisItem) (h : HypothesisItem),
      h ∈ preregisterBuildable items → QueueAccepted h
  | [], _, hmem => by cases hmem
  | x :: xs, h, hmem => by
      unfold preregisterBuildable at hmem
      cases hx : x.isBuildableFalsifiable with
      | true =>
          rw [hx] at hmem
          cases hmem with
          | head => exact (sop27_accepted_iff_buildable_bool x).mpr hx
          | tail _ htail => exact sop27_preregister_queue_strictly_falsifiable xs h htail
      | false =>
          rw [hx] at hmem
          exact sop27_preregister_queue_strictly_falsifiable xs h hmem

/-- No unfalsifiable metaphysical claim, tautology, or bedrock wall can ever appear
    inside the preregistered buildable queue. -/
theorem sop27_no_metaphysics_in_preregistered_queue (items : List HypothesisItem) (h : HypothesisItem)
    (hmem : h ∈ preregisterBuildable items) :
    h.kind ≠ .UnfalsifiableMetaphysics ∧
    h.kind ≠ .Tautology ∧
    h.kind ≠ .PhysicalBedrockWall := by
  have hacc : QueueAccepted h := sop27_preregister_queue_strictly_falsifiable items h hmem
  rcases hacc with ⟨hk, _⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hm; rw [hm] at hk; cases hk
  · intro ht; rw [ht] at hk; cases hk
  · intro hw; rw [hw] at hk; cases hk

/-- Exact cardinality parity: `preregisterBuildable` length equals `countBuildable`. -/
theorem sop27_preregister_length_eq_countBuildable :
    ∀ items : List HypothesisItem, (preregisterBuildable items).length = countBuildable items
  | [] => rfl
  | x :: xs => by
      unfold preregisterBuildable countBuildable
      cases hx : x.isBuildableFalsifiable with
      | true =>
          change (preregisterBuildable xs).length + 1 = countBuildable xs + 1
          exact congrArg Nat.succ (sop27_preregister_length_eq_countBuildable xs)
      | false =>
          exact sop27_preregister_length_eq_countBuildable xs

/-! ## Part 5: Self-Directed Recursion Soundness & Guaranteed Finite Termination -/

/-- Valid self-directed recursive peeling transition from Layer `n` (`prev`) to Layer `n + 1` (`next`):
    (1) `prev` must not be halted (`shouldContinuePeeling prev = true`);
    (2) `next` increments depth by `1`;
    (3) `next` peels at least `1` assumption retained by `prev`;
    (4) conservation: `next.retainedAssumptions + next.peeledAssumptions = prev.retainedAssumptions`. -/
def SelfDirectedStep (prev next : PeelLayer) : Prop :=
  next.depth = prev.depth + 1 ∧
  shouldContinuePeeling prev = true ∧
  1 ≤ next.peeledAssumptions ∧
  next.retainedAssumptions + next.peeledAssumptions = prev.retainedAssumptions

/-- Every self-directed peeling step strictly reduces retained assumptions (`next < prev`). -/
theorem sop27_self_directed_strict_descent (prev next : PeelLayer)
    (hstep : SelfDirectedStep prev next) :
    next.retainedAssumptions + 1 ≤ prev.retainedAssumptions := by
  rcases hstep with ⟨_, _, hpeel, hcons⟩
  exact nat_lt_of_add_pos_pure hpeel hcons

/-- Zero-peel recursion (`peeledAssumptions = 0`) is provably rejected: Layer `n + 1`
    must peel at least one assumption retained by Layer `n`. -/
theorem sop27_no_zero_peel_step (prev next : PeelLayer)
    (hz : next.peeledAssumptions = 0) :
    ¬ SelfDirectedStep prev next := by
  intro hstep
  rcases hstep with ⟨_, _, hpeel, _⟩
  rw [hz] at hpeel
  cases hpeel

/-- No peeling step can proceed once the stopping gate fires (`shouldContinuePeeling prev = false`). -/
theorem sop27_no_step_after_stop (prev next : PeelLayer)
    (hstop : shouldContinuePeeling prev = false) :
    ¬ SelfDirectedStep prev next := by
  intro hstep
  rcases hstep with ⟨_, hcont, _⟩
  rw [hstop] at hcont
  cases hcont

/-- Once all retained assumptions are exhausted (`prev.retainedAssumptions = 0`), no further
    self-directed peel step is possible. -/
theorem sop27_no_step_when_assumptions_exhausted (prev next : PeelLayer)
    (hexh : prev.retainedAssumptions = 0) :
    ¬ SelfDirectedStep prev next := by
  intro hstep
  have hlt : next.retainedAssumptions + 1 ≤ prev.retainedAssumptions :=
    sop27_self_directed_strict_descent prev next hstep
  rw [hexh] at hlt
  cases hlt

/-- A valid self-directed peeling cascade: each consecutive pair satisfies `SelfDirectedStep`. -/
inductive ValidCascade : List PeelLayer → Prop where
  | single (l : PeelLayer) : ValidCascade [l]
  | cons {l1 l2 : PeelLayer} {rest : List PeelLayer} :
      SelfDirectedStep l1 l2 → ValidCascade (l2 :: rest) → ValidCascade (l1 :: l2 :: rest)

/-- A terminated SOP-27 cascade: a valid self-directed cascade whose final layer halts
    cleanly at `shouldContinuePeeling last = false`. -/
inductive TerminatedCascade : List PeelLayer → Prop where
  | halt (l : PeelLayer) (hstop : shouldContinuePeeling l = false) :
      TerminatedCascade [l]
  | step {l1 l2 : PeelLayer} {rest : List PeelLayer} :
      SelfDirectedStep l1 l2 → TerminatedCascade (l2 :: rest) → TerminatedCascade (l1 :: l2 :: rest)

/-- Aggregate preregistered buildable queue across every layer of a cascade. -/
def collectPreregistered : List PeelLayer → List HypothesisItem
  | [] => []
  | l :: ls => preregisterBuildable l.items ++ collectPreregistered ls

private theorem validCascade_length_bound :
    ∀ (rest : List PeelLayer) (l0 : PeelLayer),
      ValidCascade (l0 :: rest) → rest.length ≤ l0.retainedAssumptions
  | [], l0, _ => nat_zero_le_pure l0.retainedAssumptions
  | l1 :: rs, l0, hvc => by
      cases hvc with
      | cons hstep htail =>
          have ih : rs.length ≤ l1.retainedAssumptions := validCascade_length_bound rs l1 htail
          have hdesc : l1.retainedAssumptions + 1 ≤ l0.retainedAssumptions :=
            sop27_self_directed_strict_descent l0 l1 hstep
          have hsucc : rs.length + 1 ≤ l1.retainedAssumptions + 1 := nat_succ_le_succ_pure ih
          exact nat_le_trans_pure hsucc hdesc

/-- Finite-termination theorem: any valid self-directed "Why?" cascade starting with `R`
    retained assumptions can perform at most `R` peeling steps (zero infinite regress). -/
theorem sop27_cascade_finite_termination_bound (l0 : PeelLayer) (rest : List PeelLayer)
    (hvc : ValidCascade (l0 :: rest)) :
    rest.length ≤ l0.retainedAssumptions :=
  validCascade_length_bound rest l0 hvc

/-- Every terminated cascade is a valid cascade and preserves strict Law-4 falsifiability
    across every hypothesis sealed into the aggregate preregistered buildable queue. -/
theorem sop27_terminated_cascade_queue_sound :
    ∀ (layers : List PeelLayer),
      TerminatedCascade layers →
      ValidCascade layers ∧ (∀ h, h ∈ collectPreregistered layers → QueueAccepted h)
  | _, .halt l _ => by
      constructor
      · exact ValidCascade.single l
      · intro h hmem
        unfold collectPreregistered at hmem
        cases nat_list_mem_append_elim hmem with
        | inl hloc => exact sop27_preregister_queue_strictly_falsifiable l.items h hloc
        | inr hnil => cases hnil
  | _, .step hstep htail => by
      rcases sop27_terminated_cascade_queue_sound _ htail with ⟨hvc, hq⟩
      constructor
      · exact ValidCascade.cons hstep hvc
      · intro h hmem
        unfold collectPreregistered at hmem
        cases nat_list_mem_append_elim hmem with
        | inl hloc => exact sop27_preregister_queue_strictly_falsifiable _ h hloc
        | inr hrest => exact hq h hrest

/-! ## Part 6: Constructive Non-Vacuity Witness (Hone-Style 4-Layer Cascade to Bedrock) -/

def honeL1Item : HypothesisItem :=
  { id := 1
    kind := .BuildableFalsifiable
    isFalsifiable := true
    hasMatchedNull := true
    hasPreregHash := true
    peeledFromLayer := 0 }

def honeL2Item : HypothesisItem :=
  { id := 8
    kind := .BuildableFalsifiable
    isFalsifiable := true
    hasMatchedNull := true
    hasPreregHash := true
    peeledFromLayer := 1 }

def honeL3Item : HypothesisItem :=
  { id := 15
    kind := .BuildableFalsifiable
    isFalsifiable := true
    hasMatchedNull := true
    hasPreregHash := true
    peeledFromLayer := 2 }

def honeBedrockWallItem : HypothesisItem :=
  { id := 99
    kind := .PhysicalBedrockWall
    isFalsifiable := false
    hasMatchedNull := false
    hasPreregHash := false
    peeledFromLayer := 3 }

def honeMetaphysicsItem : HypothesisItem :=
  { id := 100
    kind := .UnfalsifiableMetaphysics
    isFalsifiable := false
    hasMatchedNull := false
    hasPreregHash := false
    peeledFromLayer := 3 }

def canonicalLayer1 : PeelLayer :=
  { depth := 1
    retainedAssumptions := 10
    peeledAssumptions := 7
    items := [honeL1Item]
    wallHit := .None }

def canonicalLayer2 : PeelLayer :=
  { depth := 2
    retainedAssumptions := 5
    peeledAssumptions := 5
    items := [honeL2Item]
    wallHit := .None }

def canonicalLayer3 : PeelLayer :=
  { depth := 3
    retainedAssumptions := 2
    peeledAssumptions := 3
    items := [honeL3Item]
    wallHit := .None }

def canonicalBedrockLayer : PeelLayer :=
  { depth := 4
    retainedAssumptions := 0
    peeledAssumptions := 2
    items := [honeBedrockWallItem, honeMetaphysicsItem]
    wallHit := .LandauerThermal }

def canonicalHoneCascade : List PeelLayer :=
  [canonicalLayer1, canonicalLayer2, canonicalLayer3, canonicalBedrockLayer]

/-- Constructive non-vacuity witness: a 4-layer Hone-style cascade peels self-directed
    assumptions (`10 -> 5 -> 2 -> 0`), seals `3` buildable hypotheses (`H1`, `H8`, `H15`),
    filters out the bedrock wall & metaphysics items, and halts deterministically at L4/L5. -/
theorem sop27_hone_style_cascade_witness :
    TerminatedCascade canonicalHoneCascade ∧
    (collectPreregistered canonicalHoneCascade).length = 3 ∧
    shouldContinuePeeling canonicalBedrockLayer = false := by
  have h12 : SelfDirectedStep canonicalLayer1 canonicalLayer2 :=
    ⟨rfl, rfl, Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step Nat.le.refl))), rfl⟩
  have h23 : SelfDirectedStep canonicalLayer2 canonicalLayer3 :=
    ⟨rfl, rfl, Nat.le.step (Nat.le.step Nat.le.refl), rfl⟩
  have h34 : SelfDirectedStep canonicalLayer3 canonicalBedrockLayer :=
    ⟨rfl, rfl, Nat.le.step Nat.le.refl, rfl⟩
  have hterm : TerminatedCascade canonicalHoneCascade :=
    TerminatedCascade.step h12
      (TerminatedCascade.step h23
        (TerminatedCascade.step h34
          (TerminatedCascade.halt canonicalBedrockLayer rfl)))
  exact ⟨hterm, rfl, rfl⟩

end Sop27RecursiveWhyGate
