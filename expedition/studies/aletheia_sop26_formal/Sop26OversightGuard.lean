/-
Aletheia SOP-26 / CS-36 Formal Verification:
PI Oversight Systemic-Fix + Two-Alternates Protocol & K-11 Portal Anti-Skim Gate.

Pure-`Init` Lean `4.36.0` formalization with:
  - Zero external packages / zero Mathlib
  - Zero `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `grind`, `simp`, `dsimp`
  - Literal `[]` axioms across EVERY public theorem (zero `Classical.choice`,
    zero `propext`, zero `Quot.sound`)

Scope note: This module formally verifies the discrete state-machine invariants of:
  1. `OversightStateMachine` & `SOP26Valid` (systemic root-cause fix + verification +
     3 pairwise-distinct strategy options A/B/C + ledger logging),
  2. Fail-open one-shot PreInvocation hook loop-safety (`<= 1` directive per oversight turn),
  3. `K-11` portal batch convergence gate (`ClosedConverged` requires `k >= 1` and 100%
     coverage of `OPERATOR_CARD_V1`, intra-wave cross-check, past-work interposition, and
     exact/empirical verification).
Runtime user-oversight detection and reply validation live in
`scripts/sop26_oversight_guard.py` and `scripts/epistemic_health_check.py`.
-/

namespace Sop26OversightGuard

/-! ## Part 1: Helper Lemmas over `Nat` and `Bool` (Literal `[]` Axioms) -/

private theorem nat_beq_refl_pure : ∀ n : Nat, (n == n) = true
  | 0 => rfl
  | n + 1 => nat_beq_refl_pure n

private theorem nat_eq_of_beq_true_pure : ∀ a b : Nat, (a == b) = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h
  | a + 1, b + 1, h => congrArg Nat.succ (nat_eq_of_beq_true_pure a b h)

private theorem nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) : (a == b) = false := by
  cases hb : (a == b) with
  | false => rfl
  | true => exact False.elim (h (nat_eq_of_beq_true_pure a b hb))

private theorem nat_beq_true_of_eq {a b : Nat} (h : a = b) : (a == b) = true := by
  cases h
  exact nat_beq_refl_pure a

private theorem bool_true_ne_false : true ≠ false := by
  intro h
  cases h

private theorem nat_add_zero_right (n : Nat) : n + 0 = n := rfl

private theorem nat_le_refl (n : Nat) : n ≤ n := Nat.le.refl

private theorem nat_le_succ_of_le {a b : Nat} (h : a ≤ b) : a ≤ b + 1 :=
  Nat.le.step h

private theorem nat_zero_le_one : 0 ≤ 1 := Nat.le.step Nat.le.refl

/-! ## Part 2: SOP-26 / CS-36 Oversight State Machine -/

/-- Event emitted when the PI highlights an oversight, skimming, or systemic defect. -/
structure OversightFlag where
  turnId : Nat
  oversightFlagged : Bool
  descriptionHash : Nat
  deriving Repr, DecidableEq

/-- Resolution packet produced by the coordinator for an oversight event. -/
structure OversightResolution where
  rootCauseInvestigated : Bool
  systemicFixApplied : Bool
  appliedFixVerified : Bool
  optionA : Nat
  optionB : Nat
  optionC : Nat
  ledgerLogged : Bool
  deriving Repr, DecidableEq

/-- Core SOP-26 validity predicate: systemic root-cause fix applied & verified,
    3 pairwise-distinct strategy options (`optionA` applied + `optionB` + `optionC`),
    and durable ledger logging. -/
def SOP26Valid (res : OversightResolution) : Prop :=
  res.rootCauseInvestigated = true ∧
  res.systemicFixApplied = true ∧
  res.appliedFixVerified = true ∧
  res.optionA ≠ res.optionB ∧
  res.optionA ≠ res.optionC ∧
  res.optionB ≠ res.optionC ∧
  res.ledgerLogged = true

/-- Exact cardinality of distinct strategy IDs offered across `(optionA, optionB, optionC)`. -/
def distinctOptionCount (a b c : Nat) : Nat :=
  1 +
  (if b == a then 0 else 1) +
  (if (c == a) || (c == b) then 0 else 1)

/-- States of the SOP-26 oversight lifecycle. -/
inductive OversightState where
  | Idle
  | Flagged (ev : OversightFlag)
  | Investigating (ev : OversightFlag)
  | Resolved (ev : OversightFlag) (res : OversightResolution)
  deriving Repr, DecidableEq

/-- Actions in the SOP-26 oversight state machine. -/
inductive OversightAction where
  | FlagOversight (ev : OversightFlag)
  | BeginInvestigation
  | ApplyResolution (res : OversightResolution)
  deriving Repr, DecidableEq

/-- Single-step governed transition relation enforcing `SOP26Valid` on closure. -/
inductive OversightStep : OversightState → OversightAction → OversightState → Prop where
  | flag (ev : OversightFlag) (hf : ev.oversightFlagged = true) :
      OversightStep .Idle (.FlagOversight ev) (.Flagged ev)
  | investigate (ev : OversightFlag) :
      OversightStep (.Flagged ev) .BeginInvestigation (.Investigating ev)
  | resolve (ev : OversightFlag) (res : OversightResolution)
      (hf : ev.oversightFlagged = true) (hv : SOP26Valid res) :
      OversightStep (.Investigating ev) (.ApplyResolution res) (.Resolved ev res)

/-- Multi-step trace closure of `OversightStateMachine`. -/
inductive OversightTrace : OversightState → List OversightAction → OversightState → Prop where
  | refl (s : OversightState) : OversightTrace s [] s
  | step {s1 s2 s3 : OversightState} {a : OversightAction} {as : List OversightAction} :
      OversightStep s1 a s2 → OversightTrace s2 as s3 → OversightTrace s1 (a :: as) s3

/-- Symptom-only patching (`systemicFixApplied = false`) can never satisfy `SOP26Valid`. -/
theorem sop26_no_symptom_only_escape (res : OversightResolution)
    (hsym : res.systemicFixApplied = false) : ¬ SOP26Valid res := by
  intro hv
  rcases hv with ⟨_, hsys, _⟩
  rw [hsym] at hsys
  cases hsys

/-- Symptom-only patching cannot transition `OversightStateMachine` to `Resolved`. -/
theorem sop26_no_symptom_only_transition (ev : OversightFlag) (res : OversightResolution)
    (hsym : res.systemicFixApplied = false) :
    ¬ OversightStep (.Investigating ev) (.ApplyResolution res) (.Resolved ev res) := by
  intro hstep
  cases hstep with
  | resolve _ _ _ hv => exact sop26_no_symptom_only_escape res hsym hv

/-- Uninvestigated root cause cannot satisfy `SOP26Valid`. -/
theorem sop26_uninvestigated_root_cause_rejected (res : OversightResolution)
    (hrc : res.rootCauseInvestigated = false) : ¬ SOP26Valid res := by
  intro hv
  rcases hv with ⟨hroot, _⟩
  rw [hrc] at hroot
  cases hroot

/-- Unverified applied fix cannot satisfy `SOP26Valid`. -/
theorem sop26_unverified_fix_rejected (res : OversightResolution)
    (hver : res.appliedFixVerified = false) : ¬ SOP26Valid res := by
  intro hv
  rcases hv with ⟨_, _, happ, _⟩
  rw [hver] at happ
  cases happ

/-- Unlogged resolution (`ledgerLogged = false`) cannot satisfy `SOP26Valid`. -/
theorem sop26_unlogged_resolution_rejected (res : OversightResolution)
    (hlog : res.ledgerLogged = false) : ¬ SOP26Valid res := by
  intro hv
  rcases hv with ⟨_, _, _, _, _, _, hlg⟩
  rw [hlog] at hlg
  cases hlg

/-- Any duplicate-option padding (`A = B`, `A = C`, or `B = C`) provably fails `SOP26Valid`. -/
theorem sop26_duplicate_option_rejected (res : OversightResolution)
    (hdup : res.optionA = res.optionB ∨ res.optionA = res.optionC ∨ res.optionB = res.optionC) :
    ¬ SOP26Valid res := by
  intro hv
  rcases hv with ⟨_, _, _, hab, hac, hbc, _⟩
  cases hdup with
  | inl heq => exact hab heq
  | inr hrest =>
      cases hrest with
      | inl heq => exact hac heq
      | inr heq => exact hbc heq

/-- Every `SOP26Valid` resolution offers exactly `3` (`>= 3`) pairwise-distinct strategies. -/
theorem sop26_three_way_choice_cardinality (res : OversightResolution) (hv : SOP26Valid res) :
    distinctOptionCount res.optionA res.optionB res.optionC = 3 ∧
    3 ≤ distinctOptionCount res.optionA res.optionB res.optionC := by
  rcases hv with ⟨_, _, _, hab, hac, hbc, _⟩
  have hba : res.optionB ≠ res.optionA := fun h => hab h.symm
  have hca : res.optionC ≠ res.optionA := fun h => hac h.symm
  have hcb : res.optionC ≠ res.optionB := fun h => hbc h.symm
  have hb_eq : (res.optionB == res.optionA) = false := nat_beq_false_of_ne hba
  have hca_eq : (res.optionC == res.optionA) = false := nat_beq_false_of_ne hca
  have hcb_eq : (res.optionC == res.optionB) = false := nat_beq_false_of_ne hcb
  have hcnt : distinctOptionCount res.optionA res.optionB res.optionC = 3 := by
    unfold distinctOptionCount
    rw [hb_eq, hca_eq, hcb_eq]
    rfl
  exact ⟨hcnt, by rw [hcnt]; exact Nat.le.refl⟩

/-- Duplicate options strictly drop `distinctOptionCount` below `3`. -/
theorem sop26_duplicate_drops_cardinality_below_three (a b c : Nat)
    (hdup : a = b ∨ a = c ∨ b = c) : distinctOptionCount a b c ≤ 2 := by
  unfold distinctOptionCount
  cases hdup with
  | inl hab =>
      have hba : (b == a) = true := nat_beq_true_of_eq hab.symm
      rw [hba]
      cases ((c == a) || (c == b)) with
      | true => exact Nat.le.step Nat.le.refl
      | false => exact Nat.le.refl
  | inr hrest =>
      cases hrest with
      | inl hac =>
          have hca : (c == a) = true := nat_beq_true_of_eq hac.symm
          rw [hca]
          cases (b == a) with
          | true => exact Nat.le.step Nat.le.refl
          | false => exact Nat.le.refl
      | inr hbc =>
          have hcb : (c == b) = true := nat_beq_true_of_eq hbc.symm
          rw [hcb]
          cases (c == a) with
          | true =>
              cases (b == a) with
              | true => exact Nat.le.step Nat.le.refl
              | false => exact Nat.le.refl
          | false =>
              cases (b == a) with
              | true => exact Nat.le.step Nat.le.refl
              | false => exact Nat.le.refl

/-- Constructive non-vacuity witness: a valid 3-option resolution reaches `.Resolved` from `.Idle`. -/
def canonicalOversightFlag : OversightFlag :=
  { turnId := 1, oversightFlagged := true, descriptionHash := 7308 }

def canonicalOversightResolution : OversightResolution :=
  { rootCauseInvestigated := true
    systemicFixApplied := true
    appliedFixVerified := true
    optionA := 1
    optionB := 2
    optionC := 3
    ledgerLogged := true }

theorem sop26_valid_witness_exists :
    SOP26Valid canonicalOversightResolution ∧
    OversightTrace .Idle
      [.FlagOversight canonicalOversightFlag, .BeginInvestigation, .ApplyResolution canonicalOversightResolution]
      (.Resolved canonicalOversightFlag canonicalOversightResolution) := by
  have hv : SOP26Valid canonicalOversightResolution :=
    ⟨rfl, rfl, rfl, by decide, by decide, by decide, rfl⟩
  refine ⟨hv, ?_⟩
  exact OversightTrace.step
    (OversightStep.flag canonicalOversightFlag rfl)
    (OversightTrace.step
      (OversightStep.investigate canonicalOversightFlag)
      (OversightTrace.step
        (OversightStep.resolve canonicalOversightFlag canonicalOversightResolution rfl hv)
        (OversightTrace.refl _)))

/-! ## Part 3: Fail-Open One-Shot PreInvocation Hook Loop-Safety -/

/-- Persistent dedup state of the PreInvocation `sop26_oversight_guard` hook. -/
structure HookState where
  lastAlertedTurn : Option Nat
  pendingDirective : Bool
  resolved : Bool
  deriving Repr, DecidableEq

/-- One PreInvocation hook evaluation on `(turnId, isOversight)`.
    Returns `(nextState, emittedCount)` where `emittedCount ∈ {0, 1}`. -/
def hookStep (st : HookState) (turnId : Nat) (isOversight : Bool) : HookState × Nat :=
  match isOversight with
  | false => (st, 0)
  | true =>
      match st.lastAlertedTurn with
      | some prev =>
          match (prev == turnId) with
          | true => (st, 0)
          | false => ({ lastAlertedTurn := some turnId, pendingDirective := true, resolved := false }, 1)
      | none =>
          ({ lastAlertedTurn := some turnId, pendingDirective := true, resolved := false }, 1)

/-- Clean state reset once the oversight turn has been resolved. -/
def hookResolve (st : HookState) : HookState :=
  { st with pendingDirective := false, resolved := true }

/-- Total emitted directives across `k` repeated PreInvocation polls on the same `(turnId, isOversight)`. -/
def hookRepeatSameTurn (st : HookState) (turnId : Nat) (isOversight : Bool) : Nat → HookState × Nat
  | 0 => (st, 0)
  | k + 1 =>
      ( (hookRepeatSameTurn (hookStep st turnId isOversight).1 turnId isOversight k).1
      , (hookStep st turnId isOversight).2 +
        (hookRepeatSameTurn (hookStep st turnId isOversight).1 turnId isOversight k).2 )

private theorem hookStep_false (st : HookState) (turnId : Nat) :
    hookStep st turnId false = (st, 0) := rfl

private theorem hookStep_true_none (st : HookState) (turnId : Nat)
    (hal : st.lastAlertedTurn = none) :
    hookStep st turnId true = ({ lastAlertedTurn := some turnId, pendingDirective := true, resolved := false }, 1) := by
  unfold hookStep
  rw [hal]

private theorem hookStep_true_some_eq (st : HookState) (prev turnId : Nat)
    (hal : st.lastAlertedTurn = some prev) (hpeq : (prev == turnId) = true) :
    hookStep st turnId true = (st, 0) := by
  unfold hookStep
  rw [hal]
  change (match (prev == turnId) with
    | true => (st, 0)
    | false => ({ lastAlertedTurn := some turnId, pendingDirective := true, resolved := false }, 1)) = (st, 0)
  rw [hpeq]

private theorem hookStep_true_some_ne (st : HookState) (prev turnId : Nat)
    (hal : st.lastAlertedTurn = some prev) (hpeq : (prev == turnId) = false) :
    hookStep st turnId true = ({ lastAlertedTurn := some turnId, pendingDirective := true, resolved := false }, 1) := by
  unfold hookStep
  rw [hal]
  change (match (prev == turnId) with
    | true => (st, 0)
    | false => ({ lastAlertedTurn := some turnId, pendingDirective := true, resolved := false }, 1)) =
    ({ lastAlertedTurn := some turnId, pendingDirective := true, resolved := false }, 1)
  rw [hpeq]

/-- Once `st.lastAlertedTurn = some turnId`, `hookStep` never emits again for that `turnId`. -/
theorem sop26_hook_already_alerted_silent (st : HookState) (turnId : Nat) (isOversight : Bool)
    (hal : st.lastAlertedTurn = some turnId) :
    hookStep st turnId isOversight = (st, 0) := by
  cases isOversight with
  | false => rfl
  | true => exact hookStep_true_some_eq st turnId turnId hal (nat_beq_refl_pure turnId)

/-- Repeated polling after `lastAlertedTurn = some turnId` emits `0` across all `k` polls. -/
theorem sop26_hook_repeat_after_alert_zero (st : HookState) (turnId : Nat) (isOversight : Bool)
    (hal : st.lastAlertedTurn = some turnId) :
    ∀ k : Nat, (hookRepeatSameTurn st turnId isOversight k).2 = 0 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
      unfold hookRepeatSameTurn
      rw [sop26_hook_already_alerted_silent st turnId isOversight hal]
      change 0 + (hookRepeatSameTurn st turnId isOversight k).2 = 0
      rw [Nat.zero_add]
      exact ih

private theorem hookRepeat_false_zero (st : HookState) (turnId : Nat) :
    ∀ k : Nat, (hookRepeatSameTurn st turnId false k).2 = 0 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
      unfold hookRepeatSameTurn
      rw [hookStep_false]
      change 0 + (hookRepeatSameTurn st turnId false k).2 = 0
      rw [Nat.zero_add]
      exact ih

/-- Fail-open PreInvocation loop-safety theorem:
    (1) any second poll on the same `turnId` emits `0`;
    (2) any `k` consecutive polls on the same `turnId` emit `≤ 1` total directive;
    (3) `hookResolve` clears `pendingDirective = false` and marks `resolved = true`. -/
theorem sop26_hook_loop_safe_one_shot (st : HookState) (turnId : Nat) (isOversight : Bool) (k : Nat) :
    (hookStep (hookStep st turnId isOversight).1 turnId isOversight).2 = 0 ∧
    (hookRepeatSameTurn st turnId isOversight k).2 ≤ 1 ∧
    ((hookResolve st).pendingDirective = false ∧ (hookResolve st).resolved = true) := by
  have h2nd : (hookStep (hookStep st turnId isOversight).1 turnId isOversight).2 = 0 := by
    cases isOversight with
    | false => rfl
    | true =>
        cases hal : st.lastAlertedTurn with
        | none =>
            rw [hookStep_true_none st turnId hal]
            rw [sop26_hook_already_alerted_silent
              { lastAlertedTurn := some turnId, pendingDirective := true, resolved := false }
              turnId true rfl]
        | some prev =>
            cases hpeq : (prev == turnId) with
            | true =>
                rw [hookStep_true_some_eq st prev turnId hal hpeq]
                rw [hookStep_true_some_eq st prev turnId hal hpeq]
            | false =>
                rw [hookStep_true_some_ne st prev turnId hal hpeq]
                rw [sop26_hook_already_alerted_silent
                  { lastAlertedTurn := some turnId, pendingDirective := true, resolved := false }
                  turnId true rfl]
  have hrep : (hookRepeatSameTurn st turnId isOversight k).2 ≤ 1 := by
    cases k with
    | zero => exact nat_zero_le_one
    | succ k' =>
        cases isOversight with
        | false =>
            rw [hookRepeat_false_zero st turnId (k' + 1)]
            exact nat_zero_le_one
        | true =>
            unfold hookRepeatSameTurn
            cases hal : st.lastAlertedTurn with
            | none =>
                rw [hookStep_true_none st turnId hal]
                change 1 + (hookRepeatSameTurn { lastAlertedTurn := some turnId, pendingDirective := true, resolved := false } turnId true k').2 ≤ 1
                rw [sop26_hook_repeat_after_alert_zero
                  { lastAlertedTurn := some turnId, pendingDirective := true, resolved := false }
                  turnId true rfl k']
                exact Nat.le.refl
            | some prev =>
                cases hpeq : (prev == turnId) with
                | true =>
                    rw [hookStep_true_some_eq st prev turnId hal hpeq]
                    have hpe : prev = turnId := nat_eq_of_beq_true_pure prev turnId hpeq
                    have hal' : st.lastAlertedTurn = some turnId := by rw [hal, hpe]
                    change 0 + (hookRepeatSameTurn st turnId true k').2 ≤ 1
                    rw [sop26_hook_repeat_after_alert_zero st turnId true hal' k']
                    exact nat_zero_le_one
                | false =>
                    rw [hookStep_true_some_ne st prev turnId hal hpeq]
                    change 1 + (hookRepeatSameTurn { lastAlertedTurn := some turnId, pendingDirective := true, resolved := false } turnId true k').2 ≤ 1
                    rw [sop26_hook_repeat_after_alert_zero
                      { lastAlertedTurn := some turnId, pendingDirective := true, resolved := false }
                      turnId true rfl k']
                    exact Nat.le.refl
  exact ⟨h2nd, hrep, ⟨rfl, rfl⟩⟩

/-! ## Part 4: K-11 Portal Anti-Skim Depth Convergence Gate -/

/-- Convergence audit record for one excavated portal in a batch. -/
structure PortalEntry where
  portalId : Nat
  hasOperatorCardV1 : Bool
  hasIntraWaveCrossCheck : Bool
  hasPastWorkInterposition : Bool
  hasExactOrEmpiricalVerification : Bool
  deriving Repr, DecidableEq

/-- Complete K-11 depth invariant for a single portal. -/
def PortalEntry.isDeeplyConverged (p : PortalEntry) : Prop :=
  p.hasOperatorCardV1 = true ∧
  p.hasIntraWaveCrossCheck = true ∧
  p.hasPastWorkInterposition = true ∧
  p.hasExactOrEmpiricalVerification = true

/-- Universal 100% batch convergence predicate over all portals in a list. -/
def AllConverged : List PortalEntry → Prop
  | [] => True
  | p :: ps => p.isDeeplyConverged ∧ AllConverged ps

/-- Membership extraction lemma for `AllConverged` (literal `[]` axioms). -/
theorem allConverged_mem {batch : List PortalEntry} {p : PortalEntry}
    (hall : AllConverged batch) (hmem : p ∈ batch) : p.isDeeplyConverged := by
  induction batch with
  | nil => cases hmem
  | cons q qs ih =>
      rcases hall with ⟨hq, hqs⟩
      cases hmem with
      | head => exact hq
      | tail _ htail => exact ih hqs htail

/-- Lifecycle state of an excavated portal batch (`K-11`). -/
inductive PortalBatchState where
  | Cataloged (batch : List PortalEntry)
  | Converging (batch : List PortalEntry)
  | ClosedConverged (batch : List PortalEntry)
  deriving Repr, DecidableEq

/-- Governed transition relation for portal batches (`K-11` anti-skim gate). -/
inductive PortalBatchStep : PortalBatchState → PortalBatchState → Prop where
  | beginConvergence (batch : List PortalEntry) :
      PortalBatchStep (.Cataloged batch) (.Converging batch)
  | closeConverged (batch : List PortalEntry)
      (hnonempty : 1 ≤ batch.length) (hall : AllConverged batch) :
      PortalBatchStep (.Converging batch) (.ClosedConverged batch)

/-- Main K-11 theorem: a portal batch cannot transition to `ClosedConverged` unless
    `batch.length >= 1` AND 100% of its portals satisfy `OPERATOR_CARD_V1`,
    intra-wave cross-check, past-work interposition, and exact/empirical verification. -/
theorem portal_batch_close_requires_convergence (batch : List PortalEntry)
    (hclose : PortalBatchStep (.Converging batch) (.ClosedConverged batch)) :
    1 ≤ batch.length ∧ AllConverged batch ∧ (∀ p, p ∈ batch → p.isDeeplyConverged) := by
  cases hclose with
  | closeConverged _ hne hall =>
      exact ⟨hne, hall, fun p hmem => allConverged_mem hall hmem⟩

/-- Skimmed batch obstruction: if ANY single portal `p ∈ batch` fails any K-11 criterion,
    the batch provably cannot close as `ClosedConverged`. -/
theorem portal_batch_skimmed_cannot_close (batch : List PortalEntry) (p : PortalEntry)
    (hmem : p ∈ batch) (hskim : ¬ p.isDeeplyConverged) :
    ¬ PortalBatchStep (.Converging batch) (.ClosedConverged batch) := by
  intro hclose
  rcases portal_batch_close_requires_convergence batch hclose with ⟨_, _, hall_mem⟩
  exact hskim (hall_mem p hmem)

/-- Anti-vacuity: an empty portal batch (`[]`) cannot close as `ClosedConverged`. -/
theorem portal_batch_empty_cannot_close :
    ¬ PortalBatchStep (.Converging []) (.ClosedConverged []) := by
  intro hclose
  cases hclose with
  | closeConverged _ hne _ => cases hne

/-- Constructive non-vacuity witness for a deeply converged portal batch (`P539..P540`). -/
def canonicalConvergedBatch : List PortalEntry :=
  [ { portalId := 539
      hasOperatorCardV1 := true
      hasIntraWaveCrossCheck := true
      hasPastWorkInterposition := true
      hasExactOrEmpiricalVerification := true }
  , { portalId := 540
      hasOperatorCardV1 := true
      hasIntraWaveCrossCheck := true
      hasPastWorkInterposition := true
      hasExactOrEmpiricalVerification := true } ]

theorem portal_batch_closed_witness_exists :
    PortalBatchStep (.Converging canonicalConvergedBatch) (.ClosedConverged canonicalConvergedBatch) := by
  exact PortalBatchStep.closeConverged canonicalConvergedBatch
    (Nat.le.step Nat.le.refl)
    ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨⟨rfl, rfl, rfl, rfl⟩, trivial⟩⟩

end Sop26OversightGuard
