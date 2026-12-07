# Track S8 (`AUDIT-105R`): `Moissanite-Labs/exo#934` Swarm Architecture & Two-Zone Hybrid Airlock Certifier

- **Audit ID:** `AUDIT-105R` (Track S8 — closes `#665` `EXO105-BYPASS-01..03` and `#667` Blinded Air-Gapped Verifier 3 Catches `1`–`6`)
- **Honest Novelty Tier (Law 4):** **`N0`** — formal pure-$\mathbb{Z}/\mathbb{Q}$ executable state-machine, schema, and observational non-interference verification over existing primary specifications (`Moissanite-Labs/exo#934`, open Swarm PRs `#1019`/`#1028`/`#1030`/`#1035`/`#1189`/`#1190`/`#1200`/`#1218`, and `Foundation-0/aletheia#10` `EMPIRICAL_CLAIMS.md`). No novel theorem, algorithm, or production runtime claim is made.
- **Scope & Strict Read-Only Boundary:** All `Moissanite-Labs/exo` artifacts were fetched read-only via GitHub API and pinned by exact commit SHA and SHA-256 digest (`0` writes, `0` commits, `0` PR comments to `Moissanite-Labs/exo`).
- **Artifacts in this directory:**
  - [exo_swarm_oracle.py](exo_swarm_oracle.py) — Pure-$\mathbb{Z}/\mathbb{Q}$ stdlib oracle (`0` floats, `0` bare `assert`s): Pillar 2 concurrency state-machine certifier (`I1`–`I4` + PR `#1200` `SupervisionPolicy.decide` & retry `TaskIdentity` pinning) and Pillar 3 Two-Zone Hybrid Swarm Airlock certifier + observational non-interference verifier.
  - [exo_swarm_audit.py](exo_swarm_audit.py) — Dual-mode `--live` / `--standalone` audit runner emitting canonical zero-float JSON certificates (`--live` verifies exact byte lengths and SHA-256 digests of all `10` pinned intake files, symbol/regex-parses `discussion_934_full.md` + `6` PR files, and hash-verifies the remaining `3` PR source files).
  - [test_exo_swarm_r5.py](test_exo_swarm_r5.py) — Assertion-free R5 mutation, AST `BoolOp` single-clause, adversarial bypass (`EXO105-BYPASS-01..03` + Air-Gapped Catches `1`–`6`), and synthetic mini-intake known-answer test suite.
  - [exo_swarm_certificate.json](exo_swarm_certificate.json) — Committed `--live` canonical JSON certificate (`sha256: 6c7f750b1e94e4ab03667cda7c42dde553d2136002e15d4f07f29204b8b3ca44`, inner `certificate_sha256: d073e932e08bee946a5857773ac5ccdebdb0eb9623fec0bc128a64d6a8219b3d`).

---

## 1. Pillar 1 — Primary Extraction of `Moissanite-Labs/exo#934` & Open Swarm PRs

### 1.1 Discussion `#934` Feature Register (`48` Stable Feature IDs)
Live parsing of `discussion_934_full.md` (`20,351` bytes, `sha256: 070009f18c3dd2810b6578ee5200c67743d77dac716cb85b4a08e9e244bed508`, `@abu-aska` opening post + `@razi-exo` Comment 1 `2026-10-29` & Comment 2 `2026-11-05`) confirms exactly **`48`** stable feature IDs across `8` groups:

| Prefix | Domain | Count | IDs | Key Architectural Invariants |
|---|---|---:|---|---|
| `P` | Persistent Profiles | `5` | `P01`–`P05` | Seat reuse (`P01`), truthful attribution (`P04`), multi-session isolation (`P05`) |
| `M` | Private & Shared Memory | `6` | `M01`–`M06` | Strict private memory (`M01`), deliberate publication (`M03`), revision/conflict tracking (`M04`), engine-enforced retrieval boundaries across history/search/recall/summaries/replay (`M05`) |
| `G` | Shared Group Runtime | `10` | `G01`–`G10` | Actual overlapping concurrency (`G02`), per-member delivery/consumption cursors (`G03`), restart recovery without duplicating completed side effects (`G04`), valid silence / loop prevention (`G08`), workspace isolation (`G10`) |
| `S` | Socratic Mode | `4` | `S01`–`S04` | Shared concurrent room (`S01`), dynamic mid-flight steering (`S02`), explicitly **no round-robin scheduler** (`S03`), non-scheduler human participation (`S04`) |
| `C` | Conductor Mode | `5` | `C01`–`C05` | Single conductor session (`C01`), **private worker channels** invisible to siblings (`C02`), concurrent non-batched replies (`C03`), **no authority escalation** (`C05`: routing grants zero self-approval or override power) |
| `D` | Advanced Delegation | `10` | `D01`–`D10` | 3 backends (`D01`), named model routes (`D02`), allowlisted profile routes (`D03`), fail-closed pre-spawn validation (`D05`), core-owned lifecycle (`D06`), credential-reference-only receipts (`D07`, `D10`) |
| `U` | CLI/TUI & Desktop Parity | `5` | `U01`–`U05` | Shared runtime API (`U01`), observable receipts (`U02`), truthful stop/disconnect handling (`U03`), no duplicate workers on concurrent attach (`U04`), config parity (`U05`) |
| `A` | Protean Audit Gates | `3` | `A01`–`A03` | Inventory (`A01`), source/license reuse (`A02`), explicit visibility of deferred capabilities (`A03`) |

Comment 2 (`2026-11-05`) shifts verification toward **executable evidence over adversarial prose**, declaring four initial concurrency/security properties (`I1`–`I4`) and explicitly stating: *"Agreement between agents is not acceptance evidence"* and *"Passing tests are not proofs."*

### 1.2 Open Swarm PR Inventory (`8` PRs, Pinned by Exact Commit SHA & File SHA-256)

| PR | Branch / Head Commit | Pinned Source File | Bytes | SHA-256 (first 16 hex) | Verified Mechanism / Scope Limit |
|---:|---|---|---:|---|---|
| `#1019` | `feat/swarm-launch-modes` @ `943ccb3919df` | `src/exo/group_launch.py` | `15,628` | `602e4eb063446897` | `mode in ("conductor", "socratic")`; explicit conductor rejected in `socratic` mode; mode-derived audiences; owner excluded from group members |
| `#1028` | `feat/swarm-exact-route-provider` @ `256c7a4b05be` | `src/exo/core/models/router.py` | `43,023` | `cbb23ab82fab20f8` | `Router.stream(..., _exact=...)` & `Router.provider_for()` pin one route with zero fallback while sharing cooldown/breaker/spend state |
| `#1030` | `feat/swarm-delegation-route-execution` @ `90a3fca68e93` | `src/exo/core/agents/delegate.py` | `28,663` | `7f2406917023f9c2` | Named route execution, no tier escalation above parent, `BLOCKED_TOOLS`/`BLOCKED_TOOLSETS` blocking `bus`/`memory`/`peers`; `READ_ONLY = {"critic", "scout"}` |
| `#1035` | `feat/swarm-knowledge-context` @ `932d5b0a964e` | `src/exo/core/group_knowledge.py` | `16,306` | `30a90d86b8e14ca4` | `M02`–`M04` opt-in `knowledge=False` default, owner-only CAS publish, `DEFAULT_MAX_ITEMS = 20`, `DEFAULT_MAX_CHARS = 16000`, untrusted reference data framing |
| `#1189` | `feat/swarm-task-contract` @ `281b14423e9b` | `src/exo/core/group_task_contract.py` | `25,900` | `fb6967eb13aa7784` | Standalone plan validator (`I1`–`I18`): DAG acyclicity, `19` banned `ELEVATION_CAPABILITIES` (`I11a`), anti-self-review (`I14`), read-only `REVIEWER_ROLES = {"critic", "reviewer", "verifier"}` (`I15`). Explicitly notes lexical-only scope check (not an OS sandbox) |
| `#1190` | `feat/swarm-plan-executor` @ `5b593c94c547` | `src/exo/core/group_plan_execution.py` | `36,111` | `7ccad586cb173658` | Durable plan claim before engine start, idempotent cleanup retry over pending rows only; fails closed on double start+cleanup fault |
| `#1200` | `feat/swarm-durable-attempt-foundation` @ `ccdc929ace0a` | `src/exo/core/group_attempt_ledger.py` + `src/exo/core/group_supervision.py` | `19,891` + `4,930` | `9dd1ccad579b6ea5` + `b5c38a6f60151093` | Standalone SQLite `AttemptLedger` with monotonic `epoch` fencing, `dispatch_intent`, `reconciliation_required`; sticky `stop`, `max_retries = 0` default, pure `SupervisionPolicy.decide()` |
| `#1218` | `fix/tla2tools-pin-republish` @ `655cec724f8a` | `specs/seat-binding/conformance/CI-INTERFACE.md` | `5,103` | `668f7768e4aa38df` | Repins `tla2tools.jar` `v1.8.0` SHA-256 to `7a0a1e90628ebff2e3e8733375f8b684fa59504d2e02bddc4cb51a7679bb7e04` after upstream `2026-11-06` republish; exit code `3` on missing Java/TLC |

### 1.3 Live-Detected Cross-PR Contract Tension (`PR #1189` vs. `PR #1030`)
Live parsing in `exo_swarm_audit.py` automatically detects an unmerged contract mismatch between two open Swarm PRs:
- **PR `#1189` (`src/exo/core/group_task_contract.py`):** `REVIEWER_ROLES = frozenset({"critic", "reviewer", "verifier"})` enforces rule `I15` — any task assigned role `verifier` MUST have empty `write_scopes` (strictly read-only).
- **PR `#1030` (`src/exo/core/agents/delegate.py`):** `READ_ONLY = {"critic", "scout"}` explicitly excludes `verifier` (commenting *"builder and verifier may edit files and run commands"*).

Before wiring `group_task_contract.py` into `Delegator` / `GroupPlanExecutor`, Exo must reconcile whether a `verifier` executes strictly read-only (recommended for Zone-B blinded clean-room verification, with scratch temp directories isolated outside the repository) or carries explicit bounded write scopes in both modules.

---

## 2. Pillar 2 — Formal Concurrency State-Machine Certifier (`I1`–`I4`)

`exo_swarm_oracle.py` implements two pure-$\mathbb{Z}$ executable mirrors of `exo#934` Comment 2 and PR `#1200`:
1. **`decide_supervision_retry(...)`:** Exact pure-stdlib mirror of PR `#1200`'s `SupervisionPolicy.decide()`. Only a positively classified `"transient"` failure with `"not_dispatched"` effects on a `"failed"`, non-stopped task with `attempt_number <= max_retries` returns `action = "retry"`. Stopped/cancelled states, terminal failure classes (`cancelled`, `denied`, `spend_limit`, `permanent`), uncertain/external effects, or unconfirmed states all fail closed to `"final"` or `"reconcile"`.
2. **`certify_exo_concurrency_trace(spec)`:** Fail-closed transition certifier (rejecting unexpected event keys, non-JSON containers, and unhashable lookups) enforcing:
   - **`I1` (Exclusive Reservation, Epoch Fencing & Retry `TaskIdentity`):** No competing reservation while a task is non-pending (`I1_COMPETING_RESERVATION`); strict monotonic integer `epoch == ts["epoch"] + 1` (`I1_NON_MONOTONIC_EPOCH`); retry reserves on the same task must keep the original `assigned_actor` (`I1_RETRY_ACTOR_IDENTITY_MISMATCH`); every `ack`, `dispatch`, `fail`, `mark_uncertain`, `complete`, and `action` must match the exact active `(holder, epoch)` fence (`_fence_matches`).
   - **`I2` (Sticky Stop, Terminal Non-Resumption & Post-Dispatch Contradiction Check):** Both `stop_plan` and `stop_task` are sticky (`I2_PLAN_STOP_IS_STICKY`, `I2_TASK_STOP_IS_STICKY`); stopped, completed, or `uncertain` (`reconciliation_required`) tasks reject `reserve`, `dispatch`, `fail`, `mark_uncertain`, `complete`, `action`, `retry`, and `continue`; post-dispatch `retry`/`continue` cannot falsely assert `effect_class="not_dispatched"` (`I2_DISPATCHED_EFFECT_CLASS_CONTRADICTION`).
   - **`I3` (Ack $\neq$ Completion):** `ack` and `dispatch` never satisfy `claim_complete`; `complete` requires prior `dispatch_intent` plus a valid non-uniform lowercase 64-hex `artifact_sha256` (rejecting `"0"*64` and uniform-hex placeholders).
   - **`I4` (No Coordination Authority Expansion — `C05` + `I11a`):** All `19` `EXO_ELEVATION_CAPABILITIES` from PR `#1189` are banned both in host grants and in runtime `action` requests using `.strip().lower()` canonicalization (`"APPROVE"`, `" escalate "` rejected); canonical lowercase capabilities only (`CAP_RE`); `action` requires an active reservation & matching fence; `self_approve=True` is rejected; `route_tier` cannot exceed the actor's own tier rank (`fast < standard < deep`).

In `exo_swarm_certificate.json`, the compliant 10-event trace (`plan-exo-001`) passes with `0` violations, while all four explicit counterexample traces (`plan-cex-i1`..`i4`) are deterministically rejected with exact violation codes (`EV1:I1_COMPETING_RESERVATION:t1`, `EV2:I2_ILLEGAL_RETRY:t1:cancelled`, `EV2:I3_ACK_OR_PENDING_COUNTED_AS_COMPLETION:t1`, and `I4` self-approval + case-shifted `"APPROVE"` elevation + tier escalation).

---

## 3. Pillar 3 — Two-Zone Hybrid Swarm Airlock & Observational Non-Interference

Synthesizing `exo#934`'s dual modes (`Socratic` vs. `Conductor`), memory rules (`M03`, `M05`), and authority limits (`C02`, `C05`) with `Foundation-0/aletheia#10` (`EMPIRICAL_CLAIMS.md` Part E / Part I separation + `ClaimLedger`), `exo_swarm_oracle.py` certifies the **Two-Zone Hybrid Swarm Topology**:

```
Zone A: Socratic Discovery Room          Airlock (M03 Strip)          Zone B: Blinded Verifier Chamber
┌─────────────────────────────────┐     ┌───────────────────────┐     ┌────────────────────────────────┐
│ mode="socratic", conductor=None │     │ ONLY:                 │     │ channel_mode="private_c02"     │
│ >=2 unique participants         │────▶│  • claim_ledger (N0)  │────▶│ verifier_seat ∉ Zone A (R3)    │
│ round_robin_enforced=False (S03)│     │  • pinned_inputs+seeds│     │ read_scope=[envelope_id] (M05) │
│ silent_turns_allowed=True (G08) │     │  • artifact_bundle    │     │ blocked: bus,memory,peers,...  │
│ >=2 distinct hypotheses         │     │                       │     │ can_read_zone_a_board=False    │
│ output_tag=UNVERIFIED_HYPOTHESIS│     │ STRIPS: transcript,   │     │ can_approve_own_changes=False  │
│ agreement_counted_as_ev=False   │     │ authors, models,      │     │ write_scopes=[] (I15 read-only)│
└─────────────────────────────────┘     │ votes, agreement_cnt  │     └───────────────┬────────────────┘
                                        └───────────────────────┘                     │
                                                                                      ▼
                                                                      Structured Verdict Packet:
                                                                      envelope_sha256 + Part E verdict +
                                                                      Part I grade + R5 counts + minimal cex
```

- **Strict Envelope Validation (`validate_airlock_envelope`) & Airlock Isolation (`strip_zone_a_to_airlock_envelope`):** Deep-copies stripped payloads across the Airlock (zero mutable aliasing); rejects IEEE-754 floats, `complex`/`set`/`frozenset`/non-JSON objects, unknown keys, any nested key (including inside tuples or under non-string keys) matching `FORBIDDEN_AIRLOCK_LEAK_KEYS` (`15` social/persuasion keys with `.strip().lower()`), unsafe/duplicate relative paths, invalid or uniform-hex (`"0"*64`) 64-hex digests, duplicate or negative `seeds`, control characters or whitespace/case-duplicate grammar entries, missing `code`/`test` roles, and non-`N0` default novelty.
- **Zone-B & Verdict Consistency (`certify_two_zone_airlock`):** Enforces case-insensitive `R3` disjointness (`verifier_seat.lower() not in {p.lower() for p in zone_a.participants}`), `part_i_grade <= claim_ledger.linguistic_ceiling` (for non-`EXACT_ONLY_NA`), adverse (`FALSIFIED`/`NOT_SHOWN`) grade capping (`E0_LEAD` / `EXACT_ONLY_NA` only), and `part_e_verdict` vs. `outcome_matched` polarity consistency.
- **Exact Observational Non-Interference (`verify_observational_non_interference`):** Certifies that two Zone-A rooms whose `transcript`, `authors`, `models`, and `agreement_count` are all strictly distinct — e.g., unanimous enthusiastic agreement (`agreement_count = 2`) vs. skeptical dissent (`agreement_count = 0`) — strip via `strip_zone_a_to_airlock_envelope()` to **both-valid, byte-identical** (`v1["passed"] and v2["passed"] and b1 == b2`) canonical Zone-B envelopes (`envelope_sha256: 0caf09aebb49cc72a479b700d7fc6130183535da63f8f23b0470a111f3b549ad`).
- **Adversarial Leak Rejection:** The leaky counterexample in Pillar 3 (transcript leak + `alice-prover` self-verifying in Zone B + `zone_a_board` in `read_scope` + missing blocked channels + `can_read_zone_a_board=True` + `can_approve_own_changes=True` + non-empty `write_scopes`) is rejected with all **`9`** distinct violation codes logged in `exo_swarm_certificate.json`.

---

## 4. Verification & `aletheia v2.0.0` Receipts

- **Explicit Live vs. Standalone Parity (3-Mode Isolated `-I` R4 Determinism across `-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `--live --intake-root ../intake-exo-d934 --json`: bit-identical across all 3 modes (`sha256: 6c7f750b1e94e4ab03667cda7c42dde553d2136002e15d4f07f29204b8b3ca44`, byte-identical to committed [exo_swarm_certificate.json](exo_swarm_certificate.json), `live_intake_recounted: true`, `all_gates_passed: true`).
  - `--standalone --json`: bit-identical across all 3 modes (`sha256: 48654e6e978aa326fcac88a2fbbb7903d806db92aaa44a4c4de086c8b7060af8`, `live_intake_recounted: false`, offline zero-external-file replay).
- **Assertion-Free R5 Test Suite (`test_exo_swarm_r5.py`):** `5/5 OK` across `-I -B`, `-I -O -B`, and `-I -B -W error` (`0` bare `assert`s, `0` warnings).
- **Exhaustive Mutation & AST `BoolOp` Conjunct Sweeps (`0` survivors, `truncated=False`):**
  - `aletheia v2.0.0 mutate --max-mutants 0 --add-cwd`: **`163/163 (100.0%)`** KILLED on `exo_swarm_oracle.py` + **`13/13 (100.0%)`** KILLED on `exo_swarm_audit.py` = **`176/176 (100.0%)` KILLED**.
  - Exhaustive AST `BoolOp(And)` / `BoolOp(Or)` single-clause drop sweep: **`170/170 (100.0%)`** KILLED on `exo_swarm_oracle.py` + **`43/43 (100.0%)`** KILLED on `exo_swarm_audit.py` = **`213/213 (100.0%)` KILLED**.
- **Static & Safety Hygiene (`aletheia v2.0.0 audit-check --strict-ancestors --safety-scan --scripts exo_swarm_audit.py test_exo_swarm_r5.py`):** **`PASS`** (`5` files scanned, `3` `.py`, `1` `.json`, `2/2` R4 3-mode `-I` scripts bit-identical, `0` CRLF, `0` `__pycache__`, `0` local path leaks, `0` bare `assert`s, `0` syntax/JSON errors, `0` ancestor permission findings, `0` safety findings).

---

## 5. Honest Non-Claims & Remaining Gaps

1. **Formal Model $\neq$ Live Runtime Proof:** As `exo#934` Comment 2 notes, *"Passing tests are not proofs"* and checking a finite trace certifier in Python does not prove crash/power-loss safety of Exo's SQLite or async runtime. Integrating PR `#1200`'s `AttemptLedger` into PR `#1190`'s `GroupPlanExecutor` and running TLC over formal TLA+ models (once PR `#1218` / `#1217` resolves `tla2tools.jar` pinning) remains Exo's upstream implementation milestone.
2. **Not an OS Sandbox:** Mirroring `exo#934` §4 and PR `#1189`'s explicit caveat, engine-level audience restrictions (`M05`, `C02`) and lexical `write_scopes` checks do not isolate agents that possess unrestricted shell execution on the same host.
3. **Open PRs Not Merged to `main`:** All `8` extracted `Moissanite-Labs/exo` PRs (`#1019`..`#1218`) were `OPEN` at snapshot time; none are claimed shipped on `main`.
4. **Live vs. Standalone Mode Separation:** `--standalone` intentionally replays pinned intake metrics offline (`live_intake_recounted: false`) and does NOT claim live filesystem verification of `intake-exo-d934/`; only `--live` verifies exact byte lengths and SHA-256 digests of all `10` pinned primary artifacts.
