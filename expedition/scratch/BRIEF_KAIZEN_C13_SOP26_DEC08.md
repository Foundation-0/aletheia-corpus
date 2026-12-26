# Brief: `@kaizen-core` Cycle 13 — Formally Verified `SOP-26` / `CS-36` (PI Oversight Systemic-Fix + 2 Alternates Protocol) & `K-11` Portal Anti-Skim Gate (`2026-12-08`)

## PI Request & Context (`LPI-13`, `2026-12-08T13:27-06:00`)
The PI flagged two coupled things:
1. Portals `P539..P548` felt skimmed over instead of deeply converged with each other and past work (`portal-converge-539-548` `#7307` is currently running the deep remediation).
2. **"aletheia should have a feature where if a user highlights an oversight (like this) the coordinator (you) is directed (through formal verification like everything else) to investigate and apply a fix - i thought we had something like this already where you put a fix and even give me two other alternate options in case i want to change the fix."**

Investigation confirmed: we have `CS-33` (`SOP-12`, `scripts/sop12_guard.py`, formally verified in Lean) for confirmation-gating stalls, `CS-34` (`Law 2b`, formally verified) for premature abandonment, and `CS-35` (`SOP-24`, `apros`) for external writing — **but we did NOT yet have a formally verified `SOP-26` / `CS-36` PI-Oversight Systemic-Fix + 2-Alternates hook/guard or a mechanical `K-11` portal anti-skim depth gate!**

## Strict Constraints
- **STRICT `H4` (`0` Claude):** NEVER invoke Claude.
- **Backup First (`SOP-21`):** Save a clean backup under `$HOME/.gemini/config/plugins/aletheia-research/backups/sop26-oversight-guard-dec08/` before editing plugin files.
- **Size Budgets (`SOP-20`):** `rules/AGENTS.md` MUST stay strictly **`< 24,000 B`** (`23,796 B` right now -> tighten redundant phrasing if adding `SOP-26` summary, OR keep the full spec in `SKILL.md` / `QUICK_REFERENCE.md` + compact 1-line hook reference in `AGENTS.md`!). `SKILL.md` MUST stay strictly **`< 24,000 B`**.
- **Lean Admission (`K-06`):** Wrap `lake build` & `leanchecker --fresh` via `host_resource_guard.py --pool lean --min-mem-gib 4`. Zero `sorryAx`, zero custom axioms (literal `[]`), `leanchecker --fresh RC=0`.
- **Loop-Safe Fail-Open Hook:** Follow `hooks/context_hygiene_reset.py` + `scripts/sop12_guard.py` exact fail-open contract so the hook NEVER wedges a turn and NEVER false-triggers on normal user messages!

## Deliverables (Option A Applied & Formally Verified!)
1. **Locate Existing Formal Verification Proof Suite for `SOP-12`/`CS-33` & `Law 2b`/`CS-34`:**
   - Check where the Lean 4 formal proofs for `SOP-12` (`CS-33`) and `Law 2b` (`CS-34`) live (e.g., `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine/` or `$HOME/Projects/aletheia/`).
   - Add a companion Lean 4 (`v4.36.0`, zero Mathlib / matching the existing suite) module **`Sop26OversightGuard.lean`** (or exact naming convention of the existing `Sop12*` proof) proving with literal `[]` axioms & `leanchecker --fresh RC=0`:
     - `OversightStateMachine` & `SOP26Valid`: when `oversight_flagged = true`, resolution requires `(root_cause_investigated ∧ applied_fix_verified ∧ option_a ≠ option_b ∧ option_a ≠ option_c ∧ option_b ≠ option_c ∧ ledger_logged)`.
     - **`sop26_no_symptom_only_escape`**: symptom-only patching without systemic fix fails `SOP26Valid`.
     - **`sop26_three_way_choice_cardinality`**: every valid resolution offers `>= 3` pairwise-distinct strategies (`Option A` applied + `Option B` + `Option C` alternates; duplicate-option padding is provably rejected).
     - **`sop26_hook_loop_safe_one_shot`**: fail-open PreInvocation directive emits `<= 1` directive per oversight turn and resets cleanly once resolved (zero infinite loops).
     - **`portal_batch_close_requires_convergence`**: a portal batch of size `k >= 1` cannot transition to `CLOSED_CONVERGED` unless `100%` of portals carry an `OPERATOR_CARD_V1`, intra-wave cross-check, past-work interposition, and exact-oracle/empirical verification (`K-11` invariant!).

2. **Implement Deterministic Guard & PreInvocation Hook (`scripts/sop26_oversight_guard.py`):**
   - Model directly after `scripts/sop12_guard.py` (stdlib-only, R4-parity across `3x -I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s, fail-open).
   - **PreInvocation User Oversight Detector:** Inspects the latest user turn in the conversation transcript (deduped by step/turn ID so it fires at most once per user message!) for PI oversight / skimming / defect / missed-step signals (e.g., *"oversight"*, *"skimmed over"*, *"you missed"*, *"wasn't utilized"*, *"feels like .* skimmed"*, *"forgot to"*, *"slipped through"*, *"should have a feature"*, *"pointless and wasteful"*, *"didn't actually check"*, etc. — with careful negative-match exclusions so normal praise/questions/status checks produce **0** false positives!).
   - When triggered, injects a crisp 2-line directive:
     `[SOP-26 / CS-36 PI OVERSIGHT DETECTED] Formally verified protocol active: (1) investigate systemic root cause, (2) apply & verify Recommended Fix (Option A) cleanly, (3) present TWO distinct alternate options (Option B & Option C) in case PI wants to swap, and (4) log in PI_IDEAS_LEDGER/KAIZEN_CHANGELOG.`
   - **Resolution Validator (`--validate-reply` / `--selftest`):** Programmatically checks a reply/receipt for `(root_cause + Option A applied + Option B + Option C)` with pairwise distinctness (`CS-36`), mirroring the Lean theorems 1-to-1!
   - Wire fail-open into `hooks/context_hygiene_reset.py` (right alongside `sop12_guard`!) and add comprehensive unit tests (`tests/test_sop26_oversight_guard.py` — true positives like today's ZDR & skimmed-portals messages, true negatives, dedup/loop-safety, 3-option distinctness, R4 3-mode parity).

3. **Implement `K-11` Portal Anti-Skim Depth Check in `scripts/epistemic_health_check.py`:**
   - Add check **`K-11`** (`portal_convergence_depth`): inspects recent portal ranges recorded in `cartography/frontier_portals.md` and verifies that completed portal batches have matching convergence/braid receipts (`CONVERGENCE_WEAVES.md` or `scratch/PORTALS_*_CONVERGE*`), warning if recent portals were cataloged without intra-wave + past-work convergence!

4. **Update Plugin Docs, Living Ledger (`LPI-13`), Crystals & Validate (`RC=0`):**
   - Record **`LPI-13`** in `cartography/PI_IDEAS_LEDGER.md`, append to `cartography/PI_INBOX.jsonl`, update `cartography/EXPERIMENTATION_QUEUE.md` (`<=25` WIP), `verification/AUDIT_LOG.md`, `cartography/KAIZEN_CHANGELOG.md`, and `crystals/{coordinator_crystal,kaizen-core}.md`.
   - Document `SOP-26` / `CS-36` + `K-11` cleanly in `skills/aletheia-research/SKILL.md` (`< 24,000 B`), `references/QUICK_REFERENCE.md`, and compactly in `rules/AGENTS.md` (`< 24,000 B`, tighten wording if needed to keep headroom!).
   - Run ALL gates (`RC=0`):
     - `leanchecker --fresh` on `Sop26OversightGuard` (`0` sorry, `[]` axioms)
     - `python3 -I -B`, `-I -O -B`, `-I -B -W error` on `sop26_oversight_guard.py --selftest` & `pytest` full plugin test suite
     - `agy plugin validate --strict` PASS
     - `epistemic_health_check.py`, `crystal_formula_check.py`, `aletheia diagnose`, `audit-check --safety-scan` (`0` leaks/paths, `PYCACHE=0`).

## Final Turn (`SOP-17`)
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_KAIZEN_C13_SOP26_DEC08.md` (`<=30L` receipt with Lean file/theorem names + `leanchecker RC=0`, hook/script paths + SHAs, test counts, `AGENTS.md`/`SKILL.md` byte sizes).
- Call `post_message` (`<=8L`, `<=1,500 B`, `[done]` with file path, SHA-256, Lean/hook/test verdicts) AND `swarm_wait(since=...)` in the same final turn. Never emit `tool_calls=[]`.
