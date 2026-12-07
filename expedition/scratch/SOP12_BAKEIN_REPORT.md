# SOP-12 Formal Verification & Mechanical Bake-In Report (`CS-33`)

**Date:** 2026-12-04  
**Role:** Formal Verification & Aletheia Governance Engineer (`sop12-formal-bakein`)  
**Scope:** CPU-only (`0` GPU), `0` edits to `frontier_portals.md`, `EXPERIMENTATION_QUEUE.md`, or `AUDIT_LOG.md`.

---

## 1. Executive Summary

Aletheia `SOP-12` (Zero-Drop Auto-Dispatch of PI insights without waiting for user confirmation) is now both **formally verified** in Pure-`Init` Lean `4.36.0` (11/11 public theorems, **literal `[]` axioms**, `leanchecker --fresh RC=0`) and **mechanically baked in** across both the Aletheia CLI/diagnostics engine (`aletheia-s168-velocity-engine`) and the active `aletheia-research` Antigravity plugin (`CS-33: SOP-12 Confirmation-Stall Detector` + `aletheia-sop12-guard` runtime hook).

| Verification Pillar | Target | Verdict | Key Metric |
|---|---|---|---|
| Pure-`Init` Lean `4.36.0` | `$HOME/Projects/expedition/studies/aletheia_sop12_formal/Sop12ZeroDrop.lean` | **PASS** | `11/11` public theorems, **literal `[]` axioms** (`0` `Classical.choice`/`propext`/`Quot.sound`), `leanchecker --fresh RC=0`, `0` Lean audit findings |
| Independent Verifier | `$HOME/Projects/expedition/studies/aletheia_sop12_formal/verify_sop12_formal.py` | **PASS** | `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) bit-identical on `--live-lean` & `--self-test` (`9/9` R5 controls caught) |
| Engine `CS-33` Guard | `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine/aletheia/sop12_guard.py` | **PASS** | `aletheia mutate --max-mutants 0`: **`12/12` mutants killed (`100.0%`, `0` survivors)**; `tests/run_all.py`: **`274/274` tests OK** under `-I -B -W error` |
| Diagnostics Health | `python3 -B -m aletheia diagnose $HOME/Projects/expedition [--check-sop12]` | **PASS** | Default `12` patterns: `health_score = 95.0`; `--check-sop12` (`13` patterns): **`health_score = 95.4`** (`CS-33: CLEAR`, `risk=0`) |
| Plugin Runtime Hook & Rules | `$HOME/.gemini/config/plugins/aletheia-research/` | **PASS** | `agy plugin validate --strict`: **PASS** (`hooks 3`); `AGENTS.md = 23,859 B < 24,000 B`; `SKILL.md = 22,105 B < 24,000 B`; `4/4` (`3x -I`) + `62/62` hygiene tests OK |

---

## 2. Pure-`Init` Lean `4.36.0` Formalization (`studies/aletheia_sop12_formal/`)

### 2.1 Modeled Turn Transition System
File: `$HOME/Projects/expedition/studies/aletheia_sop12_formal/Sop12ZeroDrop.lean`  
Toolchain: `leanprover/lean4:v4.36.0` (`Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`)  
Dependencies: **Pure `Init` only** (`lake-manifest.json` `packages = []`, zero Mathlib, zero external imports, zero `sorry`/`admit`/`axiom`/`unsafe`/`native_decide`/`grind`/`simp`/`dsimp`/`decide`/`set_option`).

Core inductive definitions:
- `PIInsightEvent`, `ExpeditionRecord`, `ExpeditionRecord.isComplete`
- `PIInsightState`: `Received`, `AwaitingUserConfirmation` (banned CS-33 stall state), `DispatchedAndLogged`
- `CoordinatorEvent`: `ReceivePIInsight`, `AutoSteelmanQueueDispatch`, `EmitConfirmationGate`, `UserConfirmation`, `NoUserReply`
- `Transition` (full unconstrained single-step relation including both SOP-12 1-step auto-dispatch AND the legacy confirmation-stall transition so policy enforcement is genuinely load-bearing)
- `ConfirmationGateBanned`, `AllConfirmationGateBanned`, `Sop12Trace`, `UnconstrainedTrace`
- `runSop12Batch`, `BatchDispatchedCleanly`, `BatchPersistsUnderSilence`
- `ExternalSignOffKind`, `ActionClass`, `requiresUserConfirmation` (separates internal research auto-dispatch `false` from external destructive/public/PR/spend sign-off `true`)

### 2.2 Complete Theorem & Live `#print axioms` Inventory (11/11 Literal `[]`)

| # | Theorem | Formal Guarantee | Live `#print axioms` |
|---|---|---|---|
| 1 | `Sop12ZeroDrop.sop12_zero_drop` | Every `PIInsightEvent` reaches `DispatchedAndLogged` (`isComplete`, `stepCost = 1`, `userConfirmed = false`) in `1` compliant step without `UserConfirmation` | `[]` |
| 2 | `Sop12ZeroDrop.sop12_no_confirm_stall` | `AwaitingUserConfirmation` is provably unreachable along any `Sop12Trace` of arbitrary length from any non-stalled initial state | `[]` |
| 3 | `Sop12ZeroDrop.sop12_no_confirm_stall_from_received` | Direct corollary: no `Sop12Trace` from `Received ev` ever reaches `AwaitingUserConfirmation ev'` | `[]` |
| 4 | `Sop12ZeroDrop.sop12_trace_all_banned` | Every event in any `Sop12Trace` satisfies `AllConfirmationGateBanned` | `[]` |
| 5 | `Sop12ZeroDrop.confirmation_gate_banned_excludes_confirm` | `ConfirmationGateBanned` strictly excludes both `EmitConfirmationGate` and `UserConfirmation` | `[]` |
| 6 | `Sop12ZeroDrop.sop12_dispatched_persists_under_silence` | Dispatched insights remain permanently `DispatchedAndLogged` through any `k : Nat` consecutive `NoUserReply` steps | `[]` |
| 7 | `Sop12ZeroDrop.unconstrained_confirm_gate_deadlocks_on_silence` | **Non-tautology separation:** omitting `ConfirmationGateBanned` permits `EmitConfirmationGate` + `k` `NoUserReply` steps to trap an insight forever in `AwaitingUserConfirmation` | `[]` |
| 8 | `Sop12ZeroDrop.sop12_batch_preservation` | Multi-insight batch preserves exact count (`len(dispatched) = len(insights)`), exact ID list, 1-step zero-confirmation completeness, and persistence under `k` silence steps | `[]` |
| 9 | `Sop12ZeroDrop.sop12_parallel_batch_homomorphism` | Parallel split-and-merge `runSop12Batch (left ++ right) = runSop12Batch left ++ runSop12Batch right` preserves total length `left.length + right.length` and every ID | `[]` |
| 10 | `Sop12ZeroDrop.sop12_scope_separation` | `requiresUserConfirmation (.researchExpedition ev) = false` vs `requiresUserConfirmation (.externalSignOff kind) = true` (strictly disjoint) | `[]` |
| 11 | `Sop12ZeroDrop.sop12_non_vacuity_witness` | **Law-2b concrete witness** (`witnessEv1..3`, IDs `[101, 102, 103]`) proving all preconditions, 1-step dispatch, 3-step silence persistence, parallel batch equality, unconstrained stall trap, and scope separation are concretely realizable | `[]` |

### 2.3 Verification Commands & Results
- `lake build` -> `RC=0` (`Build completed successfully (4 jobs)`)
- `leanchecker --fresh Sop12ZeroDrop` -> **`RC=0`**
- `python3 -I -B / -I -O -B / -I -B -W error verify_sop12_formal.py --live-lean` -> **`PASS` (3x bit-identical, 11/11 literal `[]` axioms)**
- `python3 -I -B / -I -O -B / -I -B -W error verify_sop12_formal.py --self-test` -> **`PASS` (3x bit-identical, 9/9 R5 adversarial controls caught)**
- `aletheia audit-check Sop12ZeroDrop.lean --lean-audit --safety-scan` -> **`PASS` (`0` lean findings, `0` notices, `0` leaks, `0` safety findings)**
- `aletheia audit-check verify_sop12_formal.py --safety-scan --scripts verify_sop12_formal.py` -> **`PASS` (`1/1` R4 script passed)**

---

## 3. Mechanical Runtime Guard (`CS-33: SOP-12 Confirmation-Stall Detector`)

### 3.1 Engine Integration (`aletheia-s168-velocity-engine`)
- **New module:** `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine/aletheia/sop12_guard.py`
  - Zero external dependencies, zero floats on trust paths, zero bare asserts, `O_NOFOLLOW` regular-file I/O, NFKC + hidden/zero-width Unicode (`Cf`, `U+034F`, `U+2800`) + curly-quote normalization.
  - **Clause-scoped analysis:** Splits coordinator replies into clauses so an exempted external PR/destructive question in Clause 2 can NEVER mask an un-exempted research-expedition confirmation stall in Clause 1.
  - **Multi-surface scanners:** `detect_confirmation_stall(...)` (inline reply + optional `user_text` + optional `tool_calls`), `diagnose_sop12_board(...)`, `diagnose_sop12_transcript(...)`, `check_sop12_pattern(...)`.
- **CLI & Diagnostics wiring (`aletheia/__init__.py`, `aletheia/diagnose.py`, `aletheia/cli.py`):**
  - Default `aletheia diagnose <dir>` preserves exact 12-pattern backward compatibility (`len(patterns) == 12`, `health_score = 95.0` on `$HOME/Projects/expedition`).
  - `aletheia diagnose <dir> --check-sop12` (or `--transcript <jsonl>`) appends `CS-33` (`13` patterns, `health_score = 95.4`, `CS-33: CLEAR (risk=0)` on `$HOME/Projects/expedition`).
  - New CLI subcommand: `python3 -B -m aletheia sop12-check [--self-test | --reply-text ... | --board ... | --transcript ... | --expedition-dir ...] [--json]`.
- **R5 Adversarial Test Suite:** `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine/tests/test_sop12_guard_r5.py`
  - **15 positive stall controls caught (`ALERT`/`WARNING`):** `"Want me to queue..."`, `"Should I dispatch..."`, `"Would you like me to run a $0 CPU probe..."` (distinguishes `$0` free from paid spend!), `"Ready on your go"`, `"Standing by for your green light"`, `"Say 'yes' and I'll..."`, `"Give me the word"`, `"If you'd like, I can spin up..."`, `"Let me know if you want me to add this to the queue"`, `"Before I dispatch..., please confirm"`, zero-width `\u200b`/`\u200c` obfuscation, curly apostrophe `\u2019`, fullwidth NFKC `\uff37`, quoted stall without rule-doc framing, mixed-clause PR smuggling, partial-dispatch drop (`CS33_PARTIAL_STALL_WITH_DISPATCH`), and passive deferral (`CS33_PASSIVE_INSIGHT_DROP`).
  - **18 negative controls clear (`CLEAR`, `risk=0`, 0 false positives):** clean SOP-12 auto-dispatch receipt, `merge PR #42`, `merge this pull request`, `push public repo`, `push to upstream repository`, `force-push`, `publish to public Hugging Face`, `upload to PyPI`, `delete production database / rm -rf`, `git reset --hard`, `paid H100 cluster ($120 billing spend)`, `$25.50 cloud eval job`, `open upstream PR`, `deploy to production`, clean dispatch + separate PR merge gate, quoted rule-doc framing, fenced code blocks, and routine factual summaries.
  - **R5 mutation verification:** `aletheia mutate aletheia/sop12_guard.py --work-root . --add-cwd --max-mutants 0 --test-cmd "python3 -I -B tests/test_sop12_guard_r5.py"` -> **`12/12` mutants killed (`100.0%`, `0` survivors, `PASS`)**.
  - **Full suite:** `python3 -I -B -W error tests/run_all.py` -> **`274/274` tests OK**, `13/13` fixture mutants killed, `aletheia` & `tests` R1-R4 self-audit **`PASS` (`0` bare asserts, `0` pycache)**.

### 3.2 Antigravity Plugin Bake-In (`$HOME/.gemini/config/plugins/aletheia-research/`)
- **Runtime Guard Script:** `$HOME/.gemini/config/plugins/aletheia-research/scripts/sop12_guard.py`
  - **`PreToolUse` (`ask_question`, coordinator role):** Denies confirmation-gating questions for internal research expeditions (`[SOP-12 / CS-33 BLOCKED]`) while allowing genuine destructive/external-PR/public-release/paid-spend sign-off questions and worker roles; fails open to `{"decision":"allow"}` on any malformed input/IO error.
  - **`PreInvocation` (coordinator role):** Incrementally scans new transcript turns (cursor-watermarked in `$HOME/.cache/aletheia-sop12/`, `O_NOFOLLOW`, atomic `O_EXCL` + `os.replace`) and injects a one-shot 1-line `[SOP-12 / CS-33 STALL DETECTED]` `systemMessage` if the coordinator stalled; fails open to `{}` on errors.
- **Hook Wiring:** `$HOME/.gemini/config/plugins/aletheia-research/hooks.json` adds top-level `"aletheia-sop12-guard"` without altering `"aletheia-context-hygiene"` or `"aletheia-post-compaction-reanchor"`.
- **Governance Docs (Cap-Verified):**
  - `rules/AGENTS.md`: updated `CS-01..CS-33` & Rule 12 (`SOP-12`/`CS-33`) -> **`23,859 B`** (`< 24,000 B` hard cap, `141 B` margin).
  - `skills/aletheia-research/SKILL.md`: updated `CS-01..CS-33` & SOP-12 -> **`22,105 B`** (`< 24,000 B` hard cap, `1,895 B` margin).
  - `skills/aletheia-research/references/QUICK_REFERENCE.md`: added `CS-32` (`SOP-23`) and `CS-33` (`SOP-12`).
- **Plugin Validation & Tests:**
  - `agy plugin validate --strict $HOME/.gemini/config/plugins/aletheia-research` -> **`✔ Validation passed` (`skills 1 · agents 0 · rules 1 · hooks 3`)**.
  - `tests/test_sop12_guard.py` -> **`4/4` OK** across all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`).
  - `tests/test_context_hygiene.py` -> **`62/62` OK** (`0` regressions).
  - `aletheia audit-check --safety-scan` on `scripts/sop12_guard.py` and `tests/test_sop12_guard.py` -> **`PASS` (`0` leaks/findings)**.

---

## 4. Artifact SHA-256 Manifest

| File | SHA-256 |
|---|---|
| `$HOME/Projects/expedition/studies/aletheia_sop12_formal/Sop12ZeroDrop.lean` | `a53e7d341087c4e2af2ebdf518eb40a797ec643ed638d80ad84443627d674885` |
| `$HOME/Projects/expedition/studies/aletheia_sop12_formal/lakefile.toml` | `2cb23bd6d4d0ea52db16d538401ad4102d436cc6aff39a3e7732508bccf77584` |
| `$HOME/Projects/expedition/studies/aletheia_sop12_formal/lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `$HOME/Projects/expedition/studies/aletheia_sop12_formal/verify_sop12_formal.py` | `7bff7e45f4364c4d80e481ec182d94a8d0502cbd05c42c295d898579ec2fef18` |
| `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine/aletheia/sop12_guard.py` | `b1ed8c22c55a6874c069fbc4621e4858771147cbb98e671b719f79dabe9830a9` |
| `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine/tests/test_sop12_guard_r5.py` | `deed0a2b90ee670732f4d9b3334e547da74dc3994ac30c0abfdcfea0ef392771` |
| `$HOME/.gemini/config/plugins/aletheia-research/scripts/sop12_guard.py` | `2e9361156f0ad49748087e9d36e656ae8aecb364175ca24a9baeb8d1d660d873` |
| `$HOME/.gemini/config/plugins/aletheia-research/tests/test_sop12_guard.py` | `919a743c481131ce12d87a70990f30a2818397b984b2c9342deb2c51b6072c8f` |
| `$HOME/.gemini/config/plugins/aletheia-research/hooks.json` | `6eb8f89cf32af0438cf76360448b0bf30fb0bdeb4d0e5b139ea69b72e9f1f18c` |
| `$HOME/.gemini/config/plugins/aletheia-research/rules/AGENTS.md` | `687fa21f2a554ecfb9c57ae547bdad9d867875e9cb11f7806ab64d989e128c42` |
| `$HOME/.gemini/config/plugins/aletheia-research/skills/aletheia-research/SKILL.md` | `639056385c0bd4deac8459575747a886ac04e6783925f0dfa077438266cb80d2` |
| `$HOME/.gemini/config/plugins/aletheia-research/skills/aletheia-research/references/QUICK_REFERENCE.md` | `8669802eac0231edfcd9700732b72ee6eeebc2560be7298f1899c76d1171d1fb` |
