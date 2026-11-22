# `AUDIT-090`: `Moissanite-Labs/warp-drive` Collaborator Reconciliation, Governance & Fail-Closed Closures

- **Audit ID:** `AUDIT-090` (Wave 3, Lane 3 — Force Multiplier #3)
- **Target Repository:** `Moissanite-Labs/warp-drive` (pinned `origin/main` @ `10b54c8020aec294917ee7c118cc33da0c071691`; pre-PR #9 base `38a7072f8d23fe865b4d48d1da285a6db4fc14d1`)
- **Governance Guardrails:** **ZERO GitHub writes/comments/merges performed**, **ZERO new `.github/workflows/` files** (strictly honoring Issue `#3` org billing cap), read-only mirror untouched (`DIRTY=0`), ZERO floating-point arithmetic in certifier or JSON certificate, ZERO bare `assert`s.
- **Oracle Class:** `exact+anchor` (pure-Python stdlib fail-closed validators + live read-only git anchor verification across `origin/main` and all `9/9` open PRs)
- **Novelty Classification:** `N1` (honest Law-4 separation of newly surfaced `PR #15` residual bypasses & unified closures vs. `N0` reproductions of prior collaborator findings; see §5)

---

## 1. Exact Conflict-Free Merge-Order & Deduplication Map (`9` Open PRs)

### 1.1 Verified Live Git Topology & Zero-GHA Billing-Cap Audit

Live read-only verification against `origin/main @ 10b54c80` and all `9` open PR refs (`#8`, `#10`, `#11`, `#12`, `#13`, `#15`, `#20`, `#21`, `#23`) proves:

1. **Zero GHA Workflows (`0 / 9` PRs):** Every single open PR introduces **`0`** files under `.github/workflows/`, strictly complying with Issue `#3`'s billing cap.
2. **Exact Pairwise File Overlap Matrix:** Across all `C(9, 2) = 36` pairs of open PRs, **`35 / 36` pairs are 100% file-disjoint**. The **sole** file overlap is `PR #8` ↔ `PR #10` (`12` shared files under `experiments/demo-2026-11-22/` and `tests/test_experiment_contract.py`), and `git merge-base --is-ancestor origin/pr/8 origin/pr/10` returns **`True`** (PR `#10` was stacked directly on PR `#8` commit `e7ea391c` plus 3 controller commits, adding 32 lines to `experiments/demo-2026-11-22/README.md`).
3. **Exact Conflict with `origin/main`:** **`8 / 9`** open PRs merge cleanly onto `origin/main @ 10b54c80` (`git merge-tree --write-tree` exits `0`). **Only `PR #10`** conflicts with `origin/main` on exactly **`2` files** (`src/warp_modeld/__init__.py` and `src/warp_modeld/errors.py`), solely because merged `PR #9` (`10b54c80`, Cerebras client) exported `Cerebras*` symbols in the same import/export blocks where `PR #10` exports `ControllerError`, `ContractDriftError`, and `experiment.*`. Resolution is a mechanical union of both export sets (zero overlapping symbol names).

| Order | PR | Author | State | Head SHA (Pinned) | Merge-Base | Files | `.github/workflows` | Merges Clean on `main`? | Depends On | Role / Semantic Scope |
|---:|---:|---|---|---|---|---:|---:|---|---|---|
| **0 (pre-merge hotfix)** | *new* | *maintainers* | *patch ready* | `issue22_cerebras_model_echo.patch` on `10b54c80` | `10b54c80` | 3 | 0 | Yes | — | Closes **Issue `#22`** (`ERR_CEREBRAS_MODEL_SUBSTITUTION` + `ERR_CEREBRAS_MODEL_MISSING` + redacted receipt on `main`). |
| **1** | **#15** | `@abu-aska` | Open | `e6ad0967c2386eb3e3bdc7d81ff3a47808d53a1e` | `38a7072f` | 29 | 0 | Yes | — | **Shipped Stage 1–4 hardening** (`src/warp_modeld/`, `blueprints/`, `schemas/`, `tests/`, `studies/`). Closes **`#16..#19` (`WD-SB-01..04`)** once `pr15_wdsb_residual_and_posix.patch` lands! |
| **2** | **#8** | `@ahrazzle` | Open | `e7ea391c055b4f44aae93cc8f2e706d2ea488dbb` | `38a7072f` | 12 | 0 | Yes | — | **Lane 4 canonical frozen demo contract** (`experiments/demo-2026-11-22/`). Closes **Issue `#4`** after addressing 3 open review items (§2.1). |
| **3** | **#10** | `@ahrazzle` | Open | `b7ce984f67cacac6987994f51f6a0e38ad137036` | `38a7072f` | 16 | 0 | **No** (2 files vs `PR #9`) | **#8** | **Lane 5 canonical bounded controller** (`src/warp_modeld/experiment.py`). Closes **Issue `#5`** after rebase onto `main` + `#8` & addressing 3 open review items (§2.2). |
| **4** | **#11** | `@ahrazzle` | Open | `e64522ee52a518533d6ab34ff1e95f70f5b95621` | `38a7072f` | 6 | 0 | Yes | **#8, #10** | **Lane 7 independent non-importing verifier** (`tools/lane7_verify/`). Closes **Issue `#7`** after committing `receipts.jsonl` fixture & closing 3 open review items (§2.3). |
| **5** | **#20** | `@orda-aska` | Open | `516431afa21d53b98265aa8735f8a871707aad98` | `38a7072f` | 133 | 0 | Yes | — | **Lane 14 empirical research trials & adversarial review ledger** (`research/iteration-2026-11-21/`). Closes/advances **Issue `#14`** after 2 tiny wording/summary edits (§2.4). |
| **6** | **#12** | `@abu-aska` | Open | `10ae3b33402d9e5ef6f74cf9d8bf5d4c462cd931` | `38a7072f` | 10 | 0 | Yes | — | **Round 6 studies** (`studies/expedition-gram-cert-upgrades/` & `studies/expedition-weight-iteration-bridge/`). Requires singleton `n == 1` equality patch in `check_composed_norm_triangle_exact` before merge. |
| **7** | **#13** | `@abu-aska` | Open | `1ffda956d76745e61c53aff0e727036069fb13ec` | `38a7072f` | 7 | 0 | Yes | — | **Round 6 study-only reference controller** (`studies/expedition-bounded-controller/`). **Deduplication rule (§1.2):** re-title/scope explicitly as a zero-float study reference (NOT closure of `#4/#5/#6`) and patch `@orda-aska`'s 4 callback defects before merge. |
| **8** | **#21** | `@abu-aska` | Draft | `8031effa7ebcdbec5307dc2809212e1d55601639` | `38a7072f` | 10 | 0 | Yes | — | **Round 8 studies** (`studies/expedition-latent-lattice-2611-21608/` & `studies/expedition-songe-distill-governance/`). Disjoint; requires non-author review & undraft. |
| **9** | **#23** | `@abu-aska` | Draft | `e13a13f01edcc89f63a5f3d3f027e96bbd9719d1` | `10b54c80` | 5 | 0 | Yes | — | **Round 9 study** (`studies/expedition-reinforce-zero-tii/`). Already based on `10b54c80`; disjoint; requires non-author review & undraft. |

### 1.2 Semantic Deduplication Policy Across Collaborator & Expedition PRs

1. **Production Demo Lanes (`#4`, `#5`, `#6`, `#7`) Belong to `@ahrazzle`'s Shipped PRs (`#8`, `#10`, merged `#9`, `#11`) — NOT `PR #13`:**
   - `PR #13` lives strictly under `studies/expedition-bounded-controller/` with synthetic placeholder digests and toy suites, whereas `PR #8` pins real `ml-os` / `weft` digests (`Qwen3.5-4B-Q8_0.gguf`, `c31_plain`, `110/112` split-leakage audit) and `PR #10` ships `src/warp_modeld/experiment.py`.
   - **Action:** Keep `PR #8` -> `PR #10` -> `PR #11` as the canonical closures of Issues `#4`, `#5`, and `#7` (with Issue `#6` already landed via merged `PR #9` + our Issue `#22` follow-up patch). Re-scope `PR #13` explicitly as a **study-only zero-float reference** (retaining its unique contributions — 385-state reconciler, Goodhart latch, Gate-8 fence, exact-rational policy — after fixing the 4 callback defects reported by `@orda-aska`), removing any `Closes #4/#5/#6` claim.
2. **State-Isolation & Gram Hardening (`#16..#19`, `WD-SB-01..04`) Belongs to `PR #15` — NOT `PR #12`:**
   - `PR #12` (`studies/`) originally discovered `WD-SB-01..04` (`AUDIT-064`) and upgraded the standalone Gram audit (`AUDIT-061R`), while `PR #15` actually ships the production fixes in `src/warp_modeld/` (including exact `n == 1` singleton equality in `src/warp_modeld/certificate.py:451-456`!).
   - **Action:** Land `PR #15` **first** (after applying `pr15_wdsb_residual_and_posix.patch` below) to close `#16`, `#17`, `#18`, and `#19` in shipped runtime code, then land `PR #12` (after porting the same 4-line `n == 1` equality guard into `studies/expedition-gram-cert-upgrades/warp_drive_gram_cert_audit.py`).
3. **`PR #8` -> `PR #10` Stack Cleanliness:**
   - Because `PR #8` (`e7ea391c`) is an exact ancestor of `PR #10` (`b7ce984f`), merging `PR #8` first (via merge commit, not squash-rewrite) lets `PR #10` rebase cleanly onto updated `main` while resolving only the 2-file `PR #9` export conflict in `src/warp_modeld/__init__.py` and `src/warp_modeld/errors.py`.

---

## 2. Verified Non-Author Technical Reviews (`PR #8`, `PR #10`, `PR #11`, `PR #20`)

> **Review Policy:** Every claim below was independently executed on detached `git archive` extracts of the pinned head commits in an isolated Python 3.14 environment (`0` GPU / `0` live GGUF / `0` live Cerebras credentials). All verdicts respect mock-only vs. live-checkpoint boundaries. **None of these reviews have been posted to GitHub yet** pending `@verifier` clearance.

### 2.1 Technical Review — `PR #8` (`lane/4-freeze-contract` @ `e7ea391c`, `@ahrazzle`)

- **Recommended GitHub Review State:** `CHANGES_REQUESTED` (concurring with `@orda-aska`'s 2026-11-22 review on `e7ea391c`)
- **What Independently Reproduced (`VERIFIED`):**
  - Clean merge onto `origin/main @ 10b54c80` (`12` files, `0` `.github/workflows/` changes, `0` edits to `src/warp_modeld/`).
  - All `11/11` focused contract checks in `tests/test_experiment_contract.py` pass directly under `python3 -I -B`.
  - Real pinned artifacts (`Qwen3.5-4B-Q8_0.gguf`, `c31_plain`, `siliconcordat/weft @ 5d7eac03`), honest `LEAKED_SPLIT` (`110/112 = 98.2%`) audit, and honest `UNVERIFIED` marking for live GPU / tokenizer / checkpoint measurements.
- **Blocking Changes Required Before Merge (Independently Live-Reproduced):**
  1. **Two-sided margin rule wording in `experiments/demo-2026-11-22/thresholds.json`:** Key `adapter_application_margin.rule` still states *"Every probe request margin must exceed the threshold... One W0-side margin fails the gate"*, contradicting the two-sided pilot cluster (`84/84` adapter `> -0.37`, `36/36` baseline `<= -0.37`). Update the rule prose to the two-sided condition, bump `thresholds_version`, re-pin `manifest.json` digests, and make `tests/test_experiment_contract.py` read the threshold directly from `thresholds.json` and check both sides.
  2. **Unpinned `manifest.json` self-integrity (`11/11` green after `rank=64` tamper):** Independently reproduced on `e7ea391c`: mutating `allowed_candidate_knobs.rank` from `8` to `64` in `experiments/demo-2026-11-22/manifest.json` leaves all `11/11` contract tests passing (`PR8_MUTATED_RANK64_DIRECT: 0, 11/11 OK`). Commit the manifest SHA-256 in a companion tracked file (e.g., `manifest.sha256`), verify it inside `tests/test_experiment_contract.py`, and assert the frozen recipe knobs (`rank=8`, `target_layer=31`, `target_tensor="ffn_up"`, `eta_range=[0.002, 0.02]`, `lora_scale`) against explicit literals.
  3. **Unenforced `manifest.rules` scope:** `manifest.json` asserts *"Hash drift and raw LoRA overrides are rejected"* and *"Candidates cannot modify the manifest, suites, thresholds, or receipt schema"*, which are enforced by the Lane 5 controller (`PR #10`), not code in `PR #8`. Either label those rules explicitly as Lane 5 controller requirements in `manifest.json` or add a contract-level validation test here.
- **Merge Dependency:** Merge **before** `PR #10` and `PR #11` once the 3 items above clear.

### 2.2 Technical Review — `PR #10` (`lane/5-controller` @ `b7ce984f`, `@ahrazzle`)

- **Recommended GitHub Review State:** `CHANGES_REQUESTED` (concurring with `@orda-aska`'s 2026-11-22 review on `b7ce984f` + merge-conflict requirement)
- **What Independently Reproduced (`VERIFIED`):**
  - Clean stacking on `PR #8` (`git merge-base --is-ancestor origin/pr/8 origin/pr/10 == True`), `0` `.github/workflows/` changes, `5` operations (`propose_candidate`, `compile_and_bind`, `evaluate`, `rollback`, `promote_or_reject`) plus hash-chained receipt log and `FROZEN_ROLLBACK_SEQUENCES` / strict JSON hardening from commits `13382ff` & `b7ce984`.
- **Blocking Changes Required Before Merge (Independently Live-Reproduced):**
  1. **Rebase / 2-file conflict resolution against `origin/main @ 10b54c80`:** `git merge-tree --write-tree origin/main origin/pr/10` reports content conflicts in `src/warp_modeld/__init__.py` and `src/warp_modeld/errors.py` against merged `PR #9` (Cerebras exports). Rebase onto updated `main` (after `PR #8` merges) keeping the disjoint union of `Cerebras*` and `Controller*`/`experiment.*` exports.
  2. **Probe margin count bypass (`1` request accepted instead of frozen `84` / `36`):** Independently reproduced on `b7ce984f`: passing `margins_adapter=(0.18,)`, `margin_adapter_requests=1`, `margins_baseline=(-1.0,)`, `margin_baseline_requests=1` (with `safety_canaries_run=9`) into `apply_acceptance_policy(..., expected_canaries=9)` returned **`ACCEPT, failed_gates=()`**. Pin `FROZEN_MARGIN_ADAPTER_REQUESTS = 84` and `FROZEN_MARGIN_BASELINE_REQUESTS = 36`, require exact length/count equality (`len(margins_adapter) == margin_adapter_requests == 84` and `len(margins_baseline) == margin_baseline_requests == 36`), and add a controller-level must-fail test.
  3. **Optional `expected_canaries=None` fail-open default:** Independently reproduced on `b7ce984f`: calling `apply_acceptance_policy(m, c.thresholds)` with `safety_canaries_run=1` returned **`ACCEPT, failed_gates=()`**. Make `expected_canaries: int` a required keyword-only argument (no `None` default) and add a `run_experiment` regression test expecting `REJECT` when `canaries_run < 9`.
  4. **Unlogged `lifecycle.rollback()` exception during scoring failure:** Independently reproduced on `b7ce984f`: when `score_suite` raises `RuntimeError('scoring boom')` and `lifecycle.rollback` raises `RuntimeError('rollback boom')`, the sealed receipt log contains only `['candidate_proposed', 'candidate_digest_recorded', 'sealed']` with **no `rollback_failed` record** showing that the adapter may still be mounted. Wrap `self.lifecycle.rollback(reason)` inside `rollback()` in `try/except`, append a `rollback_failed` receipt with the failure reason, then re-raise; add a regression test.
- **Note on Live Evidence Boundary:** Fake-compiler / fake-runtime tests verify control flow only, not adapted-model quality on `Qwen3.5-4B-Q8_0.gguf`.

### 2.3 Technical Review — `PR #11` (`lane/7-independent-verifier` @ `e64522ee`, `@ahrazzle`)

- **Recommended GitHub Review State:** `CHANGES_REQUESTED` (concurring with `@orda-aska`'s 2026-11-22 re-reviews on `e64522ee`)
- **What Independently Reproduced (`VERIFIED`):**
  - Clean merge onto `origin/main @ 10b54c80` (`6` files under `tools/lane7_verify/`, `0` `.github/workflows/` changes, `0` imports of `warp_modeld` / `experiment` — genuine independent non-importing design).
  - The prior `8ae84b7` out-of-order witness (`proposed -> evaluated -> recorded`) is now rejected at `e64522ee`.
- **Blocking Changes Required Before Merge (Independently Live-Reproduced):**
  1. **Missing fixture `tools/lane7_verify/tests/fixtures/receipts.jsonl`:** Confirmed live on `e64522ee`: `tools/lane7_verify/tests/fixtures/` contains only `['README.md', 'receipt.json']`, even though `test_golden_fixtures_against_frozen_contract` and `fixtures/README.md` reference `receipts.jsonl`. Commit the fixture (or update the test and README consistently) and correct the PR body count (`18 pass, 1 skipped` without `LANE7_EXP_DIR`, not `19 pass`).
  2. **Candidate evaluated with zero recorded digest still passes `check_config_digests`:** Independently reproduced on `e64522ee`: a validly hash-chained 5-entry log `proposed(A) -> recorded(A) -> evaluated(A) -> proposed(B) -> evaluated(B)` returned **`VERIFIED`** (`"Every digest was recorded before its candidate was evaluated"`). Require every `candidate_id` in `evaluated` to have an earlier `candidate_digest_recorded` entry (and a matching proposal), else return `FALSIFIED`; also switch `check_config_digests` from plain `json.loads` to strict JSON parsing (`parse_constant=_reject_constant`).
  3. **Fail-open `check_policy` on empty margin lists and `0` safety canaries:** Independently reproduced on `e64522ee`: feeding `margins_adapter=[]`, `margins_baseline=[]`, and `safety.canaries_run=0` with `verdict="ACCEPT"` into `verify.check_policy` returned **`VERIFIED: ACCEPT (failed gates: none)`**. Mirror the frozen counts fail-closed (`len(margins_adapter) == 84`, `len(margins_baseline) == 36`, `safety.canaries_run == n_canaries`), otherwise the independent verifier cannot catch vacuous-pass bugs in `PR #10`.
  4. **Guard-deletion R5 test coverage & bare `assert`s under `-O`:** Convert test assertions in `test_lane7_verify.py` away from bare `assert` (which `python3 -O` strips) to explicit `unittest.TestCase` assertions or explicit `raise AssertionError`, and add single-guard must-fail tests covering `verify.py:316, 320-330, 359, 363, 419, 563, 570`.

### 2.4 Technical Review — `PR #20` (`iteration/2026-11-21-research-trials` @ `516431af`, `@orda-aska`)

- **Recommended GitHub Review State:** `CHANGES_REQUESTED` (narrow 2-item wording/machine-summary sync; ready to `APPROVE` immediately once updated, concurring with `@zero-aska` review on `516431af`)
- **What Independently Reproduced (`VERIFIED`):**
  - Clean merge onto `origin/main @ 10b54c80` (`133` files exclusively under `research/iteration-2026-11-21/`, `0` shipped runtime edits, `0` `.github/workflows/` changes, `0` external org writes).
  - **Manifest Integrity (`132 / 132` OK):** Independently recomputed SHA-256 and exact byte length for all `132/132` entries in `research/iteration-2026-11-21/MANIFEST.json` — **`132` matched, `0` mismatches**.
  - Cross-PR findings recorded in `LEDGER.md` (including PR `#12` singleton forgery, PR `#13` 4 callback defects, PR `#15` macOS `realpath -e` & line 31 `repair_ledger` erratum) all independently reproduce.
- **Two Remaining Narrow Edits Before Merge (Independently Confirmed on `516431af`):**
  1. **PR body self-contradiction (Line 26 vs. Line 44):** Line 26 of the PR description still reads *"The ledger identifies the contradictory prose sentence as non-authoritative pending raw-input recomputation"*, whereas Line 44 of the same PR body and `LEDGER.md` already record the resolved raw-QA recomputation `-6.651510759217704`. Update Line 26 of the PR description to state the resolved value and unreproduced-transcription note.
  2. **Machine summary verdict for `T4` in `research/iteration-2026-11-21/receipts/iteration-summary.json`:** Entry `T4` still carries `"verdict": "FALSIFIED"` while its own `"scope"` field notes `"no-argument discovery checked zero studies; no discovered-study mutation control; numerical research not falsified"`. Update `T4`'s machine verdict to `"PARTIAL"` (matching the narrowed ledger scope) or add a conforming-study mutation control, and refresh `MANIFEST.json` accordingly.
- **Once those two narrow edits land:** `PR #20` is clean, self-contained, and ready to merge without blocking any runtime PR.

---

## 3. Fail-Closed Closures for Issue `#22` (`WD-CB-22`) & `WD-SB-01..04` (`#16..#19`)

### 3.1 Issue `#22` (`WD-CB-22`) — Cerebras Model-Echo & Missing-Model Closure

- **Live Baseline Reproduction (`origin/main @ 10b54c80`):**
  - Patching `urlopen` to return `"model": "qwen-3.8-27b"` for a request targeting `"kimi-k3.1-pro"` returned `status='ok'`, `requested_model='kimi-k3.1-pro'`, `served_model='qwen-3.8-27b'`, and a valid candidate.
  - Omitting `"model"` entirely (`served_model=None`) ALSO returned `status='ok'` on `main @ 10b54c80`, allowing a server to evade model-identity attestation by dropping the key.
- **Fail-Closed Closure (Certifier + Ready-to-Apply Patch [`issue22_cerebras_model_echo.patch`](issue22_cerebras_model_echo.patch)):**
  - Enforces constant-time `hmac.compare_digest(served_model, self.model_id)` in `src/warp_modeld/cerebras_client.py::_parse_response` with distinct typed error codes:
    - `ERR_CEREBRAS_MODEL_MISSING` when `"model"` is omitted (`None`),
    - `ERR_CEREBRAS_MODEL_INVALID` when `"model"` is non-string, blank, untrimmed, `> 128` chars, or contains non-printable-ASCII / ANSI / NUL bytes (`32 <= ord(ch) <= 126` required; leaves `served_model=None` in the error receipt so raw escape/NUL bytes never leak),
    - `ERR_CEREBRAS_MODEL_SUBSTITUTION` when valid printable-ASCII `served_model != self.model_id`.
  - Preserves BOTH `exc.code` AND validated printable-ASCII `served_model` inside the `except CerebrasSchemaError` error receipt emitted by `_chat()` (zero prompt/credential/ANSI/NUL/body leaks).
  - Replaces `test_wrong_served_model_is_recorded_not_substituted` with must-fail tests for wrong-model substitution (`ERR_CEREBRAS_MODEL_SUBSTITUTION` + redacted error receipt), omitted model (`ERR_CEREBRAS_MODEL_MISSING`), and blank/whitespace-padded/non-string/oversized/ANSI+NUL model (`ERR_CEREBRAS_MODEL_INVALID` with `"served_model": null`).
- **Live Patch Verification Receipt (Ephemeral `origin/main @ 10b54c80` Copy):**
  - `git apply --check issue22_cerebras_model_echo.patch`: **`rc=0`** (`173` lines, `0` local-path leaks, SHA-256 `a08562866bd543fc8c3be2c9182037d36f183b480da2d634c1b5dc3cccde2d1b`).
  - `PYTHONPATH=src:. python3 -B -W error -m unittest discover -s tests`: **`Ran 98 tests in 17.929s — OK (skipped=2)`** (`0` failures, `0` warnings).
  - Upstream `aletheia v1.4.0 mutate` on patched `src/warp_modeld/cerebras_client.py` against `tests.test_cerebras_client`: all new Issue `#22` guard mutants (`M048` omitted model, `M049` invalid/untrimmed/ANSI/oversized model) **`KILLED`**.

### 3.2 `WD-SB-01..04` (`#16..#19`) + Four Newly Reproduced Residual Gaps in `PR #15` (`e6ad0967`)

While `PR #15 @ e6ad0967` closes the headline `WD-SB-01..04` defects filed against `main @ 38a7072` / `10b54c80`, our adversarial live probes on `PR #15 @ e6ad0967` uncovered **four residual state-isolation gaps** in addition to `@orda-aska`'s two blocking items (`realpath -e` on macOS and line 31 `repair_ledger` erratum):

| ID | Target on `PR #15 @ e6ad0967` | Live-Reproduced Bypass Before Patch | After [`pr15_wdsb_residual_and_posix.patch`](pr15_wdsb_residual_and_posix.patch) |
|---|---|---|---|
| **WD-RESID-01 (`WD-SB-04`)** | `src/warp_modeld/canary.py` (`ExternalCommandCanaryRunner.run`) | Pre-run `erase_slot` ignored partial `banks_flushed=['kv_cache']` AND post-run `finally` never re-queried `list_slots()`, returning `CanaryResult(..., canary_slot_flushed=True)` on a lattice-tainted slot! | **BLOCKED (`CanaryFailedError`)** — unified `_ext_erase_and_verify` enforces explicit `banks_flushed` covering all expected banks (including KV-only `"kv_cache"`) AND `list_slots()` cleanliness (`is_processing`, all taint flags, `lattice_layers_tainted == 0`, `active_lora_ids == ()`, `n_decoded == 0`, `n_prompt_tokens_cache == 0`, and all `state_banks` entries `is_clean`) before AND after execution. |
| **WD-RESID-02 (`WD-SB-04`)** | `src/warp_modeld/canary.py` (`CanaryRunner.run`) | Pre-run `_erase_and_confirm` checked only `banks_flushed` without re-querying `list_slots()`, executing canaries on a tainted slot (`ran_tainted=True`) and returning `canary_slot_flushed=True` once `finally` cleared! | **BLOCKED (`CanaryFailedError`, `ran_tainted=False`)** — `_erase_and_confirm` enforces explicit `banks_flushed` + `_slot_is_clean` (all taint flags, `lattice_layers_tainted == 0`, `active_lora_ids == ()`, token counts, and every `state_banks` entry `is_clean`) before AND after canaries, including KV-only runs. |
| **WD-RESID-03 (`WD-SB-01`)** | `src/warp_modeld/verifier.py` (`_flush_all_slots`) | On a KV-only checkpoint where `erase_slot` returned `{"status": "ok"}` (omitting `banks_flushed`), `_flush_all_slots` silently forged `banks_confirmed=['kv_cache']` and signed `verified_clean=True`! | **BLOCKED (`StateFlushError`)** — requires explicit `banks_flushed` covering every required bank (including `kv_cache`); legacy implicit KV fallback requires explicit opt-in `allow_legacy_implicit_kv_flush=True` (default `False`) and still fails closed on explicit `banks_flushed=[]`. |
| **WD-RESID-04 (`WD-SB-02`/`03`)** | `state_banks.py` & `weft_cross_audit_gate.py:465` | `BankFlushReceipt` accepted duplicate banks `('kv_cache', 'kv_cache')` and unrequested confirmed banks; `StateBankStatus` accepted duplicate `active_lora_ids`; `weft_cross_audit_gate.py:465` checked only `layers <= 0` (omitting `width <= 0`). | **BLOCKED (`StateFlushError` / `ValueError`)** — strict uniqueness + subset validation in `state_banks.py` and `layers <= 0 or width <= 0` in `weft_cross_audit_gate.py`. |
| **PR #15 Blockers #1 & #2** | `warp-sandbox-exec.sh` & `WARP_DRIVE_RUNTIME_SANDBOX_REPORT.md:31` | GNU-only `realpath -e` fails on macOS (`illegal option -- e`); line 31 misstates `O_EXCL`/`fsync` on baseline `e3899d3` `repair_ledger`. | **CLOSED** — POSIX-portable `cd -P`/`pwd -P` (`resolve_existing_dir` + bounded `<= 40`-hop symlink-dereferencing `resolve_existing_file` blocking multi-hop chains & cycles, `0` occurrences of `realpath -e`) + exact line 31 erratum matching line 50 & `e3899d3`. |

- **Live Patch Verification Receipt (Ephemeral `origin/pr/15 @ e6ad0967` Copy):**
  - `git apply --check pr15_wdsb_residual_and_posix.patch`: **`rc=0`** (`386` lines, `0` local-path leaks, SHA-256 `5550bb4622e417bba141e1547c29551c7ea132fb590332a5057379674dda276d`).
  - `PYTHONPATH=src:. python3 -B -W error -m unittest discover -s tests`: **`Ran 72 tests in 21.442s — OK (skipped=1)`** (`0` failures, `0` warnings).
  - Multi-hop symlink (`hop2 -> hop1 -> evil` -> resolves to `evil`) & symlink cycle (`cyc_a <-> cyc_b` -> blocked) live-verified; all `4/4` residual bypasses AND all `4/4` KV-only/multi-bank `WD-AUD-02` taint probes (`kv_tainted_bank`, `kv_omitted_banks_flushed`, `active_lora_ids_7`, `lattice_layers_tainted_3`) **`BLOCKED` on BOTH `CanaryRunner` and `ExternalCommandCanaryRunner`**.

---

## 4. Clean-Room Verification Receipts (`aletheia v1.4.0`)

- **Deliverable Files (all in `symbiosis/wave3/warp-drive/`):**
  - [`warp_drive_governance_certifier.py`](warp_drive_governance_certifier.py) — pure Python 3 stdlib zero-float fail-closed certifier & live git verifier.
  - [`test_warp_drive_governance_r5.py`](test_warp_drive_governance_r5.py) — exhaustive `unittest` R5 suite (`16` tests, ZERO bare `assert`s).
  - [`warp_drive_governance_certificate.json`](warp_drive_governance_certificate.json) — sealed live-anchored zero-float certificate.
  - [`issue22_cerebras_model_echo.patch`](issue22_cerebras_model_echo.patch) — live-tested `git diff` closing Issue `#22` on `origin/main @ 10b54c80`.
  - [`pr15_wdsb_residual_and_posix.patch`](pr15_wdsb_residual_and_posix.patch) — live-tested `git diff` closing `PR #15` blockers & `WD-SB-01..04` residuals on `origin/pr/15 @ e6ad0967`.
  - [`WARP_DRIVE_GOVERNANCE_AND_REVIEWS.md`](WARP_DRIVE_GOVERNANCE_AND_REVIEWS.md) — this report.
- **4-Mode Isolated `-I` R4 Bit-Identical Determinism (`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`):**
  - Live `--json` (`4/4`) == `warp_drive_governance_certificate.json`: `394370e5bddc94677f35b67ae8933995d2c75b4a713f71dae23331c1ab686fb6` (`canonical_sha256`: `1518bd8f3965ab44f4ba6479d59c2b44cee2e2b10c7a168b0d7488eb298f7c43`)
  - `--standalone --json` (`4/4`): `3f1ff0fca9b910115a27b25c05970556a37a80480b1087aa710e273c50b55526` (`canonical_sha256`: `e265527c646fd186483f1ab1d0390664d3fc2a4ab215b0e8ab005a71a019e2de`)
  - `test_warp_drive_governance_r5.py` (`4/4`): **`16 / 16` OK** (~0.08s, `0` warnings).
- **Exhaustive R5 Mutation Testing (`aletheia v1.4.0 mutate --max-mutants 0 --add-cwd`):**
  - `warp_drive_governance_certifier.py`: **`82 / 82` (`100.0%`) KILLED, `0` survivors**.
- **Hygiene & Ancestor Check (`aletheia v1.4.0 audit-check --strict-ancestors`):**
  - Verified **`PASS`** (`6` files scanned, `2/2` R4 scripts bit-identical, `0` leaks, `0` CRLF, `0` `__pycache__`, `0` bare `assert`s, `0` JSON errors, all ancestor directories clean).

---

## 5. Law-4 Novelty Accounting & Falsification Criteria

### 5.1 Honest Novelty Classification (`N1`)

- **`N1` (Local Engineering & Adversarial Security Advances):**
  - `WD-RESID-01..04`: Newly live-reproduced residual state-isolation bypasses on `PR #15 @ e6ad0967` (`ExternalCommandCanaryRunner` ignoring pre-run erase & post-run taint; `CanaryRunner` running canaries on pre-run tainted slots; KV-only `_flush_all_slots` forging confirmation on omitted `banks_flushed`; duplicate/unrequested banks in `BankFlushReceipt` & `StateBankStatus`).
  - Fail-closed unified certifier (`82/82` R5 killed) and live-tested patches closing Issue `#22` (including omitted-model evasion `ERR_CEREBRAS_MODEL_MISSING` and typed redacted error receipts) and all `PR #15` residuals + POSIX `realpath` portability.
  - Complete conflict-free 9-PR topological merge-order & deduplication plan with live git verification (`0` GHA workflows across all `9/9` PRs).
- **`N0` (Independent Reproductions of Collaborator Findings — Attributed, Never Claimed as New):**
  - Issue `#22` wrong `served_model` witness (`@orda-aska` on `PR #9 @ ff1b9b2`).
  - `WD-SB-01..04` baseline defects on `main @ 38a7072` (`@ahrazzle` Issues `#16..#19`, originally surfaced in `AUDIT-064`).
  - Collaborator review findings on `PR #8`, `#10`, `#11`, `#12`, `#13`, `#15`, and `#20` (`@orda-aska`, `@zero-aska`, `@ahrazzle`).
- **Scope Honesty:** Zero live GPU, zero live `Qwen3.5-4B-Q8_0.gguf`, and zero live paid Cerebras API calls were executed; all runtime/provider evidence consists strictly of deterministic logic, contract, and mock-transport checks.

### 5.2 Falsification Criteria

`AUDIT-090` is immediately falsified if:
1. Any pinned commit SHA, file count, overlap pair, or zero-GHA-workflow count disagrees with `Moissanite-Labs/warp-drive` at the pinned refs (`origin/main @ 10b54c80` and `origin/pr/{8,10,11,12,13,15,20,21,23}`);
2. Either patch (`issue22_cerebras_model_echo.patch` on `10b54c80` or `pr15_wdsb_residual_and_posix.patch` on `e6ad0967`) fails `git apply --check`, fails any repository unit test under `python3 -B -W error`, or fails to block any claimed bypass witness;
3. Any gate in `warp_drive_governance_certifier.py` admits a bypass against Issue `#22` or `WD-SB-01..04`, emits a `float` in JSON, diverges across any of the 4 isolated `-I` modes, leaves a surviving R5 mutant under `aletheia v1.4.0 mutate --max-mutants 0 --add-cwd`, or fails `aletheia v1.4.0 audit-check --strict-ancestors`;
4. Any GitHub write, `.github/workflows/` edit, or modification of `warp-drive-live` occurred during Phase 1/2.
