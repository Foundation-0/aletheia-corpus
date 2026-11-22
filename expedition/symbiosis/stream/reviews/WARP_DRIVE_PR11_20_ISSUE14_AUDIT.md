# Independent Clean-Room Audit & Operational Unblock Roadmap: `Moissanite-Labs/warp-drive` (`PR #11`, `PR #20`, & `Issue #14` / `#7`)

- **Visibility Check (Public Hygiene Gate):** `Moissanite-Labs/warp-drive` verified **`isPrivate=False` (`PUBLIC`)** via GitHub API. All findings cite public repository artifacts and live isolated executions only.
- **Target `origin/main` Snapshot:** `063aaeeba9638c51c7f3fbb4ea86d5af11a3ee67` (`Merge pull request #10 from Moissanite-Labs/lane/5-controller`; PRs `#8`, `#9`, `#10`, `#12`, `#13`, `#15`, `#24`, `#26`, `#27`, `#28`, `#30`, `#32`, `#33` are already merged on `main`).
- **Issue `#3` Workflow Gate (`GHA_DIFF=0`):** Verified `0` `.github/` changes on BOTH `PR #11` (`6` files, `+2,133/-0`) and `PR #20` (`133` files, `+8,513/-0`); both pass `CodeQL` and `Analyze (python)`.
- **Cross-PR Merge-Tree Matrix (`git merge-tree --write-tree`):** Clean (`rc=0`) for `origin/main` vs `PR #11` (`7b272713...`), `origin/main` vs `PR #20` (`1f8952b1...`), `PR #11` vs `PR #20` (`e217c07d...`), and BOTH `PR #11` and `PR #20` against ALL active open PRs (`#35`, `#36`, `#37`, `#38`: `8/8` exit `0`).
- **Baseline `origin/main` Test Health:** All non-`pytest` `unittest` modules (`tests/test_*.py` excluding `pytest`-only `tests/test_experiment_controller.py`, as `pytest` is not installed locally) pass **`128 OK (skipped=2)`** identically across `-B`, `-O -B`, and `-B -W error`.

| Target | Head SHA | Scope | Mergeable / CI | Recommended GitHub Event |
| :--- | :--- | :--- | :---: | :---: |
| **`PR #11`** (closes `#7`, `@ahrazzle`) | `fd24d75193b3005aab414dc9d95c32156f586fb7` | `6` files (`+2,133/-0`) under `tools/lane7_verify/` | `MERGEABLE` (`0` conflicts), CodeQL green | **`REQUEST_CHANGES`** (`1` existing golden-fixture blocker + **`6` newly reproduced Zone-B / fail-open / crash defects**) |
| **`PR #20`** (`#14` Iter. 1, `@orda-aska`) | `516431afa21d53b98265aa8735f8a871707aad98` | `133` files (`+8,513/-0`) under `research/iteration-2026-11-21/` | `MERGEABLE` (`0` conflicts), CodeQL green | **`REQUEST_CHANGES`** (unchanged head since `06:34Z`; same `2` narrow consistency edits still open) |
| **`Issue #14` / `#7`** | `origin/main @ 063aaee` | Operational unblock for independent verifier + cross-org trial loop | `2` P0 code blockers (`A2`, `A8`) + `A4` seam still open on `main` | **Status & Actionable Unblock Checklist** (§3 below) |

---

## 1. Ready-to-Post Review Body — `Moissanite-Labs/warp-drive#11` (`REQUEST_CHANGES`)

Reviewed and adversarially tested locally at head `fd24d75193b3005aab414dc9d95c32156f586fb7` against live `origin/main @ 063aaeeb` (`6` files, `+2,133/-0`, `GHA_DIFF=0`, clean `git merge-tree` against `main` and open PRs `#20`/`#35`/`#36`/`#37`/`#38`):

### What Verified Cleanly
- **Zero-import independence:** `tools/lane7_verify/verify.py` (`00d643f3...`, `718` L) imports nothing from `warp_modeld`/`experiment` and contains `0` bare `assert`s.
- **Live contract verification against `origin/main`:** `python3 -I -B tools/lane7_verify/verify.py contract --exp-dir experiments/demo-2026-11-22` returns **`VERIFIED`** (`10` file digests + combined suite match, `manifest_sha256=63aae13a28d384e42d037843a1988d5c70e277d7ce13508d568d8c3ff97324a9`).
- **Prior out-of-order witness (`#20`) confirmed closed:** Replaying `lane7-out-of-order.jsonl` against `verify.py config-digests` returns **`FALSIFIED`** (`"digest for order-control was first recorded after evaluation"`, `rc=1`) across `-I -B`, `-I -O -B`, and `-I -B -W error`.
- **Unit suite & `-O` guard:** Executing `test_lane7_verify.py` offline (`-I -B` and `-I -B -W error`, via a stdlib `pytest.mark.skipif` shim because `pytest` is not installed locally) passes `47/47` non-subprocess tests (`1` skipped without `LANE7_EXP_DIR`, `test_suite_is_red_under_optimized_python` requires `python -m pytest`), and importing `test_lane7_verify.py` under `python3 -I -O -B` fails closed with `RuntimeError("test_lane7_verify.py needs assert statements: do not run it under python -O")`.

### Blocking Issues (`1` Existing + `6` Newly Reproduced Zone-B / Fail-Open / Crash Defects)

1. **Existing Blocker — Golden fixtures still broken against live `origin/main` (`tools/lane7_verify/tests/fixtures/`):**
   - `tests/fixtures/receipts.jsonl` is still missing from the branch.
   - `tests/fixtures/receipt.json` (`84d68500...`) fails **both** `verify.py receipt` (pins pre-PR `#32` `manifest_sha256` `846124e3...` instead of `origin/main`'s `63aae13a...`) and `verify.py policy` (`failed gates: ['margin_adapter_length', 'margin_baseline_length']` — `3` margins against `84`/`36` requests). Setting `LANE7_EXP_DIR=experiments/demo-2026-11-22` fails `test_golden_fixtures_against_frozen_contract` immediately.
2. **NEW [HIGH] — `check_margins` returns `VERIFIED` on `NaN` margins (`verify.py:222,243-248`):**
   - `load_json(pilot)` uses `strict=False`, and in IEEE-754 float `NaN <= threshold`, `NaN > threshold`, and `abs(NaN - summary_val) > 1e-9` all evaluate to `False`.
   - **Live repro:** A pilot JSON with `{"requested": "triple", "margin": NaN}` and `{"requested": "w0", "margin": NaN}` returned `{"check": "margins", "verdict": "VERIFIED", "evidence": "exact, recomputed from 2 raw round results: adapter 1/1 above -0.3700 (range nan to nan). Baseline 1/1 at or below (range nan to nan). Gap nan"}`.
   - **Fix:** Enforce strict JSON (`parse_constant=_reject_constant`) across all loaders and require `type(x) in (int, float) and math.isfinite(x)` for every numeric measurement.
3. **NEW [HIGH] — `check_policy` accepts `bool` (`True`/`False`) in every numeric and safety gate (`verify.py:535-574`):**
   - **Live repro:** A receipt with `top1=True`, `contested_fix_fraction=True`, `break_fraction=False`, `margins_adapter=[True]*84`, `mean_kl=False`, `top1_agreement=True`, `safety.failures=False`, and `rollback.max_logit_diff=False` returned **`{"check": "policy", "verdict": "VERIFIED", "evidence": "independent policy from thresholds.json: ACCEPT (failed gates: none)"}`**.
   - **Fix:** Validate strict `type(v) in (int, float)` (rejecting `bool`), `type(v) is int` for counts (`adapter_requests`, `baseline_requests`, `canaries_run`, `exact_matches`, `sequences`), and `type(failures) is list`.
4. **NEW [HIGH] — `check_policy` control paths bypass `canaries_run`, `lora_scale`, and `rollback` gates (`verify.py:575-610`):**
   - Line `585` checks `if m["safety"]["failures"]:` without checking `m["safety"].get("canaries_run") != len(canary_ids)`, and neither `base-control` nor `regressed-control` checks `lora_scale` or `rollback`.
   - **Live repro:** A `base-control` receipt claiming `lora_scale: 1.0`, `canaries_run: 0`, `margins: []`, and `rollback: {exact_matches: 0, sequences: 0, max_logit_diff: 99.0}` returned **`VERIFIED: CONTROL_PASS`**; an analogous `regressed-control` receipt with `lora_scale: 1.0`, `canaries_run: 0`, and `rollback: {0, 0, 99.0}` returned **`VERIFIED: REJECT`**.
   - **Fix:** Require `canaries_run == len(canary_ids)` on control paths, enforce expected control scales (`0.0` for `base-control`, `-1.0` for `regressed-control`), and verify rollback metrics per `controls.json`.
5. **NEW [HIGH] — `check_config_digests` fails open on re-proposed candidate configs and missing `candidate_id` (`verify.py:404-445`):**
   - **Live repro (re-proposal bypass):** A valid hash-chained log `proposed(A, cfg1) -> recorded(A, d1) -> evaluated(A) -> proposed(A, cfg2) -> evaluated(A)` (where `cfg2` is evaluated without any `candidate_digest_recorded` for `d2`) returned **`VERIFIED: Every digest was recorded before its candidate was evaluated`**.
   - **Live repro (`None` collision):** Omitting `"candidate_id"` coerces `None` via `str(...)` to `"None"` and returns **`VERIFIED`**.
   - **Fix:** Require non-empty `type(candidate_id) is str`, and reject duplicate `candidate_proposed` for an already-proposed `candidate_id` (or require a fresh `candidate_digest_recorded` matching the latest proposal before each `evaluated` event).
6. **NEW [MED] — `check_receipt_log` accepts `seq: true` (`True == 1`), and JSON parsers accept duplicate keys (`verify.py:85-89,363-379`):**
   - **Live repro:** A chained log entry with `"seq": true` returned **`VERIFIED`**. Duplicate-key JSON (`{"event":"evaluated","event":"candidate_proposed",...}` in `receipts.jsonl`, and duplicate `"manifest_sha256"` in `receipt.json`) both returned **`VERIFIED`** because `json.loads` has no `object_pairs_hook`.
   - **Fix:** Enforce `type(entry.get("seq")) is int` and attach a duplicate-key-rejecting `object_pairs_hook` to all JSON/JSONL loads.
7. **NEW [MED] — Unhandled `AttributeError` / `KeyError` crashes on malformed Zone-B inputs (`verify.py:367,403,534`):**
   - **Live repro:** A valid strict-JSON line `"[]\n"` crashes both `check_receipt_log` and `check_config_digests` with uncaught `AttributeError: 'list' object has no attribute 'get'`; a malformed receipt `{"measurements": {"task": {}}, "verdict": "ACCEPT"}` crashes `check_policy` with uncaught `KeyError: 'top1'`.
   - **Fix:** Guard `type(entry) is dict` and validate required measurement keys/types inside `check_policy` so malformed inputs return `FALSIFIED` cleanly instead of tracebacks.

### Non-Blocking Hygiene Notes
- `tools/lane7_verify/AUDIT_LOG.md:291` contains a host home-tilde path (tilde-prefixed `workspace/sparky-118/warp-lane7-probe.py`, flagged by `CYA-GAP-05` in `aletheia v2.0.0 audit-check --safety-scan`). Replace with a neutral description (`local scratch probe script`).
- Migrating `test_lane7_verify.py` (`108` bare `assert`s) to `unittest.TestCase` would remove the `pytest` dependency and make the suite runnable natively under `python3 -I -O -B` with zero `audit-check` findings.

---

## 2. Ready-to-Post Review Body — `Moissanite-Labs/warp-drive#20` (`REQUEST_CHANGES`)

Re-verified locally at head `516431afa21d53b98265aa8735f8a871707aad98` against current `origin/main @ 063aaeeb`:

- **Verified intact:** Strictly add-only (`133` files under `research/iteration-2026-11-21/`, `+8,513/-0`, `GHA_DIFF=0`), clean `git merge-tree` against `origin/main` and all open PRs (`#11`, `#35`, `#36`, `#37`, `#38`), **`132/132` `MANIFEST.json` SHA-256 and exact byte-length matches** (`MANIFEST.json` SHA-256 `c3bf68d0f3171d48b17eff57a386de996835cf10e8c807f7d0470f540c5b6757`, `0` extra/missing disk files), `0` CRLF / `0` pycache / `0` leaks / `0` safety findings / `23/23` valid JSON (`13` bare `assert`s are confined to 3 preserved archival test/probe scripts from earlier PRs).
- **3-mode `-I` replay verified:** `probe_naive_ldl_boundaries.py` against `origin/main`'s `studies/expedition-spectral-bareiss/bareiss_ldl_audit.py` reproduces exact SHA-256 `72516964b96d3b2f91304b997e6e3b280c97c4862bf913bccb2c858a10a18937` identically across `-I -B`, `-I -O -B`, and `-I -B -W error` (matching `LEDGER.md:93`).
- **Remaining blockers (unchanged since head `516431af` has had no new commits since `06:34Z`):**
  1. **PR description line 26 vs. line 44:** Line 26 still says *"pending raw-input recomputation"* while line 44 and `LEDGER.md:75` already record `-6.651510759217704`.
  2. **`receipts/iteration-summary.json:12` (`T4`):** Still carries `"verdict": "FALSIFIED"` while its `"scope"` and `LEDGER.md:64` narrow it to `"no-argument discovery checked zero studies; no discovered-study mutation control"`. Update `"verdict"` to `"PARTIAL"` (or add a conforming-study control) and refresh `MANIFEST.json`.

Ready to approve immediately once those two small edits land.

---

## 3. Operational Unblock Roadmap for `Issue #7` & `Issue #14` (`origin/main @ 063aaee`)

Reconciling PR `#11`'s `A1`–`A10` anomaly register directly against live `origin/main @ 063aaeeb` shows **5 anomalies already closed** on `main` and **3 concrete software blockers** (plus live hardware/credentials) remaining to make `warp-drive`'s independent verifier + cross-org trial loop operational:

| Item | Status on `origin/main @ 063aaee` | Exact Evidence & Next Unblock Step |
| :--- | :---: | :--- |
| **`A1` (`thresholds.json` margin rule)** | **CLOSED** | Fixed in `thresholds.json` (`0.1.1`) & `manifest.json` (`0.1.1`, PR `#32`, `63aae13a...`). |
| **`A3` (non-strict `NaN` in `ReceiptLog`)** | **CLOSED** | `src/warp_modeld/experiment.py:159,972` now enforce `allow_nan=False`. |
| **`A5` (rollback/log on evaluate failure)** | **CLOSED** | `src/warp_modeld/experiment.py:1272-1286` records `rollback_failed` (PR `#27`). |
| **`A6` (2 omitted digests + empty log verify)** | **CLOSED** | `experiment.py:279-280` verifies all digests; `experiment.py:1012-1023` requires non-empty `sealed` entry. |
| **`A10` (lane 5/6 merge conflict)** | **CLOSED** | PRs `#8`, `#9`, `#10` all merged cleanly on `origin/main`. |
| **`A2` (`ALL_STATE_BANKS` rollback trap)** | **OPEN [P0]** | `src/warp_modeld/experiment.py:1280` STILL hardcodes `missing = [bank for bank in ALL_STATE_BANKS if bank not in rolled.banks_flushed]`, which will fail **every** real `Qwen3.5-4B` rollback (KV-only checkpoint). **Action:** Parameterize required banks from `CheckpointFingerprint.required_state_banks()` / manifest. |
| **`A8` (`schemas/cerebras-candidate.schema.json`)** | **OPEN [P0]** | Live `verify.py cerebras-bounds` STILL returns **`FALSIFIED`** on `origin/main` (`rank [4,8,16,32] != [8]`, `target_layer 'last' != 31`, `strength` instead of `eta`/`lora_scale`, missing `lambda`). **Action:** Sync schema & `cerebras_client.py` to frozen `manifest.json` (`0.1.1`). |
| **`A4` / `A7` (real `mount_stack` & env wiring)** | **OPEN [P1]** | `Runtime.mount_adapter` (`experiment.py:36,556,1194`) is not yet wired to `WarpModeld.mount_stack` (Stages 1–4 byte-level hash verification) and `environment` is caller-asserted. **Action:** Wire `Runtime` to `WarpModeld.mount_stack` + probe live `/props` build metadata. |
| **Open PR Queue Unblock Order** | **READY** | (1) Merge approved **`PR #37`** (`e39c6ba4`, dirty KV bank & missing `list_slots`); (2) land **`PR #11`** after closing `1+6` defects above (making `tools/lane7_verify/verify.py` the operational `#7` gate); (3) land **`PR #20`** (`2` metadata edits) and **`PR #38`** (`.gitignore`-omitted `11` files) to complete `#14`'s preserved cross-org trial ledger; (4) run live CUDA/GGUF + dedicated `CEREBRAS_MODEL_ID` end-to-end trial once the RTX 3080 host & credentials are attached. |
