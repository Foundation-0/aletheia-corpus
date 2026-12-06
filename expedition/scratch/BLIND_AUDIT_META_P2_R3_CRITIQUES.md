# Blinded External Panel Critiques — Meta Wave-2 Phase-2 Option A1 Pre-Spend R3 Audit (`R3`)

- **Audit ID:** `AUDIT-META-WAVE2-P2-R3`
- **Date (UTC):** `2026-12-06T01:20Z`
- **Directive:** `council-meta-p2-r3` (`#6945`, `$HOME/Projects/expedition/scratch/BRIEF_COUNCIL_META_P2_R3.md`, `SOP-11` / `H4` Strict Zero-Claude, `$0.00` Meta API spend, `0` `chabi/meta.txt` reads)
- **Blinded Prompt:** `PROMPT_BLIND.md` (`36` L, `4,539` B, `sha256:53971709f974df2e52e52df6d5e6ef7a777317304596732f655a947900fa330a`, zero external reviewer model/vendor/tier/CLI names, zero raw home paths)
- **Read-Only Snapshot (`chmod -R a-w` during CLI runs, removed `SNAP_GONE=1` post-audit):** `$HOME/.cache/aletheia-snaps/meta_p2_r3_audit/snap/` (`run_meta_wave2.py @ 89125640`, `test_meta_wave2.py @ c2742cc1`, `R2_TO_R3_MANIFEST_SUMMARY.md @ b965ab7a`, `0` keys, `0` `chabi/`, `0` `.pyc`)

---

## 1. Panel A (`vibe` — `mistral-large-4-0`, `121.8s`, `rc=0`)

- **Command:** `PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360 --prompt .../PROMPT_BLIND.md --log .../vibe.log --cwd .../snap`
- **Routing / H4 Gate & Tool Telemetry:** `route=PASS h4=PASS`, `homing=ORBITING p_fail=0.24 score=+0.52`; `23` read-only `file_system.read_file` effects, `2` `file_system.bash` calls denied by RO approval policy (`0` bash/write executed).
- **Raw Log SHA-256:** `08100bf2ff0a831e97be39046e0c812e1c9f33c8cc3ec0f88fa614a77787a1dd` (`2,174` L, `306,564` B); **Extracted Critique SHA-256:** `bb467ba8093f95279103d5be9e8b767ec6dff2660e97eebb1a01e99376bea66f` (`18` L, `3,736` B)
- **Raw Verdict:** **`CLEAR_FOR_LIVE_SPEND`** (`P0: 0 | P1: 0 | P2: 0`)

`````markdown
Audit complete. I read the manifest in full, and in `run_meta_wave2.py`: the exclusion/canary/SHA256SUMS block (6300–6720), both HTTP status-handling paths (1660–1800), `execute_live_batches` (7200–7380, 7620–7680), `execute_live_chat` (9000–9600), `select_specs`/`run_dry_run` (10483–10730), `main()` (10940–11210), the P2-3 triviality regions (4225–4370, 4590–4670), and in `test_meta_wave2.py`: the `check()`/`expect_wave2_error` helpers (1–120), t40 (8990–9510), t41 tail and the dynamic summary (9720–9819).

VERDICT: CLEAR_FOR_LIVE_SPEND
COUNTS: P0=0 | P1=0 | P2=0

Findings per checklist:

1. **Exclusion surface** — `parse_exclude_models` (run_meta_wave2.py:6351) rejects non-str/blank/unknown names with `ERR_UNKNOWN_EXCLUDE_MODEL` against `MODEL_PRICING_USD_PER_1M`; `filter_specs_excluding_models` (6390) fails closed with `ERR_NO_ACTIVE_SHARDS` and double-checks `ERR_EXCLUDED_MODEL_PRESENT`. Wired through `select_specs`, `run_dry_run`, `run_chat_dry_run` (8682–8684), `execute_live_batches` (7237–7240), `execute_live_chat` (9038–9041), `main()` (10961–10966), plus the pending-queue recheck at 9334–9341. `muse-wonder-1.0` cannot reach dispatch, billing, or offline-verify under the flag; t40 verifies 0 wonder bytes on the wire in both modes.

2. **Canary gate** — `validate_phase2_three_family_canary_receipt` (6501) with `required_models=frozenset(s.model for s in specs)` runs pre-key-read in `main()` (11115–11129, before `load_meta_api_key` at 11130) and under flock in both executors before any HTTP. Against the staged `state.json`, ember (`84441b…`) and spark (`f62eec…`) receipts match the `SHA256SUMS` digests, `passed=True`, `low@6144`. Omitting `--exclude-models` still requires wonder and fails with `ERR_PHASE2_CANARY_REQUIRED`; missing/tampered ember/spark receipts fail closed (t40 cases `T40_NO_EXCLUDE_STILL_BLOCKED`, `T40_ACTIVE_GATE_*` assert 0 HTTP).

3. **P2 closures** — `verify_staged_sha256sums` (6417) verifies all 15 active shards against the 17-entry `SHA256SUMS` read-only, with distinct codes for mismatch/missing/malformed; excluded dry-runs write subset-tagged `SHA256SUMS.subset_*` so the staged files are never clobbered. P2-1 cross-checks `input_sha256` whenever present and shard binding is independently enforced (model/status/completed_count), so the `rec_sha is not None` branch is not a reachable bypass. P2-2 uses `spec.count` as denominator and fails closed on `tot==0`. P2-3 `_aux*` scoping rejects vacuous `True` on all decls and `_aux*`-only trivial files; no bypass found. P2-4: 408 is in `AMBIGUOUS_CHAT_HTTP_EXTRA_CODES` (232), outside `RETRYABLE_CHAT_HTTP_CODES`, so both mock and urllib paths raise `ChatAmbiguousBillingError` with 0 retries and write the durable 0600 tombstone at `worst_case_usd_q`; resume skips tombstones. P2-6 is sound because `check()` raises on any non-True, so a returned non-empty dict implies all sub-checks passed.

4. **Budget/resume/privacy** — Exact `Fraction` accounting throughout; sunk `$0.684125` + pending `$45.491588` = `$46.1757135` ≤ `$58.00` with per-row reserve checks before each POST; state/ledger/tombstones persisted `0600`; dry-run does metadata-only key stat; no upload paths outside `api.meta.ai`.

5. **Test rigor** — No bare asserts; `check()` is `-O`-safe (`type(cond) is not bool`); t40/t41 drive the real gate through a loopback server rather than mocking it away.

Two informational notes, not defects: the manifest's cumulative numerator `923514270/20000000` differs from the sum of its own components by `2/20000000` (1e-7 doc rounding), and P2-1's optional `input_sha256` could be made mandatory for stricter receipt binding — neither affects dispatch safety.
`````

---

## 2. Primary Panel B Attempt (`opencode` — `opencode-go/glm-5.3`, `2.4s`, `rc=1` Quota Exhausted -> Fallback Triggered)

- **Command:** `PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli opencode --model opencode-go/glm-5.3 --read-only --timeout 420 --prompt .../PROMPT_BLIND.md --log .../opencode.log --cwd .../snap`
- **Routing / H4 Gate:** `route=PASS h4=PASS`
- **Raw Log SHA-256:** `8f4d04dda2382ce39811a0803e20f8073c644bfa825238365090fafc927bcbb9` (`2` L, `944` B)
- **Outcome:** Failed in `2.4s` (`rc=1`) with HTTP `429 GoUsageLimitError` (`OpenCode Go monthly usage limit reached`, resets in `12d 7h`). Triggered designated `BRIEF_COUNCIL_META_P2_R3.md` fallback to Panel B (`hermes`).

---

## 3. Panel B Fallback (`hermes` — `deepseek/deepseek-v4.1-flash-1017`, `342.3s`, `rc=0`)

- **Command:** `PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 420 --prompt .../PROMPT_BLIND.md --log .../hermes.log --cwd .../snap`
- **Routing / H4 Gate & Telemetry:** `route=PASS h4=PASS`, `homing=CONVERGING p_fail=0.11 score=+0.78`
- **Log SHA-256:** `b4553fdbbe9c31246d49a6535bac50c7eb7e627de716295397a178c327904257` (`31` L, `7,353` B)
- **Raw Verdict:** **`CLEAR_FOR_LIVE_SPEND`** (`P0: 0 | P1: 0 | P2: 4`)

`````markdown
VERDICT: CLEAR_FOR_LIVE_SPEND
COUNTS: P0=0 | P1=0 | P2=4

Findings (all non-blocking hardening / precision; none gate live spend or authorize `muse-wonder-1.0`):

P2-1  run_meta_wave2.py:6596-6600 and 6614-6619 — the receipt↔staged-input binding and the shard-level canary re-check are both *conditional*, so a receipt that omits a field is accepted.
    Mechanism: `rec_sha = rec.get("input_sha256"); if rec_sha is not None:` — if the key is absent, the equality against `shard_ent["input_sha256"]` is skipped. Likewise `if isinstance(vs, Mapping) and "canary_quality_gate" in vs:` — if `verification_summary` is absent, the `canary_quality_gate.passed is True` re-check is skipped. A `canary_passed_models[model]` entry containing only {passed=True, reason_code="OK", model, reasoning_effort="low", max_completion_tokens=6144, 1<=rows_checked<=5, >=80% valid_json, <=20% finish_reason_length, http_fatal_error_count=0, accepted_unique_count>=1, shard_name="track_b_p2_*"} plus a `chat.shards[shard_name]` entry {model matching, status="partial_canary", ambiguous_count=0, completed_count>=rows_checked} with `input_sha256` and `verification_summary` deleted passes the gate. No legitimate writer omits these (10089-10090, 10147-10148, 10323-10324), so this is reachable only by editing the tool-owned 0600 `state.json`; that is why it is P2, not P1. The R3 negative test only *mutates* the sha (test_meta_wave2.py:9339), never deletes the key, so this variant is untested.
    Minimal fix: require `isinstance(rec_sha, str) and len(rec_sha)==64 and rec_sha == shard_ent.get("input_sha256")`, and require `isinstance(vs, Mapping)` with `vs["canary_quality_gate"]["passed"] is True` for every receipt (drop both `if` guards and fail closed).

P2-2  run_meta_wave2.py:6425-6427 vs 10612-10622 / 10632-10633 / 10656 — a directory staged only through the excluded (subset) dry-run has no integrity anchor, and the live path then silently skips input verification.
    Mechanism: `verify_staged_sha256sums` returns `None` whenever `output_dir/SHA256SUMS` is absent and has no knowledge of `SHA256SUMS.<subset>`. `run_dry_run` writes `SHA256SUMS.{subset_tag}` for exactly the 15-shard Option A1 set (10533-10542, 10633, 10656), and `run_chat_dry_run` writes no checksum file at all (9006). Consequently `execute_live_batches` (7315-7320) and `execute_live_chat` (9141-9145) perform no staged-SHA verification against such a directory; the only remaining binding is `state`/`ledger` drift, which does not exist for a brand-new shard. In the operative `staged_phase2/` this is moot (the canonical 17-entry `SHA256SUMS` exists and covers all 15 active shards), so not blocking.
    Minimal fix: in `verify_staged_sha256sums`, fall back to `SHA256SUMS.<subset_tag>` for the supplied spec set (or an explicit sidecar), and fail closed in Phase-2 live dispatch when neither file exists.

P2-3  run_meta_wave2.py:4238 (with 4333-4335, 4348-4351) — the new `x - x = 0` / `Nat.zero` triviality rule is evadable with a type-ascribed literal.
    Mechanism: `_SIMPLE_LEAN_ZERO_RE = ^(?:0+|(?:_root_\.)?Nat\.zero)$` is fullmatched against the stripped RHS, but `_strip_prop_wrappers` does not peel `(0 : Nat)` (the ascription branch at 4030-4037 only fires for `Prop`/`Sort`). So `theorem w2p2_subself (a : Nat) : a - a = (0 : Nat) := Nat.sub_self a` is not recognized by line 4350 and is accepted by `audit_lean4_pure_init_static(..., reject_trivial_identities=True)`; the same evasion defeats the `+ 0` / `* 0` rules. t41 only exercises bare `0` and `Nat.zero` (test_meta_wave2.py:9523-9525). Quality-filter false negative only — it does not gate spend.
    Minimal fix: peel `(<expr> : <type>)` around zero literals before matching, or extend the regex to allow an optional `:\s*[A-Za-z_][\w.']*` suffix.

P2-4  test_meta_wave2.py:9803-9805 — the verifier's `tests_passed`/`overall_pass` cannot see a `False` boolean returned inside a test result.
    Mechanism: `tests_passed = sum(1 for v in results.values() if isinstance(v, dict) and len(v) > 0)` counts any non-empty dict as a pass. Concrete witnesses already exist: test_meta_wave2.py:872 (`"live_leanchecker_fresh_verified": run_leanchecker`) and :3047 (`"leanchecker_fresh_verified": run_leanchecker`); with `--skip-leanchecker` (9740-9745) these are `False` while the summary still reports 41/41 passed and `overall_pass=*** This does not currently mask a real regression because `check()` (78-80) raises on any failed condition and `main()` does not catch `R5CheckError`, but the summary itself cannot represent a partial/false sub-result.
    Minimal fix: require every boolean leaf in each returned dict to be `True` (recursive check) or have each test return an explicit `passed: bool` that `tests_passed` reads.

Verified clean (by direct trace of the code and the reproduced `state.json`):

- Wonder cannot be dispatched/billed with the flag: filtered independently in main (10961-10968), select_specs (10528-10529), run_dry_run (10560-10562), run_chat_dry_run (8683-8685), execute_live_batches (7238-7240), execute_live_chat (9037-9039), plus the pending-queue defense (9334-9341) and the per-row model equality check in load_staged_chat_shard_rows (8186-8193). Empty/comma/repeated/unknown flags all fail with ERR_UNKNOWN_EXCLUDE_MODEL or ERR_NO_ACTIVE_SHARDS (6351-6414; argparse `action="append"` at 10811-10815).
- Gate passes for the documented receipts: ember `84441b…` / spark `f62eec…`, `passed=True`, `low`, `6144`, rows=5, valid=5, flen=0, hfat=0, acc>=1, shard status `partial_canary`, completed_count=5, rec sha == shard sha == SHA256SUMS entry (manifest lines 48/55/71-103) — all predicates at 6569-6620 hold. The aggregate `chat.canary_quality_gate.passed=false` is correctly *not* consulted (it is only written, 10472).
- Full dispatch without the flag still fails closed: required_models = all 3 (6507-6508), wonder absent from `canary_passed_models` → ERR_PHASE2_CANARY_REQUIRED (6622-6630). Pre-key-read ordering holds in main (11115-11130) before 11130, and under flock in execute_live_chat (9110-9116) / execute_live_batches (7273-7274); all three hold 0 HTTP, 0 key reads.
- SHA256SUMS: 15 active shards verified, 17 total entries, tamper→ERR_STAGED_SHA256SUMS_MISMATCH, canonical-missing→ERR_STAGED_SHA256SUMS_MISSING, malformed→ERR_SHA256SUMS_FORMAT (6417-6498). The excluded path always yields a non-None subset tag, so `SHA256SUMS`/`dryrun_manifest.json` are not rewritten (10533-10542, 10632-10633; test asserts digest unchanged at 9139/9151).
- Resume/budget reconciles exactly: sunk $0.684125 (5429/625000 + 73391/800000 + 5837/10000) + pending $45.491588 (909831767/20000000) = $46.1757135 ≤ $58.00 (dry-run 8884-8925; live 9262-9297, 9370-9407 reserve path; wonder counted once via `_sum_other_chat_shards_spend` 8562-8609). Batch acceptance floor uses `spec.count` (7639-7648) and rejects empty/partial output before 25% (7685-7721). HTTP 408 is non-retryable and tombstoned at worst-case on both mock and urllib paths (232, 1662-1700, 1758-1789), with durable 0600 ledger+state writes (9474-9479) and resume skip (9312-9330).
- No HF/remote upload path exists (grep clean); state/ledger/results writes use mode=0o600; 0 secrets in the reproduced state.

session_id: local-88dbd36fc89f29520476251b187003afd2bf3c06bfca27bc895bc4381802c9f8
`````

---

## 4. Blinded Prompt Used Verbatim (`PROMPT_BLIND.md`, `sha256:53971709f974df2e52e52df6d5e6ef7a777317304596732f655a947900fa330a`)

`````markdown
You are an independent adversarial code auditor performing a pre-spend Round-3 (R3) security, budget-safety, and correctness audit of the Option A1 `--exclude-models muse-wonder-1.0` patch prior to live dispatch of 15 remaining shards (`8,710` pending rows, `$45.49` pending / `$46.18` cumulative worst-case under a `$58.00` cap).

STRICT ISOLATION & READ-ONLY RULES:
- Inspect ONLY the three files inside the current working directory (`.`):
  1. `run_meta_wave2.py` (`11,230` L)
  2. `test_meta_wave2.py` (`9,819` L)
  3. `R2_TO_R3_MANIFEST_SUMMARY.md`
- STRICTLY READ-ONLY: do NOT write, modify, or delete any file; do NOT run shell/bash/python/network commands; do NOT read any paths outside `.`.

ADVERSARIAL CHECKLIST — HUNT FOR REAL P0 / P1 / P2 DEFECTS ONLY:
1. `--exclude-models` Filtering & Bypass Surface:
   - Check `parse_exclude_models`, `filter_specs_excluding_models`, `select_specs`, `run_dry_run`, `run_chat_dry_run`, `execute_live_batches`, `execute_live_chat`, and `main()`.
   - Check `ERR_UNKNOWN_EXCLUDE_MODEL`, `ERR_NO_ACTIVE_SHARDS`, `ERR_EXCLUDED_MODEL_PRESENT`, comma-separated/repeated flags, `--only-shard`, `--phase2-canary`, `--max-rows`, `--verify-chat-offline`, `--mode batch`, `--mode chat`, `--poll`, and direct helper calls.
   - Verify whether `muse-wonder-1.0` can ever be dispatched, billed, or required on resume/offline-verify when `--exclude-models muse-wonder-1.0` is passed.
2. Dynamic Active-Model Canary Gate (`validate_phase2_three_family_canary_receipt`):
   - Check against the exact `staged_phase2/state.json` reproduced in `R2_TO_R3_MANIFEST_SUMMARY.md`: confirm `muse-ember-1.0` and `muse-spark-1.3` (`passed=True`, `low@6144`, matching `input_sha256`) pass when `--exclude-models muse-wonder-1.0` is passed.
   - Verify no un-canaried model can slip through, omitting `--exclude-models` STILL fails closed (`ERR_PHASE2_CANARY_REQUIRED`, 0 HTTP, 0 key reads), and missing/tampered/forged `ember` or `spark` receipts STILL fail closed (`0` HTTP, `0` key reads).
   - Check `--only-shard`, `--max-rows`, `--phase2-canary`, `execute_live_batches`, `execute_live_chat`, and `main()` pre-key-read gate ordering.
3. `verify_staged_sha256sums` & R2 P2 Closures (`P2-1`, `P2-2`, `P2-3`, `P2-4`, `P2-6`):
   - `verify_staged_sha256sums`: check `15/15` active-shard verification against all `17` entries of `SHA256SUMS`, error codes on tamper/missing/malformed lines, and confirm `SHA256SUMS` and `dryrun_manifest.json` are not clobbered.
   - `P2-1`: partial `input_sha256` receipt cross-check (does `rec_sha is not None` allow an omitted `input_sha256` bypass or is it properly gated?).
   - `P2-2`: batch acceptance floor denominator `spec.count` in `execute_live_batches` (check edge cases: empty outputs, partial outputs, `phase2_acceptance_floor` metadata).
   - `P2-3`: `_aux*` helper triviality scoping + `x - x = 0` / `Nat.zero` / `_root_.Nat.zero` in `_is_trivial_identity_prop` and `audit_lean4_pure_init_static` (check if `_aux*` scoping or regexes open any vacuous/trivial bypass or false positive).
   - `P2-4`: `HTTP 408` ambiguous tombstone (`AMBIGUOUS_CHAT_HTTP_EXTRA_CODES`, `0` retries, durable `0600` tombstone at `worst_case_usd_q`, mock vs urllib paths, resume behavior).
   - `P2-6`: dynamic verifier summary (`tests_passed`, `overall_pass`) in `test_meta_wave2.py` (check if `isinstance(v, dict) and len(v) > 0` or sub-check dicts can mask a false boolean).
4. Resume Safety, Exact-Fraction Budget, Privacy & Permissions:
   - Check `staged_phase2/state.json` resume accounting (`$0.684125` sunk incl. `$0.583700` wonder sunk + `10` completed canary rows -> `8,710` pending rows `$45.491588` -> `$46.175714` cumulative <= `$58.00`), `0600` permissions, local-only privacy (0 HF uploads), and pre-gate key isolation.
5. Test Rigor (`test_meta_wave2.py`, especially `t40` and `t41` + `t01..t39`):
   - Check for tautologies, bare `assert`s, `-O`-unsafe checks, or mocked-away gates.

OUTPUT FORMAT:
- Begin with exact lines:
  `VERDICT: CLEAR_FOR_LIVE_SPEND` (ONLY if P0=0 and P1=0) or `VERDICT: HOLD`
  `COUNTS: P0=<n> | P1=<n> | P2=<n>`
- Report ONLY real defects grounded in exact `file:line` citations you read directly. Do not invent hypothetical defects without a concrete reachable path or verified edge case.
- List exact severity (`P0` = live money/safety/bypass/corruption blocker, `P1` = broken gate/wrong verdict/missing enforcement/material correctness bug, `P2` = non-blocking hardening/edge case/cosmetic precision), `file:line`, mechanism, and minimal fix.
`````
