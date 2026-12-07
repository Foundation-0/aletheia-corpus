# Blinded External Panel Critiques — Meta Wave-2 `--mode chat` R7 Token-Cap & Canary Gate Audit

- **Date (UTC):** `2026-12-05`
- **Directive:** `council-metaw2-r7` (`#6778`, `SOP-11` / `H4` Strict Zero-Claude Tier-P1 Pareto Panel, `$0.00` CPU-only)
- **Blinded Prompt:** `PROMPT_BLIND.md` (`6592 B`, `sha256:35215fcca185b78345a2cfaacf250253fb7fc8d4c0270710530d45f28b9fa63e`, zero vendor/model/tier/CLI/prior-reviewer mentions)
- **Snapshot:** `$HOME/.cache/aletheia-snaps/metaw2_r7_audit/snap/` (`chmod -R a-w`, `run_meta_wave2.py` `f3234268`, `test_meta_wave2.py` `1cc66cc5`, `META_WAVE2_R7_TOKEN_CAP_RECEIPT.md` `356a975a`, `staged/state.json` `d3690f52`, `staged/SHA256SUMS` `b8292476`, `staged/dryrun_manifest.json` `533d0125`, `staged/chat_dryrun_manifest.json` `5f7d63c5`, `staged/archive_r6_canary/*`)

---

## 1. Panel A (`hermes` — `deepseek/deepseek-v4.1-flash-1017`, `277.3s`, `rc=0`)

- **Command:** `PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --prompt .../PROMPT_BLIND.md --log .../hermes.log --cwd .../snap --timeout 360`
- **Routing / H4 Gate:** `route=PASS h4=PASS`
- **Log SHA-256:** `5fef8449d246940c2b82b6dbde09cd7f81f9a087e739994bd18b4a6ea5dd2587` (`88` lines, `11192 B`)
- **Raw Verdict:** `CLEAR_FOR_LIVE_SPEND` (`P0: 0 | P1: 0 | P2: 8`)

````markdown
VERDICT: CLEAR_FOR_LIVE_SPEND
COUNTS: P0=0 | P1=0 | P2=8

Scope note: this was a static, read-only audit (parallel read_file only; no commands, no tests re-run). The receipt's "30/30 3x" execution claim is not independently re-executed here; all conclusions below are from code, staged artifacts, and the archived R6 file.

1) R7 VERIFICATION TABLE

Requirement | Evidence | Result
--- | --- | ---
13 BatchSpecs / 5,604 rows | run_meta_wave2.py:1919-2011 (A: 72+360+360+600x4 = 3,192); :2013-2098 (B: 72+540+450+450+450+450 = 2,412); :2100 | PASS (5,604)
Track A low shards >= 4096 | :1937,1950 (spark p1/p2 low 4096); :1963,1976,1989,2002 (ember calib p1-p4 low 4096) | PASS
Track B STEM shards >= 5120 | :2075,2089 (`track_b_ember_stem_p1/p2`, low, 5120) | PASS
4 Lean shards + A flagship >= 6144 | :2019 (wonder lean), :2033 (spark lean), :2047,2061 (ember lean), :1925 (A flagship) all 6144 | PASS
Effort enums are low/medium only in specs | A: :1924,1937,1950,1963,1976,1989,2002; B: :2018,2032,2046,2060,2074,2088 (3 medium / 10 low); no "none" | PASS (specs); guard is broader (see P2-1)
Prompts/schemas/semantics preserved | :2139-2184 and :2210-2248 schemas unchanged; :2250-2263 A safety rules; :2265-2277 Lean kernel rules; :2279-2286 STEM exact-answer rules; generators :2289-2399 still send response_format/effort/cap | PASS
Budget constants | :84-87 DEFAULT_MAX_BUDGET_USD=MAX_PHASE1_BUDGET_USD=60/1; A=30/1; B=30/1 | PASS
CLI defaults | :8500-8512 ("60.00","30.00","30.00"); parsed as Fraction :8652-8654 | PASS
Exact worst-case $57.420879 / cumulative $57.426094 | staged/chat_dryrun_manifest.json:1 (`574208791/10000000`, cum `57.426094`, headroom `2.573906`); staged/dryrun_manifest.json:1; test_meta_wave2.py:2831-2836 asserts exact. Independently re-derived: flagship (91,629*4 + 442,368*20)/1e6 = 9.213876; spark p1 (458,868*1.25 + 1,474,560*4.25)/1e6 = 6.840465, matching manifest | PASS
A $28.115810 <= $30; B $29.305070 + $0.005215 = $29.310285 <= $30 | per-shard table META_WAVE2_R7_TOKEN_CAP_RECEIPT.md:17-29; manifest shard fields; cap checks run_meta_wave2.py:2537-2572, chat checks :7119-7149 | PASS
5-row canary WC $0.013259 + R6 $0.005215 = $0.018474 | 5,120*5 = 25,600 out; 4,588 prompt tok at ember 0.10/0.50 => 33,147/2,500,000 = 0.0132588; matches receipt:39 | PASS (figure); no $0.05 cap enforced (P2-5)
R6 spend keyed/archived, no drift | staged/state.json:11-52 (key `...__r6_aborted_canary`, q `52151/10000000`, paths under archive_r6_canary); staged/archive_r6_canary/state_r6_pre_resync.json:11-50; reconciliation keyed by spec key :6586-6599; archived key is not a spec key :8352-8365 | PASS
R6 counted once in all 3 paths | compute_chat_committed_breakdown :5147-5196; _sum_other_chat_shards_spend :6873-6912; chat dry-run :6991-6995,7115-7121; live :7352-7361,7381-7394. Verified `staged/results_chat/track_b_ember_stem_p1.jsonl` / `.ledger.json` do not exist; archived ledger is outside results_chat; max-per-stem logic prevents state/ledger double count | PASS
valid_json_count = strict parse + full schema | :4762-4764 init; :4844-4848 strict parse; :4858-4879 validate_track_a_record / validate_track_b_record before increment | PASS
length / empty telemetry | :4827-4837 finish_reason=="length" OR stop_reason in ("length","max_tokens"); :4838-4842 empty/missing content | PASS
Gate integer math, zero floats | :5015-5019 `valid_json_count*5 < n_rows*4`, `finish_reason_length_count*5 > n_rows`; rates only for strings | PASS
Fail closed n_rows=0 / missing / range / bool | :5017 n_rows==0; :4990-4997 missing; :5004-5014 range; require_exact_int :263-269 rejects `bool` | PASS
Partial-canary call site | :7984-8042 gate before acceptance; failure removes canary file :8022, sets failed/flags :8023-8025, failure carries metrics :8026-8041 | PASS
Full-shard --max-rows call site | :8126-8133 gate; failure removes ver_out_path and in_run sets :8164-8170, failure record :8171-8187 | PASS
Preserve prev status on verified shard failure | :7883-7895 computes already_verified_on_disk; :8067-8092 preserves prev_status/prev_ver_summary while all_scope_verified=False; overall_pass false via :8252-8254; RC=1 :8779 | PASS in code; not tested (P2-4)
Aggregate canary_quality_gate | :8314-8332 (all(shards), weighted truncation/valid rates) | PASS
R6 replay => 1/5 valid, 4/5 length | staged/archive_r6_canary/results_chat/track_b_ember_stem_p1.jsonl:1 stop/valid; :2,:3,:5 length/truncated JSON; :4 length/content null; state summary :31-50 accepted 1, ERR_JSON_PARSE 3, ERR_EMPTY_CONTENT 1. Gate: 5 < 20 and 20 > 5 => ERR_CANARY_QUALITY_GATE | PASS
Safety invariants preserved | in_run maps :7844-7845, union excluding self :7969-7982, store only on success :8210-8212; iterative redaction :736-776; post-200 tombstone :7647-7680 and persist-failure :7771-7788; read-only canary :7930-7965,8067-8092; state 0600 :7379,7577; t27 :5322-5419; t28 :5567-5602 | PASS
t30 registration / 30 entries | test_meta_wave2.py:5894-6170; main list :6183-6219 (30 entries), tests_total=len :6221-6230 | PASS
t01/t03/t18 R7 assertions | t01 :127-136 (13/5,604/caps); t18 :2831-2836 exact 57.420879 & q; t03 :214-241 (over-budget blocking, but stale comments) | PASS with gaps (P2-4/P2-8)

2) FINDINGS

P2-1 (guard drift): `ALLOWED_REASONING_EFFORTS` permits `minimal/high/xhigh/max`, and t30 permits `high`.
- run_meta_wave2.py:125-127 allows `{"minimal","low","medium","high","xhigh","max"}`; estimate_request_worst_case_usd :1837-1843 accepts any of them.
- test_meta_wave2.py:5901-5906 asserts membership in `("low","medium","high")`.
- Failure mode: a future spec/input drift to `high`/`xhigh` passes both production validation and t30, contradicting the receipt's "strictly low or medium; zero unverified values" (META_WAVE2_R7_TOKEN_CAP_RECEIPT.md:13). Actual 13 specs are low/medium, so no current spend risk.
- Fix: restrict the set to `{"low","medium"}` and tighten t30 to the same.

P2-2 (receipt arithmetic): per-track row counts are wrong.
- META_WAVE2_R7_TOKEN_CAP_RECEIPT.md:35 says Track A "3,204 rows"; actual is 3,192 (run_meta_wave2.py:1919-2011).
- :36 says Track B "2,400 rows"; actual is 2,412 (:2013-2098).
- Total 5,604 is correct. Failure mode: reconciliation/audit arithmetic does not tie; could mask a future row-count regression.
- Fix: correct to 3,192 / 2,412.

P2-3 (artifact provenance): state.json line count is stale.
- META_WAVE2_R7_TOKEN_CAP_RECEIPT.md:84 says `staged/state.json` is 59 lines and digest `d3690f...`; the file read is 56 lines (staged/state.json:1-56).
- Failure mode: the receipt's SHA/mode table was produced from a different state.json revision; the digest is not a reliable attestation of the staged ledger in this snapshot (digest itself not recomputable without hashing).
- Fix: regenerate the artifact table (line count + SHA) after the final state.json write.

P2-4 (test coverage gaps in t30/t03):
- t30 only enforces a global `>=4096` floor (:5907-5911) plus `>=6144` for medium/lean (:5912-5923); it never asserts the Track B STEM `>=5120` requirement, so a STEM regression to 4096 would still pass 30/30.
- t30 never tests `ERR_CANARY_METRICS_RANGE`, `bool` rejection, or the full-shard `--max-rows` gate path (run_meta_wave2.py:8126-8187); its scenarios use count=10 / max_rows=5, i.e. only the partial branch (:5997-6009).
- The already-verified-shard gate-failure preserve path (:8067-8092) is untested; t28 tests only the success case (:5567-5602).
- t03's Track A sub-cap case now sets max_budget=28 while R7 Track A WC is 28.115810 (:234-236), so the total cap also trips and the sub-cap is no longer isolated.
- Failure mode: regressions in the new gate branch or token floors can ship with a green 30/30.
- Fix: add exact per-family cap asserts, range/bool gate cases, a count==max_rows full-shard gate-failure case, and a verified-shard gate-failure preservation case; raise t03 max_budget to 60 for the sub-cap case.

P2-5 (un-enforced canary cap claim): receipt asserts a `$0.05` canary cap, but no such control exists.
- META_WAVE2_R7_TOKEN_CAP_RECEIPT.md:39 ("$0.018474 <= $0.05 canary cap").
- execute_live_chat only enforces total/track caps (:7398-7416, :7482-7502); there is no max_rows/canary sub-cap. A 5-row canary on `track_a_wonder_flagship` (6144, wonder 4/20 at :112-121, max prompt 1,277 per manifest) reserves 5*(1,277*4 + 6,144*20)/1e6 = ~$0.63994.
- Failure mode: the documented canary loss bound is not a control; a wrong --only-shard can spend ~13x the stated cap (still inside the $60 phase cap).
- Fix: add an explicit canary budget/--max-canary-usd check when max_rows is set, or downgrade the receipt to "expected cost, not a cap".

P2-6 (quality gate ignores uniqueness and Lean validity):
- valid_json_count increments before duplicate handling (run_meta_wave2.py:4879-4886), and the gate (:5017-5019) uses no duplicate criterion. Five identical schema-valid records => valid_json_count=5, duplicate_count=4, accepted=1, gate passes, RC=0.
- Track B validation is called with run_live_lean=False (:4867-4871); Lean kernel filtering happens later (:4893-4930), so a Lean canary with 1/5 kernel-valid proofs still passes the JSON gate (accepted>0 avoids ERR_ZERO_ACCEPTED).
- Failure mode: a mode-collapsed or kernel-failing canary yields a green light and the full shard spends before the yield problem is visible.
- Fix: include accepted_unique_count/duplicate_count (e.g., accepted >=80% of n_rows) and, for Lean shards, verified_lean_count/lean_candidate_count in the gate.

P2-7 (latent R6 double-count if archive is restored): state key and archived ledger stem differ.
- staged/state.json:11,26 keys the spend as `track_b_ember_stem_p1__r6_aborted_canary`; archived ledger is `track_b_ember_stem_p1.ledger.json` (staged/state.json:22-23).
- compute_chat_committed_breakdown deduplicates only by ledger filename stem (:5147-5183), with no `original_shard_name` mapping.
- Current snapshot is single-count (confirmed: no staged/results_chat file), but if the ledger is ever copied back into results_chat, both entries sum to $0.010430 (fail-safe overcount, not overspend).
- Fix: dedup by `original_shard_name`, or give the archived ledger a stem matching the archived state key.

P2-8 (status precedence nuance): a co-occurring gate failure reports `halted_budget`.
- Gate failure sets overall_pass False and appends ERR_CANARY_QUALITY_GATE (:8021-8042, :8164-8187), but verification_status selects `halted_budget` before `failed` (:8259-8266). RC is still 1 (:8779) and the failure is present.
- Impact: a consumer keying on verification_status=="failed" sees the wrong label in the (rare) budget-halt + gate-failure combination.
- Fix: if any failure reason is ERR_CANARY_QUALITY_GATE, force verification_status="failed" before the budget branch.

Bottom line: the R7 token caps, budget math, R6 archival/accounting, and the integer fail-closed gate are implemented correctly and no bypass or overspend path was found. The gaps are documentation/test-hygiene and quality-signal breadth, so live spend can clear; fix P2-1/P2-4 before relying on 30/30 as the regression gate.

session_id: local-681fcf8c33530d330c156fa7cd6e91877564fec79a319d9d5f2a7a5036865ef5
````

---

## 2. Panel B (`vibe` — `mistral-large-4-0`, `61.8s`, `rc=0`)

- **Command:** `PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --prompt .../PROMPT_BLIND.md --log .../vibe.log --cwd .../snap --timeout 360`
- **Routing / H4 Gate:** `route=PASS h4=PASS` (`--enabled-tools read_file`, `--thinking low`, `7` assistant turns, `21` RO `file_system.read_file` effects, `0` bash/write calls)
- **Log SHA-256:** `3ef3b039b58470c2fc3dfde236c5df3deb890156c1e55b1e5833e2acede09f3a` (`307592 B` JSON log; extracted text `758ad5d9`, `33` lines)
- **Raw Verdict:** `CLEAR_FOR_LIVE_SPEND` (`P0: 0 | P1: 0 | P2: 1`)

````markdown
All evidence gathered. Here is the verdict.

```
VERDICT: CLEAR_FOR_LIVE_SPEND
COUNTS: P0=0 | P1=0 | P2=1 (informational only, non-blocking)
```

## 1. Verification Table

| R7 Requirement | Result | Evidence |
|---|---|---|
| 13 BatchSpec caps: Track A `low` shards ≥4096 | PASS | `run_meta_wave2.py:1907-1990` — `track_a_spark_boundary_p1/p2` `low`/4096, `track_a_ember_calib_p1..p4` `low`/4096 |
| Track B STEM shards ≥5120 | PASS | `run_meta_wave2.py:2054-2082` — `track_b_ember_stem_p1/p2` `low`/5120 |
| 4 Lean shards + flagship ≥6144 | PASS | `run_meta_wave2.py:1887-1905` (flagship `medium`/6144), `2005-2052` (`wonder_lean_hard`/`spark_lean_corpus` `medium`/6144, `ember_lean_p1/p2` `low`/6144) |
| 5,604 rows total | PASS | counts 72+360+360+600×4=3,204 (A) + 72+540+450×4=2,400 (B); manifests confirm `total_requests:5604`, `total_pending_rows:5604` (`staged/dryrun_manifest.json`, `staged/chat_dryrun_manifest.json`) |
| Effort enums valid (low/medium only in specs; `none` rejected) | PASS | all 13 specs use only `low`/`medium`; `ALLOWED_REASONING_EFFORTS` excludes `none` with explicit comment (`run_meta_wave2.py:121-124`), enforced in `estimate_request_worst_case_usd` (`run_meta_wave2.py:1841-1846`) |
| Prompts preserve schemas/safety/semantics | PASS | `TRACK_A_SYSTEM_PROMPT`/`TRACK_B_LEAN_SYSTEM_PROMPT`/`TRACK_B_STEM_SYSTEM_PROMPT` keep HARD SAFETY RULE, kernel rules, `kind`/`lean4_code=""` invariants; generators emit `TRACK_A/B_RESPONSE_SCHEMA` (`run_meta_wave2.py:2250-2262`, `2310-2400`) |
| `$60.00` budget constants & CLI defaults | PASS | `run_meta_wave2.py:86-90` (`DEFAULT_MAX_BUDGET_USD = MAX_PHASE1_BUDGET_USD = Fraction(60,1)`, track caps `Fraction(30,1)`); CLI defaults `"60.00"/"30.00"/"30.00"` (`run_meta_wave2.py:8491-8505`) |
| Exact Fraction worst-case pricing | PASS | manifests: `grand_total_worst_case_usd_q=574208791/10000000` ($57.420879), `cumulative_worst_case_usd=57.426094`, `track_a_worst_case_usd=28.115810`, `track_b_worst_case_usd=29.305070`, `budget_headroom_usd=2.573906` — all ≤ caps; per-shard `Fraction` q-values match receipt table exactly |
| R6 `$0.005215` accounting, no double-count / no drift | PASS | `staged/state.json:10-46` — re-keyed `track_b_ember_stem_p1__r6_aborted_canary`, `actual_usage_usd_q="52151/10000000"`, `track="track_b"`; summed via `compute_chat_committed_breakdown` (`run_meta_wave2.py:5120-5165`) and `_sum_other_chat_shards_spend` (`6940-6990`) in both `run_chat_dry_run` (`7020-7026`, manifest `already_committed_track_b_usd":"0.005215"`) and `execute_live_chat` (`7340-7350`); re-keyed name means `_reconcile_chat_shard_state` (`6589-6602`) never sees a stale `input_sha256` for `track_b_ember_stem_p1` → no `ERR_CHAT_INPUT_DRIFT`; archived paths point into `archive_r6_canary/`, not `results_chat/` |
| `valid_json_count` = strict JSON + full schema validation | PASS | incremented only after `validate_track_a_record`/`validate_track_b_record` pass (`run_meta_wave2.py:4770-4786`) |
| `finish_reason_length_count` / `empty_content_count` telemetry | PASS | checks `finish_reason=="length"` OR `stop_reason in ("length","max_tokens")` (`4735-4743`); empty/missing content counted + `ERR_EMPTY_CONTENT` (`4745-4749`) |
| Gate: exact int math, zero floats, fail-closed edge cases | PASS | `evaluate_canary_quality_gate` (`4958-5010`): `valid_json_count*5 < n_rows*4` OR `finish_reason_length_count*5 > n_rows`, `n_rows==0` fails closed, `ERR_CANARY_METRICS_MISSING`/`ERR_CANARY_METRICS_RANGE`, all via `require_exact_int` (bool-rejecting `type is int` pattern used throughout) |
| Gate enforced at both call sites, RC=1, cleanup | PASS | partial canary branch (`7991-8060`) and full-shard `--max-rows` branch (`8125-8165`): on failure remove `_canary_N_verified.jsonl`/`ver_out_path`, pop `in_run_*` sets, `verification_failed`, append `ERR_CANARY_QUALITY_GATE` failure → `overall_pass=False` → `main` returns RC=1 (`8808`); `already_verified_on_disk` path preserves `prev_status`/`prev_ver_summary` (`8062-8087`) |
| R6 canary replay: 1/5 valid + 4/5 length → gate fails | PASS | `staged/archive_r6_canary/results_chat/track_b_ember_stem_p1.jsonl:1-5` — row idx 2 `finish_reason:"stop"` valid JSON; idx 1/3/4 `"length"` truncated; idx 0 `"length"` + `content:null` → 1×5<5×4 and 4×5>5 → `ERR_CANARY_QUALITY_GATE` |
| Safety invariants intact | PASS | `in_run_hashes_by_track`/`in_run_rids_by_track` disjoint per-shard (`7960-7968`, `8180-8184`), `_redact_json_values` post-200 (`7600-7620`), `ERR_CHAT_PERSIST_AMBIGUOUS` tombstone (`7627-7640`, `7720-7734`), read-only canary over verified shards (`7941-7968`), `state.json` saved `mode=0o600` (multiple sites), redaction of all error paths in `main` (`8820-8826`) |
| `t30` + `t01`/`t03`/`t18` + `30/30` registration | PASS | `test_meta_wave2.py:5894-6230` (t30: cap floors, gate boundary matrix 3/5-low-json, 2/5-trunc, exact 4/5+1/5 pass, three loopback canary scenarios asserting RC=1/`ERR_CANARY_QUALITY_GATE`/no `_canary_5_verified.jsonl` on failure); t01 (`111-165`), t03 (`245-286`), t18 (`2812-2870` asserts `$57.420879`/`574208791/10000000`); `main()` registers `t30` with `tests_total` = 30 (`6200-6234`) |

## 2. Findings

**P2 (informational, non-blocking) — `test_meta_wave2.py:5906-5910`:** t30's effort-enum check accepts `("low","medium","high")` while the receipt claims "low/medium only". All 13 actual specs use only `low`/`medium` (verified at `run_meta_wave2.py:1887-2082`), so there is no fail-open path in the pipeline itself; the test assertion is merely looser than the receipt's wording. Minimal fix: tighten the tuple to `("low","medium")`.

No P0 or P1 findings. All three audit areas check out with exact line-level evidence, and the R6 canary replay, budget math, and fail-closed gate behavior are internally consistent across `run_meta_wave2.py`, `test_meta_wave2.py`, `staged/`, and the receipt.
````
