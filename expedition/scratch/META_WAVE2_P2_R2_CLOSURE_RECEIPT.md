# Meta Wave-2 Phase-2 R2 Audit Closure Receipt (`3/3 P1 + 9/9 P2 CLOSED`, `$0.00` Live Spend)

- **Date (UTC):** `2026-12-05T22:37Z`
- **Worker / Assignment:** `meta-p2-r2-fix` (`#6899`; `$HOME/Projects/expedition/scratch/BRIEF_meta-p2-r2-fix.md`)
- **Audit Baseline Closed:** `$HOME/Projects/expedition/verification/reports/AUDIT_META_WAVE2_P2_R1_DEC05.md` (`sha256:006ab87d76bc4025f8ab8c4aec356e1ac3f48fe46cd2254c73d35e7cc211bb18`, `P0: 0 | P1: 3 | P2: 9`)
- **Live Spend & Credential Hygiene:** **`$0.000000`** (`0` live Meta API HTTP calls; `$HOME/Documents/aletheia/setup/chabi/meta.txt` NEVER read or printed; Phase-1 `staged/` `14/14 OK` and `staged/state.json @ df27436d` byte-untouched; `PYCACHE=0`).

---

## 1. Blocking P1 Closures (`3/3 CLOSED`)

| ID | Root Finding (`AUDIT_META_WAVE2_P2_R1_DEC05.md`) | Exact R2 Fix & Line Locations | Non-Vacuous Regression Proof |
| :--- | :--- | :--- | :--- |
| **`P1-1`** | Default `--phase2 --mode batch` omitted Phase-1 `verified_outputs` dedup in `execute_live_batches` and lacked mandatory 3-family canary gating. | `run_meta_wave2.py`: wired read-only Phase-1 `verified_outputs` dedup into `execute_live_batches` (`L7402-7412`, matching `execute_live_chat:9684-9694`), wired `validate_phase2_three_family_canary_receipt(state)` in `main()` before `load_meta_api_key` (`L10818-10831`) AND inside `execute_live_batches` (`L7073-7074`) and `execute_live_chat` (`L8881-8888`) under output-dir flock (`ERR_PHASE2_CANARY_REQUIRED`). | `t36_p1_1_batch_p1_dedup_and_canary_gate` (`test_meta_wave2.py:7784`): proves CLI default `--mode batch` & direct `execute_live_batches` fail closed (`ERR_PHASE2_CANARY_REQUIRED`, `0` HTTP, key unread) without 3-family receipt; after valid receipt, `execute_live_batches(poll_batches=True)` drops Phase-1 verified-output duplicate (`duplicate_count == 1`, `3/3` unique proofs verified via live `leanchecker --fresh`). |
| **`P1-2`** | Exhausted `5xx` retries (`500`/`502`/`503`/`504`) raised `Wave2Error("ERR_CHAT_RETRY_EXHAUSTED")`, releasing `$0` reserve without tombstoning and re-dispatching on resume. | `run_meta_wave2.py`: added `AMBIGUOUS_CHAT_HTTP_5XX_CODES = {500, 502, 503, 504}` (`L231`) and `saw_ambiguous_5xx` tracking across both mock (`L1619-1695`) and `urllib` (`L1756-1790`) transports in `create_chat_completion`. Any exhausted `5xx` (or `504 -> 429` mixed sequence) raises `ChatAmbiguousBillingError("ERR_CHAT_RETRY_EXHAUSTED_AMBIGUOUS")`, and any non-retryable `5xx` (e.g. `524`) raises `ChatAmbiguousBillingError("ERR_META_HTTP_<5xx>_AMBIGUOUS")`, writing durable `0600` `ambiguous_billed` tombstones at `worst_case_usd_q` in both `<shard>.ledger.json` and `state.json`. Unbilled `429`-only exhaustion stays `Wave2Error("ERR_CHAT_RETRY_EXHAUSTED")` (`t21` preserved). Added `ERR_CHAT_RETRY_EXHAUSTED_AMBIGUOUS` to `shard_http_fatals` (`L9609`, `L9703`). | `t37_p1_2_5xx_exhaustion_tombstone` (`test_meta_wave2.py:8030`): reproduces exact loopback `HTTP 504` (`max_retries=2`, `3` calls) -> `ERR_CHAT_RETRY_EXHAUSTED_AMBIGUOUS`, `ambiguous_spend_usd_q == row0_wc`, `0600` tombstones persisted; immediate resume without `--retry-ambiguous` sends `0` re-dispatch calls for row 0 (`rows_skipped_ambiguous == 1`, idempotent re-resume `0` HTTP); explicit `--retry-ambiguous` recovers cleanly; also verifies `500`/`502`/`503`/`504->429`/`524` + canary `504` `http_fatal_error_count == 1`. |
| **`P1-3`** | `META_WAVE2_PHASE2_PREP_RECEIPT.md:44` overstated Phase-1 `low@6144` API verification for `wonder` (`med@6144`) and `spark` (`low@4096`/`med@6144`), and `main()` lacked a 3-family canary gate. | (1) Rewrote `META_WAVE2_PHASE2_PREP_RECEIPT.md` §1 (`L46`) accurately distinguishing Phase-1 verified `ember low@6144` from `spark` (`low@4096`, `med@6144`) and `wonder` (`med@6144` only). (2) Added `PHASE2_REQUIRED_CANARY_MODELS` (`L103`) + `validate_phase2_three_family_canary_receipt` (`L6334-6441`, cross-checking `canary_passed_models` against `chat.shards`) + per-model persistence/revocation in `execute_live_chat` (`L9636-9641`, `L9822-9850`, `L9880-9907`, `L10056-10082`, `L10203-10220`) + pre-key-read enforcement in `main()` (`L10818-10831`). | `t38_p1_3_three_family_canary_gate` (`test_meta_wave2.py:8325`): missing `state.json` blocks (`0` HTTP, key unread); `1/3` ember-only canary still blocks full dispatch (`0` HTTP); `4` receipt forgeries (`medium` effort, missing shard, `http_fatal=1`, `3/5` JSON) fail closed; full 3-family canary unlocks full dispatch; subsequent failing spark canary revokes `muse-spark-1.3` and re-blocks full dispatch (`0` HTTP). |

---

## 2. Non-Blocking P2 Closures (`9/9 CLOSED`)

| ID | Finding (`AUDIT_META_WAVE2_P2_R1_DEC05.md`) | Exact R2 Closure | Verification |
| :--- | :--- | :--- | :--- |
| **`P2-1`** | Receipt model subtotal rounding (`$0.000001`) & 3-row spark canary figure. | Recomputed exact `Fraction` model subtotals (`wonder` `$10.255952` `640997/62500`, `spark` `$20.001956` `3200313/160000`, `ember` `$25.644493` `2003476/78125`; sum `$55.902401` `1118048021/20000000`) and exact 3-row spark canary range (`$0.083301`–`$0.083372`) directly from exact rationals in `META_WAVE2_PHASE2_PREP_RECEIPT.md`. | Exact `Fraction` recompute vs `staged_phase2/dryrun_manifest.json`. |
| **`P2-2`** | Phase-2 template dropped anti-triviality example; static vacuity only blocked `: True` / `False -> ...`. | Restored/strengthened anti-triviality guidance in `_generate_track_b_phase2_requests` (`distinct from trivial a = a, a + 0 = a, or a + b = b + a`), added `_is_trivial_identity_prop` (`L4291-4356`) + `reject_trivial_identities=is_phase2` (`ERR_LEAN_TRIVIAL_IDENTITY`, Phase-1 default unchanged), and re-staged `staged_phase2/` (`$0.00`). | `t39`: `8` trivial identities rejected under `reject_trivial_identities=True`, non-trivial theorems & Phase-1 compat pass. |
| **`P2-3`** | Phase-1/2 prompt-hash dedup compared literal strings containing unique `record_id`/`seed #`/`variant #`. | Added `compute_request_prompt_skeleton_sha256` (`L2943-2965`) stripping `record_id`, `seed #`, `variant #`, `(k,m)`, and `` `w2[p2]_*` `` theorem prefixes; enforced `ERR_PHASE1_PHASE2_SKELETON_OVERLAP` in `assert_zero_phase1_phase2_prompt_overlap`; emitted `phase1_phase2_literal_prompt_overlap_count` (`0`), `phase1_phase2_skeleton_overlap_count` (`0`), `phase1_unique_skeleton_hashes` (`3,234`), and `phase2_unique_skeleton_hashes` (`520`). | `t39`: `520` unique Phase-2 skeletons (`< 8,800`), re-seeded/renamed Phase-1 prompt clone triggers `ERR_PHASE1_PHASE2_SKELETON_OVERLAP`. |
| **`P2-4`** | `--output-dir` nested inside `--phase1-dir` (`staged/p2`) not blocked. | Added bidirectional `is_relative_to` helper `_require_phase2_output_dir_disjoint` (`L3296-3310`) wired into `main()`, `run_chat_dry_run`, `execute_live_chat`, and `execute_live_batches`. | `t39`: both `<p1>/nested_p2` and `<p1>.parent` rejected with `ERR_PHASE2_OUTPUT_DIR_COLLISION`. |
| **`P2-5`** | Single-row post-reconcile overshoot if live `usage` exceeds worst-case. | Recorded `actual_exceeded_worst_case` in chat ledger rows (`L9386`) and added immediate fail-closed `ERR_CHAT_WORST_CASE_EXCEEDED` halt (`L9430-9445`) whenever `eff_cost > row.worst_case_usd`, plus explicit 1-window overshoot documentation in receipt. | `t39`: live row exceeding worst-case reserve (still `< $58` cap) halts immediately after `1` row with `ERR_CHAT_WORST_CASE_EXCEEDED`. |
| **`P2-6`** | Full 8,800-row Phase-2 run lacked a minimum acceptance-rate floor. | Added `evaluate_phase2_acceptance_floor` (`L6305-6331`, `>= 25%` = `1/4` unique accepted floor -> `ERR_PHASE2_ACCEPTANCE_FLOOR`) enforced on full Phase-2 shards in both `execute_live_chat` (`L9929-9932`, `L10019-10035`) and `execute_live_batches` (`L7427-7433`, `L7493-7512`). | `t39`: full Phase-2 shard with `1/5` (`20% < 25%`) acceptance fails closed (`ERR_PHASE2_ACCEPTANCE_FLOOR`, `verified_outputs` removed). |
| **`P2-7`** | System prompt `"zero-axiom verification"` vs `ALLOWED_LEAN_AXIOMS = {propext, Classical.choice, Quot.sound}`. | Aligned `TRACK_B_PHASE2_LEAN_SYSTEM_PROMPT` (`L2711-2715`) with `ALLOWED_LEAN_AXIOMS` and user prompt (`no custom axioms; at most standard propext/Classical.choice/Quot.sound, targeting [] where constructive`) and re-staged `staged_phase2/`. | `t39` assertion + `staged_phase2/SHA256SUMS` `17/17 OK`. |
| **`P2-8`** | Conservative prompt estimator uncalibrated statically vs exact BPE. | Empirically calibrated across all `13/13` live Phase-1 shards in `staged/state.json` (`6,623,853` est vs `3,169,946` actual BPE = `2.0896x`; Track B Lean `1.9729x`–`1.9775x`, min `1.9729x`, max `2.3609x`, `0/13` underestimates), documented in `estimate_prompt_tokens_conservative` (`L1839-1848`) & receipt + backed by `P2-5` runtime guard. | Direct Phase-1 `staged/state.json` calibration + `P2-5` runtime guard. |
| **`P2-9`** | Early-exit `--max-rows` skipped `evaluate_canary_quality_gate` on incomplete shards and lacked `$1.00` canary cap. | Enabled `evaluate_canary_quality_gate` on incomplete `--max-rows` shards (`L9600`), added `select_phase2_max_rows_default_budget` (`L3273-3293`), and enforced `canary_mode=(canary_rows_per_model is not None or max_rows is not None)` (`$1.00` ceiling `ERR_PHASE2_CANARY_BUDGET_CEILING`) in `main()`, `run_chat_dry_run`, and `execute_live_chat`. | `t39`: `--phase2 --max-rows 5 --max-budget-usd 1.01` blocked (`ERR_PHASE2_CANARY_BUDGET_CEILING`); ember `--max-rows 5` defaults to `$0.10`; incomplete `--max-rows` HTTP 400 emits `canary_quality_gate` (`passed=False`, `http_fatal_error_count=1`). |

---

## 3. Verification Matrix (`5/5` Bit-Exact Live-`leanchecker --fresh`, `$0.00` Live Spend)

| Run | Command | RC | Tests | Stderr | Duration | Stdout SHA-256 |
| :--- | :--- | ---: | :---: | ---: | ---: | :--- |
| `run1_IB` | `PYTHONDONTWRITEBYTECODE=1 python3 -I -B test_meta_wave2.py` | `0` | `39/39` | `0 B` | `483.7s` | `eb0d7ef3b1eeeb675037315b2f1d5ace68be3e867503f7c46f1a8af795391668` |
| `run2_IB` | `PYTHONDONTWRITEBYTECODE=1 python3 -I -B test_meta_wave2.py` | `0` | `39/39` | `0 B` | `540.2s` | `eb0d7ef3b1eeeb675037315b2f1d5ace68be3e867503f7c46f1a8af795391668` |
| `run3_IB` | `PYTHONDONTWRITEBYTECODE=1 python3 -I -B test_meta_wave2.py` | `0` | `39/39` | `0 B` | `521.6s` | `eb0d7ef3b1eeeb675037315b2f1d5ace68be3e867503f7c46f1a8af795391668` |
| `run4_IOB` | `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B test_meta_wave2.py` | `0` | `39/39` | `0 B` | `484.3s` | `eb0d7ef3b1eeeb675037315b2f1d5ace68be3e867503f7c46f1a8af795391668` |
| `run5_IBW` | `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error test_meta_wave2.py` | `0` | `39/39` | `0 B` | `548.8s` | `eb0d7ef3b1eeeb675037315b2f1d5ace68be3e867503f7c46f1a8af795391668` |

- **Live `leanchecker --fresh` Confirmed:** `t10`, `t16`, `t18`, `t31`, `t35`, and `t36` all executed live Lean `4.36.0` + `leanchecker --fresh` (`RC=0`, `live_spend_usd="0.000000"`).
- **3-Mode `--skip-leanchecker` Parity (`-I -B` / `-I -O -B` / `-I -B -W error`):** `3/3` bit-exact (`0 B` stderr, `a58ffb5524777534cafa5403bcdfca8157bd66a17a6b9afec6317b1f1044a312`).
- **3-Mode `--phase2 --mode chat --dry-run` Parity:** `3/3` bit-exact (`0 B` stderr, `950c006510c25ccab273f8d97fdea037c5e41ce4089f5eebc0a336ad7bf99dc2`).
- **Staged Checksums & Phase-1 Integrity:**
  - `staged_phase2/SHA256SUMS`: **`17/17 OK`** (`sha256:d67b7678f18c74849d90f54ec6ca5f88b71354bd872ce8682bde1053f928fdf5`; worst-case **`$55.902401 <= $56.00 <= $58.00 <= $62.852681`**)
  - Phase-1 `staged/SHA256SUMS`: **`14/14 OK`** (`sha256:b82924769f35f61ee77f99be2b1c51c058eb354d4dda4fd678e8cca3283cf8a8`, untouched)
  - Phase-1 `staged/state.json`: `mode 0600` (`sha256:df27436d13242d57d4191374e62848f8f25f16579a4045fbd1bfb1d7da0c89e2`, untouched)
- **Hygiene & Safety Scan (`aletheia audit-check --safety-scan --include-host-hygiene`):** **`PASS`** (`0` findings, `0` leaks, `0` bare `assert`s, `0` CRLF, `PYCACHE=0`) across `run_meta_wave2.py`, `test_meta_wave2.py`, `staged_phase2/SHA256SUMS`, all `4` Phase-2 manifests, all `16` `staged_phase2/inputs/*.jsonl` (`--safety-max-file-bytes 33554432`), `META_WAVE2_PHASE2_PREP_RECEIPT.md`, and this receipt.

---

## 4. Updated Artifact SHA-256 Summary

| Artifact | Lines | Bytes | Full 64-Char SHA-256 |
| :--- | ---: | ---: | :--- |
| `$HOME/Projects/expedition/scratch/meta_wave2_synth/run_meta_wave2.py` | `10,926` | `466,824` | `db62bd43bbd8f8380a0db03d860a6d4d1001678ac62374aebb08e9cdb282468c` |
| `$HOME/Projects/expedition/scratch/meta_wave2_synth/test_meta_wave2.py` | `9,074` | `420,393` | `2a3a97861545e9a788a402a5328611a094fb562171b1b4387784d01a0dcace8c` |
| `$HOME/Projects/expedition/scratch/meta_wave2_synth/staged_phase2/SHA256SUMS` | `17` | `1,849` | `d67b7678f18c74849d90f54ec6ca5f88b71354bd872ce8682bde1053f928fdf5` |
| `$HOME/Projects/expedition/scratch/meta_wave2_synth/staged_phase2/dryrun_manifest.json` | `1` | `12,548` | `f6a338a22ec8a246e6abe6bcc9c2e91fc2e3fc271c9011f60528cb4c04eaa8a6` |
| `$HOME/Projects/expedition/scratch/meta_wave2_synth/staged_phase2/chat_dryrun_manifest.json` | `1` | `11,809` | `6eae3982918375dc86f920d43ea2a0f4d540d6851c4743d31fabc9fd29cab8e6` |
| `$HOME/Projects/expedition/scratch/meta_wave2_synth/staged_phase2/chat_dryrun_manifest_canary_rpm_5.json` | `1` | `3,929` | `693961ec234d6bd7dd3b37fee0fd4f9737a405d8b01f4743bc25e38e753c84ec` |
| `$HOME/Projects/expedition/scratch/meta_wave2_synth/staged_phase2/chat_dryrun_manifest_subset_be1c58de31e1_canary_rpm_5.json` | `1` | `2,774` | `f5348c525cbecb7302ba24cfd5309d9cab581681f040063988b060498d9306e6` |
| `$HOME/Projects/expedition/scratch/META_WAVE2_PHASE2_PREP_RECEIPT.md` | `183` | `30,925` | `8e355405d48a87dfda8504a0b2c78130bb31feb7d26093df899da811fdff1543` |

**Next Gate:** Ready for blinded pre-spend R2 council verification (`$0.00` spend; live HTTP remains HELD until R2 `CLEAR_FOR_LIVE_SPEND`).
