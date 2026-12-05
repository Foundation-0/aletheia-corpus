# Meta Wave-2 R7 Token-Cap & Canary Quality Gate Receipt (`$0`, `0` `--live` Calls)

- **Date (UTC):** `2026-12-05T17:01Z`
- **Worker / Assignment:** `metaw2-r7-fix` (`#6765`, `$HOME/Projects/expedition/scratch/BRIEF_metaw2_r7_token_cap_fix.md`)
- **Triggering Live Evidence:** `#6764` (`$HOME/Projects/expedition/scratch/LIVE_META_WAVE2_CHAT_PHASE1_RECEIPT.md`) — 5-row live canary on `track_b_ember_stem_p1` (`$0.005215` spent, `5/5` HTTP `200`, `0` retries) hit `4/5` (`80%`) `finish_reason="length"` at `max_completion_tokens=2048` (`1,008–2,046` `reasoning_tokens` consumed at `reasoning_effort="low"`), leaving only `1/5` valid JSON (`ERR_EMPTY_CONTENT: 1`, `ERR_JSON_PARSE: 3`).
- **Spend This Task:** **`$0.000000`** (`0` `--live` calls; remaining Meta credit balance unchanged at `~$93.364785`, expiring `2026-12-09 15:00 PST` / `2026-12-09T23:00:00Z`).
- **Outcome:** **R7 FIX VERIFIED (`30/30` PASS `3x -I -B` bit-exact with live `leanchecker --fresh`, `3x -I -B --mode chat --dry-run` bit-exact, `SHA256SUMS` `14/14 OK`, `state.json` `0600` intact, `audit-check --safety-scan PASS`, `PYCACHE=0`).**

---

## 1. Before / After `BatchSpec` Token Caps & Phase-1 Budget (`5,604` Rows, `13` Shards)

All `13` shards use strictly verified Meta API `reasoning_effort` enums (`"low"` or `"medium"`; zero unverified values). Standard Track A JSON shards (`low`) raised to `4096`; Track B STEM shards (`low`, canary shard family) raised to `5120` (`2.5x` max observed `2,046` canary reasoning tokens); all four formal Lean shards (`track_b_wonder_lean_hard`, `track_b_spark_lean_corpus`, `track_b_ember_lean_p1..p2`) and flagship `track_a_wonder_flagship` (`medium`) raised to `6144` (`3.0x` max observed canary reasoning tokens). System/user prompts were tightened minimally to keep JSON fields and derivations concise and direct without altering dataset semantics.

| Shard (`batch_key`) | Track | Model | Rows | Old Effort | New Effort | Old `max_comp_tok` | New `max_comp_tok` | Old WC USD | New WC USD |
| :--- | :--- | :--- | ---: | :--- | :--- | ---: | ---: | ---: | ---: |
| `track_a_wonder_flagship` | `track_a` | `muse-wonder-1.0` | `72` | `medium` | `medium` | `2560` | **`6144`** | `$4.045428` | `$9.213876` |
| `track_a_spark_boundary_p1` | `track_a` | `muse-spark-1.3` | `360` | `medium` | **`low`** | `2048` | **`4096`** | `$3.695325` | `$6.840465` |
| `track_a_spark_boundary_p2` | `track_a` | `muse-spark-1.3` | `360` | `medium` | **`low`** | `2048` | **`4096`** | `$3.695465` | `$6.840605` |
| `track_a_ember_calib_p1` | `track_a` | `muse-ember-1.0` | `600` | `low` | `low` | `1536` | **`4096`** | `$0.535660` | `$1.305220` |
| `track_a_ember_calib_p2` | `track_a` | `muse-ember-1.0` | `600` | `low` | `low` | `1536` | **`4096`** | `$0.535654` | `$1.305214` |
| `track_a_ember_calib_p3` | `track_a` | `muse-ember-1.0` | `600` | `low` | `low` | `1536` | **`4096`** | `$0.535647` | `$1.305207` |
| `track_a_ember_calib_p4` | `track_a` | `muse-ember-1.0` | `600` | `low` | `low` | `1536` | **`4096`** | `$0.535663` | `$1.305223` |
| `track_b_wonder_lean_hard` | `track_b` | `muse-wonder-1.0` | `72` | `medium` | `medium` | `3072` | **`6144`** | `$4.742136` | `$9.176304` |
| `track_b_spark_lean_corpus` | `track_b` | `muse-spark-1.3` | `540` | `medium` | `medium` | `2560` | **`6144`** | `$6.624508` | `$14.874323` |
| `track_b_ember_lean_p1` | `track_b` | `muse-ember-1.0` | `450` | `low` | `low` | `2048` | **`6144`** | `$0.510648` | `$1.433887` |
| `track_b_ember_lean_p2` | `track_b` | `muse-ember-1.0` | `450` | `low` | `low` | `2048` | **`6144`** | `$0.510673` | `$1.433914` |
| `track_b_ember_stem_p1` | `track_b` | `muse-ember-1.0` | `450` | `low` | `low` | `2048` | **`5120`** | `$0.501441` | `$1.193315` |
| `track_b_ember_stem_p2` | `track_b` | `muse-ember-1.0` | `450` | `low` | `low` | `2048` | **`5120`** | `$0.501458` | `$1.193328` |
| **Totals (`13` shards)** | **All** | **3 ZDR models** | **`5,604`** | `5` med / `8` low | `3` med / `10` low | `1536–3072` | **`4096–6144`** | **`$26.969704`** | **`$57.420879`** |

### Exact Budget & Expected Spend Accounting (`fractions.Fraction`)

- **Default Phase-1 Budget Caps (`run_meta_wave2.py`):** `DEFAULT_MAX_BUDGET_USD = MAX_PHASE1_BUDGET_USD = $60.00`, `DEFAULT_TRACK_A_CAP_USD = $30.00`, `DEFAULT_TRACK_B_CAP_USD = $30.00`.
- **Track A Worst-Case (`7` shards, `3,204` rows):** `$28.115810` (`<= $30.00`).
- **Track B Worst-Case (`6` shards, `2,400` rows):** `$29.305070` (`+ $0.005215` archived R6 canary = `$29.310285 <= $30.00`).
- **Grand Total New Worst-Case (`5,604` rows):** **`$57.420879`** (`574208791/10000000` USD).
- **Cumulative Worst-Case (incl. `$0.005215` prior R6 canary):** **`$57.426094`** (`<= $60.00`, `$2.573906` cap headroom; leaves `>=$35.94` of the `$93.37` initial / `$93.364785` current credit for Phase-2 even at 100% worst-case token ceiling).
- **R7 5-Row Canary Worst-Case (`track_b_ember_stem_p1`, `5120` tok):** `$0.013259` (`33147/2500000` USD); with `$0.005215` prior R6 spend = `$0.018474 <= $0.05` canary cap.
- **Expected Actual Phase-1 Spend:** **`$23.43 – $34.29`** (modeled at `35%–55%` completion utilization for `low` shards, `45%–65%` for `medium` shards, and `~40%` actual-to-conservative prompt ratio observed in canary, leaving `~$59 – $70` for Phase-2).

---

## 2. Fail-Closed Canary Quality Gate (`ERR_CANARY_QUALITY_GATE`)

- **`verify_and_deduplicate_jsonl()` Telemetry:** Explicitly tracks and emits `valid_json_count`, `finish_reason_length_count` (inspecting `finish_reason == "length"` and `stop_reason in ("length", "max_tokens")`), `empty_content_count`, `truncation_rate` (exact rational string `num/den`), and `valid_json_rate`.
- **`evaluate_canary_quality_gate()` Gate Rule (Exact Integer Cross-Multiplication, Zero Floats):**
  - Fails closed on missing/out-of-range telemetry (`ERR_CANARY_METRICS_MISSING` / `ERR_CANARY_METRICS_RANGE`).
  - Fails closed (`ERR_CANARY_QUALITY_GATE`, `overall_pass=False`, `verification_status="failed"`, non-zero CLI exit `RC=1`, removes disjoint `_canary_N_verified.jsonl`) if:
    - `valid_json_count * 5 < total_rows * 4` (`<80%` valid JSON), **OR**
    - `finish_reason_length_count * 5 > total_rows` (`>20%` length-truncated).
  - Enforced across both partial canaries (`is_partial_slice or not full_shard_complete`) and full-shard `--max-rows` runs (never bypassed by `--max-rows` reuse).
  - Preserves all R5/R6 safety invariants (`P0-1`, `P1-1..3`, `P2-2..4`, read-only canary over already-verified shards, `state.json` `0600`, zero secret logging).
- **Replay Against Real R6 Aborted Canary (`archive_r6_canary/results_chat/track_b_ember_stem_p1.jsonl`):** Emits `valid_json_count=1`, `finish_reason_length_count=4`, `empty_content_count=1`, `truncation_rate="4/5"`, `passed=False`, `reason_code="ERR_CANARY_QUALITY_GATE"`.

---

## 3. Forensic Archival of R6 Canary State & `SHA256SUMS` Resync

- To avoid `ERR_CHAT_INPUT_DRIFT` against regenerated R7 `inputs/track_b_ember_stem_p1.jsonl` while permanently preserving exact `$0.005215` (`52151/10000000` USD) Track B spend accounting:
  - R6 canary files (`state_r6_pre_resync.json` and `results_chat/track_b_ember_stem_p1*`) were archived untouched (`0600`) under `$HOME/Projects/expedition/scratch/meta_wave2_synth/staged/archive_r6_canary/` (`0700`).
  - `staged/state.json` (`0600`) re-keys the R6 entry to `track_b_ember_stem_p1__r6_aborted_canary` (`status="r6_aborted_canary"`, `actual_usage_usd_q="52151/10000000"`), which is automatically summed as `already_committed_track_b_usd = "0.005215"` by `--dry-run`, `--mode chat --dry-run`, and `--live`.
- Regenerated all 13 `staged/inputs/*.jsonl` (`< 2 MiB` each; max `1,727,570 B`), `staged/dryrun_manifest.json`, and `staged/SHA256SUMS` (`14/14 OK`).

---

## 4. Verification Matrix & Full SHA-256 Artifact Table (`$0`, `0` `--live`)

| Gate | Command / Scope | Result & Digest |
| :--- | :--- | :--- |
| **`3x -I -B` Full Test Suite (Live `leanchecker --fresh`)** | `python3 -I -B test_meta_wave2.py` (`30/30` incl. `t30`) | **BIT-EXACT 3/3**, `0` stderr, `sha256:1fe6fe6dfbb1a4933cddfed296959306d838656b7a399ddd7bfa4e7de9bfd64e` |
| **`-I -O -B` & `-I -B -W error` Suite** | `test_meta_wave2.py --skip-leanchecker` (`30/30`) | **BIT-EXACT MATCH**, `0` stderr, `sha256:27f923dff063a7bc90a8c92f0947162df9d4fec7c0b96ef33fdfeaa8a71210c6` |
| **`3x -I -B` Chat Dry-Run (`5,604` rows)** | `run_meta_wave2.py --mode chat --dry-run` | **BIT-EXACT 3/3**, `0` stderr, `sha256:5f7d63c58304c7146e15e513f92cdb737c1ceaa4f620e80a45ae2141574c807e` (`$57.420879` new / `$57.426094` cum `<= $60.00`) |
| **Checksums & Hygiene** | `(cd staged && sha256sum -c SHA256SUMS)` + `PYCACHE` + AST | **`14/14 OK`**, `state.json` `0600`, `PYCACHE=0`, `0` bare `assert`s |
| **Single-Path `audit-check --safety-scan`** | `run_meta_wave2.py`, `test_meta_wave2.py`, `staged/state.json`, receipt | **`PASS` (`0` leaks, `0` CRLF, `0` safety/path findings)** |

| Artifact (`$HOME/Projects/expedition/scratch/...`) | Mode | Lines | SHA-256 Digest |
| :--- | :--- | ---: | :--- |
| `meta_wave2_synth/run_meta_wave2.py` | `0644` | `8,826` | `f32342687d691f2d688673df7ad6cc6b348f15e94cbea829c240910f6ae03fc8` |
| `meta_wave2_synth/test_meta_wave2.py` | `0644` | `6,234` | `1cc66cc5839a0f44e292e15653a70311f7be35f189a7f4974a9356466dcad2fb` |
| `meta_wave2_synth/staged/SHA256SUMS` | `0644` | `14` | `b82924769f35f61ee77f99be2b1c51c058eb354d4dda4fd678e8cca3283cf8a8` |
| `meta_wave2_synth/staged/dryrun_manifest.json` | `0644` | `1` | `533d0125c705cbb072ec47061995fe46759df3bf9b53b76d14c694c4d6bec767` |
| `meta_wave2_synth/staged/chat_dryrun_manifest.json` | `0644` | `1` | `5f7d63c58304c7146e15e513f92cdb737c1ceaa4f620e80a45ae2141574c807e` |
| `meta_wave2_synth/staged/state.json` | `0600` | `59` | `d3690f52b99b7a7e2f750d77fb94c85df478f594381cbfc589c88b283af9e81c` |
