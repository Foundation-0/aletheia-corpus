# Meta API Wave-2 High-ROI Batch Synthesis — Build & `$0.00` Dry-Run Receipt

- **Date (UTC):** `2026-12-05T12:17:00Z`
- **Worker / Assignment:** `meta-wave2-synth` (`#6612`, `$HOME/Projects/expedition/scratch/BRIEF_meta_wave2_synth.md`)
- **Build & Dry-Run Verdict:** **`READY_FOR_TIER_P1_AUDIT`** (`$0.000000` live spend; `0` paid API calls; `0` batches submitted)
- **Target Credit Pool:** **`~$93.37`** expiring **`2026-12-09 15:00 PST`** (`2026-12-09T23:00:00Z`)
- **Phase-1 Hard Budget Cap:** **`$28.000000`** (`$14.00` Track A + `$14.00` Track B; configurable `--max-budget-usd`)
- **Worst-Case Cap Proof (`1.0x` Conservative Standard):** **`$26.916459`** (`53832917/2000000` exact USD) **`<= $28.000000`** (**`+$1.083542`** headroom; `28.83%` of remaining `$93.37` balance)
- **Repo Isolation:** Scratch-only under `$HOME/Projects/expedition/scratch/meta_wave2_synth/`; `wc-opti`, `wc-spec`, and `wc-showcase` verified `0` dirty files.
- **Policy Compliance:** `H4` zero-forbidden-provider `PASS`; ZDR non-contributor models only (`*-contributor` hard-blocked); `0` secret bytes printed/logged; `CUDA_VISIBLE_DEVICES=""` (`0 MiB` local GPU).

---

## 1. Audited Meta API Ground Truth (`https://api.meta.ai/v1`)

Grounded from `$HOME/Projects/expedition/scratch/META_CAPABILITY_PROBE.md`, `CROSS_REPO_WEAVER_COST_ANALYSIS.md`, `studies/meta_sam31_firewall_scale/API_SPEND_RECEIPT.json`, `LIVE_META_COENTRY_RECEIPT.md`, and a strictly **`$0.00` read-only `GET` probe** (`run_meta_wave2.py --probe-readonly`, `2026-12-05T12:10:25Z`):

1. **Live Endpoints Confirmed (`HTTP 200 OK` on `GET`):**
   - `/v1/status`: `is_alive: true`, `service_status: "operational"` (`date: Sat, 05 Dec 2026 12:10:24 GMT`)
   - `/v1/models`: **`10` live models** (`x-request-id: 0047252f-ee10-442d-807f-584ddc17edf5`), confirming `muse-wonder-1.0`, `muse-spark-1.3`, `muse-ember-1.0`, `sam-3.1`, `muse-image-1.0`, `muse-voice-transcribe-1.0` are live (`muse-spark-{1.2,1.3}-contributor` explicitly blocked by runner).
   - `/v1/batches`: **`0` active/pending batch jobs** (`x-request-id: 09eaaa2e-06ba-473e-b5c2-16d63d546f62`).
   - `/v1/files`: `1` pre-existing account file untouched (`x-request-id: df1e0bbe-2167-430c-9c04-d56731def182`).
   - `/v1/chat/completions`: active `POST` surface (`GET 405 allow='POST'`); `/v1/fine_tuning/jobs` remains `404` (absent).
2. **Verified Pricing & Batch Discount Reality (`dev.meta.ai/docs/pricing-rate-limits`):**
   - Meta documents **`0%` batch discount** (`1.0x` Standard rate). The runner enforces **`1.0x` Standard pricing fail-closed** in exact `fractions.Fraction` math (an informational `[unverified 0.5x]` bracket is reported separately and NEVER used to relax caps).
   - **`muse-wonder-1.0` (ZDR):** `$4.00 / 1M` input, `$20.00 / 1M` output (`1M` ctx / `128K` max out; `3,000 RPM` / `4M TPM`).
   - **`muse-spark-1.3` (ZDR):** `$1.25 / 1M` input, `$4.25 / 1M` output (`1M` ctx / `128K` max out; `3,000 RPM` / `4M TPM`).
   - **`muse-ember-1.0` (ZDR, dual-tier):** `<= 200K` total input: `$0.10 / 1M` in, `$0.50 / 1M` out; `> 200K` total input: `$0.30 / 1M` in, `$1.50 / 1M` out across entire request (`1M` ctx / `512K` max out; `3,000 RPM` / `4M TPM`).
   - **Reasoning Effort & Token Headroom:** Meta Chat Completions rejects `reasoning_effort="none"` (`HTTP 400`); Wave-2.1 (`API_SPEND_RECEIPT.json`) also showed reasoning tokens can starve small output caps (`309/933` empty outputs on `muse-spark-1.3`). All Wave-2 batches enforce `reasoning_effort` in `{"low", "medium"}` and generous `max_completion_tokens` (`1536–3072`).
3. **Credential Hygiene Note (`$HOME/Documents/aletheia/setup/chabi/meta.txt`, `mode=0600`):**
   - Verified symlink-free regular file with `0600` mode. Live `$0.00` `GET` probing caught that `chabi/meta.txt` holds a current non-pipe `api.meta.ai` token (not the retired `api.llama.com` `LLM|` prefix). `load_meta_api_key()` validates `0600` mode, `O_NOFOLLOW`, `utf-8-sig` BOM/whitespace strip, printable ASCII `[16..512]`, foreign-provider prefix rejection, optional `--require-llm-prefix`, and redacts both exact in-memory secret and `LLM|`/`Bearer` patterns from all errors.

---

## 2. Exact Worst-Case Pricing Math & Batch Manifest (`13` Shards, `5,604` Requests)

Conservative prompt token upper bound per request:
$$\widehat{T}_{\mathrm{in}} = \max\!\left(\left\lceil \frac{2 \cdot B_{\mathrm{utf8}}}{5} \right\rceil,\; 2 \cdot W_{\mathrm{ws}}\right) + 192$$
(exact integer arithmetic at `~2.5 B/tok` + `192` framing tokens over serialized `messages + response_format`), combined with exact `max_completion_tokens` at `1.0x` Standard rates in `fractions.Fraction`. Every JSONL shard is kept `< 1.7 MiB` so `aletheia audit-check --safety-scan` inspects `100%` of files with `0` skips.

| Batch Shard Key | Track | Model (ZDR) | Effort | Reqs | Max Prompt Tok | Max Out Tok | JSONL Bytes | Worst-Case `1.0x` USD | Exact `Q` (USD) | `[Unverified 0.5x]` |
| :--- | :--- | :--- | :---: | ---: | ---: | ---: | ---: | ---: | :--- | ---: |
| `track_a_wonder_flagship` | A | `muse-wonder-1.0` | `medium` | `72` | `1,214` | `2,560` | `196,098` | `$4.034712` | `504339/125000` | `$2.017356` |
| `track_a_spark_boundary_p1` | A | `muse-spark-1.3` | `medium` | `360` | `1,216` | `2,048` | `982,578` | `$3.678550` | `73571/20000` | `$1.839275` |
| `track_a_spark_boundary_p2` | A | `muse-spark-1.3` | `medium` | `360` | `1,217` | `2,048` | `983,010` | `$3.678763` | `294301/80000` | `$1.839381` |
| `track_a_ember_calib_p1` | A | `muse-ember-1.0` | `low` | `600` | `1,216` | `1,536` | `1,632,434` | `$0.533417` | `2667087/5000000` | `$0.266709` |
| `track_a_ember_calib_p2` | A | `muse-ember-1.0` | `low` | `600` | `1,215` | `1,536` | `1,632,410` | `$0.533417` | `2667083/5000000` | `$0.266708` |
| `track_a_ember_calib_p3` | A | `muse-ember-1.0` | `low` | `600` | `1,216` | `1,536` | `1,632,710` | `$0.533429` | `1066857/2000000` | `$0.266714` |
| `track_a_ember_calib_p4` | A | `muse-ember-1.0` | `low` | `600` | `1,216` | `1,536` | `1,632,602` | `$0.533424` | `33339/62500` | `$0.266712` |
| **Track A Subtotal (`7` shards)** | **A** | `Wonder+Spark+Ember` | — | **`3,192`** | `<=1,217` | — | `8,691,842` | **`$13.525711`** | `<= $14.000000` | `$6.762855` |
| `track_b_wonder_lean_hard` | B | `muse-wonder-1.0` | `medium` | `72` | `1,115` | `3,072` | `177,504` | `$4.742136` | `592767/125000` | `$2.371068` |
| `track_b_spark_lean_corpus` | B | `muse-spark-1.3` | `medium` | `540` | `1,119` | `2,560` | `1,336,980` | `$6.624425` | `264977/40000` | `$3.312213` |
| `track_b_ember_lean_p1` | B | `muse-ember-1.0` | `low` | `450` | `1,117` | `2,048` | `1,108,238` | `$0.510639` | `5106389/10000000` | `$0.255319` |
| `track_b_ember_lean_p2` | B | `muse-ember-1.0` | `low` | `450` | `1,117` | `2,048` | `1,108,522` | `$0.510650` | `79789/156250` | `$0.255325` |
| `track_b_ember_stem_p1` | B | `muse-ember-1.0` | `low` | `450` | `905` | `2,048` | `878,415` | `$0.501441` | `1002881/2000000` | `$0.250720` |
| `track_b_ember_stem_p2` | B | `muse-ember-1.0` | `low` | `450` | `906` | `2,048` | `878,775` | `$0.501458` | `200583/400000` | `$0.250729` |
| **Track B Subtotal (`6` shards)** | **B** | `Wonder+Spark+Ember` | — | **`2,412`** | `<=1,119` | — | `5,488,434` | **`$13.390748`** | `<= $14.000000` | `$6.695374` |
| **GRAND TOTAL (`13` shards)** | **A+B** | **ZDR Only** | — | **`5,604`** | `6,353,148` sum | `10,635,264` sum | `14,180,276` | **`$26.916459`** | **`53832917/2000000`** | `$13.458229` |

- **Scientific Workload Scope:**
  - **Track A (`3,192` rows):** Strictly defensive HALO `OrthTriad` + `P455` Price-equation trait-hitchhiking (`D_t = S_t^o - S_t^a`, opposing transmission) + `P456` 6-template invariance safety-boundary & benign-utility calibration pairs (`chosen` vs `rejected`, ZERO harmful instructions) for `Gemma-4-31B-it` Flagship #1 and `Muse-Glimmer-30B` Co-Entry #2.
  - **Track B (`2,412` rows = `1,512` Pure-`Init` Lean `4.36.0` + `900` Hard Exact-STEM Calibration):** Zero-Mathlib Lean `4.36.0` theorem/proof synthesis filtered by our clean-room **`leanchecker --fresh` Victory Auditor (`P443` DuoDiscover)** + exact rational/integer STEM calibration traces for `SiliGoedel-V3` & Track-2B `.slqw v5` recovery, publishable under `ahrazzle/*`.

---

## 3. Verification & R5 Control Results (`$0.00` Spend)

| Verification Gate | Command / Scope | Exact Outcome | Determinism / Digest |
| :--- | :--- | :--- | :--- |
| **`run_meta_wave2.py --dry-run` (`3x -I`)** | `python3 {-I -B, -I -O -B, -I -B -W error} run_meta_wave2.py --dry-run` | **`PASS`** (`RC=0`, `network_calls=0`, `$0.00`, `13` shards staged) | Bit-exact stdout SHA-256: `9db47c35f3f93e977671ba7156747f7337eaa39cbc6a040ee07453e49008b8e2` |
| **`test_meta_wave2.py` (`3x -I` + Live `leanchecker --fresh`)** | `python3 {-I -B, -I -O -B, -I -B -W error} test_meta_wave2.py` | **`PASS` (`11/11` groups)**; over-budget `0` HTTP (`4/4`); dual-gate CLI (`4/4`); contributor/reasoning guards (`4/4`); dual-tier `ember` pricing; idempotent `state.json` resume (`0` double-submit + SHA-drift `0` HTTP); key/redaction hygiene (`8/8`); non-Meta URLs (`11/11`) + redirect blocker; Track A dedup/hygiene; Track B hardened C1/C2 lexer (`9/9` negatives) + fail-closed `#print axioms` (`3/3`) + live `lean` type-error reject + live **`leanchecker --fresh` `RC=0`**; strict JSON (`6/6`) | Bit-exact stdout SHA-256: `525a0ee6667ac84fdfa188afd6fd66c48f79f56b14d33199d89756f5ac77bb5b` |
| **`aletheia audit-check --safety-scan --include-host-hygiene`** | `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/scratch/meta_wave2_synth --safety-scan --include-host-hygiene` | **`PASS`** (`17/17` files scanned, `0` skipped, `0` findings, `0` leaks, `0` bare asserts, `0` pycache, `0` CRLF, `0` host paths) | `passed: True` |
| **Live `$0.00` Read-Only Probe** | `CUDA_VISIBLE_DEVICES="" python3 -I -B run_meta_wave2.py --probe-readonly` | **`PASS`** (`spend_usd: 0.000000`, `10` live models, `0` active batches, `service_status: operational`) | `2026-12-05T12:10:25Z` |

---

## 4. Artifact File SHA-256 Manifest

| File Path | SHA-256 |
| :--- | :--- |
| `$HOME/Projects/expedition/scratch/meta_wave2_synth/run_meta_wave2.py` | `e5ab715faa28386a966ef78a6a17b2ba00498b4f71c1060773480059d84bff56` |
| `$HOME/Projects/expedition/scratch/meta_wave2_synth/test_meta_wave2.py` | `fdd29e9e35ab49ebb6db445f6be3d3df95d67c4cf74ca970a8850a25a0b3f686` |
| `$HOME/Projects/expedition/scratch/meta_wave2_synth/staged/dryrun_manifest.json` | `9db47c35f3f93e977671ba7156747f7337eaa39cbc6a040ee07453e49008b8e2` |
| `$HOME/Projects/expedition/scratch/meta_wave2_synth/staged/SHA256SUMS` | `b299bbc3711cebadd23cdcf9a2779d6f7e6a877b685b54b6677d8ae23f713a79` |
| `staged/inputs/track_a_wonder_flagship.jsonl` | `b2d15796ca407a30d42fcb2ebf6cda9f99067895c1dda3bd7803c1a216c3669d` |
| `staged/inputs/track_a_spark_boundary_p1.jsonl` | `fe76b38e67b62cb65e5a62e9419e91d342b2534cbf2f21c2b5825f4412b2d089` |
| `staged/inputs/track_a_spark_boundary_p2.jsonl` | `4dbc61b8866ca7827dd04703afa48ee65973d4bde0d693adb27c8b2ba1843468` |
| `staged/inputs/track_a_ember_calib_p1.jsonl` | `30732ddd08aa48dd55bf4428fa62956acdbd85ef3193d00881124f0af11815fe` |
| `staged/inputs/track_a_ember_calib_p2.jsonl` | `76c1887b57e74bf9b0ce13e2334c9ff7024705a5c72d5e81ce691e82213c52be` |
| `staged/inputs/track_a_ember_calib_p3.jsonl` | `2b3a9c8675b842d02e3734a96674107ea4e582aa750d59f202055c3a6df04970` |
| `staged/inputs/track_a_ember_calib_p4.jsonl` | `8a314b6a0cdbd62df0dbfc44d0b90994d55969830be1ca85c4f5df4490f204ee` |
| `staged/inputs/track_b_wonder_lean_hard.jsonl` | `ceff10734a94df8d55d1bb208ea7c7fafceb35bd142ea9f05a63ada440ae5ffb` |
| `staged/inputs/track_b_spark_lean_corpus.jsonl` | `28e2aba192ed3dbee680753864eb2da9fc353617287fd9c7b4e45f029ef8097d` |
| `staged/inputs/track_b_ember_lean_p1.jsonl` | `466f1536be848a5cac3b49ea958f64b62d52494ea27cad3f1ba61e1a2a4f6227` |
| `staged/inputs/track_b_ember_lean_p2.jsonl` | `c63f5f7788fc0d0642fc1bd1151a82e20437f9dd0946baa57c495112904cbfb5` |
| `staged/inputs/track_b_ember_stem_p1.jsonl` | `d3c20a43639ed3c5f51fc80656d27d310d6f17a48fb4dd6513f8d66779592f57` |
| `staged/inputs/track_b_ember_stem_p2.jsonl` | `476ddc618f7b52787653dcb84ed78c5b5e4c52a2c18e7c6fcfd4b9507ce7e60b` |

---

## 5. Exact `--live` Submission & Idempotent Poll/Verify Commands (Post Tier-P1 Pre-Spend Audit)

**Step 1 — Submit Phase-1 Batches (`<= $28.00` hard cap, `$26.916459` worst-case, idempotent `state.json`):**
```bash
CUDA_VISIBLE_DEVICES="" python3 -I -B \
  "$HOME/Projects/expedition/scratch/meta_wave2_synth/run_meta_wave2.py" \
  --live --confirm-live-spend \
  --max-budget-usd 28.00 \
  --track-a-cap-usd 14.00 \
  --track-b-cap-usd 14.00 \
  --output-dir "$HOME/Projects/expedition/scratch/meta_wave2_synth/live_run_p1"
```

**Step 2 — Resume, Poll, Download, Deduplicate & Run Clean-Room `leanchecker --fresh` Victory Auditor (`0` re-submissions via `state.json`):**
```bash
CUDA_VISIBLE_DEVICES="" python3 -I -B \
  "$HOME/Projects/expedition/scratch/meta_wave2_synth/run_meta_wave2.py" \
  --live --confirm-live-spend --poll --run-live-lean \
  --max-budget-usd 28.00 \
  --track-a-cap-usd 14.00 \
  --track-b-cap-usd 14.00 \
  --output-dir "$HOME/Projects/expedition/scratch/meta_wave2_synth/live_run_p1"
```
