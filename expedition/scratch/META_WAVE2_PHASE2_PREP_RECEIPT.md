# Meta Wave-2 Phase-2 Preparation, Spec & Verification Receipt (`$0.00` Live Spend — R2 Hardened)

- **Date (UTC):** `2026-12-05T22:37Z` *(R2 update closing `3/3 P1 + 9/9 P2` from `AUDIT_META_WAVE2_P2_R1_DEC05.md`; initial prep `2026-12-05T21:32Z`)*
- **Workers / Assignments:** `meta-phase2-prep` (`#6834`) + `meta-p2-r2-fix` (`#6899`; `$HOME/Projects/expedition/scratch/BRIEF_meta-p2-r2-fix.md`)
- **Live Spend Guarantee:** **`$0.000000`** (`0` live Meta API HTTP calls; `$HOME/Documents/aletheia/setup/chabi/meta.txt` `0600` / `52 B` NEVER read; metadata-only `os.lstat` in `--dry-run`; ready for blinded pre-spend R2 council audit before firing live HTTP).
- **Phase-1 Baseline Preserved Untouched:**
  - `staged/state.json`: `0600`, `sha256:df27436d13242d57d4191374e62848f8f25f16579a4045fbd1bfb1d7da0c89e2` (bit-exact vs R8)
  - `staged/SHA256SUMS`: `14/14 OK`, `sha256:b82924769f35f61ee77f99be2b1c51c058eb354d4dda4fd678e8cca3283cf8a8` (bit-exact vs R8)
- **Updated Runner & Regression Suite (R2):**
  - `$HOME/Projects/expedition/scratch/meta_wave2_synth/run_meta_wave2.py` (`10,926` L, `466,824` B, `sha256:db62bd43bbd8f8380a0db03d860a6d4d1001678ac62374aebb08e9cdb282468c`)
  - `$HOME/Projects/expedition/scratch/meta_wave2_synth/test_meta_wave2.py` (`9,074` L, `420,393` B, `sha256:2a3a97861545e9a788a402a5328611a094fb562171b1b4387784d01a0dcace8c`)
- **Phase-2 Staged Corpus (`$HOME/Projects/expedition/scratch/meta_wave2_synth/staged_phase2/`):**
  - **`16` Shards / `8,800` Pure-`Init` Lean `4.36.0` Prompts**, ALL `reasoning_effort="low"` @ `max_completion_tokens=6144` across `3` ZDR models (`muse-wonder-1.0`, `muse-spark-1.3`, `muse-ember-1.0`) and `5` disjoint mathematical pillars (`20` sub-domains).
  - **Worst-Case Cost (`1.0x` Standard, exact `Fraction`):** **`$55.902401`** (`1118048021/20000000` USD) — strictly `<= $56.00` target (`$0.097599` below target), strictly `<= $58.00` hard fail-closed abort ceiling (`$2.097599` ceiling headroom), strictly `<= $62.852681` remaining expiring Meta credits (`$6.950280` total safety cushion; expires `2026-12-09 15:00 PST` / `2026-12-09T23:00:00Z`).
  - **Strict Phase-1 / Phase-2 Literal, Skeleton & Output Dedup:** **`0` literal prompt duplicates** AND **`0` modality/domain/angle skeleton duplicates** across `5,604` Phase-1 prompts (`3,234` unique skeletons; canonical + all `13` on-disk `staged/inputs/*.jsonl`) vs `8,800` Phase-2 prompts (`520` unique skeletons; `0` intra-Phase-2 duplicates; `phase1_prompt_set_sha256:4da51054...`, `phase2_prompt_set_sha256:351e2493...`), PLUS read-only Phase-1 `verified_outputs` semantic output dedup wired in **both** `--mode chat` (`execute_live_chat`) and default `--mode batch` (`execute_live_batches`).
  - **5-Run Bit-Exact Test Matrix (`3x -I -B`, `-I -O -B`, `-I -B -W error`):** **`39/39` PASS** (`5/5` bit-exact stdout `sha256:eb0d7ef3b1eeeb675037315b2f1d5ace68be3e867503f7c46f1a8af795391668`, `0 B` stderr, live `leanchecker --fresh` executed in `t10`/`t16`/`t18`/`t31`/`t35`/`t36`).

---

## 1. Verified Phase-1 Spend Ledger & Empirical Cost/Yield Analysis

Verified directly from `$HOME/Projects/expedition/scratch/meta_wave2_synth/staged/state.json` (`df27436d...`) and R8 receipt (`LIVE_META_WAVE2_R8_PHASE2_VICTORY_RECEIPT.md`):

- **Pre-Phase-1 Verified Credit Balance:** `$93.370000` (`9337/100` USD; expires `2026-12-09 15:00 PST` / `2026-12-09T23:00:00Z`)
- **Phase-1 Reconciled Cumulative Spend:** **`$30.517319`** (`305173191/10000000` USD = `$6.988661` Track A + `$23.523443` Track B R7 + `$0.005215` R6 archived canary)
- **Verified Remaining Expiring Credits:** **`$62.852681`** (`628526809/10000000` USD)
- **Phase-1 Prompt Token Estimator Calibration (`P2-8`):** Across all `13/13` live Phase-1 shards (`5,604` rows), conservative `max((2b+4)//5, 2w)+192` estimated `6,623,853` prompt tokens vs `3,169,946` actual Meta BPE tokens (**`2.0896x`** aggregate upper bound; Track B Lean **`1.9729x`–`1.9775x`**, Track A `2.0901x`–`2.0983x`, Track B STEM `2.3602x`–`2.3609x`, **`0/13`** shards underestimated).

| Phase-1 Shard (`batch_key`) | Model (`Effort`/`MaxTok`) | Rows | Prompt Tok | Comp Tok | Exact USD (`Fraction`) | Valid JSON | `length` Trunc | Verified Rows | `leanchecker --fresh` Thms (`[]` / std) | Verified Rec / `$` |
| :--- | :--- | ---: | ---: | ---: | :--- | ---: | ---: | ---: | ---: | ---: |
| `track_a_wonder_flagship` | `muse-wonder-1.0` (`med`/`6144`) | `72` | `43,668` | `83,944` | `$1.853552` (`115847/62500`) | `72/72` | `0` | `72` | `—` | `38.8` |
| `track_a_spark_boundary_p1..p2` | `muse-spark-1.3` (`low`/`4096`) | `720` | `437,976` | `802,196` | `$3.956803` (`7913606/2000000`) | `720/720` | `0` | `720` | `—` | `182.0` |
| `track_a_ember_calib_p1..p4` | `muse-ember-1.0` (`low`/`4096`) | `2,400` | `1,462,340` | `2,064,144` | `$1.178306` (`1178306/1000000`) | `2,400/2,400` | `0` | `2,399` | `—` | `2,036.0` |
| `track_b_wonder_lean_hard` | `muse-wonder-1.0` (`med`/`6144`) | `72` | `41,682` | `355,708` | `$7.280888` (`910111/125000`) | `47/72` (`65.3%`) | `25` (`34.7%`) | **`34`** | `146` (`49` `[]`) | **`4.7`** |
| `track_b_spark_lean_corpus` | `muse-spark-1.3` (`med`/`6144`) | `540` | `313,155` | `3,185,523` | `$13.929917` (`27859833/2000000`) | `103/540` (`19.1%`) | `437` (`80.9%`) | **`88`** | `273` (`70` `[]`) | **`6.3`** |
| `track_b_ember_lean_p1` | `muse-ember-1.0` (`low`/`6144`) | `450` | `260,516` | `1,406,040` | `$0.729072` (`1822679/2500000`) | `431/450` (`95.8%`) | `14` (`3.1%`) | **`253`** | `944` (`341` `[]`) | **`347.0`** |
| `track_b_ember_lean_p2` | `muse-ember-1.0` (`low`/`6144`) | `450` | `260,509` | `1,416,471` | `$0.734286` (`458929/625000`) | `426/450` (`94.7%`) | `19` (`4.2%`) | **`244`** | `888` (`296` `[]`) | **`332.3`** |
| `track_b_ember_stem_p1..p2` | `muse-ember-1.0` (`low`/`5120`) | `900` | `350,100` | `1,628,541` | `$0.849281` (`1698561/2000000`) | `900/900` | `0` | `899` | `—` | `1,058.5` |
| *R6 Archived Canary* | `muse-ember-1.0` (`low`/`2048`) | `5` | `1,906` | `10,049` | `$0.005215` (`52151/10000000`) | `1/5` | `4` | `0` | `—` | `—` |
| **Phase-1 Total** | **3 ZDR Models** | **`5,604`** (+5) | **`3,171,852`** | **`10,952,616`** | **`$30.517319`** (`305173191/10000000`) | `5,109/5,604` | `495` | **`4,709`** | **`2,251` (`756` `[]`)** | `26.3` (Track B Lean) |

**Key Empirical Takeaway Driving Phase-2 Architecture (`P1-3` Accurate Scope Disclosure):**
- `muse-spark-1.3` achieved the **highest kernel pass rate on valid JSON (`88/103 = 85.4%`)**, but `reasoning_effort="medium"` @ `6144` caused `437/540` (`80.9%`) reasoning-token truncations (`$13.93` for `88` proofs). By contrast, `muse-spark-1.3` at `reasoning_effort="low"` @ `4096` (`track_a_spark_boundary_p1..p2`) had `0/720` truncations (`100%` valid JSON).
- `muse-ember-1.0` at `reasoning_effort="low"` @ `6144` achieved `857/900` (`95.2%`) static-valid JSON and `497` `leanchecker --fresh` proofs (`1,832` theorems) for `$1.463358` (**`339.6` verified records / USD, `1,251.9` verified theorems / USD**).
- Therefore, Phase-2 configures `wonder`, `spark`, and `ember` uniformly at **`reasoning_effort="low"` @ `max_completion_tokens=6144`** plus explicit Pure-`Init` anti-Mathlib/anti-triviality guidance (`ALLOWED_LEAN_AXIOMS = {propext, Classical.choice, Quot.sound}`, targeting `[]` where constructive). **Phase-1 API envelope scope (`Law 4`):** only `muse-ember-1.0` was sent `low @ 6144` in Phase-1 (`900` rows); `muse-spark-1.3` was verified at `low @ 4096` (`720` rows) and `medium @ 6144` (`540` rows), NOT jointly at `low @ 6144`; and `muse-wonder-1.0` was verified strictly at `medium @ 6144` (`144` rows total — `low` was NEVER sent to `muse-wonder-1.0` in Phase-1). Consequently, `§6.2`'s 3-family `--phase2-canary` (`ember` + `spark` + `wonder` at `low @ 6144`, `$0.795665` wc) is a **mandatory code-enforced prerequisite** (`ERR_PHASE2_CANARY_REQUIRED` in `main()`, `execute_live_chat`, and `execute_live_batches`) proving live `low @ 6144` compatibility for all 3 families before full Phase-2 (`$55.902401`) dispatch can unlock.

---

## 2. Phase-2 Architecture, Safety Gates & Domain Design (`--phase2` / `--phase2-canary`)

1. **CLI, 3-Family Canary Prerequisite & Backward Compatibility (`run_meta_wave2.py @ db62bd43`):**
   - Phase-1 default behavior (when `--phase2` / `--phase2-canary` are omitted) is **100% preserved** (`13` shards, `5,604` rows, `$60.00` cap, `staged/`, all `31` R1–R8 tests passing unchanged).
   - `--phase2` selects the `16` Phase-2 shards (`PHASE2_BATCH_SPECS`), defaults `--output-dir` to `staged_phase2/` (failing closed with `ERR_PHASE2_OUTPUT_DIR_COLLISION` if equal to, nested inside, or enclosing `--phase1-dir`), defaults `--max-budget-usd` to `$58.00`, `--track-a-cap-usd` to `$0.00`, `--track-b-cap-usd` to `$58.00`, and forbids `--track track_a` (`ERR_PHASE2_TRACK_A_FORBIDDEN`).
   - **Mandatory 3-Family Canary Gate (`P1-1` / `P1-3`):** Live non-canary `--phase2` dispatch (BOTH default `--mode batch` and `--mode chat`, including `--phase2 --max-rows`) fails closed with `ERR_PHASE2_CANARY_REQUIRED` **before reading the API key or making any HTTP call** unless `state.json` contains verified `passed=True` `low @ 6144` canary receipts (`canary_passed_models`, cross-checked against `chat.shards`) for ALL 3 model families (`muse-ember-1.0`, `muse-spark-1.3`, `muse-wonder-1.0`); any subsequent failing canary revokes that model's receipt immediately.
   - **Hard Budget Ceilings, 5xx Fail-Closed Tombstoning & Worst-Case Overshoot Guard (`P1-2` / `P2-5` / `P2-9`):**
     - `validate_phase2_budget_caps` rejects `--max-budget-usd > 58.00` or `--track-b-cap-usd > 58.00` (`ERR_PHASE2_BUDGET_CEILING`), and enforces the `$1.00` hard canary ceiling (`ERR_PHASE2_CANARY_BUDGET_CEILING`) on **both** `--phase2-canary` and `--phase2 --max-rows`.
     - Real-time pre-dispatch exact-`Fraction` reserve-before-HTTP aborts before crossing `$58.00` (`actual_spent + reserved_inflight + row_wc <= $58.00` -> `ERR_CHAT_BUDGET_CAP_HALT`). Under live usage reconciliation, if any single row's actual cost ever exceeds its conservative worst-case reserve (`eff_cost > row.worst_case_usd`), dispatch halts immediately on that row (`ERR_CHAT_WORST_CASE_EXCEEDED`, `actual_exceeded_worst_case=True`), bounding any anomalous post-reconcile overshoot to at most the currently in-flight window (unreachable under the `1.97x`–`2.36x` Phase-1-calibrated estimator and `$2.097599` headroom).
     - Exhausted `5xx` retries (`500`/`502`/`503`/`504`, mixed `504 -> 429`, or non-retryable `5xx` like `524`) raise `ChatAmbiguousBillingError` (`ERR_CHAT_RETRY_EXHAUSTED_AMBIGUOUS` / `ERR_META_HTTP_<5xx>_AMBIGUOUS`), writing a durable `0600` `ambiguous_billed` tombstone charged at `worst_case_usd_q` in both `<shard>.ledger.json` and `state.json` and blocking silent resume re-dispatch (`0` HTTP on resume unless `--retry-ambiguous` is explicitly passed); unbilled `429`-only exhaustion remains `Wave2Error("ERR_CHAT_RETRY_EXHAUSTED")`.
2. **Five Disjoint Mathematical Pillars (`20` Pure-`Init` Lean `4.36.0` Sub-Domains × `11` Coprime Proof Angles):**
   - **Pillar 1 (`pure_init_math`):** `p2_monoid_ring_identities`, `p2_combinatorics_counting`, `p2_lattice_galois_closures`, `p2_numtheory_dfa_graphs`
   - **Pillar 2 (`hbri_platos_key`):** `p2_hbri_intertwiner_comm`, `p2_platos_subspace_obstruct`, `p2_csr_sparse_invariants`, `p2_transport_contraction`
   - **Pillar 3 (`flow_lp_packed24`):** `p2_flow_cut_conservation`, `p2_minimax_lp_duality`, `p2_packed24_ternary_bij`, `p2_coding_hamming_bounds`
   - **Pillar 4 (`thermo_reality_invariants`):** `p2_markov_dissip_g1_g4` (`GAP.md` `G1..G4`), `p2_tur_proofread_g5_g8` (`G5..G8`, `R1`), `p2_dec_holonomy_r2_r12` (`R2`/`R9`/`R11`/`R12`), `p2_rrns_crn_murray_r3_r13` (`R3`/`R5`/`R7`/`R13`)
   - **Pillar 5 (`adversarial_falsification`):** `p2_counterex_negation`, `p2_boundary_offbyone_fix`, `p2_noncomm_obstruct_fix`, `p2_invariant_break_repair`
3. **Strict Phase-1 Literal/Skeleton Prompt Dedup, Verified-Output Dedup & Anti-Triviality (`P1-1` / `P2-2` / `P2-3` / `P2-6` / `P2-7`):**
   - `load_phase1_prompt_hash_index` loads the union of all `5,604` canonical Phase-1 requests AND all `13` on-disk `staged/inputs/*.jsonl` files (`O_RDONLY|O_NOFOLLOW|O_NONBLOCK|O_CLOEXEC`, strict JSON `object_pairs_hook` + finite floats).
   - `assert_zero_phase1_phase2_prompt_overlap` checks `custom_id`, `raw_prompt_sha256`, `normalized_body_sha256`, `user_body_only_sha256` (`phase1_phase2_literal_prompt_overlap_count = 0`), AND a non-tautological seed/variant/param/theorem-stripped modality skeleton (`compute_request_prompt_skeleton_sha256`, `520` unique Phase-2 skeletons vs `3,234` Phase-1 skeletons -> `phase1_phase2_skeleton_overlap_count = 0`, `ERR_PHASE1_PHASE2_SKELETON_OVERLAP`).
   - Output-side semantic dedup loads Phase-1 `staged/verified_outputs/track_b_*_verified.jsonl` read-only in **both** `execute_live_chat` (`--mode chat` / `--verify-chat-offline`) AND `execute_live_batches` (default `--mode batch`), so verified Phase-2 outputs can never duplicate Phase-1 on any transport.
   - Phase-2 verification additionally rejects syntactic trivial identities (`a = a`, `a + 0 = a`, `0 + a = a`, `a * 1 = a`, `a * 0 = 0`, `a - 0 = a`, `a + b = b + a`, `a * b = b * a` -> `ERR_LEAN_TRIVIAL_IDENTITY`) and enforces a `>= 25%` (`1/4`) minimum acceptance-rate floor (`ERR_PHASE2_ACCEPTANCE_FLOOR`) on full Phase-2 shards across both transports.
4. **Canary-First Mode (`--phase2-canary`) & Honest Exact-`Fraction` Budget Envelope (`Law 4`, `P2-1` / `P2-9`):**
   - Requires `--mode chat` (`ERR_PHASE2_CANARY_CHAT_ONLY`), selects `<= 5` rows per distinct model family via `_slice_chat_rows_per_model` (`--canary-rows-per-model` in `[1, 5]`, else `ERR_CANARY_ROWS_LIMIT`).
   - Enforces `evaluate_canary_quality_gate` (`ERR_CANARY_QUALITY_GATE`) symmetrically on both `--phase2-canary` and `--max-rows` (including incomplete shards aborted mid-flight): `>= 80%` valid JSON (`valid_json_count * 5 >= n_rows * 4`), `<= 20%` `finish_reason="length"` (`finish_reason_length_count * 5 <= n_rows`), AND `0` HTTP 4xx/5xx fatal errors (`http_fatal_error_count == 0`, including `ERR_CHAT_RETRY_EXHAUSTED_AMBIGUOUS`).
   - **Honest Canary Budget Envelope (`Law 4`):**
     - `muse-ember-1.0` (`5` rows @ `low`/`6144`, `track_b_p2_ember_pure_init_p1`): worst-case **`$0.016023`** (`20029/1250000`) -> automatic default cap **`$0.100000`** (`PASS <= $0.10`).
     - `muse-spark-1.3` (`3` rows @ `low`/`6144` across the 5 spark shards): worst-case **`$0.083301`–`$0.083372`** (`83301/1000000`..`333489/4000000`) -> automatic default cap **`$0.100000`** (`PASS <= $0.10`); `5` rows (`pure_init`) = **`$0.138838`** (`11107/80000`) worst-case (`~$0.072` expected).
     - `muse-wonder-1.0` (`low`/`6144`): `1` row mathematically costs `6144 * $20/1M = $0.12288` in output tokens alone (**`$0.128156`** = `32039/250000` with prompt > `$0.10` worst-case). Therefore, a full 3-family canary (`5 wonder + 5 spark + 5 ember = 15` rows) has exact worst-case **`$0.795665`** (`7956647/10000000` = `$0.640804` wonder + `$0.138838` spark + `$0.016023` ember; `~$0.41` expected) under hard canary ceiling **`$1.000000`** (`ERR_PHASE2_CANARY_BUDGET_CEILING` if `> $1.00`), while passing `--max-budget-usd 0.10` across all 3 families fails closed with `ERR_BUDGET_CAP_EXCEEDED`.

---

## 3. Phase-2 Per-Shard Cost Breakdown & Expected Verified Lean `4.36.0` Yield

All `16` shards run `reasoning_effort="low"` @ `max_completion_tokens=6144`, `track="track_b"`, `kind="lean4_pure_init"`. Expected actual spend and kernel-verified yield projections are conservative estimates anchored to Phase-1 empirical rates (`ember`: `$0.00163/row`, `55%` verified, `3.68` thms/rec; `spark` `low`: `$0.0145/row`, `70%` verified [= `85%` valid JSON × `82%` kernel pass vs `85.4%` in Phase-1], `3.10` thms/rec; `wonder` `low`: `$0.072/row`, `62%` verified, `4.20` thms/rec).

| Shard (`batch_key`) | Model (`Effort`/`MaxTok`) | Pillar | Rows | Cons. Prompt Tok | Max Comp Tok | Worst-Case USD (`Fraction`) | Est. Actual USD | Est. Kernel-Verified Recs | Est. Verified Thms |
| :--- | :--- | :--- | ---: | ---: | ---: | :--- | ---: | ---: | ---: |
| `track_b_p2_wonder_frontier` | `muse-wonder-1.0` (`low`/`6144`) | All 5 Pillars (`20×4`) | `80` | `106,388` | `491,520` | `$10.255952` (`640997/62500`) | `~$5.76` | `~50` | `~210` |
| `track_b_p2_spark_pure_init` | `muse-spark-1.3` (`low`/`6144`) | Pillar 1 (`pure_init_math`) | `144` | `190,996` | `884,736` | `$3.998873` (`3998873/1000000`) | `~$2.09` | `~101` | `~313` |
| `track_b_p2_spark_hbri_plato` | `muse-spark-1.3` (`low`/`6144`) | Pillar 2 (`hbri_platos_key`) | `144` | `191,287` | `884,736` | `$3.999237` (`15996947/4000000`) | `~$2.09` | `~101` | `~313` |
| `track_b_p2_spark_flow_packed24` | `muse-spark-1.3` (`low`/`6144`) | Pillar 3 (`flow_lp_packed24`) | `144` | `191,573` | `884,736` | `$3.999594` (`15998377/4000000`) | `~$2.09` | `~101` | `~313` |
| `track_b_p2_spark_thermo_reality` | `muse-spark-1.3` (`low`/`6144`) | Pillar 4 (`thermo_reality`) | `144` | `193,783` | `884,736` | `$4.002357` (`16009427/4000000`) | `~$2.09` | `~101` | `~313` |
| `track_b_p2_spark_adv_falsify` | `muse-spark-1.3` (`low`/`6144`) | Pillar 5 (`adv_falsify`) | `144` | `193,414` | `884,736` | `$4.001896` (`8003791/2000000`) | `~$2.09` | `~101` | `~313` |
| `track_b_p2_ember_pure_init_p1` | `muse-ember-1.0` (`low`/`6144`) | Pillar 1 (`pure_init_math`) | `800` | `1,061,797` | `4,915,200` | `$2.563780` (`25637797/10000000`) | `~$1.30` | `~440` | `~1,619` |
| `track_b_p2_ember_pure_init_p2` | `muse-ember-1.0` (`low`/`6144`) | Pillar 1 (`pure_init_math`) | `800` | `1,061,770` | `4,915,200` | `$2.563777` (`2563777/1000000`) | `~$1.30` | `~440` | `~1,619` |
| `track_b_p2_ember_hbri_plato_p1` | `muse-ember-1.0` (`low`/`6144`) | Pillar 2 (`hbri_platos_key`) | `800` | `1,063,302` | `4,915,200` | `$2.563930` (`12819651/5000000`) | `~$1.30` | `~440` | `~1,619` |
| `track_b_p2_ember_hbri_plato_p2` | `muse-ember-1.0` (`low`/`6144`) | Pillar 2 (`hbri_platos_key`) | `800` | `1,063,311` | `4,915,200` | `$2.563931` (`25639311/10000000`) | `~$1.30` | `~440` | `~1,619` |
| `track_b_p2_ember_flow_packed24_p1` | `muse-ember-1.0` (`low`/`6144`) | Pillar 3 (`flow_lp_packed24`) | `800` | `1,065,026` | `4,915,200` | `$2.564103` (`12820513/5000000`) | `~$1.30` | `~440` | `~1,619` |
| `track_b_p2_ember_flow_packed24_p2` | `muse-ember-1.0` (`low`/`6144`) | Pillar 3 (`flow_lp_packed24`) | `800` | `1,065,062` | `4,915,200` | `$2.564106` (`12820531/5000000`) | `~$1.30` | `~440` | `~1,619` |
| `track_b_p2_ember_thermo_reality_p1` | `muse-ember-1.0` (`low`/`6144`) | Pillar 4 (`thermo_reality`) | `800` | `1,077,147` | `4,915,200` | `$2.565315` (`25653147/10000000`) | `~$1.30` | `~440` | `~1,619` |
| `track_b_p2_ember_thermo_reality_p2` | `muse-ember-1.0` (`low`/`6144`) | Pillar 4 (`thermo_reality`) | `800` | `1,077,102` | `4,915,200` | `$2.565310` (`12826551/5000000`) | `~$1.30` | `~440` | `~1,619` |
| `track_b_p2_ember_adv_falsify_p1` | `muse-ember-1.0` (`low`/`6144`) | Pillar 5 (`adv_falsify`) | `800` | `1,075,219` | `4,915,200` | `$2.565122` (`25651219/10000000`) | `~$1.30` | `~440` | `~1,619` |
| `track_b_p2_ember_adv_falsify_p2` | `muse-ember-1.0` (`low`/`6144`) | Pillar 5 (`adv_falsify`) | `800` | `1,075,192` | `4,915,200` | `$2.565119` (`3206399/1250000`) | `~$1.30` | `~440` | `~1,619` |
| **Phase-2 Total (`16` Shards)** | **3 ZDR Models (`low`/`6144`)** | **5 Pillars (`20` Sub-Domains)** | **`8,800`** | **`11,752,369`** | **`54,067,200`** | **`$55.902401`** (`1118048021/20000000`) | **`~$29.25`** | **`~4,955`** | **`~17,965`** |

- **Exact `Fraction` Model Subtotals (`P2-1` zero rounding drift):** `muse-wonder-1.0`: `1` shard / `80` rows / **`$10.255952`** (`640997/62500`); `muse-spark-1.3`: `5` shards / `720` rows / **`$20.001956`** (`3200313/160000`); `muse-ember-1.0`: `10` shards / `8,000` rows / **`$25.644493`** (`2003476/78125`). Exact sum = `1118048021/20000000` = **`$55.902401`**.
- **Hard Budget Safety Margins:** `$55.902401 <= $56.000000` target (`$0.097599` margin), `<= $58.000000` hard fail-closed abort ceiling (`$2.097599` headroom), `<= $62.852681` remaining credits (`$6.950280` cushion; `~$33.60` projected remaining post-Phase-2 for optional Wave-3).

---

## 4. Verification Matrix (`39/39` PASS, `5/5` Bit-Exact) & Safety Scans (`PASS`)

`test_meta_wave2.py` now runs **`39` comprehensive suites** (`t01..t31` Phase-1 + `t32..t35` Phase-2 Prep + `t36..t39` R2 `3/3 P1 + 9/9 P2` regressions):
- `t32_phase2_prompt_gen_and_zero_phase1_overlap`: `16` shards, `8,800` rows, all `20` sub-domains, `$55.902401 <= $56.00`, `0` Phase-1/Phase-2 literal + skeleton hash overlap, `6` fail-closed negative controls.
- `t33_phase2_budget_ceiling_fail_closed_abort`: `6` static CLI ceiling negative controls (`58.01` total/track-b, `1.01` canary, `6` canary rows, `$0.10` over 3-family canary, batch canary), `$0.10` auto-cap ember canary PASS (`$0.016023`), and real-time loopback cumulative spend abort before `$58.00` (`$57.96` seeded with valid 3-family canary receipt -> `1` row dispatched -> `$57.974988`, row 2 blocked with `0` HTTP, `ERR_CHAT_BUDGET_CAP_HALT`, `halted_budget`, `0600`).
- `t34_phase2_canary_quality_gate_pass_and_reject`: 3-family loopback `--phase2-canary` (`15` rows = `5` per model family): rejects `length > 20%`, rejects `valid_json < 80%`, rejects HTTP `400` fatal (`http_fatal_error_count == 1`, `calls == 1`), and passes 3-family boundary (`14/15` valid JSON, `1/15` length, `0` HTTP fatal, `0` canonical `verified_outputs/` written, `0600` canary outputs).
- `t35_phase2_offline_leanchecker_harvest_and_p1_dedup`: `$0.00` `--phase2 --mode chat --verify-chat-offline --run-live-lean` running live `leanchecker --fresh` across `5` Pure-`Init` Lean `4.36.0` proofs covering all `5` pillars + dropping `1` Phase-1 verified-output duplicate (`5/5` accepted, `1` dup dropped, `network_calls=0`, `live_spend_usd="0.000000"`, `verified_lean_kernel`).
- `t36_p1_1_batch_p1_dedup_and_canary_gate`: Default `--phase2 --mode batch --live --confirm-live-spend` and direct `execute_live_batches(..., phase2_mode=True)` fail closed with `ERR_PHASE2_CANARY_REQUIRED` (`0` HTTP, key unread); after valid 3-family canary receipt, `execute_live_batches(poll_batches=True)` drops Phase-1 `verified_outputs` duplicate (`duplicate_count == 1`, `3/3` unique proofs verified via live `leanchecker --fresh`).
- `t37_p1_2_5xx_exhaustion_tombstone`: Loopback `HTTP 504` exhaustion (`max_retries=2`, `3` calls) writes durable `0600` `ambiguous_billed` tombstone (`ERR_CHAT_RETRY_EXHAUSTED_AMBIGUOUS`, exact `worst_case_usd_q` charged); immediate resume without `--retry-ambiguous` sends `0` re-dispatch calls for row 0 (`rows_skipped_ambiguous == 1`); explicit `--retry-ambiguous` clears tombstone cleanly; plus `500`/`502`/`503`/`504->429`/`524` mock parity and canary `504` `http_fatal_error_count == 1`.
- `t38_p1_3_three_family_canary_gate`: Missing `state.json` blocks (`0` HTTP, key unread); `1/3` ember-only canary still blocks full dispatch (`0` HTTP); `4` receipt forgeries (`medium` effort, missing shard, `http_fatal=1`, `3/5` JSON) fail closed; 3-family canary persists all 3 models (`0600`) and unlocks full dispatch; subsequent failing spark canary revokes `muse-spark-1.3` and re-blocks full dispatch (`0` HTTP).
- `t39_r2_p2_1_to_p2_9_hardening`: Covers `P2-2` (`8` trivial identities rejected under `reject_trivial_identities=True`, Phase-1 compat preserved), `P2-3` (`520` unique Phase-2 skeletons, `ERR_PHASE1_PHASE2_SKELETON_OVERLAP` on re-seeded Phase-1 clone), `P2-4` (nested `p1/nested_p2` and enclosing parent blocked), `P2-5` (`ERR_CHAT_WORST_CASE_EXCEEDED` immediate row-0 halt), `P2-6` (`1/5` acceptance rejected with `ERR_PHASE2_ACCEPTANCE_FLOOR`), `P2-7` (system prompt aligned with `ALLOWED_LEAN_AXIOMS`), and `P2-9` (`--phase2 --max-rows` `$1.00` cap + `$0.10` ember default + incomplete-shard symmetric `canary_quality_gate`).

| Run | Command | RC | Tests | Stderr | Duration | Full Output SHA-256 |
| :--- | :--- | ---: | :---: | ---: | ---: | :--- |
| `run1_IB` | `python3 -I -B test_meta_wave2.py` | `0` | `39/39` | `0 B` | `483.7s` | `eb0d7ef3b1eeeb675037315b2f1d5ace68be3e867503f7c46f1a8af795391668` |
| `run2_IB` | `python3 -I -B test_meta_wave2.py` | `0` | `39/39` | `0 B` | `540.2s` | `eb0d7ef3b1eeeb675037315b2f1d5ace68be3e867503f7c46f1a8af795391668` |
| `run3_IB` | `python3 -I -B test_meta_wave2.py` | `0` | `39/39` | `0 B` | `521.6s` | `eb0d7ef3b1eeeb675037315b2f1d5ace68be3e867503f7c46f1a8af795391668` |
| `run4_IOB` | `python3 -I -O -B test_meta_wave2.py` | `0` | `39/39` | `0 B` | `484.3s` | `eb0d7ef3b1eeeb675037315b2f1d5ace68be3e867503f7c46f1a8af795391668` |
| `run5_IBW` | `python3 -I -B -W error test_meta_wave2.py` | `0` | `39/39` | `0 B` | `548.8s` | `eb0d7ef3b1eeeb675037315b2f1d5ace68be3e867503f7c46f1a8af795391668` |

- **3-Mode `--skip-leanchecker` Parity (`-I -B` / `-I -O -B` / `-I -B -W error`):** `3/3` bit-exact (`RC=0`, `0 B` stderr, stdout `sha256:a58ffb5524777534cafa5403bcdfca8157bd66a17a6b9afec6317b1f1044a312`).
- **3-Mode `--phase2 --mode chat --dry-run` Parity:** `3/3` bit-exact (`RC=0`, `0 B` stderr, `sha256:950c006510c25ccab273f8d97fdea037c5e41ce4089f5eebc0a336ad7bf99dc2`).
- **Hygiene & `aletheia audit-check --safety-scan --include-host-hygiene`:** **`PASS`** (`0` findings, `0` leaks, `0` CRLF, `0` bare asserts, `PYCACHE=0`) across `run_meta_wave2.py`, `test_meta_wave2.py`, `staged_phase2/SHA256SUMS` (`17/17 OK`), all `4` Phase-2 manifests, all `16` `staged_phase2/inputs/*.jsonl` (`--safety-max-file-bytes 33554432`), and both receipts.

---

## 5. Exact Full 64-Char SHA-256 Artifact Inventory (R2)

| Artifact (`$HOME/Projects/expedition/scratch/meta_wave2_synth/...`) | Mode | Lines | Bytes | Full 64-Char SHA-256 Digest |
| :--- | :--- | ---: | ---: | :--- |
| `run_meta_wave2.py` | `0644` | `10,926` | `466,824` | `db62bd43bbd8f8380a0db03d860a6d4d1001678ac62374aebb08e9cdb282468c` |
| `test_meta_wave2.py` | `0644` | `9,074` | `420,393` | `2a3a97861545e9a788a402a5328611a094fb562171b1b4387784d01a0dcace8c` |
| `staged_phase2/SHA256SUMS` (`17/17 OK`) | `0644` | `17` | `1,849` | `d67b7678f18c74849d90f54ec6ca5f88b71354bd872ce8682bde1053f928fdf5` |
| `staged_phase2/dryrun_manifest.json` | `0644` | `1` | `12,548` | `f6a338a22ec8a246e6abe6bcc9c2e91fc2e3fc271c9011f60528cb4c04eaa8a6` |
| `staged_phase2/chat_dryrun_manifest.json` | `0644` | `1` | `11,809` | `6eae3982918375dc86f920d43ea2a0f4d540d6851c4743d31fabc9fd29cab8e6` |
| `staged_phase2/chat_dryrun_manifest_canary_rpm_5.json` | `0644` | `1` | `3,929` | `693961ec234d6bd7dd3b37fee0fd4f9737a405d8b01f4743bc25e38e753c84ec` |
| `staged_phase2/chat_dryrun_manifest_subset_be1c58de31e1_canary_rpm_5.json` | `0644` | `1` | `2,774` | `f5348c525cbecb7302ba24cfd5309d9cab581681f040063988b060498d9306e6` |
| `staged_phase2/inputs/track_b_p2_wonder_frontier.jsonl` | `0644` | `80` | `242,299` | `ee4369ef7e056b00e5548341226474371b9258e4774a435205bf8bbc803fad1f` |
| `staged_phase2/inputs/track_b_p2_spark_pure_init.jsonl` | `0644` | `144` | `434,721` | `f62eec0ef9227e847fc02bc9a0067f587b51155fd01eedf94892ef42c99e719c` |
| `staged_phase2/inputs/track_b_p2_spark_hbri_plato.jsonl` | `0644` | `144` | `435,594` | `d89be008fcd06e3a5a9b1ba2f1f1b25e66640018ffa22256b66d5da84e1e435a` |
| `staged_phase2/inputs/track_b_p2_spark_flow_packed24.jsonl` | `0644` | `144` | `436,743` | `741eed0259987eaf33b93a92e510386a94f91a51d6ad2aea7e3bf465e7a7280b` |
| `staged_phase2/inputs/track_b_p2_spark_thermo_reality.jsonl` | `0644` | `144` | `442,399` | `ae23f0776fd509b0e51140fc78e25b78c349f6f7d366c8dff9adb41720d4a707` |
| `staged_phase2/inputs/track_b_p2_spark_adv_falsify.jsonl` | `0644` | `144` | `441,044` | `783a8491a0baad699707693b0016a8e0f057c2f6083ab1454420921164bf65b3` |
| `staged_phase2/inputs/track_b_p2_ember_pure_init_p1.jsonl` | `0644` | `800` | `2,419,272` | `84441b123296e260f63ddf0610b9f6527786439dcba1dd1973d1d01f558aa530` |
| `staged_phase2/inputs/track_b_p2_ember_pure_init_p2.jsonl` | `0644` | `800` | `2,419,221` | `1220c31bf203d7fff99e7420c0a36b59770cb5d85a6245300029b89da738d9f4` |
| `staged_phase2/inputs/track_b_p2_ember_hbri_plato_p1.jsonl` | `0644` | `800` | `2,423,808` | `0209a87a78f2628ceaabe810f54b4f63bc2c719aa48990cf5eccfd60ba340ca4` |
| `staged_phase2/inputs/track_b_p2_ember_hbri_plato_p2.jsonl` | `0644` | `800` | `2,423,843` | `fbf0c700e57e1b7194985e01a67cb2daab176dd892464ec7d156b3bd76a73621` |
| `staged_phase2/inputs/track_b_p2_ember_flow_packed24_p1.jsonl` | `0644` | `800` | `2,430,569` | `9bf5dbc84341441a91b09d735e7d919d295296442eb3374ca29c3431e9ea4ea8` |
| `staged_phase2/inputs/track_b_p2_ember_flow_packed24_p2.jsonl` | `0644` | `800` | `2,430,664` | `7814d28acb7548a9798585f2d634481a779e56ce1b1c82f826de56987abfe5cb` |
| `staged_phase2/inputs/track_b_p2_ember_thermo_reality_p1.jsonl` | `0644` | `800` | `2,461,660` | `653e3956874ed3a103f463ce71c961da2b052afae607f250c1aedca06c44cce9` |
| `staged_phase2/inputs/track_b_p2_ember_thermo_reality_p2.jsonl` | `0644` | `800` | `2,461,583` | `ddf0bbf4906292ee57bb87136b576cdb79a07a7401117e292580e8a34f11a111` |
| `staged_phase2/inputs/track_b_p2_ember_adv_falsify_p1.jsonl` | `0644` | `800` | `2,454,479` | `56db8989a53bb7d277009eadf7449e2df51318adb2b552edbbe937ab75cad136` |
| `staged_phase2/inputs/track_b_p2_ember_adv_falsify_p2.jsonl` | `0644` | `800` | `2,454,397` | `01202aa1e315f0db7f14f014646e1310d3c52bf46dd5e33ea37db3f7b5c88f2f` |

---

## 6. Post-Audit Live Execution Sequence (BLOCKED Pending Blinded Pre-Spend R2 Council Sign-Off)

1. **Low-Cost Ember Canary (`<=$0.10` cap, `5` rows, `$0.016023` wc):**
   ```bash
   PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$HOME/Projects/expedition/scratch/meta_wave2_synth/run_meta_wave2.py" \
     --phase2 --phase2-canary --mode chat --only-shard track_b_p2_ember_pure_init_p1 --concurrency 4 --live --confirm-live-spend
   ```
2. **Mandatory All-3-Family Canary (`<=$1.00` cap, `15` rows = `5` per model, `$0.795665` wc — required by `ERR_PHASE2_CANARY_REQUIRED` before §6.3):**
   ```bash
   PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$HOME/Projects/expedition/scratch/meta_wave2_synth/run_meta_wave2.py" \
     --phase2 --phase2-canary --mode chat --concurrency 4 --live --confirm-live-spend
   ```
3. **Full Phase-2 HTTP Dispatch (`$55.902401` wc <= `$56.00` target <= `$58.00` hard fail-closed ceiling) + `$0.00` Offline Lean `4.36.0` `leanchecker --fresh` Harvest:**
   ```bash
   PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$HOME/Projects/expedition/scratch/meta_wave2_synth/run_meta_wave2.py" \
     --phase2 --mode chat --concurrency 8 --live --confirm-live-spend
   PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$HOME/Projects/expedition/scratch/meta_wave2_synth/run_meta_wave2.py" \
     --phase2 --mode chat --verify-chat-offline --run-live-lean --key-path /nonexistent_offline_zero_http_guard
   ```
