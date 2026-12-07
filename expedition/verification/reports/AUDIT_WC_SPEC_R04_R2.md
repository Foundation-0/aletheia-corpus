# Blinded External Audit Report — `Foundation-0/wc-spec` Round 04 (`round_04_t2_recovery/`, R2)

- **Target:** `$HOME/Projects/wc-spec/experiments/round_04_t2_recovery/` (`Foundation-0/wc-spec` `main@a40404c493702337dd44b669596688ebe4283593`, R1 parent `436264ce676b72ea8992830fa0ff658fca18ec7a`, pre-exec prereg lock `73effc361c74563d36d3062d00213fe31b0aa7bd`, `isPrivate=true` verified via `gh repo view`, strictly read-only on repo; `0` edits/pushes/PRs) + supporting Round-04 modules/docs/tests (`infra/modal_round4_t2_recovery.py`, `scripts/score_round4_t2_recovery.py`, `scripts/check_submission_readiness.py`, `src/wc_spec/{stage3_data,lean_prompts,actgra_lora,anti_goodhart_gate,riccati_halt,prefix_hoist_cache}.py`, `src/wc_spec/eval/`, `tests/test_round4_t2_recovery.py`, `experiments/INDEX.md`, `README.md`, `simulated_submission/submission_ft_lean.yaml`)
- **Audit Round:** `R2` (Independent Blinded External Confirmation & Regression Audit, `SOP-11` / strict `H4` non-Claude ML domain, strictly private-safe paid native CLI only, CPU-only / `0` local GPU)
- **Timestamp (UTC):** `2026-12-03T16:39:07Z`
- **External Auditor Harness / Model Provenance:**
  - `qwen` / `qwen4-max` invoked via `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli qwen --model qwen4-max --read-only --scope systems --timeout 1200 --cwd $HOME/.cache/aletheia-snaps/wc_spec_r04_audit/r2 --prompt $HOME/.cache/aletheia-snaps/wc_spec_r04_audit/PROMPT_R2.md --log $HOME/.cache/aletheia-snaps/wc_spec_r04_audit/qwen_r2.log` (`rc=0`, `elapsed=557.6s`, `duration_ms=556,910`, `16` turns / `47` assistant msgs, `75` read-only tool calls [`50 read_file`, `22 grep_search`, `3 glob`], `is_error=False`, `permission_denials=[]`, `usage={"cache_read_input_tokens": 1735628, "input_tokens": 2108772, "output_tokens": 56748, "total_tokens": 2165520}`, `homing=ORBITING p_fail=0.24 score=+0.53 (0.3ms)`; `prompt_bytes=10,292` `prompt_sha256=c27259ef22d515d7775d8b07e48672f82d9c47d497e542822e68314c15e94e14`, `raw_log_bytes=342,446` `raw_log_sha256=32f380ae4a8e8067464535f7097c1bd4fdc778aeb8fee5b57df82b7fcff99308`, extracted critique at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_WC_SPEC_R04_R2_QWEN.md` [`76` lines, `10,515 B`, `sha256:f1849ef1cb392b51e4b66b1b45c8b20bb3df7a89a58b635c718d9582d3d3f9b3`, `audit-check` `0` findings]; isolated read-only snapshot `chmod -R a-w` from `git archive a40404c49370`, `PRE_DIFF_RC=0` & `POST_RUN_DIFF_RC=0` excluding `.git`/`.pytest_cache`, strictly blinded prompt with `0` model/vendor/tier/CLI names or host paths).
- **Audit Verdict:** **`PASS`** (`P0: 0 | P1: 0 | P2: 4`, non-blocking residuals only)
  - Blinded external CLI (`qwen` / `qwen4-max`) returned **`VERDICT: PASS`** (`COUNTS: P0=0 | P1=0 | P2=4`).
  - Independent router verification confirmed **ALL `5/5` P1 and `16/16` P2 findings from `AUDIT_WC_SPEC_R04_R1.md` are CLOSED**, **`0` live H200 measurements altered** (`results.json` matches exact byte-for-byte re-scoring of unmodified `round4_t2_recovery_modal_raw.json`, `34,879 B`; `PREREGISTRATION.md` and `experiments/round_01..03/` `0` diff lines across `436264ce676b..a40404c49370`), **`105/105` (`100.0%`) `aletheia mutate`** in both zero-arg and `--test` modes (`0` survivors), **`12/12` `3x -I` bit-identical**, `aletheia audit-check` **`0` findings** across all targets (`r4=1/1`, `--prereg-check` `PASS`, `87`-file RO snapshot), and confirmed all `4` minor non-blocking `[P2]` residuals surfaced in R2 with line-citation normalizations.

---

## 1. Audited Target SHA-256 Manifest (`main@a40404c49370`)

| File | Lines | Bytes | SHA-256 | Status vs R1 |
|---|---:|---:|---|---|
| `experiments/round_04_t2_recovery/PREREGISTRATION.md` | 65 | 13,282 | `c9b61f32418a91103182622aa53b3396fd9a7d04463227be0205ab5ea23fb2e6` | Untouched (`0` diff lines) |
| `experiments/round_04_t2_recovery/REPORT.md` | 103 | 21,624 | `decbc630db7db265a769e83f5eb38f04727e336124401ecb64155a5735c31e51` | Updated (`P1-1,2,4,5`, `P2-1..3,5..7,11..16`) |
| `experiments/round_04_t2_recovery/results.json` | 1,377 | 34,879 | `1a97f03a29777000cba83f203d750c2cdfe4253e8c8e3658697839ff20617ff4` | Updated (metadata/scope/fixed-point bytes only; `0` H200 measurements altered) |
| `experiments/round_04_t2_recovery/verify.py` | 1,211 | 64,181 | `b0ae20c81672bc3916846616d70749ad439f7cac71708da38f4c00da1aa22856` | Updated (`P1-1..5`, `P2-1..5,8..11,13,15`, `121` R5 controls) |
| `infra/modal_round4_t2_recovery.py` | 2,721 | 134,921 | `14cf1d21e17ed119d5e90a769d566813f88faabd193887bf652a2f9102c06dca` | Updated (`P1-1,2,4`, `P2-1..3,12,14..16`) |
| `scripts/score_round4_t2_recovery.py` | 1,044 | 47,102 | `a634b0f94e3db335448987d6b44730efcb24bf2558e49df8d7b375eb16dae5c9` | Updated (`P1-1,2,4`, `P2-1..4,10,15`) |
| `scripts/check_submission_readiness.py` | 172 | 9,613 | `5e29975597bb33122f05ebcaf2121370f0fb564766f3e6604598dd993239e7a6` | Unchanged |
| `src/wc_spec/stage3_data.py` | 1,237 | 53,185 | `719c3d8e6641da06fdd3bc86c5a73f6e5fd692065dbbddb77a3671c1332c16ff` | Updated (`P1-1,4,5`, `P2-14`) |
| `src/wc_spec/lean_prompts.py` | 530 | 30,466 | `0a17fe0921fb5aca5fe98e31434071a073e3fdc544015c13fd413d58957e744b` | Updated (`P2-16d` T4 hint; v1 bit-identical) |
| `src/wc_spec/actgra_lora.py` | 148 | 11,360 | `20c4b3748345d540b5953507b8ac7cf49f56937e61dac70e4daf8410da64cda9` | Unchanged |
| `src/wc_spec/anti_goodhart_gate.py` | 773 | 36,599 | `b9f21822b73cc3cbf7575779e4550fd813f558cca8304ee8038ad50af318bd8f` | Unchanged |
| `src/wc_spec/riccati_halt.py` | 561 | 26,086 | `be079648adbeaaa8fef56544ac16dee9dbbaff93a9cdc37f8d538d5a893e5119` | Unchanged |
| `src/wc_spec/prefix_hoist_cache.py` | 141 | 8,222 | `8fa617b67f4996a576d056c0e51002092c3cd85cdfa0fce12071eb29e3ec59b9` | Unchanged |
| `src/wc_spec/eval/fresh_lean_gen.py` | 727 | 25,559 | `b09d038b8f0e80cee0808edc0df87ccfc729036931fbfc80b6849bd5cceb07b3` | Unchanged |
| `src/wc_spec/eval/lean_oracle.py` | 1,028 | 39,505 | `6b875d17f215c70571d71bb3ef350fdfa484d96e10cdd5ab94a558ac2edc8f61` | Unchanged |
| `tests/test_round4_t2_recovery.py` | 295 | 14,564 | `281550c06c79c96163e05654145fff95c9efc59209ce483a00f874ecfe81dbe9` | Updated (`5` unit tests) |
| `experiments/INDEX.md` | 13 | 5,649 | `3a350904a9ea4de6de3ebc86e053f3a55be1ea84d0603d00fc2f5c64f0ee806d` | Updated (`P1-5`) |
| `README.md` | 107 | 12,388 | `c20f9d74247205d93be82899bed9910bb77d7a93bb15f7ba8c5af230c9f1b821` | Unchanged |
| `simulated_submission/submission_ft_lean.yaml` | 83 | 5,404 | `540e9027729dc32cf38d0715b57834b498b491f6ca2aa10ff63a534cb57cb59e` | Updated (`P2-8`) |
| **Snapshot Isolation & Prior Rounds:** `diff -rq` pre/post vs repo; `round_01..03/` diff | — | — | `PRE_DIFF_RC=0`, `POST_RUN_DIFF_RC=0`, `round_01..03/` `0` diff lines | Strictly RO & untouched |

---

## 2. Independent Router Deterministic Verification Receipts (CPU-Only)

All local deterministic checks ran read-only under `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1` with `0` local GPU usage:

- **`aletheia mutate` (`PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine $HOME/.venvs/aletheia-gpu/bin/python3 -B -m aletheia mutate $HOME/Projects/wc-spec/experiments/round_04_t2_recovery/verify.py --work-root $HOME/Projects/wc-spec --guards _check --workers 4 --timeout 20 --max-mutants 0 --json`):**
  - `--test-cmd "...python3 -I -B {target}"` (zero-arg): **`PASS`** (`null_mutant: passed`, `mutants_discovered: 105`, **`killed: 105`**, **`survived: 0`**, **`kill_rate_pct: 100.0`**, `truncated: false`).
  - `--test-cmd "...python3 -I -B {target} --test"`: **`PASS`** (`null_mutant: passed`, `mutants_discovered: 105`, **`killed: 105`**, **`survived: 0`**, **`kill_rate_pct: 100.0`**, `truncated: false`).
- **`12/12` `3x -I` Bit-Identical Parity (`$HOME/.venvs/aletheia-gpu/bin/python3` in `-I -B`, `-I -O -B`, `-I -B -W error`, `RC=0/0/0` on RO snapshot `r2`):**
  - `experiments/round_04_t2_recovery/verify.py` (zero-arg & `--test`): **`PASS` (`3/3` BIT-IDENTICAL)** (`720 B`, `stdout_sha256=a1684aa0e3c96eafc730e120a22827c071ec0bdcd164238694ba8911fc255ece`, `live_r5_suites_executed=4`, `live_generator_fp_checked=true`, `r5_negative_controls_passed=121`, `results_bytes=34879`, `results_sha256=1a97f03a...`).
  - `tests/test_round4_t2_recovery.py`: **`PASS` (`3/3` BIT-IDENTICAL)** (`31 B`, `6d1d8e74abcaeb88134d0de7a1d46a4b7bb7ee7c09ec6570a6f78039dd95ae1d`, `{"status": "PASS", "tests": 5}`).
  - Prior verifiers: `round_01` (`976 B`, `d780ce74...`), `round_02` (`1,252 B`, `497cfdbe...`), `round_02b` (`471 B`, `0573ba7e...`), `round_03` (`564 B`, `3bbd3808...`) — all **`PASS` (`3/3` BIT-IDENTICAL)**.
  - Existing unit & readiness scripts: `test_spec_v1.py` (`1,342 B`, `07239925...`), `test_spec_synth_v2.py` (`1,510 B`, `5e6ebabe...`), `test_spec_converge_v3.py` (`1,588 B`, `de9b202d...`), `test_spec_portal_harden.py` (`1,505 B`, `5b4a1a49...`), `check_submission_readiness.py --repo ...` (`222 B`, `e9e1be08...`, `files_checked=87`, `max_file_bytes=134,921`, `total_bytes=1,735,562`, `weights_in_git=0`, `errors=[]`, `passed=true`) — all **`PASS` (`3/3` BIT-IDENTICAL)**.
- **`aletheia audit-check`:**
  - `experiments/round_04_t2_recovery --scripts .../verify.py --safety-scan --include-host-hygiene --strict-ancestors`: **`PASS` (`0` findings, `r4_scripts_checked=1`, `r4_scripts_passed=1`)** (`files_scanned=4`, `py=1`, `json=1`, `crlf=0`, `pycache=0`, `leak=0`, `syntax_error=0`, `bare_assert=0`, `json_error=0`, `ancestor_permission=0`, `safety=0`, `symlink=0`, `stdout_sha256=a1684aa0e3c96eaf...`).
  - Full `87`-file RO snapshot `--safety-scan --include-host-hygiene`: **`PASS` (`0` findings)** (`files_scanned=87`, `py=47`, `json=9`, `0` leaks/safety/CRLF/pycache).
  - Git-DAG `--prereg-check` on `$HOME/Projects/wc-spec/experiments/round_04_t2_recovery` (`plan=73effc361c74`, `data=a40404c49370`): **`PASS`**.
  - Extracted critique `$HOME/Projects/expedition/scratch/BLIND_AUDIT_WC_SPEC_R04_R2_QWEN.md`: **`PASS` (`0` findings)**.
- **Raw H200 Measurement Preservation & CPU `ActGRA`/`G10` Cross-Check:**
  - Re-scoring unmodified `$HOME/Projects/expedition/scratch/round4_t2_recovery_modal_raw.json` (`sha256:2e17a963f938753c634529ea7b2aa0c11b95f5718acfebec8aa7d48b2f708614`) via `scripts/score_round4_t2_recovery.py:score_round4_modal_raw` yields exact byte-for-byte parity with committed `results.json` (`34,879 B`, `sha256:1a97f03a29777000cba83f203d750c2cdfe4253e8c8e3658697839ff20617ff4`, `exact_byte_match=True`, `exact_dict_match=True`).
  - CPU `GaugeWhitenedActGRA` FP64 check: `qr_orth_err=6.752e-08`, `nullspace_leak=1.553e-08`, `radial_cos=3.147e-09`, `refit_leak=5.574e-08` (all `< 1e-6`); `evaluate_g10_artifact_contract` `PASS` (`34,879 B`).

---

## 3. R1 Closure Confirmation Matrix (`5/5` P1 + `16/16` P2 Closed)

### `[P1]` Closures (`5/5` CLOSED)

| ID | Closure Evidence (Verified on Disk) | Status |
|---|---|---|
| **P1-1** | `resolve_phase_b_entry_guard` (`src/wc_spec/stage3_data.py:1222-1237`) handles `escape_breach` / `insufficient_active_groups` / `time_guard` (`time_cutoff_hit=True`); `infra/modal_round4_t2_recovery.py:1729-1739,2465-2468` sets `grpo_time_cutoff_hit=True` and logs `phase_b_skipped_reason`, `entry_elapsed_sec`, `entry_guard_limit_sec`; `scripts/score_round4_t2_recovery.py:653-666,832-833` & `results.json:580,1210,1229-1230` preserve raw `time_cutoff_hit: false` honestly with `phase_b_skipped_reason: "time_guard"` and `time_cutoff_hit_scope: "loop_only_live_r04_entry_guard_patched_post_run"`; `verify.py:64-73,563-572,1004-1013,1074-1075` cross-checks + R5 controls; `REPORT.md:63` & `tests/test_round4_t2_recovery.py:105-121` verified. | **CLOSED** |
| **P1-2** | `infra/modal_round4_t2_recovery.py:463,2183,2195-2200,2228-2235,2272-2273,2537-2544,2699` defaults `riccati_pool_max_length=2048` and emits measured untrimmed lengths & truncation counts (`non_k1_prompt_truncated_tasks`, `h0/h1/h2_truncated_count`); `scripts/score_round4_t2_recovery.py:278-320` (`_derive_riccati_hidden_eval`) & `verify.py:75-95,621-630,972-1002,1087-1092` derive validity dynamically (genuine `rho_hat == 0.0` @ `2048` stays `VALID`) while preserving legacy R04 `768` audit (`results.json:1348-1365`, `non_k1_prompt_truncated_tasks: null`); `tests/test_round4_t2_recovery.py:217-253` & `REPORT.md:69` verified. | **CLOSED** |
| **P1-3** | `verify.py:707-766` re-derives `exp_max_qr`, `exp_max_leak`, `exp_max_rcos`, `exp_min_act_red`, `exp_eta_cap = round(weft_eta_max / adapted_layers, 8)`, `max_eta_post <= eta_cap_per_layer + 1e-9` (SFT + active GRPO), `init_max_*`/`history_sampled`, and `L15_q_proj` bench directly from raw `phase_a_sft`/`phase_b_online_grpo`/`config`/`hardware_and_cost` and asserts equality to `g5[...]`; R5 controls at `verify.py:1015-1029,1104-1118` cover every enumerated clause (`bad_g5_sft_qr`, `bad_g5_sft_leak`, `bad_g5_sft_rcos`, `bad_g5_sft_eta_post`, `bad_g5_sft_eta_cap`, `bad_g5_sft_hist_leak`, `bad_g5_bench_leak`, `bad_g5_bench_qr`, `bad_g5_act_red`, `bad_g5_non_lm*`, `bad_g5_frozen_l0_9`, `bad_g5_henrici`). | **CLOSED** |
| **P1-4** | `verify_round4_zero_contamination` (`src/wc_spec/stage3_data.py:666-737`) fails closed on empty/unparseable signatures (`G2_UNPARSEABLE_SIGNATURE` `:716-719`) and asserts `cnt == exp_lines` against `manifest.artifacts[fname]["lines"]` across all `6/6` shards (`G2_SHARD_LINE_COUNT_MISMATCH` `:722-725`); launcher passes `manifest_check` (`:508-512`), scorer verifies `g2_shards_complete` (`:599-614,727`), `results.json:526` records `all_6_shards_line_complete: true`, `verify.py:684,1100` enforces + R5 control, and `tests/test_round4_t2_recovery.py:181-211` tests both failure modes. | **CLOSED** |
| **P1-5** | `load_round4_sft_curriculum` (`src/wc_spec/stage3_data.py:877,912-913,1065-1073,1208-1210`) defaults `enforce_clean_qrat_context: bool = True` and tracks `qrat_fragment_skipped`/`qrat_fragment_exempt_count`; `tests/test_round4_t2_recovery.py:185-191` verifies both strict and exempt modes; `REPORT.md:55` and `experiments/INDEX.md:13` honestly disclose that live Round 04 exempted the `78` recovered `QRat` records; `verify.py:319,328,345,892,894` enforces qualified wording. | **CLOSED** |

### `[P2]` Closures (`16/16` CLOSED)

- **`P2-1` (CLOSED):** `infra/modal_round4_t2_recovery.py:1718-1719,2490-2491` separates `rollout_peak_vram_allocated_gb` and sets `grpo_peak_alloc_gb = None` when skipped; `score_round4_t2_recovery.py:834-839`, `results.json:1212`, `verify.py:578-580,1077`, and `REPORT.md:63` scope live `66.209` cleanly.
- **`P2-2` (CLOSED):** `infra/modal_round4_t2_recovery.py:1724,2398-2402`, `score_round4_t2_recovery.py:841-850`, `results.json:376,385-391`, `verify.py:600-603,1080-1081`, and `REPORT.md:63` mark skipped Phase-B retention `ran: false`, `scope: "duplicated_phase_a_sft_phase_b_skipped"`, and `grpo_vs_base_top1_delta_pp: null`.
- **`P2-3` (CLOSED):** `infra/modal_round4_t2_recovery.py:627,1377,2389`, `score_round4_t2_recovery.py:743`, `results.json:554`, `verify.py:293,702-705`, and `REPORT.md:92` add strict `f_ids` BOS checking in retention and qualify live Round-04 `1,700/1,700` scope.
- **`P2-4` (CLOSED):** `score_round4_t2_recovery.py:250-275`, `results.json:317,344`, `verify.py:612-613,1083`, and `tests/test_round4_t2_recovery.py:255-269` add and test a dedicated `r1_forbidden_axiom` bucket.
- **`P2-5` (CLOSED):** `REPORT.md:58` corrected to exact `10,944x` (`3.989e-05 / 3.645e-09`), pinned by `verify.py:298`.
- **`P2-6` (CLOSED):** `REPORT.md:46` cites uniform-share estimate `~360` from sealed R03 `590/1,957` across `149` steps (`1,192` examples) and states R03 did not log `tier_seen_in_steps`.
- **`P2-7` (CLOSED):** `REPORT.md:43` documents sealed R03 subfamily provenance (`passed_task_ids` joined with `generate_multiseed_benchmark((42, 1337, 2026))`).
- **`P2-8` (CLOSED):** `simulated_submission/submission_ft_lean.yaml:76-83` documents explicit Round-04 `G5`/`G9` non-promotion status (`round04_status`), verified in `verify.py:358-363,896-897` without breaking R03 or `check_submission_readiness.py`.
- **`P2-9` (CLOSED):** `verify.py:52-61` enforces `type(val) is int` via `_int_eq`/`_int_gt`/`_int_ge` across headline, R5, rollout, taxonomy, Riccati counts, NVML, and gate fields, with bool R5 controls (`:1044,1099,1103,1116,1123`). *(Adjacent bare-`==` residue noted as non-blocking R2 Finding 1 below.)*
- **`P2-10` (CLOSED):** `score_round4_t2_recovery.py:323-340,995` implements `_finalize_g10_bytes_fixed_point`, `verify.py:827,1127` enforces `g10["results_json_bytes"] == len(raw_bytes)` (`34,879 == 34,879`), and `tests/test_round4_t2_recovery.py:271-281` unit-tests convergence.
- **`P2-11` (CLOSED):** `verify.py:223-363` expands `_validate_doc_parity` across `REPORT.md`, `INDEX.md`, `README.md`, and `submission_ft_lean.yaml` (all delta-pp, Fisher p, frontier `50/120`, `138/138`, `9,326`, `1,700/1,700`, Phase-A/B/retention/behavioral/`G8`/`G10`, `10,944x`, `20` subfamily keys, R1 disclosures).
- **`P2-12` (CLOSED):** `REPORT.md:67` & `infra/modal_round4_t2_recovery.py:2076` clarify fail-closed `graph_init_guard: 82/82 passed (0 rejections)`.
- **`P2-13` (CLOSED):** `REPORT.md:55,63` and `verify.py:294,321,576,1076` disclose `loss_end = 0.13890` below `PREREGISTRATION.md:39` (`~0.20–0.40`) and unmeasured `pre_grpo_entropy_probe = {"ran": false}`.
- **`P2-14` (CLOSED):** `src/wc_spec/stage3_data.py:887-889,1169-1171` softens docstring/comments to `"approximately"` / `"approximate"` pre-tokenization proportions.
- **`P2-15` (CLOSED):** `infra/modal_round4_t2_recovery.py:2068,2507`, `scripts/score_round4_t2_recovery.py:962-967`, `results.json:341`, `verify.py:323,617-618,1084`, and `REPORT.md:67` clarify `turn1_diagnostic_input_error_class_histogram_scope`.
- **`P2-16` (CLOSED):** `(a)` `modal_round4_t2_recovery.py:719-735,778` disables TF32 for `G8` parity + `REPORT.md:96` discloses live `allow_tf32=True`; `(b)` `:698-714,770-774,789` measures CUDA `expand_alloc_delta_bytes` + `untyped_storage().data_ptr()` + `REPORT.md:96` discloses live formula; `(c)` `:2708` uses `WC_SPEC_OUT_DIR` / `REPO_ROOT / ".local_runs"` with `0` personal home paths; `(d)` `lean_prompts.py:200` replaces `Vec2`/`Mat2` struct nouns generically (`tests/test_round4_t2_recovery.py:52-53`, v1 bit-identical `:41-42`, live R04 wording disclosed `REPORT.md:55`).

---

## 4. Residual R2 Findings (`0` P0 | `0` P1 | `4` Non-Blocking P2) & Router Line Normalizations

External reviewer and router cross-checking confirmed **`0` `[P0]`** and **`0` `[P1]`** regressions, and identified **`4` minor non-blocking `[P2]` residuals** (none alter any H200 measurement, none falsify any headline/gate check, and `results.json` itself has `0` non-`int` / `bool` count fields verified directly):

1. **`R2-P2-1` — Residual bare-`==` / `>` type checks (`experiments/round_04_t2_recovery/verify.py:82-92,485-497,513-518,529-532,804-810`):** Adjacent to `P2-9`, `by_tier`, `by_seed`, `by_subfamily`, `G9` (`t2_k2_passed`, `pass1_passed`, `pass_k2_repl_passed`, `general_capability_top1_drop_pp`), and `_expected_riccati_validity` (`h1_t`, `h2_t`, legacy `measured_non_k1_mean_rho_hat == 0.0`) still use bare `==`/`>` rather than `_int_eq` / `type(x) is float` (`False == 0` / `True == 1` in Python). Direct inspection of `results.json` confirmed `0` bool-as-int fields (`bool_or_non_int_fields_in_results: []`).
2. **`R2-P2-2` — Riccati non-`k=1` truncation boundary `>=` vs `>` (`infra/modal_round4_t2_recovery.py:2200,2272`):** Line `:2200` flags `truncated_count` with `len(untrimmed_ids) > max_length`, whereas `:2272` increments `riccati_non_k1_prompt_truncated` with `>= riccati_pool_max_length`. Fail-safe direction (when prompt equals `max_length`, `h1` completion has zero token budget and truncates anyway, though naming `non_k1_prompt_truncated_tasks` includes exact-`max_length` prompts).
3. **`R2-P2-3` — Latent `config_riccati_pool_max_length` source mismatch (`scripts/score_round4_t2_recovery.py:299-301` vs `experiments/round_04_t2_recovery/verify.py:78-95`):** If a raw artifact lacked launcher truncation telemetry while `config` contained `riccati_pool_max_length`, scorer emits `truncation_max_length_source = "config_riccati_pool_max_length"`, which `_expected_riccati_validity` rejects (`VERIFY_FAIL: unsupported truncation_max_length_source`). Unreachable for sealed R04 (legacy `cfg` lacks the key) and post-patch runs (launcher emits telemetry -> `"emitted_by_launcher"`), and fails closed.
4. **`R2-P2-4` — `init_max_step0_b_abs` omitted from `verify.py` `actgra_init` re-check (`results.json:831` vs `experiments/round_04_t2_recovery/verify.py:727-736`):** `verify.py` re-checks `init_max_qr_orth_err` and `init_max_nullspace_leak` (`== 0.0` at init) but does not assert `act_init["init_max_step0_b_abs"] == 0.0` (`results.json:831` verified `0.0`).

- **Router Line-Citation Normalizations vs `$HOME/Projects/expedition/scratch/BLIND_AUDIT_WC_SPEC_R04_R2_QWEN.md`:**
  - `P1-2`: Riccati launcher truncation telemetry emission is at `infra/modal_round4_t2_recovery.py:2537-2544` (external critique cited `:2632-2645`).
  - `P1-3`: G5 R5 controls are at `verify.py:1015-1029,1104-1118` (external critique cited `:1099-1123`).
  - `P1-4` / `P1-5`: Unit tests are at `tests/test_round4_t2_recovery.py:181-211` (`P1-4`) and `:185-191` (`P1-5`); `verify.py` fragment overclaim pin is at `:319` (external critique cited `:178-205`, `:166-176`, `:296`).
  - `P2-1`: `grpo_peak_alloc_gb = None` is at `infra/modal_round4_t2_recovery.py:1718-1719` (external critique cited `:1753-1754`).
  - `P2-12` / `P2-13` / `P2-15`: `build_structured_k2_repair_plan` `raise ValueError` is at `lean_prompts.py:399-400` and launcher call at `modal:2076-2083`; `verify.py` `loss_start -> loss_end` needle is at `:294`, `pre_grpo_entropy_probe` at `:321,576`, `turn1_diagnostic_input_...` at `:323` and `modal:2507` (external critique cited `lean_prompts:410-414`, `modal:2086-2092,2618`, `verify:281,296,300-305,580`).
  - `R2-P2-1` / `R2-P2-3`: `_expected_riccati_validity` `h1_t`/`h2_t` check is at `verify.py:82-87` and unsupported source raise at `:95` (external critique cited `:84-85`, `:98`).

---

## 5. Final R2 Verdict

**`PASS` (`P0: 0 | P1: 0 | P2: 4`, non-blocking residuals only).**
All `5/5` `[P1]` and `16/16` `[P2]` findings from `AUDIT_WC_SPEC_R04_R1.md` are verified closed under independent blinded external CLI review (`qwen` / `qwen4-max`), deterministic CPU-only checks (`105/105` `100.0%` `aletheia mutate` zero-arg & `--test`, `12/12` `3x -I` bit-identical parity, `aletheia audit-check` `0` findings incl. `--prereg-check`), exact raw H200 rescore byte-parity (`34,879 B`), and zero regressions across `round_01..04` and `src/wc_spec/`.
