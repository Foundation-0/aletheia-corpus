# Remediation Receipt — `Foundation-0/wc-spec` Round 04 (`round_04_t2_recovery/`, Post-R1 Fix)

- **Repo & Commit:** `Foundation-0/wc-spec` (`isPrivate == true` verified via `gh repo view`), `main@a40404c493702337dd44b669596688ebe4283593` (parent `436264ce676b72ea8992830fa0ff658fca18ec7a`; locked pre-exec prereg `73effc361c74563d36d3062d00213fe31b0aa7bd` untouched)
- **Issue Update:** `https://github.com/Foundation-0/wc-spec/issues/1#issuecomment-7384787787` (5-line summary posted)
- **Execution Mode:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`, `$0` GPU, `0` live H200 measurements altered, `experiments/round_01..03/` & `PREREGISTRATION.md` strictly untouched with `0` diff lines)
- **Audit Source Closed:** `$HOME/Projects/expedition/verification/reports/AUDIT_WC_SPEC_R04_R1.md` — **`5/5` P1 + `16/16` P2 closed**

---

## 1. P1 Closures (`5/5`)

| ID | Closure Summary | Files Updated |
|---|---|---|
| **P1-1** | Added `resolve_phase_b_entry_guard(...)` in `src/wc_spec/stage3_data.py` returning `(enter_grpo, skipped_reason, time_cutoff_hit)` (`"escape_breach"` / `"insufficient_active_groups"` / `"time_guard"` with `time_cutoff_hit=True` on entry time skip). Emitted `phase_b_skipped_reason`, `entry_elapsed_sec`, `entry_guard_limit_sec` in `infra/modal_round4_t2_recovery.py`; preserved untouched raw `time_cutoff_hit: false` in live Round-04 `results.json` while adding explicit `phase_b_skipped_reason: "time_guard"` & `time_cutoff_hit_scope: "loop_only_live_r04_entry_guard_patched_post_run"` in `score_round4_t2_recovery.py`; cross-checked in `verify.py` (with R5 controls) and reconciled honestly in `REPORT.md:63`. | `src/wc_spec/stage3_data.py`, `infra/modal_round4_t2_recovery.py`, `scripts/score_round4_t2_recovery.py`, `experiments/round_04_t2_recovery/{results.json,REPORT.md,verify.py}`, `tests/test_round4_t2_recovery.py` |
| **P1-2** | Made `riccati_pool_max_length` configurable (`default=2048`) in `infra/modal_round4_t2_recovery.py` and measured untrimmed per-sequence token lengths + truncation counts (`h0_prompt_truncated_count`, `h1_truncated_count`, `h2_truncated_count`, `non_k1_prompt_truncated_tasks`). Replaced hardcoded `768` / symptom-only inference in `scripts/score_round4_t2_recovery.py` (`_derive_riccati_hidden_eval`) and `verify.py` (`_expected_riccati_validity`) so post-patch runs derive validity from measured truncation counts (never flagging genuine `rho_hat == 0.0` as `768` invalid) while honestly preserving legacy Round-04 `768`-tok prefix truncation disclosure (`non_k1_prompt_truncated_tasks: null`, `truncation_max_length_source: "legacy_live_r04_container_default_768_patched_to_2048_post_run"`). | `infra/modal_round4_t2_recovery.py`, `scripts/score_round4_t2_recovery.py`, `experiments/round_04_t2_recovery/{results.json,REPORT.md,verify.py}`, `tests/test_round4_t2_recovery.py` |
| **P1-3** | Rewrote `verify.py` `G5` verification to re-derive `exp_max_qr`, `exp_max_leak`, `exp_max_rcos`, `exp_min_act_red`, `exp_eta_cap = round(weft_eta_max / adapted_layers, 8)`, `max_eta_post <= eta_cap_per_layer + 1e-9` (SFT & active GRPO), `init_max_*`/`history_sampled` envelopes, and `L15_q_proj` bench checks directly from raw `phase_a_sft`/`phase_b_online_grpo`/`config`/`hardware_and_cost`, asserting exact equality to `g5["max_*"]`, `g5["min_activation_reduction_pct"]`, `g5["peak_vram_allocated_gb"]`, `g5["free_vram_headroom_gb"]`, and `g5["nvml_telemetry_complete"]`, with dedicated R5 controls for every sub-clause. | `experiments/round_04_t2_recovery/verify.py` |
| **P1-4** | Hardened `verify_round4_zero_contamination(...)` in `src/wc_spec/stage3_data.py` to fail closed on any empty/unparseable signature (`G2_UNPARSEABLE_SIGNATURE`) and assert `shard_counts[fname] == manifest.artifacts[fname]["lines"]` for all `6/6` shards (`G2_SHARD_LINE_COUNT_MISMATCH`), passing `manifest_check` from launcher, re-checking `all_6_shards_line_complete` in `score_round4_t2_recovery.py`, verifying in `verify.py`, and unit-testing both failure modes in `tests/test_round4_t2_recovery.py`. | `src/wc_spec/stage3_data.py`, `infra/modal_round4_t2_recovery.py`, `scripts/score_round4_t2_recovery.py`, `experiments/round_04_t2_recovery/{results.json,REPORT.md,verify.py}`, `tests/test_round4_t2_recovery.py` |
| **P1-5** | Added `enforce_clean_qrat_context: bool = True` (default strict) + `qrat_fragment_skipped`/`qrat_fragment_exempt_count` stats in `load_round4_sft_curriculum` (`src/wc_spec/stage3_data.py`), reconciled `REPORT.md:55` & `experiments/INDEX.md:13` honestly to disclose that live Round 04 exempted the `78` recovered `QRat` records from `_is_clean_lean_context(ctx)`, added anti-overclaim guards in `verify.py`, and added unit tests for both strict and exempt modes in `tests/test_round4_t2_recovery.py`. | `src/wc_spec/stage3_data.py`, `experiments/round_04_t2_recovery/{REPORT.md,verify.py}`, `experiments/INDEX.md`, `tests/test_round4_t2_recovery.py` |

---

## 2. P2 Polish & Hygiene Closures (`16/16`)

- **`P2-1`:** Launcher initializes `grpo_peak_alloc_gb = None` + logs `rollout_peak_vram_allocated_gb`; live Round-04 `results.json` keeps raw `66.209` untouched with explicit `peak_vram_allocated_gb_scope: "carried_over_from_phase_a_sft_no_grpo_steps_run"`, verified in `verify.py` and disclosed in `REPORT.md`.
- **`P2-2`:** Launcher initializes skipped `grpo_retention = {"ran": False, ...}` and nulls `grpo_vs_base_top1_delta_pp`; live Round-04 `results.json` sets `post_phase_b_online_grpo.ran = false`, `scope = "duplicated_phase_a_sft_phase_b_skipped"`, and `grpo_vs_base_top1_delta_pp = null`, verified in `verify.py`.
- **`P2-3`:** Launcher adds `_check_gemma4_bos_strict(f_ids)` in `_eval_neutral_retention` and emits `bos_contract.scope`; `REPORT.md:92` and `G4.scope` scope live Round-04's `1,700/1,700` count accurately.
- **`P2-4`:** Added dedicated `r1_forbidden_axiom` bucket in `_rejection_summary` (`scripts/score_round4_t2_recovery.py`), verified `== 0` with `type(x) is int` in `verify.py`, and unit-tested standalone vs compile-coupled `R1_FORBIDDEN_AXIOM` in `tests/test_round4_t2_recovery.py`.
- **`P2-5`:** Corrected `REPORT.md:58` ratio from `10,947x` to exact `10,944x` (`3.989e-05 / 3.645e-09 = 10,943.76x`) and pinned in `verify.py`.
- **`P2-6`:** Updated `REPORT.md:46` to cite exact uniform-share estimate `~360` from sealed R03 `590/1,957` across `149` steps (`1,192` examples; R03 did not log `tier_seen_in_steps`).
- **`P2-7`:** Documented R03 subfamily provenance in `REPORT.md:43` (derived from sealed `experiments/round_03_gemma31b_stage3/results.json` `passed_task_ids` joined with `generate_multiseed_benchmark((42, 1337, 2026))`).
- **`P2-8`:** Added explicit Round-04 status & non-promotion rationale (`G5`/`G9` `FAIL`, pinned to Round 03 pending Round 05) to `simulated_submission/submission_ft_lean.yaml` (`notes`, `limitations`, `extra.round04_status`), verified in `verify.py` without breaking `round_03/verify.py` or `check_submission_readiness.py`.
- **`P2-9`:** Enforced `type(x) is int` via `_int_eq`/`_int_gt`/`_int_ge` across all integer count checks in `verify.py` with explicit `bool`-as-`0`/`bool`-as-`>0` R5 controls (`bad_g2_bool_zero`, `bad_g4_bool_checked`, `bad_g5_non_lm_bool`, `bad_g8_bool_zero`).
- **`P2-10`:** Replaced two-pass sizing in `score_round4_t2_recovery.py` with `_finalize_g10_bytes_fixed_point` (`34,879 B == 34,879 B` exact match), enforced `g10["results_json_bytes"] == len(raw_bytes)` in `verify.py`, and unit-tested in `tests/test_round4_t2_recovery.py`.
- **`P2-11`:** Expanded `_validate_doc_parity` in `verify.py` to pin delta-pp cells, Fisher p-values, frontier `50/120`, `138/138`, `9,326`, `1,700/1,700`, Phase-A/B/retention/behavioral/`G8`/`G10` cells, `10,944x`, all `20` subfamily keys, and honest R1 disclosures.
- **`P2-12`:** Clarified `REPORT.md:67` as `"Fail-closed graph_init_guard: 82/82 passed (0 rejections)"` (with inline launcher note).
- **`P2-13`:** Disclosed `PREREGISTRATION.md:39` Phase-A `loss_end = 0.13890` deviation below `~0.20–0.40` and unmeasured `pre_grpo_entropy_probe = {"ran": false}` in `REPORT.md:55,63` and pinned in `verify.py`.
- **`P2-14`:** Softened `load_round4_sft_curriculum` docstring/comments (`stage3_data.py`, `modal_round4_t2_recovery.py`) from `"exact"` to `"approximate"` pre-tokenization proportions.
- **`P2-15`:** Clarified `REPORT.md:67` and added `turn1_diagnostic_input_error_class_histogram_scope` in launcher, scorer, `results.json`, and `verify.py`.
- **`P2-16`:** (a) Strict `allow_tf32=False` `G8` parity block in launcher + live TF32 disclosure in `REPORT.md:96`; (b) CUDA allocator delta `expand_alloc_delta_bytes` + `untyped_storage().data_ptr()` check in launcher + disclosure in `REPORT.md:96`; (c) replaced personal `Path.home() / "Projects/expedition/scratch/..."` fallback in launcher with repo-relative `WC_SPEC_OUT_DIR` / `REPO_ROOT / ".local_runs"`; (d) generalized `TIER_PURE_INIT_HINTS_V2["T4"]` (`lean_prompts.py`) to remove `Vec2`/`Mat2` struct nouns (while keeping `rstation_p40` v1 bit-identical and disclosing live R04 wording in `REPORT.md:55`).

---

## 3. Deterministic Verification Receipts (CPU-Only, `0` GPU)

- **`aletheia mutate` (`verify.py`, `--guards _check --workers 4 --timeout 20 --max-mutants 0 --json`):**
  - Zero-arg (`{target}`): **`PASS`** (`null_mutant: passed`, `mutants_discovered: 105`, **`killed: 105`**, **`survived: 0`**, **`kill_rate_pct: 100.0`**, `truncated: false`).
  - `--test` (`{target} --test`): **`PASS`** (`null_mutant: passed`, `mutants_discovered: 105`, **`killed: 105`**, **`survived: 0`**, **`kill_rate_pct: 100.0`**, `truncated: false`).
- **`12/12` `3x -I` Bit-Identical Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `RC=0/0/0`, `0` stderr):**
  - `round_01_verify` (`976 B`, `d780ce74b7c1d518`), `round_02_verify` (`1,252 B`, `497cfdbec7e25711`), `round_02b_verify` (`471 B`, `0573ba7ef2f77fe4`), `round_03_verify` (`564 B`, `3bbd38082b20202e`), `round_04_verify` (`720 B`, `a1684aa0e3c96eaf`, `r5_negative_controls_passed=121`), `round_04_verify --test` (`720 B`, `a1684aa0e3c96eaf`), `test_round4` (`31 B`, `6d1d8e74abcaeb88`, `tests=5`), `test_spec_v1` (`1,342 B`, `072399255ba65f4b`), `test_spec_synth_v2` (`1,510 B`, `2ad4f46f4c6a3d60`), `test_spec_converge_v3` (`1,588 B`, `de9b202d2af1e907`), `test_spec_portal_harden` (`1,505 B`, `5b4a1a49f884b372`), `submission_readiness` (`222 B`, `b0c8bb42e5152ea0`, `WEIGHTS=0`, `errors=[]`) — **`12/12 PASS`**.
- **`aletheia audit-check`:**
  - `experiments/round_04_t2_recovery --scripts .../verify.py --prereg-check --plan-commit 73effc361c74 --data-commit a40404c49370 --safety-scan --include-host-hygiene --strict-ancestors`: **`PASS`** (`r4_scripts_checked=1`, `r4_scripts_passed=1`, `0` findings).
  - Full `87`-file repo `--safety-scan --include-host-hygiene`: **`PASS`** (`0` findings).
  - Per-file `10/10` modified files `--safety-scan --include-host-hygiene --strict-ancestors`: **`PASS`** (`0` findings).
- **Live H200 Measurement Preservation:** Re-scored `results.json` directly from unmodified `$HOME/Projects/expedition/scratch/round4_t2_recovery_modal_raw.json`; `git diff` confirmed `0` numeric H200 measurements altered (`38/51/48/60`, `T2=3/8/4`, `$3.7444`, `46.365 GB`, NVML `356.7119 Wh` all preserved identically).

---

## 4. Updated SHA-256 Manifest (`main@a40404c49370`)

| File | Lines | Bytes | SHA-256 |
|---|---:|---:|---|
| `experiments/round_04_t2_recovery/PREREGISTRATION.md` *(untouched)* | 65 | 13,282 | `c9b61f32418a91103182622aa53b3396fd9a7d04463227be0205ab5ea23fb2e6` |
| `experiments/round_04_t2_recovery/REPORT.md` | 103 | 21,624 | `decbc630db7db265a769e83f5eb38f04727e336124401ecb64155a5735c31e51` |
| `experiments/round_04_t2_recovery/results.json` | 1,377 | 34,879 | `1a97f03a29777000cba83f203d750c2cdfe4253e8c8e3658697839ff20617ff4` |
| `experiments/round_04_t2_recovery/verify.py` | 1,211 | 64,181 | `b0ae20c81672bc3916846616d70749ad439f7cac71708da38f4c00da1aa22856` |
| `infra/modal_round4_t2_recovery.py` | 2,721 | 134,921 | `14cf1d21e17ed119d5e90a769d566813f88faabd193887bf652a2f9102c06dca` |
| `scripts/score_round4_t2_recovery.py` | 1,044 | 47,102 | `a634b0f94e3db335448987d6b44730efcb24bf2558e49df8d7b375eb16dae5c9` |
| `src/wc_spec/stage3_data.py` | 1,237 | 53,185 | `719c3d8e6641da06fdd3bc86c5a73f6e5fd692065dbbddb77a3671c1332c16ff` |
| `src/wc_spec/lean_prompts.py` | 530 | 30,466 | `0a17fe0921fb5aca5fe98e31434071a073e3fdc544015c13fd413d58957e744b` |
| `tests/test_round4_t2_recovery.py` | 295 | 14,564 | `281550c06c79c96163e05654145fff95c9efc59209ce483a00f874ecfe81dbe9` |
| `experiments/INDEX.md` | 13 | 5,649 | `3a350904a9ea4de6de3ebc86e053f3a55be1ea84d0603d00fc2f5c64f0ee806d` |
| `simulated_submission/submission_ft_lean.yaml` | 83 | 5,404 | `540e9027729dc32cf38d0715b57834b498b491f6ca2aa10ff63a534cb57cb59e` |

*Honest GPU Scope Note:* All fixes above were verified strictly on CPU (`$0` GPU). Launcher-side runtime improvements (`riccati_pool_max_length=2048` measured token truncation, `allow_tf32=False` `G8` parity, `expand_alloc_delta_bytes`, `resolve_phase_b_entry_guard`, and retention `f_ids` BOS check) are unit-tested on CPU and ready for the next live H200 run (Round 05).
