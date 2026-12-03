# Remediation Receipt — `Foundation-0/wc-spec` Round 03 (`round_03_gemma31b_stage3/`, R1 -> R2 Ready)

- **Repository:** `Foundation-0/wc-spec` (`isPrivate=true` verified via `gh repo view`)
- **Commit:** `main@dfaac9edc93d18b868ab5117331f155936912acd` (parent `6603dfdd30522904cb0892a6053acad7981ffb83`, pushed to `origin/main`)
- **Issue Update:** Posted 5-line update on `Foundation-0/wc-spec#1`
- **Execution Mode:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `$0` GPU spend; zero live H200 measurements altered or fabricated)
- **Source Audit:** `$HOME/Projects/expedition/verification/reports/AUDIT_WC_SPEC_R03_R1.md` (`P0: 0 | P1: 4 | P2: 11`)

---

## 1. Closure Matrix (`4/4` P1 + `11/11` P2 Closed)

| Finding | Status | Exact Remediation & Modified Files |
|---|---|---|
| **P1-1** | **CLOSED** | Upgraded `experiments/round_03_gemma31b_stage3/verify.py` to execute all 4 live R5 suites CPU-only (`run_r5_zero_escape_audit_suite`, `run_r5_goodhart_attack_suite`, `run_r5_antidoom_regression_suite`, `verify_r5_oracle_selfcheck` live Lean `4.36.0`) and added `62` in-memory R5 fault-injection negative controls (executed both by default and via `--test`). `aletheia mutate` improved from `17/69 (24.64%)` to **`61/61 (100.0%, 0 survivors)`** in both `--test` and zero-arg modes. |
| **P1-2** | **CLOSED** | Upgraded `verify.py` to re-derive all headline/tier/seed rates, Wilson 95% CIs, unrounded + 6-dp Fisher exact p-values, `passed_task_ids` set/sort/subset/disjoint/union identities & tier/seed partitions against the live benchmark catalog, `sft_only_diag_local_verified`, curriculum/tok/s/history step uniqueness, retention PPL & deltas, error taxonomy, Riccati counts, NVML physics (`Wh`, `W`, `J/tok`, `tok/J`, `MiB->GB`), VRAM headroom, spend, all `G1–G10` kill gates (including live repo `WEIGHTS=0` scan), and full raw-byte `REPORT.md` / `INDEX.md` / `README.md` / `submission_ft_lean.yaml` parity. |
| **P1-3** | **CLOSED** | Replaced hardcoded `G10 PASS` at `scripts/score_stage3_31b.py:564` with `evaluate_g10_artifact_contract()` computing `weights_in_git`, `free_vram_headroom_gb > 50.0`, `estimated_bf16_adapter_mb` offload, adapter volume-path hygiene, `check_repo_readiness`, and two-pass exact `<100 KB` serialized byte size (`PASS` + `3/3` fail-closed negative controls verified). Reconciled `simulated_submission/{submission_ft_lean.yaml, recipes/ft_gemma_lean_offline_grpo.yaml, SUBMISSION_TEMPLATE.md}` from Day-1 `E4B` to Round-03 `google/gemma-4-31B-it` (`pass@4 12.50% -> 36.67%`, `final_review: false`) and added model/config parity + weight-file scan + `readiness_scope` in `scripts/check_submission_readiness.py`. |
| **P1-4** | **CLOSED** | Removed unqualified `"SURPASSING FRONTIER"` / `"beating DeepSeek-V4.1-Flash"` wording across `REPORT.md`, `experiments/INDEX.md`, and `README.md`; explicitly qualified `53/120` `2`-turn `K=2 REPL` vs `DeepSeek-V4.1-Flash` `1`-turn direct `pass@1` (`50/120`, `0` feedback) as unmatched turn/feedback budgets alongside apples-to-apples `1`-turn `pass@1 = 40/120` (`33.3%`; SFT-only diag `42/120 = 35.0%`). Enforced anti-overclaim guards inside `verify.py`. |
| **P2-1** | **CLOSED** | Tightened `src/wc_spec/actgra_lora.py:122,138` `nullspace_leak` to FP64 (eliminating Hopper TF32 matmul floor; synthetic CPU check `6.24e-09 < 1e-6`), labeled `L15_q_proj` (`live_module_bench`) vs `L15_down_proj` (`analytical_formula_only`) in `infra/modal_stage3_gemma31b.py`, and reconciled module-bench/analytical scope + live PEFT gradient-checkpointing VRAM (`66.047 GB`) + bench TF32 leak (`3.99e-05`/`4.31e-05`) in `REPORT.md`. |
| **P2-2** | **CLOSED** | Clarified `G8` `P3` `PrefixHoistCache` standalone synthetic-KV benchmark scope (GRPO ran full forwards) and `50`-iter timing (legacy key `*_20iters_ms`) in `REPORT.md` & `INDEX.md`; derived `bytes_copied` programmatically from `data_ptr_equal and stride0_zero` and renamed keys to `*_50iters_ms` (`bench_iters: 50`, `bench_scope`) in `infra/modal_stage3_gemma31b.py`. |
| **P2-3** | **CLOSED** | Relabeled `289,519` as `train+generation tokens accounted` in `REPORT.md` (`§4`) & commented exact sum in `infra/modal_stage3_gemma31b.py:2182`, disclosing omitted retention/ref-precompute/Riccati/probe tokens (conservative `5.9242 J/tok`). |
| **P2-4** | **CLOSED** | Added `_sample_history_unique()` in `infra/modal_stage3_gemma31b.py` and `_dedupe_history_sampled()` in `scripts/score_stage3_31b.py`, removed ONLY the verbatim duplicate tail step-3 dict (`13` lines) in `results.json` (`0` measured values altered; `steps_completed = 3` intact), and enforced strict step uniqueness in `verify.py`. |
| **P2-5** | **CLOSED** | Masked `step_ent` by `keep_mask` in `infra/modal_stage3_gemma31b.py` for future runs and disclosed in `REPORT.md` (`§3.2`, `§5` `G6`) that live Round 03 passed unmasked full-mean completion entropy (`0.0000`, so protected subset was identically `0.0000` and `HALT_GOODHART` holds). |
| **P2-6** | **CLOSED** | Added `k1_verified_precedence_zeros`, `measured_trajectories`, `measured_contractive_count`, and `measured_mean_rho_hat` tracking to `infra/modal_stage3_gemma31b.py` and disclosed in `REPORT.md` (`§3.3`) the `40` `k=1` structural zeros inside `108/120` / `0.1435` (`68/80 = 85.0%` contractive, implied measured `mean_rho_hat ≈ 0.2153 < 0.618` across `80` measured trajectories). |
| **P2-7** | **CLOSED** | Disclosed `1` SFT+GRPO training run (`seed=42`) evaluated across `3` held-out benchmark-generation seeds `[42, 1337, 2026]` and unpaired one-sided Fisher exact test over `120` paired tasks (`pass@1` exact `3.36e-08`, stored `0.0` at 6-dp, reported `p < 1e-6`) in `REPORT.md`, `INDEX.md`, and `simulated_submission/`. |
| **P2-8** | **CLOSED** | Scoped `G7 PASS` in `REPORT.md` (`§3.3`, `§5`) to `7/7` R5 + `0/5` FP + `36/560` live triggers (`0` FP on verified) while explicitly noting the `>= 3.0 pp` unguarded-control drop check is deferred with Arm 2; added `"unguarded_control_drop_check": "DEFERRED_WITH_ARM2"` in `scripts/score_stage3_31b.py`. |
| **P2-9** | **CLOSED** | Documented `8/8` manifest integrity shards vs `5/5` training-bearing contamination-scanned shards (`9,026` statements; `3` non-training auxiliary shards excluded from training loaders) in `src/wc_spec/stage3_data.py` and `REPORT.md` (`§3.1`, `§5` `G2`). |
| **P2-10** | **CLOSED** | Added `parse_constant=_reject_constant` rejecting `NaN`/`Infinity` and non-silent fail-closed `repo_src.is_dir()` + live generator FP check in `verify.py` (both covered by in-memory R5 controls). |
| **P2-11** | **CLOSED** | (a) Fixed R02b `K=2` Wilson CI upper bound `24.4 -> 24.3` in `REPORT.md:18` (verified in `verify.py`); (b) disclosed `149/200` SFT steps (`time_cutoff_hit = True`, cosine LR `1.365e-5`) in `REPORT.md:50`; (c) documented reserved `T4 riccati_max_length=3072` unused status in `src/wc_spec/lean_prompts.py` & `REPORT.md`; (d) added mid-sequence `BOS=2` sanitization + `_check_gemma4_bos_strict` re-check to `_extract_pooled_h` (`h0/h1/h2`) in `infra/modal_stage3_gemma31b.py` and disclosed post-run scope in `REPORT.md` `G4`. |

---

## 2. Deterministic Verification Evidence (CPU-Only)

- **`aletheia mutate` (`verify.py`, `--workers 4 --timeout 15 --max-mutants 0 --json`):**
  - `--test-cmd "...python3 -I -B {target} --test"`: **`PASS`** (`61/61` killed, `0` survived, **`100.0%`**, `null_mutant: passed`, `truncated: false`)
  - `--test-cmd "...python3 -I -B {target}"` (zero-arg): **`PASS`** (`61/61` killed, `0` survived, **`100.0%`**, `null_mutant: passed`, `truncated: false`)
- **`3x -I` Bit-Identical Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `8/8` Scripts):**
  - `experiments/round_03_gemma31b_stage3/verify.py`: `PASS` (`3bbd38082b20202e3e5076a634aaeffe94f512ed40dc63e54323fdacf7b5f824`, `564 B`, `RC=0/0/0`)
  - `experiments/round_01_day1_sft_baseline/verify.py`: `PASS` (`d780ce74...`)
  - `experiments/round_02_day2_offline_grpo_p4_repl/verify.py`: `PASS` (`497cfdbe...`)
  - `experiments/round_02_scale_ladder/verify.py`: `PASS` (`0573ba7e...`)
  - `tests/test_spec_v1.py` (`07239925...`), `tests/test_spec_synth_v2.py` (`60b39a03...`), `tests/test_spec_converge_v3.py` (`de9b202d...`), `tests/test_spec_portal_harden.py` (`5b4a1a49...`): **ALL `4/4` PASS (`RC=0/0/0`)**
- **`aletheia audit-check`:**
  - `experiments/round_03_gemma31b_stage3 --scripts .../verify.py --safety-scan --include-host-hygiene --strict-ancestors`: **`PASS`** (`0` findings, `r4_scripts_passed=1/1`, `pycache=0`, `safety=0`)
  - Full `wc-spec` repo `--safety-scan --include-host-hygiene`: **`PASS`** (`80` files, `0` findings, `pycache=0`, `safety=0`)
- **`scripts/check_submission_readiness.py`:** **`PASS`** (`errors=[]`, `weights_in_git=0`, `readiness_scope=structural_schema_and_manifest_parity_not_live_3seed_retrain`)
- **Dynamic `G10` & ActGRA CPU Controls:** `evaluate_g10_artifact_contract` positive `PASS` (`weights_in_git=0`, `estimated_bf16_adapter_mb=171.49`, `free_vram_headroom_gb=54.039`, `results_json_bytes=28929`) + `3/3` fail-closed negative controls tripped `FAIL`; `GaugeWhitenedActGRA.post_step` FP64 `nullspace_leak=6.24e-09 < 1e-6`.

---

## 3. Artifact SHA-256 Manifest (`main@dfaac9edc93d`)

| File | SHA-256 |
|---|---|
| `experiments/round_03_gemma31b_stage3/verify.py` | `6e1e733b79051b06897b8b43ee4082d5ab36ef2c3bdadbd1e7279a6aa8a84341` |
| `experiments/round_03_gemma31b_stage3/REPORT.md` | `578aabc1339c91bf2294916401ffe15d5e60e12322086d84d338da568dbdeb8d` |
| `experiments/round_03_gemma31b_stage3/results.json` | `1458c85ee2a19965d6894acbd93373937a569b1dd916203b479c2d9ac23425ea` |
| `scripts/score_stage3_31b.py` | `774ae1120d3c4ad7de563f8f9faafe8ac95eed055b0f79731a71936abbc3b14d` |
| `scripts/check_submission_readiness.py` | `5e29975597bb33122f05ebcaf2121370f0fb564766f3e6604598dd993239e7a6` |
| `simulated_submission/submission_ft_lean.yaml` | `687685aeb336b1c9f4621daa4e5b80eaceb82670cae4448a34e7ddbace5df489` |
| `experiments/INDEX.md` | `83aa4528637b415256e753278c6f5b377b2b3be5a422288981432a981545e48b` |
| `README.md` | `23e10cb09de11c050d0bec7a8a7c88e77d6588cd1a38df0b524e17865c9b1d62` |
| `infra/modal_stage3_gemma31b.py` | `395161aa999d9c4504682a15e5ea6c6a5a2ea132a635749c7e1be45fa39a9a72` |
| `src/wc_spec/actgra_lora.py` | `20c4b3748345d540b5953507b8ac7cf49f56937e61dac70e4daf8410da64cda9` |

- **GPU Re-Check Needed:** None for R2 CPU audit sign-off (`0` live GPU measurements altered); post-run code fixes in `modal_stage3_gemma31b.py` (masked entropy, 50-iter P3 keys, Riccati BOS check, measured-trajectory stats) and `actgra_lora.py` (FP64 leak metric) take effect automatically on the next Round-04 GPU run.
