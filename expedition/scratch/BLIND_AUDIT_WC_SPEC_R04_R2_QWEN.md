Audit complete. All files inspected read-only; every P1/P2 target traced to exact code/JSON/doc lines, prior-round anchors and reference modules cross-checked, and residual gaps confirmed. Report follows.

---

# R2 Confirmation & Regression Audit — Round-04 T2-Recovery Bundle

## 1. Scope & Exact Slices Read

**Core bundle** (`experiments/round_04_t2_recovery/`):
- `PREREGISTRATION.md` 1–65 (full; unchanged pre-exec lock, loss band at :39)
- `REPORT.md` 1–103 (full)
- `results.json` 1–450, 451–900, 901–1350, 1351–1378 (full; 1378 lines incl. trailing LF)
- `verify.py` 1–222, 223–365, 366–815, 816–1135, 1136–1212 (full)

**Supporting code/tests/docs/manifest:**
- `infra/modal_round4_t2_recovery.py` 1–450, 451–900, 901–1350, 1351–1800, 1801–2250, 2251–2700, 2701–2722 (full)
- `scripts/score_round4_t2_recovery.py` 1–342, 343–792, 793–1045 (full)
- `src/wc_spec/stage3_data.py` 1–215, 618–1067, 1068–1238 (full Round-04 + shared context)
- `src/wc_spec/lean_prompts.py` 1–450, 451–531 (full)
- `tests/test_round4_t2_recovery.py` 1–295 (full)
- `experiments/INDEX.md` 1–13, `README.md` 1–107, `simulated_submission/submission_ft_lean.yaml` 1–83, `scripts/check_submission_readiness.py` 1–172, `pyproject.toml` (full)

**Unchanged references (regression check):**
- `actgra_lora.py` 1–148, `prefix_hoist_cache.py` 1–141, `riccati_halt.py` 1–450/451–562, `anti_goodhart_gate.py` 1–450/451–774, `eval/fresh_lean_gen.py` 1–450/451–728, `eval/lean_oracle.py` 1–450/451–900/901–1029 (full)
- Prior rounds: `round_03_gemma31b_stage3/results.json` (anchors/curriculum/TF32 leak), `round_02_scale_ladder/results.json` (7/15/20 winner), `round_01`/`round_02` bundles via INDEX/grep.

**Hygiene greps:** `/home/`, `ghp_`/`github_pat_`/`hf_`/`sk-`/PRIVATE-KEY across bundle → **0 hits**; weight-extension glob across repo → **0 files**. Authentic measurements preserved: `38/51/48/60`, T2 `3/8/4`, T4 `12/14/15`, `+0.21 pp`, `$3.7444`, `46.365 GB`, NVML `356.7119 Wh`/`432.54 W`/`5.9020 J/tok` (results.json + REPORT + verify physics re-derivation all agree).

## 2. P1 Closure Matrix

| ID | Status | Evidence (file:line) |
|---|---|---|
| **P1-1** | **CLOSED** | `stage3_data.py:1222-1238` 3-tuple guard (`escape_breach`/`insufficient_active_groups`/`time_guard`+`True`); `modal:1729-1738` entry elapsed/limit + `entry_time_cutoff_hit→grpo_time_cutoff_hit`, telemetry `2467-2471`; `score:653-666,832-833` raw `time_cutoff_hit:false` + `scope=loop_only_live_r04_entry_guard_patched_post_run`; `verify.py:64-73,563-585` cross-check + R5 `bad_grpo_time_scope:1075`, `phase_b_active_steps_not_time_guard:1005`; `REPORT.md:63`; `tests:107-127` |
| **P1-2** | **CLOSED** | `modal:464` `riccati_pool_max_length=2048`, cfg `2697`; untrimmed lens/flags `2196-2200`, counts `2632-2645`; `score:281-296` dynamic (`rho_hat=0.0`@2048→`VALID`), legacy `299-318`; `verify.py:75-98` `_expected_riccati_validity`; results `truncation_max_length:768`+`source:legacy…`, `non_k1…:null`; R5 `bad_riccati_2048_*:1087-1090`; `tests:212-256` |
| **P1-3** | **CLOSED** | `verify.py:707-768` G5 re-derived from `phase_a_sft`/`phase_b`/`config`/`hardware_and_cost` (qr/leak/rcos, `eta_cap=weft_eta_max/adapted_layers`, `max_eta_post<=cap+1e-9`, `init_max_qr/leak<=max`, history, `min_act_red>=70`, bench `L15_q_proj`, headroom/VRAM/NVML) == `g5[...]`; R5 controls `1099-1123` cover every enumerated clause. *(Residual: `init_max_step0_b_abs` unchecked → Finding 4)* |
| **P1-4** | **CLOSED** | `stage3_data.py:666-745` fail-closed `G2_UNPARSEABLE_SIGNATURE:718` + per-shard `G2_SHARD_LINE_COUNT_MISMATCH:724` (6/6); launcher `manifest_check`; `score:727` `all_6_shards_line_complete`; `verify.py:684` + R5 `bad_g2_lines_incomplete:1100`; `tests:178-205` both failure modes |
| **P1-5** | **CLOSED** | `stage3_data.py:877` `enforce_clean_qrat_context: bool = True`, counters `912-913,1068-1072,1209-1210`; `tests:166-176` strict+exempt; `REPORT.md:55` + `INDEX.md:13` (`fragment-filtered [non-QRat]`) disclose live 78-QRat exemption; `verify.py:296` pins "were exempted from `_is_clean_lean_context(ctx)`" |

## 3. P2 Closure Matrix

| ID | Status | Evidence (file:line) |
|---|---|---|
| **P2-1** | **CLOSED** | `modal:1753-1754` `grpo_peak_alloc_gb=None` + `rollout_peak…`; `score:835-839` carried-over scope; results `66.209` scoped; `verify.py:578-583`; `REPORT.md:63` |
| **P2-2** | **CLOSED** | `score:843-846` `ran:false`+`scope=duplicated_phase_a_sft_phase_b_skipped`+`grpo_vs_base…:null`; `verify.py:603-606`; results retention block |
| **P2-3** | **CLOSED** | `modal:627,1377` `_check_gemma4_bos_strict(f_ids)`; `score:743` scope; `verify.py:702-705`; `REPORT.md:92` |
| **P2-4** | **CLOSED** | `score:246-274` dedicated `r1_forb_ax` bucket (R1 w/o R4); results `r1_forbidden_axiom:0`; `verify.py:613-614`; `tests:259-272` |
| **P2-5** | **CLOSED** | `REPORT.md:58` `10,944x` (3.989e-05/3.645e-09=10943.8→10,944); `verify.py:298` needle; R03 leak `round_03/results.json:637` |
| **P2-6** | **CLOSED** | `REPORT.md:46` `~360` from `590/1,957`×149 steps + "R03 did not log per-step `tier_seen_in_steps`"; R03 curriculum `results.json:674,681` |
| **P2-7** | **CLOSED** | `REPORT.md:43` provenance header (sealed R03 `passed_task_ids` ⋈ `generate_multiseed_benchmark`); R03 anchor `verify.py:455-458` |
| **P2-8** | **CLOSED** | `submission_ft_lean.yaml` `notes`/`limitations`/`extra.round04_status` (G5/G9 FAIL, pinned R03); `verify.py:356-361` parity; readiness schema intact (`check_submission_readiness.py:54-92`) |
| **P2-9** | **CLOSED** | `verify.py:52-61` `type(val) is int`; `_int_eq/_int_gt/_int_ge` on headline/R5/rollout/taxonomy/riccati-counts/NVML/gates; bool R5 `1044,1099,1103,1116,1123`. *(Residual bare-`==` on by_tier/by_seed/by_subfamily/G9-drop_pp → Finding 1)* |
| **P2-10** | **CLOSED** | `score:324-342` fixed-point (digit-crossing safe, raises on non-convergence); `verify.py:829` `results_json_bytes==len(raw)`; R5 `bad_g10_bytes:1127`; `tests:275-288` |
| **P2-11** | **CLOSED** | `verify.py:223-365` needles: delta-pp, Fisher p, `50/120 (41.7%`, `138/138`, `9,326`, `1,700/1,700`, Phase-A/B/retention/behavioral/G8/G10 cells, `10,944x`, all 20 subfamily keys (`324`), R1 disclosures |
| **P2-12** | **CLOSED** | `REPORT.md:67` `82/82`; `lean_prompts.py:410-414` raises `ValueError`; `modal:2086-2092` fail-closed; `verify.py:615-616` |
| **P2-13** | **CLOSED** | `REPORT.md:55` loss-band deviation (`PREREGISTRATION.md:39`) + `pre_grpo_entropy_probe {"ran":false}`; `verify.py:580,300-303` pins probe; loss `.5f` needle `281` |
| **P2-14** | **CLOSED** | `stage3_data.py:889` "approximately around these targets" (softened from "exact") |
| **P2-15** | **CLOSED** | `modal:2086,2618` scope key+comment; `verify.py:617-618,305`; `REPORT.md:67` |
| **P2-16** | **CLOSED** | (a) `modal:721-722,778` TF32-off parity + live `True` disclosed `REPORT` G8; (b) `702,706-710,789` alloc-delta+`data_ptr` fail-closed; (c) `2708` `WC_SPEC_OUT_DIR`/`.local_runs`, 0 home paths; (d) `lean_prompts.py` generic V2 T4, v1 bit-identical (`tests:51-52`), live wording disclosed `REPORT.md:55` |

## 4. Regression / New Findings

All are minor **[P2]**; none alter authentic hardware measurements, none are fail-open on the headline/gate counts, and the sealed R04 artifact verifies cleanly.

- **[P2] Finding 1 — Residual bool-as-int type gap (adjacent to P2-9 scope).** `verify.py:485-497` (by_tier), `513-516` (by_seed), `529-532` (by_subfamily), `804-810` (G9 `t2_k2_passed`/`pass1`/`k2`/`drop_pp`), and `92` (legacy `measured_non_k1_mean_rho_hat == 0.0`) still use bare `==`. A JSON `false` smuggled into a 0/1-valued subfamily count, `turn2_rescued=1`, `drop_pp=0.0`, or `rho_hat=0.0` would pass (`False==0`/`False==0.0`). Headline 38/51/48/60 and all gate counts are `_int_eq`-protected, so no measurement falsification — type-hygiene residual only. `_expected_riccati_validity` `h1_t/h2_t` (`verify.py:84-85`) likewise lack `type is int`.
- **[P2] Finding 2 — Riccati truncation boundary off-by-one.** `modal:2272` counts non-k1 prompt truncation with `untrimmed_lens[i] >= riccati_pool_max_length`, while `modal:2200` defines `truncated_flags` with `> max_length`. A prompt of exactly `max_length` tokens is untruncated yet counted as truncated. Fail-safe direction (over-counts → `INVALID` rather than `VALID`/`PARTIAL`); narrow edge case.
- **[P2] Finding 3 — Latent scorer/verifier source-string contract gap.** `score:301` legacy-cfg branch emits `truncation_max_length_source="config_riccati_pool_max_length"`, which `verify.py:98` rejects (`unsupported … source`). Only reachable for mixed artifacts (raw lacks telemetry but cfg carries `riccati_pool_max_length`); unreachable for sealed R04 (cfg lacks key → 768 legacy branch) and normal post-patch runs (launcher always emits telemetry → `emitted_by_launcher`). Fail-closed, not fail-open.
- **[P2] Finding 4 — `init_max_step0_b_abs` not re-derived by verify.** Present at `results.json:831` (`0.0`); `verify.py:728-729` checks only `init_max_qr_orth_err`/`init_max_nullspace_leak`. Launcher enforces `max_step0_b==0` fail-closed at init, so the authentic value is guaranteed; verify simply omits re-checking this one emitted `init_max_*` field.

**No [P0] or [P1] findings.** No unchecked `_check` path lacks an R5 control among the enumerated G5 clauses; strict parser (`verify.py:108,152`) rejects NaN/Inf/duplicate keys, so no `isfinite` gap; no hardcoded value contradicts dynamic re-derivation (doc needles match re-derived data; `p=0.177`/`50/120`/`10,944x` are consistent pinned constants). Reference modules (`actgra_lora` FP64 leak, `riccati_halt` k=1 sentinel/anti-doom 5+7, `anti_goodhart` 6+18, `lean_oracle` 14+3, `fresh_lean_gen` 20 subfamilies/seeds) and prior-round anchors (R02b 7/15/20, R03 40/44/53/55, T2 k2=1) are intact and cross-consistent. GPU-vs-CPU scope honest; zero secrets/host-paths/weights.

## 5. Final Verdict

All **5/5 P1** and **16/16 P2** remediation targets are genuinely and fail-closed closed, with authentic measurements preserved and full doc/JSON/code parity. The regression hunt surfaced only four minor [P2] residual/latent issues (type-hygiene bare-`==`, a fail-safe truncation boundary off-by-one, a fail-closed latent source-string contract gap, and one unchecked `init_max_*` field) — none falsify measurements or break the sealed bundle.

VERDICT: PASS
COUNTS: P0=0 | P1=0 | P2=4
