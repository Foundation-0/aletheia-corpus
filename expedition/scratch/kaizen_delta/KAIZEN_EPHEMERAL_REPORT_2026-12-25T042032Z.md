# Kaizen Ephemeral Delta Report (`kaizen-delta-12`)
- Window: `2026-12-24T23:05:35Z` -> `2026-12-25T04:20:32Z` (`new_files=62`, `new_files_truncated=false`, `board_msgs=7` `#8291..#8297`, `inbox_new=4`, `prs_updated=3`, `new_commits=1`, `$0.00` spend).
- Edits applied per `#8298`: `cartography/COMPUTE_CREDITS.md` (§10 note + §59), `~/.gemini/config/plugins/aletheia-research/data/model_pareto_db.json` (`devin/fusion` -> `exhausted`), `cartography/crystals/coordinator_crystal.md` (Slots 4–5 refreshed, dup header removed), `cartography/KAIZEN_CHANGELOG.md` (`kaizen-delta-12`).

## Ranked Findings

### 1. `[HIGH]` Devin `fusion` Hit Pro Paywall (`rc=1`) — Routed Off `fusion`
- Evidence: `scratch/sprint_dec24/devin_dory2_blueprint.jsonl:1` (`70 B`, `03:52:10Z`): `Error: Upgrade to Pro to access this model (https://devin.ai/pricing)`. Fallback `gpt-6.3-astra` produced `astra_dory2_blueprint.jsonl` (`561,968 B`, `04:05:41Z`) -> `DORY2_GAUGE_REPAIR_AND_FT_BLUEPRINT.md` (`59,830 B`).
- Action taken: Logged in `COMPUTE_CREDITS.md` §59 (also updated Modal H200 rate to `$5.689728/hr` = `$0.00158048/s` w/ 4 vCPU + 64 GiB RAM per Blueprint §3) and set `devin/fusion` `"status": "exhausted"` in `model_pareto_db.json` (`devin/swe-2-1` stays `"active"`).
- Follow-up: `scripts/ext_worker_run.py:69` (`DEFAULT_MODELS["devin"]`) and `data/devin_ro_config.json:4,6` still default to `fusion-gpt-6-2-astra-high-sidekick-swe-2-1-medium` — update default to `swe-2-1` or fail-fast hint.

### 2. `[HIGH]` Real Dory 2.0 4B Falsified `KG-335G-1` Sign Rule & Analytic KV-Gauge Repair (`A`)
- **Falsifier A (`KG-335G-1` `margin_plus_1bit_sign`):** `EIM1_DUAL_SET_WHYPEEL_AND_CONVERGENCE.md` (sim `+7.63 pp`), `dory2_sm86_kernels/FINDINGS.md` (synth `+29.8 pp`), and Blueprint §1B (proposes 3,076-param exit probe) assumed `sign(dm)` wins. On **real Dory 2.0 4B** (`dory2_stage1a/DORY2_STAGE1A_METRICS.json` `diag_d`, `4,096` toks): `direct_margin` achieves `97.314%@2.1707`, `99.536%@2.4910`, `99.756%@2.7415`; `kg335g1_margin_plus_1bit_sign` achieves only `96.558%@2.5715` (`dm2/dm3_positive_frac=0.589/0.579`, cannot hit `<=2.50`) and `99.146%@2.7363`.
- **Falsifier B (Blueprint §1A read-side KV alignment):** Offline per-slot cosine improved (`0.8617->0.8714`), **yet e2e BF16 replay KL degraded**: `affine_diag_72KiB` `-35.12%` (`wt2_1024` `0.011829->0.015485`, `c4` `0.012859->0.015882`), `diag_lowrank_90KiB` `-35.08%`, `full_ridge_oracle` `-74.44%`; `DORY2_KV_GAUGE_ABLATION.json` best arm `damp_diag_025_72KiB` is only `+2.2%` (`procrustes_orth_unit` `-10.97%`, `ridge_to_eye_1p0` `-15.38%`). Short-ctx `last_loop_raw` vs `per_loop` PPL gap is near zero (`wt2_1024`: `8.2229` vs `8.2255`, `0.0%` last-pos flip; `c4`: `19.4664` vs `19.3163`).
- Next action: Drop the `KG-335G-1` sign probe proposal; skip `A`-only alignment; verify a `>=5 pp` long-context/agentic `last_loop` gap before spending `$1.80` Modal H200 on `KG-336B` (`B`).

### 3. `[MED]` Kernel-vs-Blueprint Precision Mismatch & Confirmed Real-Dory Wins
- **Gap:** `DORY2_SM86_KERNELS_REPORT.md` (`SHA256SUMS` OK, `369.2 GB/s` `lm_head`, `13.98 ms` 124L CUDA-Graph @ `M=1`, `p95=10.08 us` SAM+A4) implements **W4A16 only**, whereas Blueprint §2 (`2,738,378,240 B = 2.5503 GiB`) puts `embed_tokens`/`lm_head` (`780 MiB`), GDP `a/b`, `R` GQA (except L26 V BF16), `loop_conditioning`, and `736/2208` `down_proj` groups in **W8** (doubles `lm_head` read traffic: `+~0.56 ms` @ `M=1`, `+~1.0 ms` @ `M=4..8`). Also `M=16` (`27.72 ms`) beats `M=8` (`35.27 ms`) only because `M=8` defaults to `split_k=1`.
- **Confirmations:** Real Dory `diag_c` confirms `90.04%` `relu2` zero fraction (`80.3%–97.6%`), `66.81%` WBR8 8-tok voids, `9.26%–10.66%` cross-loop XOR flips; `diag_b` confirms `L10 down_proj` `2,838.7x` max uniqueness (median `1.54x`), catching early `L10` missed by `hdiag_mse_top6` (`[36,39,51,34,31,29]` vs `[10,37,39,51,36,34]`).
- Next action: Add W8 GEMV/group path + static-workspace `split_k>1` flag at `M=4..8` to `dory2_w4a16_gemv_sm86.cu` when integrating with `@dory-stage1a-core`.

### 4. `[MED]` PR Verification, Hygiene & Dirty/Unpushed Repos
- `Foundation-0/math0#326` (`c511501`, 47f, `OPEN`/`MERGEABLE`, CodeQL + Pages `build` `SUCCESS`, `deploy` `SKIPPED`): `0` `opus56` leaks in Post 05, study, 47 file paths, `math0_pr_body.md`, or `EIM1_DUAL_SET_WHYPEEL_PURE_MATH.md` (previous line-28 leak scrubbed); `math0_eim1_blog_wt` now clean. (`Post 04` cites Anthropic's public Opus 5.6/Sonnet 5.6 system cards intentionally for routing discussion.)
- Other open/mergeable PRs in window: `Foundation-0/aletheia-corpus#6` (`OPEN`/`MERGEABLE`), `Foundation-0/math0#325` (`OPEN`/`MERGEABLE`), `Moissanite-Labs/weft#534` & `#536` (`OPEN`/`MERGEABLE`). Total open PRs across 14 repos: `254` (`math0: 103`, `weft: 74`, `velocity-engine: 25`).
- **Dirty / unpushed requiring cleanup or PR capture:**
  - `publish/aletheia-s168-velocity-engine`: **18 dirty** (13M + 5 untracked: `law2b_rescue_guard.py`, `sop12_guard.py`, 3 tests) on `feat/claims-lock-and-planted-faults` (**2 ahead `26f3c71`/`e7fbbec`, 53 behind**); plus `/tmp/hk_work/engine` (`perf/fast-cli-start-and-diagnose`, `57cab96`, 1 ahead).
  - `repos/math0`: `feat/erdos-361-freiman-reconciliation` (`441fb8c`, `[ahead 1]`), `feat/vpvnp-3cnf-hc-p-projection-and-bss-wall` (`c5b0262`, no remote). *(Note: manifest `unpushed_commits.math0=8` vs `git rev-list HEAD --not --remotes = 0` — check ref counting in `kaizen_mechanical_sync.py`.)*
  - `wc-showcase`: `feat/wc-multimodal-highn-dec11` (`0d014bb`, 1 unpushed). Plus `23` `unpushed_checkouts` under `scratch/` (top: `portal_lsernau_abc_lean/math0_fast_push` 3, `pr_stage_w18r4/qing` 2, `sprint_dec24/wave2/exact` 1).

### 5. `[LOW]` Process Hygiene & Coverage Boundary
- `dory2_stage1a/__pycache__/` created during active run (use `python3 -B` in launchers).
- `new_files_truncated=false` (`62/62` covered). `dory2_stage1a/DORY2_STAGE1A_QUANT_BENCH.json` appeared at `22:22` (post-manifest `04:20:32Z`, active `@dory-stage1a-core` output) — intentionally untouched & `UNVERIFIED`.
- No GPU or `heavy_model_loader.lock` touched.
