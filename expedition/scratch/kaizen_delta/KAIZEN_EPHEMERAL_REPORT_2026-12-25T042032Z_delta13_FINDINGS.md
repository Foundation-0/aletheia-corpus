# Kaizen Ephemeral Delta Report (`kaizen-delta-13`)
- Window: `2026-12-24T23:05:35Z` -> `2026-12-25T04:20:32Z` (stale vs spawn `#8304` `06:04:41Z`; `62/62` files, `new_files_truncated=false`, `0` edits, `$0.00`, `0` GPU).
- Verdict: **`STALE_MANIFEST_REAUDITED` (no fresh `kaizen_mechanical_sync.py` manifest arrived in `>60s` wait; `kaizen-delta-12` `#8299` already audited `04:20:32Z`).** Incremental audit caught 1 factual `[8,4,4]` vs `[8,7,2]` error, 1 `KG-335G-3` boundary drift, 1 `diag_b` GDP W4 blind spot, and confirmed 2 prior follow-ups already resolved.

## Ranked Findings (Non-Duplicate Delta Over `kaizen-delta-12`)

### 1. `[HIGH]` Stale Delta Manifest (`1h44m` Behind Spawn `#8304`) — Sync Not Run
- Evidence: `cartography/kaizen_delta_manifest.json` mtime `2026-12-24 22:20:33 -0600` (`generated_utc=2026-12-25T04:20:32Z`, `17,104 B`), unchanged across `06:04:46Z..06:05:44Z`; no `kaizen_mechanical_sync.py` process running. Post-`04:20:32Z` artifacts (`#8300..#8303`, `PI_INBOX` `LPI-340`/`LPI-341`, 5 active external workers + GPU probe PID `83933`) are outside this manifest and intentionally unswept.
- Next action: Run `kaizen_mechanical_sync.py` once active workers settle, then spawn the next `kaizen-delta` against the fresh `generated_utc`.

### 2. `[HIGH]` `[8,4,4]` vs `[8,7,2]` Parity-Repair Error Missed by `kaizen-delta-12`
- Evidence (contradiction inside the 62-file delta):
  - `scratch/sprint_dec24/eim1_opus56_analysis/verify_deep_interweaving.py:306-307` (`S2.parity_fix_is_not_844`, PASS) and `EIM1_OPUS56_DEEP_SYNTHESIS_AND_WHYPEEL.md:167,252` prove appending a parity bit to the 112 non-codeword Wedding Vow vectors yields lines in **`[8,7,2]`** (`d_min=2`), with **zero** vectors in extended Hamming **`[8,4,4]`**. `math0_pr_body.md:13` (`math0#326`) already ships the corrected `[8,7,2]` claim.
  - Still mislabeled as `extended [8,4,4]` (and code comment asserts odd parity `sum(x8)%2==1` belongs to even-weight `[8,4,4]`!): `kg335g_probe/probe_kg335g_dual_whypeel.py:1424-1448,1565,1576`, `EIM1_DUAL_SET_WHYPEEL_AND_CONVERGENCE.md:23,60,133,141,148`, and `eim1_opus56_analysis/EIM1_DUAL_SET_WHYPEEL_PURE_MATH.md:94`.
- Why it matters: `U-5` marks `EIM1_DUAL_SET_WHYPEEL_PURE_MATH.md` ready for `math0` Post 05 reuse; leaving `[8,4,4]` there would re-introduce a falsified statement.
- Next action (not patched silently to preserve `SHA256SUMS` & `#8293` digests): Relabel `[8,4,4]` -> `[8,7,2]` odd-parity coset in those 3 files and regenerate `kg335g_probe/SHA256SUMS`.

### 3. `[MED]` Cross-Delta Convergence: `diag_b` GDP Outliers Outside Blueprint §2 `uniq_top6` Scope
- Bare form (`u_g = peak / second_peak`, dimensionless zero-slack uniqueness): transfers unchanged from `Qwen2.5-1.5B` `down_proj` (`+11.67 pp` pin6L, `EIM1_DUAL_SET_WHYPEEL_AND_CONVERGENCE.md:20`) to real `Dory 2.0 4B` (`dory2_stage1a/DORY2_STAGE1A_METRICS.json` `diag_b_kg335g2_outlier_uniqueness`):
  - `L10.mixer.down_proj`: `max_uniq_ratio=2838.72x` (median `1.5435x`).
  - `L0.mixer.out_proj` (`linear_attention`): `max_uniq_ratio=264.73x`; `L18.mixer.z_proj` (`linear_attention`): `max_uniq_ratio=120.07x` (`uniq_top6_all_layers=[10,0,18,21,3,5]` vs `hdiag_mse_top6_all_layers=[36,39,51,34,31,29]`).
- Gap: `DORY2_GAUGE_REPAIR_AND_FT_BLUEPRINT.md` §2 applies `uniq_top6` only to the 23 `mlp.down_proj` matrices, keeping `L0.out_proj` and `L18.z_proj` in W4 (`1,068.89 MiB` group).
- Concrete check: Test promoting `L0.out_proj` + `L18.z_proj` to W8 in a controlled equal-byte ablation against `down_proj`-only pinning.

### 4. `[MED]` `KG-335G-3` Topology Drift & `KG-335G-1` Stale Header
- `EIM1_DUAL_SET_WHYPEEL_AND_CONVERGENCE.md:21,106` claims cyclic Sturmian `R` needs `I/O` changes; `DORY2_GAUGE_REPAIR_AND_FT_BLUEPRINT.md:191` catches that `GGAGGGGAGGGAGG` (`[4,3,4]`) already fits original `I/O`, while `probe_kg335g_dual_whypeel.py:1024-1052` needlessly mutated `I` to `GGAGGGAG`. Real Dory `diag_e` confirms `r_block_cyclic_gdp_gaps=[3,3,5]`, 5-GDP seam rel-delta `0.76859` vs 3-GDP `0.43384` (cos `0.834761` vs `0.931605`).
- `dory2_sm86_kernels/dory2_fast_draft.py:3,303,314,557,561,748` docstrings still headline `KG-335G-1` 1-bit loop exit (falsified on real Dory `diag_d`: `direct_margin` `97.31%@2.17` / `99.54%@2.49` beats `margin+1bit` `96.56%@2.57` / `99.15%@2.74`; `dm2/dm3_pos_frac=0.589/0.579`). Next action: Deprecate `KG-335G-1` exit docstring on next kernel revision (current `SHA256SUMS` `13/13 OK`, `kg335g_probe/SHA256SUMS` `3/3 OK`).

### 5. `[LOW]` Prior Follow-Ups Closed, PRs Open/Mergeable & Ledger Gap
- **Already resolved (no action):** `ext_worker_run.py:69` and `devin_ro_config.json:4,6` already default to `"swe-2-1"` (with `resolve_model` mapping `"fusion" -> "swe-2-1"`); `dory2_stage1a/__pycache__/` no longer exists (`no pycache`).
- **PRs verified (`gh pr view` `06:05Z`, all `OPEN`/`MERGEABLE`):** `Foundation-0/math0#326` (`c511501`), `math0#325`, `aletheia-corpus#6`, `Moissanite-Labs/weft#534`, `weft#536`.
- **Ref-count bug confirmed:** `repos/math0` `rev-list HEAD --not --remotes --count = 0` (`feat/bala-supercongruence-classification`), `--branches = 1`, vs manifest `unpushed_commits.math0 = 8` (active `opus4_aletheia_systems` PID `33256` owns fix; untouched).
- **Subledger gap:** `DORY2_GAUGE_REPAIR_AND_FT_BLUEPRINT.md:198` flags reconciling the Modal Phase-1 `$2.50` subcap (`$0.1443` left in `COMPUTE_CREDITS.md:15-20`) against the proposed `$1.80` Dory H200 reallocation before spend.

## Untouched / Scope Boundaries
- `0` edits to plugin files, ledgers, crystals, hashed artifacts, `aletheia-s168-velocity-engine` (active PID `33256`), `AGENTS.md`, `kaizen_mechanical_sync.py`, or GPU (active PID `83933`). `new_files_truncated=false` (`62/62` within `04:20:32Z` manifest).
