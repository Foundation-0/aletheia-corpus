# Kaizen Ephemeral Delta Report (`kaizen-delta-11`)
- Window: `2026-12-24T21:24:13Z` -> `2026-12-24T23:05:35Z` (`new_files=328`, `new_files_truncated=false`, `board_msgs=12` `#8279..#8290`, `inbox_new=2` + `LPI-338` at `23:06:00Z`, `prs_updated=3`, watermark updated by mechanical sync, `$0.00` spend).
- Ledger edits applied per `#8291`: `cartography/PI_IDEAS_LEDGER.md` (`+LPI-338`), `cartography/COMPUTE_CREDITS.md` (`smoke + v1..v6` Modal spend), `cartography/KAIZEN_CHANGELOG.md` (`kaizen-delta-11`).

## Ranked Findings

### 1. `[HIGH]` SOP-26 OOM Prevention Guard: Live Probe Bounded, Plugin Rule Missing
- Evidence (live): PID `3660738` (`scratch/sprint_dec24/kg335g_probe/probe_kg335g_dual_whypeel.py`, `safe_open` per-layer streaming + `gc.collect()` at L562/678/691/802/871 + L1646 `peak_rss_mib < 3072.0`) runs in `run-p3660738-i3619594.scope` with `memory.max=6442450944` (`6 GiB`), `memory.swap.max=0`, `oom_kill=0`, RSS `1.21–1.47 GiB`. However, cgroup `memory.peak=5755232256` (`5.36 GiB`, **90% of cap**) from mmap/page-cache of `safetensors`.
- Evidence (systemic gap): `grep` across `$HOME/.gemini/config/plugins/aletheia-research/{rules,skills}` found no `MemoryMax` / `systemd-run` / streaming-`safetensors` requirement (only older single-loader Rule 20).
- Why it matters: Two terminal-scope `systemd-oomd` kills already hit (`#8290`: `18.7G`, `24.8G+27G swap`); larger shards can still trip `6 GiB` cgroup OOM via mmap page cache.
- Next actions (SOP-26 3-way): **A (rec):** Add persistent `streaming safetensors + systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0` rule + reusable wrapper in plugin rules/scripts. **B:** Copy-and-close shard reader / `madvise(MADV_DONTNEED)` after each layer to cap page-cache growth. **C:** Process `RLIMIT_AS` limit (caution: breaks `safetensors` mmap; avoid unless reading raw streams).

### 2. `[HIGH]` CrystalSpec `v6` Modal Spend Logged + Phase-1 Cap Near Exhaustion
- Evidence: `scratch/sprint_dec24/modal_stage1_full_qwen3_4b_v6.log:50,56,281-298` (`ap-mJxPryuUL88pg9sv12Tlef`, `277.3s`, **`$0.401290`**) finished `status=FAIL`: `wt2=1.1227x > 1.10x`, `c4=1.0929x` (PASS), `golds_q=143.5s` (`n=64` vs BF16 `90.4s`), aborted at `budget[usd]: golds_f:done accrued $0.4013 > $0.4`. Combined with `SOP27_WHY_PEEL_V4_V5_STAGE1.md:10-17` (`1349.9s / ~$1.9544`), Phase-1 Modal spend is **`$2.3557 / $2.50`** (**`$0.1443` left**; Modal `$32.6443 / $35.00`; war chest `~$126.83`).
- Next action: Updated `cartography/COMPUTE_CREDITS.md`. Before any `v7` Modal launch, pass `$0` local `KG-337A` single-pass GEMV gate (`golds_q <= 18s`) or obtain PI approval to raise the `$2.50` Phase-1 Modal cap.

### 3. `[MED]` `H4` Brand Token Leakage in Pure-Math Blog Draft
- Evidence: `scratch/sprint_dec24/eim1_opus56_analysis/EIM1_DUAL_SET_WHYPEEL_PURE_MATH.md:28` names `verify_eim1_opus56.py` and `Eim1Opus56Candidates.lean` (`0` hits for `claude`/`anthropic`/`sonnet`, `1` line hit for `opus56`).
- Next action: Replace/rename `opus56` script/Lean references before publishing into `Foundation-0/math0` (`LPI-338`).

### 4. `[MED]` Unshipped Work, Open PRs & Tracker Drift
- Corpus public flip verified (`CORPUS_PUBLIC_SHIP_RECEIPT.md:1-37`): `Foundation-0/aletheia-corpus#6` (`OPEN`, `MERGEABLE`, `19c481811c39`, `private:false`/`public`, `#5` `CLOSED`, all `20/20` >5MB NUL-header blobs `hits=[]`).
- Open PRs verified: `Foundation-0/math0` `#325/#324/#322/#321/#320` (`OPEN`, `MERGEABLE`); `Moissanite-Labs/weft#531` (`OPEN`, `MERGEABLE`, CI Dependabot/PyYAML fix).
- Uncommitted / unpushed: `scratch/sprint_dec24/math0_eim1_blog_wt` (`LPI-338`) holds untracked `content/blog/05-eim1-*.md`, `site/js/heroes/golden-clock.js`, `studies/eim1-pisano-clocks-and-waiting-duality/`, modified `scripts/test_heroes.js`. Local `scratch/sprint_dec24/wave2/exact` (`df1c3bc`, 1 ahead) + 22 other scratch checkouts + `repos/{aska-optifab,proven-commons-mission,siliconcordat-warp}` (`no-u` branches) remain unpushed.
- Tracker drift: `EXPERIMENTATION_QUEUE.md` (`24/25` WIP) & `UPSTREAM_PR_QUEUE.md:730` logged `LPI-336` (swapping out `LPI-333`), **but `LPI-337`/`KG-337A..D`, `LPI-338`, `LPI-335b/c`, and `verification/AUDIT_LOG.md` (mtime `14:03`) have no rows yet**. Added `LPI-338` to `PI_IDEAS_LEDGER.md`.
- Next action: Review/merge ready PRs (`aletheia-corpus#6`, `math0#324/#325`, `weft#531`); commit/PR `math0_eim1_blog_wt` after `01..04` inline refactor; backfill queue/audit rows as `WIP<=25` frees slots.

### 5. `[MED]` Cross-Thread Convergences (Bare-Form Verified) & 1 Drop
1. **`HalfShift` lag-pair index (`Daughter` `A4` <-> `Neutrino-2` `SuffixAutomaton` + `Tier-1`):** `DAUGHTER_SITE_FORENSICS.md:16,64,187,198` (`PostBlock_Shift_Ptr`, `r=64`, `0.258%` params, `15x` lower `ind` NLL) vs `NEUTRINO2_COLLIDER_EXCAVATION.md:146,176` (`SuffixAutomaton` + `Tier-1` shortlist). Check (`KG-337B`): ablate learned `A4`, deterministic `SuffixAutomaton`, and their union on `rare_zipf` + JSON copy under `0`-mismatch greedy verification.
2. **Launch-bound `M<=8` GEMV vs `G6` split-K crossover (`Neutrino-2` <-> `CrystalSpec v6`):** `modal_stage1_full_qwen3_4b_v6.log:56` (`golds_q=143.5s`, `B=1`) instantiates `NEUTRINO2_COLLIDER_EXCAVATION.md:104,138,146` (`mmv-fv5.cu` 1-kernel `ncols_dst=1..8` vs 2-kernel split-K `G6` for `M>=16`). Check (`KG-337A`): local `sm_86` crossover sweep `M in {1,2,4,8,16,32}`, parity `<=1e-3`.
3. **Train-vs-eval gauge mismatch (`Dory 2.0` `last_loop` KV <-> `CrystalSpec v6` `H_diag` token-0 sink):** `DORY2_PORTAL_EXCAVATION.md:123` (loop-1 `Q` attending loop-4 `K,V` -> `52/220` timeouts) shares the bare failure mode with `v6` `WT2=1.1227x` vs `C4=1.0929x`. Check: measure `cos(K_train, K_eval)` / norm shift along the exact mismatch axis (`L19/L26/L33` cross-loop; `t=0` vs `t>=1` `down_proj`) before retraining.
4. **DROP (non-equivalent operator):** `Dory 2.0` `GDP` (`beta=sigmoid(b) in (0,1)`, `det(A_t)>0`, `LPI-336`) excludes 1-step Householder sign flips; do NOT merge with `weft#529` `F_2` parity-flip XOR codes unless `beta` is relaxed to `(0,2)`.

## Coverage Note
- `new_files_truncated=false` (`328/328` accounted for). Raw scraped caches (`neutrino2_raw/`: `172`, `dory2_raw/`: `103`) were audited via top-level reports/DAG headers rather than read line-by-line; `EIM1_OPUS56_INDEPENDENT_ANALYSIS.md` read head-60L only; `UNVERIFIED`: `probe_kg335g_dual_whypeel.py` final exit/RSS (still running at report time).
