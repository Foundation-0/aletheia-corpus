# Kaizen Ephemeral Delta Report (`2026-12-24T16:14:41Z -> 2026-12-24T17:11:54Z`)

- **Manifest:** `cartography/kaizen_delta_manifest.json` (`new_files=137/137`, `new_files_truncated=false`, `new_commits=0`, `prs_updated=0`, `open_prs=249`, `inbox_new=1`, `board_messages=8`, `dirty_files=40`).
- **Exclusions respected (already dispatched):** `LPI-325d` peel (`#8226`), `Moissanite-Labs/diffusion` PR (`BRIEF_DIFFUSION_PR.md`), `mpai17/ankhdjet#1` share + `LPI-325c/d/327` ledger sync (`BRIEF_ANKHDJET_SHARE_AND_LEDGERS.md`), and `aletheia-corpus` Option A PR existence.

## P0 Findings (Active Failures & Regressions)

1. **[a+d] Both `aletheia-corpus` Option A worker runs died with `Terminated.`; `SHA256SUMS` missing:**
   - **Evidence:** `corpus_option_a_hy41.log` (1.29 MB, 18 `timed out` events, repeated 30 s timeouts on 17 GB copy) and `corpus_option_a_part2_hy41.log` (542 KB, died mid-`compile_aletheia_corpus.py` at `17:11:43Z`) both end in `Terminated.`; `scratch/sprint_dec24/corpus_option_a/` has no `SHA256SUMS`. `publish/aletheia-corpus` stays 112 ahead of `origin/main` with 22 dirty files; `/home` is 75% full (240G free).
   - **Next action:** Run `compile_aletheia_corpus.py` directly/detached outside `hy4.1-flash`'s `shell_command` (timeout >600 s), verify disk headroom before duplicating 17 GB, and finish the Option A commit/push.

2. **[d] New `crystal=WARN(2/3)` regression + `coordinator_crystal.md` 4 bytes below cliff:**
   - **Evidence:** `mechanical_sync_post_compact.log` dropped `crystal=OK(3/3) -> WARN(2/3)`. `crystal_formula_check.py` fails `cartography/crystals/definition-root.md` at `35,572 B` (85L, updated `17:10:29Z`, limit `32,768 B`). `coordinator_crystal.md` is at `32,764 B` (137L — **4 B margin**).
   - **Next action:** Compact both crystals to `<26 KB` (archive older peeled records) before the next write.

## P1 Findings (Unshipped Work, Cross-Wave Transfers, Remaining Gaps)

3. **[c] Unshipped commits, volatile `/tmp` worktree, and unfixed duplicate CI:**
   - **Evidence:** `publish/aletheia-s168-velocity-engine` (`feat/claims-lock-and-planted-faults`, ahead 2 / behind 53) holds unpushed `26f3c71` + `e7fbbec` (Lean 4 `claims-lock` pinning + planted faults), **18 dirty files** (13 `M` + 5 `??`, incl. unshipped `aletheia/sop12_guard.py:478-516` `_read_tail_utf8`, `law2b_rescue_guard.py`, and 3 test files), plus live worktree `/tmp/hk_work/engine` (`perf/fast-cli-start-and-diagnose`, `57cab96`).
   - `~/Projects/wc-showcase` commit `0d014bb` (`feat/wc-multimodal-highn-dec11`, 63,124 live events) is on no remote ref and no PR (`#1..#11`).
   - `Foundation-0/aletheia/.github/workflows/aletheia-ci.yml:3-5` still triggers on BOTH `push:` and `pull_request:` (doubles 17 m `verify-r4-r5` runs on PR branches).
   - **Next action:** Port `_read_tail_utf8` + `claims-lock` / `law2b_rescue_guard`, remove `/tmp/hk_work/engine` once landed, push or archive `wc-showcase:0d014bb`, and restrict `aletheia-ci.yml:4` to `push: {branches: [main]}`.

4. **[b] Cross-wave convergences & verified bugs NOT covered by the `diffusion` PR:**
   - **`U-5` formalization gap:** `LPI-327` `D4` (`32761/20736`, stale `+25/20736`), `H:F3` (`1/2`, `w=(1,-1)` restricted to mutable diagonals = `Holder.lean`), and `D7` (`TV=1/2`, `<J,E>=1` = `Paired-RoPE` mixed difference) are unqueued for `Foundation-0/exact-obstructions` (`SchurEig/` + `PsdCorrCompletion/`).
   - **`T*` calibration gate -> `counterfactual-harness#1`:** `SOP27_WHY_PEEL_GPU_ASYNC_MCP_V3.md` showed dead semantics invert raw NLL/PPL via 40% `z_max` drop / entropy softening (`v3_nul14 11,738 < v3_act14 50,863`; exact FP16 `dense_nul14 1.76M < dense_act14 32.4M`), while 1-param `T*` flips every ranking (`5,808 < 6,420`; `10,737 < 48,272`). Port a `T*` temperature-invariance check into `counterfactual-harness/gates.py`.
   - **D4 <-> `LPI-324` bare form:** Frozen-marginal double-counting (`D4` `+25/20736` on `P=[[2,1/5],[1/5,1]]`) matches `sensor_woodbury_mcp.py:114-142` (`cov=0` on 8 correlated `hwmon` channels); rank-1 Woodbury-Schur downdate fixes both.
   - **Porting blocker & rounding error:** `qwen_v3.py:75-94` packs 64 strips into 4 planes (`896/64=14` breaks on `open-dcoder-0.5B` & `Qwen2.5-0.5B`). `SOP27_WHY_PEEL_GPU_ASYNC_MCP_V2.md:54-55` prints `B*(3x)=23.9`, `B*(1x)=119.5`, but `3.22/(0.540+0.02256*B)` gives `23.64` and `118.79` (`DIFFUSION_CONVERGENCE_LPI327_REPORT.md:133`). Note cross-repo `H128` RTN warning: `V3` (`had128_full` `6,724.9` PPL) matches `open-dcoder` `NEGATIVE_RESULTS.md:20-40` (`H128/identity KL 2.31/2.90/1.87`).

5. **[d] Remaining `claim_ledger.sqlite` & `epistemic_health_check` gaps (outside in-flight brief):**
   - **Evidence:** `weft#528` stays `NULL/NULL`; 7 rows (`LPI-322`, `LPI-323`, `LPI-326`, `counterfactual-harness#1`, `exact-obstructions#1/#2`, `quotient-lp-bounds#29`) still have `decoy_passed=NULL` (`runtime_doctor.py claims`: `verified=4 ungated=8 failed=2`, `PROBLEM` from honest GPU V1/V2 `DECOY_FAILED`).
   - `epistemic_health_check.py` `K-11 WARN`: `portal:P801` (`LPI-319` OffPolicy/sysneurobench) and `portal:P802` (`LPI-322` Taalas HC1 passive-chip suite) lack convergence/braid receipt coverage.
   - **Next action:** Record explicit `--decoy`/`--perturbation` verdicts for `weft#528` (and mark N/A or attach decoy checks for the 7 math/harness rows); write minimal braid/convergence receipts for `P801`, `P802`.

## P2 Findings (Audit (a) Tooling False Positives & Worker Waste)

6. **[a] `kaizen_mechanical_sync.py` `[gone]` false positives & `null` repo entries:**
   - **Evidence:** `kaizen_mechanical_sync.py:511` (`rev-list --count --branches --not --remotes`) reports `math0=8` exclusively from `[gone]` squash-merged local branches in `~/Projects/math0` (`publish/math0` has `0`). `REPOS:66-80` leaves `counterfactual-harness`, `exact-obstructions`, `kernels`, `weft` as `null` (not cloned at listed paths). `unpushed_checkouts=23` still includes `wave2/exact` (`exact-obstructions#2`). Positive check: `skip_corpus=T` default cut sync runtime `97.8s -> 10.6s`.
   - **Next action:** Exclude `[gone]` upstream branches at `:511`; update or drop stale `REPOS` paths; ignore squash-merged/pushed checkouts.

7. **[a] `hy4.1-flash` timeout/token burn & minor doc nit:**
   - **Evidence:** `kaizen4_systemic_fixes_hy41.log` hit 21 `timed out` events / 76 turns / 11.64M input tok (`530.8s`); `dec24_tracker_ci_sync_hy41.log` ran 63 turns / 6.67M input tok (`518.7s`). `BRIEF_LPI327_DIFFUSION_CONVERGENCE.md:20` cited wrong path `ANKHDJET_PORTAL_AND_MCP_REPORT.md` (actual: `ankhdjet_mcp_prototype/`).
   - **Next action:** Script mechanical ledger/PR-CI polls instead of delegating 60+ turn `hy4.1-flash` loops; enforce explicit shell timeouts `>=180s` for heavy file/git commands.
