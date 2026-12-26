# KAIZEN_DELTA_30 — Post-Compaction Epistemic Delta Audit

- **Window:** `2026-12-26T07:02:25Z` -> `2026-12-26T08:06:56Z` (`board_head_seq=8427`, `new_files_truncated=false`)
- **Counts:** `95` delta files (`95` in `scratch/sprint_dec24`: `door2_zeta_record`, `dory2_crystalspec_v2`, `ml7_door1b_dory`, `qwen4_arch_genesis`, `KAIZEN_DELTA_29.md`), `0` new commits, `0` new inbox, `0` PR updates, `370` open PRs.
- **Scope:** Read-only audit of `cartography/kaizen_delta_manifest.json` and cited delta files (`WEIGHTS=0` confirmed across all 3 active scratch dirs). Zero GPU/Lean calls, zero repo/ledger edits, zero pushes/PR actions. Note: `zeta24-replay.service`, Dory v2 build (`run_v2.sh` waiting), and `arch-genesis-neon` are in-flight.

## Ranked Findings

### 1. [P1 · Process Deadlock / GPU Starvation] `HEAVY_LEAN_CONFLICT` Serializes 0%-GPU Lean Against RTX 3080
- **Evidence:** `dory2_crystalspec_v2/guard_first.log:1` hit `ERROR[HEAVY_LEAN_CONFLICT]` on `pool_lean_slot_0_of_2.lock` (PID `24861`, `zeta24-replay.service`, `0%` GPU, capped at `MemoryMax=3980M`, `23 GiB` host RAM free on `31 GiB`). `build_dory_v2_astra.log` (`item_125`) lost its initial `30 min` admission window and renewed `--wait-seconds 7200` (`run_v2.sh:8`). Meanwhile `leanchecker --fresh` (`PID 30660`, `83.8%` CPU, `16.7%` MEM) has run `24m53s` with `0 B` in `live/fresh.log` (`07:43:40Z`), after `single.log` took `1354s` (`22.6 min`).
- **Why it matters:** `#8423` assumed Door 2 and GPU closers ran in parallel; in reality `host_resource_guard.py:702-709` serialized Door 1B -> Door 2 -> Dory v2, idling the RTX 3080 for `1h+` on a `3.98 GB`-bounded CPU proof.
- **Next action:** Let `zeta24-replay.service` finish untouched; for future waves, allow `--pool lean` (`MemoryMax<=4G`) to co-run with `--require-gpu-idle` (`<=6 GiB` VRAM, `--min-mem-gib 12`) in `host_resource_guard.py:702-709` whenever `available_ram >= 16 GiB`.

### 2. [P1 · Defect / Silent Fallback] Dory v2 BF16 Fold Gate (`< 1e-4`), Card Template Drift & `door1b` Import Side Effect
- **Evidence:** `dory2_crystalspec_v2/build_and_ablate_dory_v2.py:161` gates non-zero `(fold, relu)` transforms on absolute `errors['torch.bfloat16'] < 1e-4`. In `r4.log:5-6`, exact FP64 identities (`1.99e-13`, `4.55e-13`) got BF16 abs err `1.0` and `2.0` (`eligible: False`) because BF16 (~`7.8e-3` rel ULP) cannot meet `1e-4` abs error after `ReLU²` magnitudes. Lines `:501-502` will silently skip them (real `trace['x']` magnitude `UNVERIFIED`, likely triggers fallback to `EQ`). Also `card.py:149` omits `medium_effort=True` (vs `verify_v2.py:99`), and `ml7_door1b_dory/door1b_dory_close.py:9` sets `TRITON_DEFAULT_FP_FUSION=1` on import (imported by `build_and_ablate_dory_v2.py:31`) while `:1125` keeps `TemporaryDirectory(dir=ROOT)` unfixed from `KAIZEN_DELTA_29`.
- **Why it matters:** A valid exact 5-tensor fold or `α=0.15/0.25` AWQ-`ReLU²` gauge could be falsely disqualified before ablation runs.
- **Next action:** Before Dory v2 exits guard wait (or in v2.1), switch `build_and_ablate_dory_v2.py:161` to relative BF16 error (`max_err / max(1, ref.abs().max()) < 2e-2`, keeping FP64 `< 1e-12`), add `medium_effort=True` in `card.py:149`, and drop `dir=ROOT` at `door1b_dory_close.py:1125`.

### 3. [P1 · Incomplete Closeout / Claim Drift] Door 1B Missing Final Artifacts & `#8426` Chosen-Arm Mismatch
- **Evidence:** `ml7_door1b_dory/` has `results_door1b_dory.json` (`complete=True`, `peak_mib=5463`, `exit=0 B`), `report_local` (`128L`), `audit_local` (`85L`), and **`final_local` (`0 B`)**; `FINDINGS.md`, `DOOR1B_DORY_REPORT.md`, and `SHA256SUMS` do **not** exist. In JSON, `verdict=None`, `gates=None`, and `chosen="D1B_CROSS_DAMP"` (KL `0.074496`, `-34.05%`, NLL `2.293788`, prose `2.780051`, `12/12`), whereas `#8426` cites `D1B_O_DAMP` (KL `0.074679`, `-33.89%`, NLL `2.289615`, prose `2.778561`, `12/12`). `report_local:110` confirms neither arm cleared `KG-D1B-3` Holm over all 8 nulls (`O` vs `NULL_UNIF_O`: Holm `p=0.1401` KL, `0.3779` NLL; `168/168` `GEN_12` ceiling).
- **Why it matters:** Unfinalized JSON and mixed arm attribution risk propagating a failed null-gate claim into Dory v2's README/ledgers.
- **Next action:** Execute CPU-only `report_local` + `audit_local` in `ml7_door1b_dory/` to emit `FINDINGS.md`, `DOOR1B_DORY_REPORT.md`, and `SHA256SUMS`; record `chosen=D1B_CROSS_DAMP`, `O` NLL win, and `KG-D1B-3` Holm result cleanly in ledgers.

### 4. [P2 · Broken Packaging Script] `door2_zeta_record/package.sh:26` Calls Non-Existent `assemble.py --common`
- **Evidence:** `door2_zeta_record/package.sh:26` injects `(cd ..; ./prepare.sh; python3 -I -B assemble.py --common > full-basis/sources/Common.lean)` into the staged `math0` `run_checks.sh`, but `door2_zeta_record/assemble.py` (`39L`) accepts **no CLI flags** and always writes `Solution.lean`. `math0.patch` has not been generated yet. Also `live/single.log:6,12,27,33` emits 4 `Try this: [apply] ring_nf` hints (passes `validate.py:72`'s `'warning'` substring check). Public text (`README.md`, `pr-body.md`, `pr-title.txt`, `candidate.json`) is clean: `0` em-dashes, `0` `/home/`, `0` internal IDs. (`door2_zeta_opus56.log` logged `model_refusal_fallback` `claude-opus-5-6` -> `claude-opus-5-5`.)
- **Why it matters:** The generated `Foundation-0/math0` PR package's `run_checks.sh` will fail on first clean replay.
- **Next action:** Update `door2_zeta_record/package.sh:26` after Door 2 finishes so it uses a valid `--common` flag in `assemble.py` (or the parent `zeta-simple-or-double/assemble.py` if present — `UNVERIFIED`), then test `run_checks.sh` in a clean temp clone before opening the PR.

### 5. [P2 · Missed Convergences (Exact Bare Operators)]
1. **Coupled Gram/Hessian selection beats greedy marginal ranking:**
   - `door2_zeta_record/marked_search_table.json` + `README.md:9-18`: singleton `mk1 1 2` (`97.678711%`) beats `mk1 4 3` (`97.677585%`), yet given `mk1 1 3`, adding `(4,3)` (`97.67891165%`) beats adding `(1,2)` (`97.67890047%`).
   - `ml7_door1b_dory/results_door1b_dory.json`: marginal cross-family pullback (`D1B_CROSS_DAMP`) edges `D1B_O_DAMP` on KL (`-0.000183`) yet loses `+0.004173` NLL; diagonal `W_in` (`NULL_WIN_FIXED`, KL `0.093845`) loses to `NULL_RAND_O_2459` (`0.080653`).
   - *Transferable check:* compare Schur-complement residual $\|P_{\perp S} g_j\|^2$ (joint drop/add) against marginal ranking; check Dory v2's 3-of-6 outer `down_proj` pin drop (`build_and_ablate_dory_v2.py:345-353`) jointly after calibration.
2. **Moment-blind scaling on sparse `ReLU²` amplifies active outliers:**
   - `ml7_door1b_dory/results_door1b_dory.json`: `NULL_ISO_CLIP` (`H=1`, incl. `GDP_gate`) adds `+30.32%` KL (`0.147211`); `D1B_CLIP_ONLY` (`H=1` on `W_down`) adds `+0.01603` prose NLL (`2.802592`).
   - `dory2_crystalspec_v2/FINDINGS.md:11`: weight-only cubic-root `ReLU²` gauge `(c_dn/c_up)^{1/3}` is `+12.3%..+13.3%` worse on real `L24 down_proj` (`s_j^{+4}` variance amplification).
   - *Transferable check:* block any isotropic/weight-only `ReLU²` rescaling unless it beats identity (`f=1.0, α=0`) on `H`-weighted MSE and OOD prose NLL.

### 6. [P3 · Unshipped Backlog Carried Over (0 New Commits in Window)]
- **PRs unchanged:** `Moissanite-Labs/weft#560` **OPEN/MERGEABLE/APPROVED** (`06:50:38Z`, ready for PI merge review); `Foundation-0/math0#347` OPEN/MERGEABLE/REVIEW_REQUIRED (`06:28:47Z`).
- **Repos unchanged:** `publish/aletheia-corpus` still at `0476dac65` (`2026-12-25 21:50`, missing Dec 26 seals); `publish/aletheia-s168-velocity-engine` (`18` dirty, `2` head unpushed on `feat/claims-lock-and-planted-faults`, behind `53`, plus `wip/velocity-engine-snapshot-dec24` `+1`); `math0` (`9` gone-upstream branches); `quant` (`3` unpushed); `wc-showcase` (`1` unpushed); `16` scratch `unpushed_checkouts` (top: `nrdxp_grounding_necessity/checkout` `+21`). `PI_INBOX.jsonl` `LPI-364`/`LPI-365` and `SOP27` 3 line-ref updates (`:372->:390`, `:109->:100`, `:92->:78`) remain unedited (no `cartography/` files in delta).
- **Next action:** Merge-review `weft#560`, finalize Door 1B + sync corpus after Dory v2/Door 2 close, then triage `aletheia-s168-velocity-engine` and `nrdxp` (`+21`).
