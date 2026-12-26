# Kaizen Ephemeral Delta Report (`kaizen-delta-9`)

Window: `2026-12-24T19:27:29Z` -> `2026-12-24T20:07:52Z` (`kaizen_delta_manifest.json`: `89` files, `0` new commits, `2` inbox, `3` board msgs, `1` PR updated, `new_files_truncated=false`). Plus `#8264` (`LPI333_WEIGHT_TRAIN_NEON.md`, `20:11Z`) checked strictly for `LPI-333/333b` convergence. `kaizen_watermark.json` untouched.

## Ranked Findings

1. **`HIGH` | `CrystalSpec` Phase-1 wires KILLED `T1` + CPU-only device bugs**
   - Evidence: `phase1_modal_crystalspec/w4_manifold_drafter.py:188-252,320` vs `PHASE0B_V2_Q2_STRIPED_RECEIPT.md:40-48` & `PHASE1_PATCH_RECEIPT.md:25`.
   - `T1` regressed `Qwen2.5-1.5B` WT2 PPL `+5.78245%` (`Holm 2.575e-20`, `{0,21,22}`) and `+3.50273%` (`Holm 2.376e-7`, `{0,6,10,21,22}`), yet `build_q2_banks` still calls `quantize_q2_turing` (tested only vs RTN MSE). Also `:210` (`G_rot = torch.eye(k)`) and `:250` (`blk = torch.empty(n, 128, dtype=torch.uint8)`) default to CPU while `codes`/`q_perm` sit on `w.device` (CUDA crash), `:173-178` `hadamard_128()` is CPU-only, and `:240` drops off-diagonal Hessian blocks.
   - Next action: keep `--target-mode w4` only until `quantize_q2_turing` is replaced by fixed-order `H_128` GPTQ (or gated behind a WT2/C4 flag) and `:210,:250` pass `device=w.device`.

2. **`HIGH` | Post-receipt hash drift & unlogged `$0.0242` Modal smoke run**
   - Evidence: `PHASE1_PATCH_RECEIPT.md:45-55` vs live SHAs; `modal_stage1_smoke.log:292,314,445,503-517`.
   - 4/10 files drifted after `19:55:39Z`: `modal_stage1_app.py` (`aa1c82fe->8d51af66`), `stage1_runtime.py` (`ef283ffa->62dfbba2`), `triton_w4_h200.py` (`69ba4653->87bbe319`), `w4_manifold_drafter.py` (`a46df65c->bed3fd21`). Modal smoke `ap-EBHABmfVrLR4hLJlNKnYQt` spent **`$0.02416`** (`16.69s`, `1943 J`), yet `HOUSEKEEPING_SYNC_RECEIPT.md:14` lists Modal `$0.00` spent. Smoke also emitted `"status": "PASS"` while `tau_2x2.delta_lock.pass=false` (all 4 cells `1.0`, `delta_lock=0.0`).
   - Next action: re-run `test_phase1_r4_cpu.py` + `preflight_gate.py`, update `PHASE1_PATCH_RECEIPT.md` SHAs, record `$0.0242` in `COMPUTE_CREDITS.md`, and label smoke `status` separately from `delta_lock.pass`.

3. **`MED` | `select_q2_islands` shifts objective inside constrained knapsack**
   - Evidence: `phase1_modal_crystalspec/w4_manifold_drafter.py:341-355` vs `OPUS56_PURE_COMB_MATH_REPORT.md:8`.
   - Good: calls gap-certified `qpbo.solve(inst)` (avoids `33/500` raw-persistence trap). Issue: `:349` puts Lagrange shift `lam = effs[k]` into `c_i = lam - eff[i]` inside a `sum x_i <= k` knapsack, which penalizes picking `< k` items unless `sum x_i == k` is forced.
   - Next action: compare `lam = 0` vs `lam = effs[k]` on `gateA.json` before `Qwen3-4B` island selection.

4. **`MED` | Missed convergences (`LPI-333/333b` x `CrystalSpec` x `math0#324`)**
   - **(4a) Outlier-column split (`LPI-333b` <-> `T1`):** `LPI333_WEIGHT_TRAIN_NEON.md:86-90` (`S_mag` `+39.8%` vs `S_W4` `+23.3%` KL on unrotated `W4_bulk` via tok-0 loud cols; `S_W4` `+63.8%` vs `+10.1%` on `H_128`-isotropic `Q2_bulk`) shares the bare mechanism behind `PHASE0B_V2_Q2_STRIPED_RECEIPT.md:40-48` (`T1` WT2 `+5.78%` vs C4 `-1.45%`). Check: score `KG-333-P1` with `|h_j|*||dW_Q2||` (incl. tok-0) and gate on WT2 and C4 separately. Also ensure `H_128`-rotated proxies invert `H_128^T` before `P=I` byte-range harvest.
   - **(4b) Budgeted supermodular harvest (`math0#324` <-> `LPI-333b`):** `qpbo_knapsack_exact.py` (`min sum c_i x_i + sum I_{ij} x_i x_j` s.t. `sum w_i x_i <= B`) transfers unchanged from `CrystalSpec` islands to `LPI-333b` byte-budgeted FP16-into-`Q2` restore. Check: run `qpbo.solve` with byte weights `w_i` instead of unary top-10% thresholding in `KG-333-P1`.
   - **(4c) `LPI-333` `ASTRA` vs `NEON`:** Complementary: `ASTRA` (`:121-131`) killed single-donor embedding screening (`lambda e_6`) and framed paired `1.5B-Inst - 1.5B-Base -> 0.5B-Base` stability (`v_l <= 0.25`); `NEON` (`:49-65`) verified `Q_proc` `99.6%` on untied `Qwen3.5-9B` + U-shaped interior `GL(d)` decoherence (`L0 +0.357`, mid `0.0035`).

5. **`MED` | Unpushed verified work & incomplete >5MB corpus audit**
   - `scratch/sprint_dec24/wave2/exact`: **1 unpushed commit** `df1c3bc` (`feat/field-and-repair-bounds`, S5 obstruction + C5 gap -> `Foundation-0/exact-obstructions.git`).
   - `publish/aletheia-s168-velocity-engine`: **2 unpushed commits** (`e7fbbec`, `26f3c71`, `feat/claims-lock-and-planted-faults`, ahead 2 / behind 53) + 4 dirty files.
   - `~/Projects/wc-showcase`: **1 unpushed commit** `0d014bb` (`feat/wc-multimodal-highn-dec11`, 63,124 live events).
   - `math0`: PR #324 (`687d25e`) **is pushed, OPEN, `MERGEABLE`, CodeQL 3/3 `SUCCESS`**. `publish/math0` (`5f96622`) is on `origin/feat/round5-camail-alphaxiv-math` (1 ahead of `origin/main`, 0 local-only commits; manifest `unpushed_commits.math0=8` appears stale/overcounted).
   - `aletheia-corpus`: `corpus_history_audit_v3_fast.log` (`secret_hits=0` across `79,185` blobs `<= 5 MB`) left `2,688` >5MB objects unaudited; `fast_corpus_over5m_audit.py` has no `corpus_history_audit_v3_over5m.log`. Historical `.envrc` (`7188c80339f4`) is `0` bytes (benign). `phase0b_v2_q2_striped/banks.pt` uses `1.3 GB` scratch.
   - Process: 3 Opus solver `.py` files (`diophantine_wave_scheduler.py`, `weighted_tree_stopping_exact.py`, `qpbo_knapsack_exact.py`) are byte-identical triples across `opus56_pure_comb_math/`, `phase1_modal_crystalspec/`, and `math0-pr-comb-exact/` (add SHA parity check in `preflight_gate.py` so future edits cannot silently diverge).

## What Was Clean
- `lpi333_stage1_probe/SHA256SUMS`: `9/9 OK`.
- `opus56_pure_comb_math/` == `phase1_modal_crystalspec/` across all 3 embedded exact solvers.
- `math0#324` (`687d25e`) pushed and all 3 CodeQL checks green; `LPI-333` / `LPI-333b` verified CPU-only (`$0.00`).
