# Brief: opti-r5-cal-selector-h200 (`Foundation-0/wc-opti` Round 05 — Live `1x H200` Test of `D^* = Sigma^{1/4}|W|^{-1/2}` + Calibration-Frozen Per-Projection Selector + Fused FP32-Exact Triton `D^* ⊗ U_64`/`Had.16.3` w/ Thue-Morse Co-Timing)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first.

## Goal & Scientific Hypothesis (`SOP-11b` Push-First Team Collab!)
Combining THREE breakthroughs just landed today:
1. **`EXP-SIGMA-QUARTER-OPTIMALITY`** (`157` Pure-`Init` Lean thms): Proved exact Lagrange optimum **`D^* ∝ Sigma^{1/4} |W|^{-1/2}`** (`D^* < Sigma^{1/4} < Id < Sigma^{1/2}` on correlated weights!) and exact `g16`/`g64` block-commensurability split (`S14+Had.16.3` for `g16` subgauss/heavy INT4, `S14+Id` for `g16` heavy-tailed NVFP4 spikes, `S14+U_64` for `g64`).
2. **`@43therean`'s `Foundation-0/wc-opti#4` (`scripts/paired_round04_rotation.py`, merged `394b3522`):** Proved Round 04's ONLY `G6` failure (`qwen3_14b NVFP4_g16` `+0.0001952`) came from ONE outlier dipole (`L2_gate_proj` `+0.018186` / `-10.21 dB` SQNR; excl. `gate_proj`, `g16 = -0.0014404` WIN!).
3. **`EXP-P393-P395` (`84` Pure-`Init` Lean thms):** Proved **Thue-Morse (`ABBABAAB`)** palindromic co-timing annihilates BOTH linear AND quadratic GPU thermal drift identically (`0/1`)!

## Execution Plan (`Foundation-0/wc-opti/experiments/round_05_sigma_quarter_selector/`)
1. **Sync cleanly first:** Run `git -C "$HOME/Projects/wc-opti" pull --ff-only` if clean (or work in an isolated clone `$HOME/.cache/aletheia-snaps/wc_opti_r05/wc-opti` so zero race with `ship-sigma-q-team`! Use isolated clone `$HOME/.cache/aletheia-snaps/wc_opti_r05/wc-opti`, pull latest before pushing!). NEVER touch `experiments/round_01..04/`. Verify `isPrivate == true` on `Foundation-0/wc-opti`.
2. **Preregister FIRST (`PREREGISTRATION.md`, SHA-256 locked BEFORE any GPU run!):**
   Define explicit kill gates (`G1..G7`), matched nulls, and R5 negative controls across 3 tight, high-EV arms on ALL THREE cached models (`Qwen3-14B`, `gemma-4-26B-A4B-it`, `gemma-4-31B-it` on Modal Volume `wc-spec-scale-cache` — `$0` re-download!):
   - **Arm A (`D^* = Sigma^{1/4}|W|^{-1/2}` vs `Sigma^{1/4}` vs `Id` vs `Sigma^{1/2}` + `Had.16.3` vs `U_64` on Real `14B/26B/31B` Held-Out Layer-Output MSE):**
     Across deterministic stratified layers (explicitly including `L2_gate_proj` & `L2_down_proj` on `Qwen3-14B` + early/mid/late `q/k/v/o/gate/up/down_proj` across all 3 models!), with **strictly disjoint** calibration (`cal_prompts`) and held-out evaluation (`eval_prompts`, SHA-256 verified disjoint!), compare under **BOTH `NVFP4_g16` AND `NVFP4_g64` AND `INT4_g64`**:
     - `Id`, `S14+Id`, `D_star+Id`, `S14+Had.16.3`, `D_star+Had.16.3`, `S14+U_64`, `D_star+U_64`, `S12+U_64` (overshoot check!).
     - Test falsifiable hypothesis **`G1`/`G2`**: Does `D^* = Sigma^{1/4}|W|^{-1/2}` outperform `Sigma^{1/4}` on correlated real weights, AND does **`Had.16.3`** beat **`U_64`** on `NVFP4_g16` while **`U_64`** beats **`Had.16.3`** on `NVFP4_g64`/`INT4_g64` (live H200 verification of `EXP-SIGMA-QUARTER`!)?
   - **Arm B (Calibration-Frozen Per-Projection Selector — Fixing `@43therean`'s `L2_gate_proj` Dipole with ZERO Eval Leakage!):**
     For each projection independently, select the winning operator from `{Id, S14+Id, D_star+Id, S14+Had.16.3, D_star+Had.16.3, S14+U_64, D_star+U_64}` using **ONLY `cal_prompts` MSE**, freeze the map (`cal_selected_map`), and evaluate on **strictly held-out `eval_prompts`**!
     - Measure BOTH **`rel_out_l2`** AND **`SQNR (dB)`** AND **per-layer win count** (directly adopting `@43therean`'s PR `#4` feedback!).
     - Test **`G3`/`G4`**: Does the calibration-frozen selector beat `Id` AND beat fixed `S14+U_64` across **`3/3` models** on **BOTH `NVFP4_g16` AND `NVFP4_g64`** — specifically protecting `Qwen3-14B L2_gate_proj` cleanly (zero `-10 dB` SQNR collapse!)?
     - Include **Shuffled-Selector Null** (randomly permuting `cal_selected_map` across layers — must degrade!) AND **Oracle Eval-Selected Upper Bound** (explicitly labeled as ceiling / leakage diagnostic so generalization gap `cal_selected - oracle` is transparently quantified!).
   - **Arm C (FP32-Exact Fused Triton `D^* ⊗ U_64` & `D^* ⊗ Had.16.3` Kernel + Thue-Morse `ABBABAAB` Co-Timed H200 Benchmark + Steady NVML — Recovering R04 `G3`!):**
     - Fix Round 04's `G3` dual failure (`0.015526 > 1e-5` BF16-vs-FP32 drift AND `0.870x` standalone bandwidth):
       1. Implement **FP32-accumulated Triton fused scale+rotate (`y = (x * d) @ U_64` and `y = (x * d) @ Had.16.3`)** verifying **`max_abs_err <= 1e-5` vs FP32 reference** (`G5`!) AND **`BF16 ortho = 0.0`**.
       2. Benchmark fused `D^* ⊗ U_64` & `D^* ⊗ Had.16.3` vs unfused two-pass (`scale` then `cuBLAS GSR-64` / `Block-H16`) on realistic `14B/31B` shapes (`M in {2048, 8192}, K in {5120, 14336}`) using **Thue-Morse (`ABBABAAB`) palindromic co-timing** (`P393`!) + **steady-window NVML** (`W`, `tok/J`, `G6`/`G7`!).
3. **Local CPU Preflight FIRST (`0` local GPU!):**
   - Build clean Modal runner + standalone offline `verify.py` + `test_round5.py` (strict JSON `type(x) is int`, `-0.0` guard, zero bare `assert`s, `r4=2/2`, `>=18` R5 negative controls, full Table `0..6` & prose parity check, `3x -I -B` bit-identical, single-thread BLAS, RSS/wall to `stderr`).
   - Run `--cpu-selftest` locally before touching Modal!
4. **Single Clean Modal `1x H200` Run (Hard Cost Cap: `$2.00` / `<=20 min`!):**
   - Mount `wc-spec-scale-cache` (RO) + `wc-opti-cache`, save immutable `round5_modal_raw.json`, verify clean GPU teardown (`<50 MiB`), log exact wall time & Modal USD cost.
5. **Fast Hygiene -> PUSH STRAIGHT TO `Foundation-0/wc-opti` `main` (`SOP-11b` Push-First Team Collab!):**
   - Write `{PREREGISTRATION.md, REPORT.md, results.json, round5_modal_raw.json, verify.py, test_round5.py, modal_round5_h200.py}` honestly tagging `[PRE-AUDIT / TEAM-OPEN]` (reporting ALL wins AND any honest `FALSIFIED` gates!), update `experiments/INDEX.md` & `README.md`.
   - Pass fast integrity gates: `3x -I -B`, `aletheia mutate --max-mutants 0` (`100%` target on `verify.py`), `audit-check --safety-scan --include-host-hygiene --prereg-check` (`0` findings, `WEIGHTS=0`, `PYCACHE=0`), `0` diff on `round_01..04/`, `pytest` PASS.
   - `git pull --rebase` & standalone `git push origin main`, post crisp 5–8 line link-only comment on `Foundation-0/wc-opti#2` mentioning `@43therean`, delete temp clone (`SNAP_GONE=1`), and write `$HOME/Projects/expedition/scratch/WC_OPTI_R05_RECEIPT.md`.

## Done Contract
Zero local GPU, bounded RAM (`nice -n 10`). Call `post_message` (`<=8L`, `<=1500 B`, `[done]`, headline metrics Arm A/B/C, `L2_gate_proj` fix result, Modal USD, commit SHA, `mutate` + `audit-check` receipts, receipt path + SHA-256) and `swarm_wait(since=<head>)` in the SAME final turn.
