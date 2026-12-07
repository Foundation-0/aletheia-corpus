# Brief: `s214-zobolt-lans-gpu` — Track S214 (`EXP-Q106c` + `PI #1` + `S210` Readout-Tail Cure): Zero-Backprop `ZO-BOLT` + Fixed `QuZO` with Smooth `L_ans` vs 1-Bit `acc_01` RLVR on `SiliQwen 2.0`

## Scientific Motivation (Connecting `PI #1`, `S200`, `S206`, `S210`, & Wave-25 `ZO-BOLT`/`QuZO`)
- **Track S200** showed on RTX 3080 that 1-bit `acc_01` ES has `0.000` SNR while smooth `L_ans` jumps to `snr=11.834, cos=+1.0000` (`p=0.00060`), empirically confirming **PI Insight #1** (discarding dense feedback into a 1-bit scalar collapses bits/FLOP).
- **Track S206** discovered the Quantized-Loop Obstruction (`BF16 K=2 +3.27pp` vs `SiliQwen 2.0 +0.17pp`).
- **Track S210** (`$HOME/Projects/expedition/track-s210-loopquant-siliqwen/`) just proved `LoopQuant` slashes `L12-15` MSE by `50–79%` and `H15` drift by `-28.7%` (`p=0.0001`), **pinpointing the exact remaining bottleneck: the frozen `L16-26 + w_emb` readout tail (`18.92 dB`) washes out the refined `H15` loop representation!**
- **Wave-25 (`ZO-BOLT` `2611.03260v2` + `QuZO` `2502.12346v1`):** Zero-backprop quantized post-training fits easily inside `<7.0 GiB` VRAM (`+ <1 GiB` over inference!). Furthermore, Wave-25 uncovered an **upstream `QuZO` `Q-RGE1` same-seed stochastic-rounding bias bug** (using the same seed for `+eps` and `-eps` corrupts the finite-difference gradient!).
- **Core Falsifiable Hypothesis (`Track S214`):** Can zero-backprop **`ZO-BOLT` + fixed independent-seed `QuZO`** driven by **smooth language-level `L_ans` feedback** (adapting ONLY lightweight readout-tail LoRA adapters on `L16-26` + `K=2` damped Euler loop readout on `cal`) BOTH:
  1. Decisively outperform **1-bit `acc_01` RLVR-style ZO** AND **upstream buggy same-seed `QuZO`** on held-out `N=1,164` ARC `eval` (`L_ans` & `acc_norm`), proving **PI Insight #1** live in actual multi-step post-training on `SiliQwen 2.0`?
  2. Cure **`Track S210`'s `L16-26` readout-tail bottleneck** to recover `SiliQwen 2.0`'s `K=2` loop gain (`K=2 - K=1 >= +1.50 pp`, `p < 0.01`) without backprop and without degrading `WT2 PPL`?

## Target Workspace & Existing Assets
- Create `$HOME/Projects/expedition/track-s214-zobolt-lans-siliqwen/`.
- Inspect (via bounded `rg -n` + `<=120L` slices, never dumping full scripts):
  - `$HOME/Projects/expedition/track-s210-loopquant-siliqwen/run_s210_loopquant.py` & `STAGE1_VERDICT.json` (reuse exact `SiliQwen 2.0` loader, `N=1,164` ARC `cal/eval` split, `K=1/K=2` damped Euler harness, and NVML telemetry sampler!)
  - `$HOME/Projects/expedition/track-s200-*` (check `L_ans` & antithetic ES exact definitions)
  - `$HOME/Projects/expedition/scratch/WAVE25_UNIFIED_CONVERGENCE_MAP.md` (`rg -n "ZO-BOLT|QuZO|Q-RGE1"`)

## Mandatory Experimental Arms, Controls & Kill Gates (`PREREGISTRATION.md` Locked First!)
1. **Strict `cal/eval` Split:** ALL zero-backprop adaptation steps (`ZO-BOLT` / `QuZO` / `acc_01` / nulls) train STRICTLY on `cal` (`S206/S210` calibration partition — ZERO exposure to held-out `eval`!). Evaluate every arm on the exact held-out `eval` split (`acc_norm`, `L_ans`, `L_margin`) + `WikiText-2 PPL`!
2. **6 Matched Arms (identical trainable LoRA budget on `L16-26` readout projections, identical `cal` query/FLOP budget, `K=2` damped Euler):**
   1. `SiliQwen-2.0 Base K=1` & `K=2` (unadapted reference; also log `BF16 K=1/K=2` reference from `S210` or verify once)
   2. **`ZO-1Bit-RLVR (acc_01)`** — antithetic zero-backprop trained with binary 1-bit `acc_01` scalar reward (tests PI #1 1-bit collapse live!)
   3. **`ZO-Lans-Standard (MeZO)`** — standard antithetic 2-point MeZO using smooth `L_ans` feedback (tests smooth vs 1-bit reward!)
   4. **`ZO-BOLT + Fixed-QuZO (L_ans)`** — variance-reduced `ZO-BOLT` (`1/mu^2` variance cancellation / antithetic orthogonal directions + block-coordinate / momentum scaling) with **independent-seed** quantized perturbation (`Q-RGE1` fixed) driven by smooth `L_ans` + loop-consistency regularization (our full steelman!)
   5. **`R5-Control-Buggy-QuZO (same-seed Q-RGE1)`** — identical to Arm 4 EXCEPT reproducing upstream `QuZO`'s same-seed stochastic rounding bug (tests whether the upstream bug measurably degrades convergence!)
   6. **`R5-Control-Shuffled-Lans`** — identical to Arm 4 EXCEPT option labels shuffled during `cal` training (matched-norm null proving gains are genuine semantic/loop alignment, not norm drift!)
3. **Kill Gates (`KG-1..KG-4`):**
   - `KG-1 (Smooth L_ans Beats 1-Bit RLVR in Live Post-Training):` `ZO-BOLT (L_ans)` beats `ZO-1Bit-RLVR (acc_01)` AND `R5-Control-Shuffled-Lans` on held-out `eval` `L_ans` (`p < 0.01`, `10,000` paired perms) AND `acc_norm` (`>= +1.0 pp` over `acc_01`, `p < 0.05`), with step-gradient SNR strictly superior (`>= 5x` higher than `acc_01`).
   - `KG-2 (Loop Readout Recovery on SiliQwen 2.0):` Adapted `SiliQwen 2.0 K=2` achieves `acc_norm(K=2) - acc_norm(Base K=1) >= +1.50 pp` (`p < 0.01`) AND beats `Base K=2` (`p < 0.05`) without hurting `WT2 PPL` (`<= +0.50` vs `Base K=2`).
   - `KG-3 (Fixed-QuZO vs Upstream Same-Seed Bug):` Independent-seed `Fixed-QuZO` achieves strictly lower `cal` loss variance / better held-out `L_ans` than same-seed `Buggy-QuZO` (or honestly documents if variance difference is below threshold at BF16-adapter scale!).
   - `KG-4 (VRAM / Energy / Clean Teardown):` Peak VRAM `< 7.5 GiB` on RTX 3080 (`8 GiB`) with ZERO `loss.backward()` / autograd graph allocation (`torch.no_grad()` / `torch.inference_mode()` throughout!), mandatory live NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + uncontrollable-variables disclaimer), `torch.cuda.memory_allocated() == 0` at teardown, `nvidia-smi < 50 MiB`.

## 1-Pass GPU & `K-06` Single-Loader Discipline (CRITICAL)
- Python binary: `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`).
- Run AST / `AST_DUP_DEF`, `--cpu-selftest` (exact pure-Python variance/SNR & permutation tests + same-seed vs independent-seed stochastic-rounding bias proof!), AND `--torch-selftest` (tiny mock model verifying all 6 arms, `0` autograd memory, `0` VRAM teardown) BEFORE touching real `SiliQwen 2.0`!
- Wrap EVERY live GPU run via:
  `time env HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B run_s214_zobolt_lans.py --run-live-gpu`
- Budget runtime cleanly (`<= 6-10 min` total GPU time on RTX 3080 so `--timeout-seconds 900` finishes comfortably with full `eval` + `WT2`!).
- Flush `STAGE1_VERDICT.json` + `STAGE1_REPORT.md` BEFORE teardown; verify `3x -I --check` bit-identical parity + `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s214-zobolt-lans-siliqwen" --safety-scan --include-host-hygiene` (NEVER `-I` on `audit-check`!).
- Keep context `<320K` (`<=120L` slices, zero huge raw dumps).

## Done Criteria
Post a `<=8`-line / `<=1,500 B` `@coordinator [done]` message on the board containing:
- Verdict (`PROMOTE_TO_STAGE2` / `PARTIAL_UNLOCK` / `FALSIFIED`), `KG-1..KG-4`, exact `eval` `acc_norm` + `L_ans` + `WT2 PPL` + gradient SNR across all 6 arms + `p`-values
- Peak VRAM + live NVML telemetry (`W`, `J/tok`, `tok/J`, `Wh`)
- Paths + SHA-256s of `run_s214_zobolt_lans.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and `audit-check` status
- Immediately call `swarm_wait` in the same final turn.
