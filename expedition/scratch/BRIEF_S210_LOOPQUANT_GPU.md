# Brief: `s210-loopquant-gpu` — Track S210 (`EXP-Q105a`): Curing the Quantized-Loop Obstruction (`LoopQuant` + `xllm-loop`)

## Scientific Motivation & Context
- **Track S206** discovered a sharp **Quantized-Loop Obstruction** on `N=1,164` real ARC-Easy/Challenge (`Qwen2.5-1.5B` BF16 vs `SiliQwen 2.0`):
  - BF16 `Qwen2.5-1.5B` under `K=2` damped Euler (`eta=0.375`, `+11.2%` compute) jumped **`63.40% -> 66.67%` (`+3.27 pp`, `p=0.0004`)**, beating TFLT heavy-ball (`63.92%`) and null (`60.57%`).
  - `SiliQwen 2.0` beat BF16 at `K=1` (`64.18%` vs `63.40%`), **yet collapsed to `+0.17 pp` at `K=2` (`64.18% -> 64.35%`, `p=0.449`)**!
- **Track S207** showed post-hoc `G*C^{-1}` weight editing preserved WT2 PPL (`23.700 -> 23.708`) and lifted `L_ans`, **but only recovered `3.1%` of the `K=2` accuracy gap** — proving the obstruction lives inside **loop-unaware quantization**!
- **Wave-25 Unlock (`EXP-Q105a`):** Combine **`LoopQuant` (`2610.16368` — loop-aware multi-step Hessian/residual calibration across recurrent passes `k=1..K`)** with **`xllm-loop` (`2610.06833` — orthogonal / damped residual re-injection across recurrent steps)** to test whether loop-aware calibration + orthogonal re-injection cures `SiliQwen 2.0`'s `K=2` collapse without hurting `K=1` or WikiText-2 PPL!

## Target Workspace & Existing Assets
- Create `$HOME/Projects/expedition/track-s210-loopquant-siliqwen/`.
- Inspect (via bounded `rg -n` + `<=120L` slices, never dumping huge files):
  - `$HOME/Projects/expedition/track-s206-*` (reuse exact `N=1,164` ARC `cal/eval` split, `SiliQwen 2.0` loader, `K=1/K=2` damped Euler harness, and NVML telemetry sampler!)
  - `$HOME/Projects/expedition/track-s207-*` (inspect `STAGE1_VERDICT.json` & calibration/CUES baseline)
  - `$HOME/Projects/expedition/scratch/WAVE25_UNIFIED_CONVERGENCE_MAP.md` (search `LoopQuant` and `xllm-loop` sections via `rg -n`!)

## Mandatory Methodological & Hardware Discipline (Laws 1–5, K-06, 1-Pass GPU)
1. **Preregistration First (`PREREGISTRATION.md`):** Before running any live GPU experiment, lock `PREREGISTRATION.md` (with SHA-256 recorded in `STAGE1_VERDICT.json`, `gate_verification_scope`, strict `cal/eval` split — ALL hyperparameter/eta/alpha/damping tuning strictly on `cal`, ZERO peeking at `eval`!).
2. **Exact Experimental Design & Controls (R5 + Anti-HARKing):**
   - Base model: local cached `Qwen2.5-1.5B` BF16 + `SiliQwen 2.0` (strictly `HF_HUB_OFFLINE=1` using local HF cache / `$HOME/hf-releases/` — verify exact local paths first!).
   - Arms evaluated on the identical held-out `eval` split (`N_eval` from `S206`) + WikiText-2 NLL (`L_ans` + `acc_norm` + `WT2 PPL`):
     1. `BF16 K=1` and `BF16 K=2` (reference ceiling)
     2. `SiliQwen-2.0 Baseline K=1` and `K=2` (reproduces `S206` obstruction)
     3. `LoopQuant` alone (loop-aware multi-step calibration of the looped middle block's quantization scales / low-rank residual compensation trained ONLY on `cal` looped trajectories `k=1,2`, keeping exact quantized bitwidth/storage budget!)
     4. `xllm-loop` orthogonal-damped re-injection alone (at `K=2`, projecting loop delta orthogonal to or damped against `k=1` quantization error subspace, calibrated on `cal`)
     5. `LoopQuant + xllm-loop` combined (the full `EXP-Q105a` steelman!)
     6. **Matched Adversarial Nulls (R5):** shuffled-loop-Hessian calibration control & random orthogonal projection control (matched parameter/compute budget!).
   - **Kill Gates (`KG-1..KG-4`):**
     - `KG-1 (K=2 Loop Recovery):` Best treatment achieves `K=2 - K=1 >= +1.50 pp` on held-out `eval` `acc_norm` (one-sided paired permutation `p < 0.01`, `10,000` perms) AND beats `SiliQwen-2.0 Baseline K=2` (`p < 0.01`) AND beats matched shuffled/random null (`p < 0.01`).
     - `KG-2 (No K=1 or WT2 Regression):` `K=1 acc_norm` drops by `<= 0.50 pp` vs `SiliQwen-2.0 Baseline K=1` AND `WT2 PPL` degrades by `<= +0.50` vs baseline.
     - `KG-3 (Smooth L_ans & Quantization-Drift Reduction):` Loop-step hidden-state cosine drift `1 - cos(h_quant^(2), h_bf16^(2))` shrinks by `>= 25%` AND smooth `L_ans` improves monotonically (`K=2 > K=1`, `p < 0.01`).
     - `KG-4 (VRAM / Energy / Clean Teardown):` Peak VRAM `< 7.5 GiB` on RTX 3080 (`8 GiB`), mandatory live NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + uncontrollable-variables disclaimer), `torch.cuda.memory_allocated() == 0` at teardown, `nvidia-smi < 50 MiB`.
3. **1-Pass GPU & `K-06` Single-Loader Guard (CRITICAL):**
   - Python binary: `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (with `PYTHONDONTWRITEBYTECODE=1 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`).
   - Run AST / `AST_DUP_DEF`, `--cpu-selftest` (pure-Python exact math & permutation tests), AND `--torch-selftest` (mock tiny model verifying all 6 arms, `strict=True`, `0` VRAM leak) BEFORE touching the real model!
   - Wrap EVERY live GPU run via:
     `time env HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B run_s210_loopquant.py --run-live-gpu`
   - Initialize CUDA safely (`dev=torch.device("cuda:0"); torch.cuda.set_device(dev); _ = torch.empty((1,), device=dev); del _; torch.cuda.reset_peak_memory_stats(dev)`), chunk logits so VRAM `< 7.5 GiB`, flush `STAGE1_VERDICT.json` + `STAGE1_REPORT.md` BEFORE teardown!
   - Support `--check` (CPU-only deterministic verifier of `STAGE1_VERDICT.json` & `STAGE1_REPORT.md` with `3x -I` bit-identical parity) and run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s210-loopquant-siliqwen" --safety-scan --include-host-hygiene` (NEVER `-I` on `audit-check`!).
4. **Honesty Rule:** If `LoopQuant` + `xllm-loop` fails to recover the `K=2` gain (or partially recovers it), report the exact numbers honestly (`PROMOTE_TO_STAGE2` / `PARTIAL_UNLOCK` / `FALSIFIED`) and diagnose the exact mathematical obstruction (e.g., cross-layer bitwidth floor vs activation rounding noise!).
5. Keep total context `<320K` (zero huge raw dumps; `<=120L` slices; clean up any temp files).

## Done Criteria
Post a `<=8`-line / `<=1,500 B` `@coordinator [done]` message on the board containing:
- Verdict (`PROMOTE_TO_STAGE2` / `PARTIAL_UNLOCK` / `FALSIFIED`), `KG-1..KG-4` pass/fail, exact `eval` `acc_norm` + `L_ans` + `WT2 PPL` across all 6 arms + `p`-values
- Peak VRAM + NVML telemetry (`W`, `J/tok`, `tok/J`, `Wh`)
- File paths + SHA-256s of `run_s210_loopquant.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and `audit-check` status
- Immediately call `swarm_wait` in the same final turn.
