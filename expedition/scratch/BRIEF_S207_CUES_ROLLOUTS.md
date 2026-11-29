# Track S207 (`EXP-Q103b` + `P259d` Token-Cue `G*C^{-1}` + `S206` Loop-Quantization Cure) — Live RTX 3080 Probe

## Mission (`K-06` Single-Loader GPU, ZERO Claude, ZERO Multi-GB Downloads!)
Execute the Wave-24 `EXP-Q103b` + `P259d` + `S206` synthesis probe in `$HOME/Projects/expedition/track-s207-cues-rollouts/` using cached local `Qwen2.5-1.5B-Instruct` & `SiliQwen 2.0` (`.slqw v2`, `HF_HUB_OFFLINE=1` — zero large downloads!):
- Read `$HOME/Projects/expedition/scratch/PORTALS_P259_ARXIV_CUES.md` (`<=120L` slices: `P259c` & `P259d`), `$HOME/Projects/expedition/scratch/PORTALS_P259_RESID_RL_LOOP.md` (`<=120L` slices: `P259b` & `EXP-Q103b`), and `$HOME/Projects/expedition/track-s206-qwen-euler-loop/STAGE1_REPORT.md` (`<=60L`).
- **Two Tightly Coupled Falsifiable Parts (`PREREG_S207.json` Locked Before Live GPU!):**
  1. **Part A — `P259d` (`sophielwang.com/cues`) Token-Cue & Closed-Form `G * C^{-1}` Edit + `S206` Quantized-Loop Cure:**
     - Measure 2-token reasoning/format cue sensitivity (`acc_norm`, `L_ans`, `L_MCF`, `NLL_unif`) on BF16 `Qwen2.5-1.5B-Instruct` AND quantized `SiliQwen 2.0` (`.slqw v2`) across held-out `eval` items (strictly disjoint from `cal`!).
     - Compute the low-rank **closed-form `G * C^{-1}` residual/covariance edit** (strictly fit on `cal` split ONLY!) plus matched shuffled-target adversarial null (`null_shuffle`): test whether `G * C^{-1}` improves held-out `eval` `L_ans` / `acc_norm` with minimal `NLL_unif` drift (`<= +0.05`) AND test whether **loop-aware `K=2` calibration** (fitting the `cal` `G * C^{-1}` / middle-band scalar correction directly on `K=2` Euler states of `SiliQwen 2.0`!) **recovers the missing `+3.1 pp` `K=2` damped Euler gain that `Track S206` showed was lost on quantized `SiliQwen 2.0` (`+0.17 pp` vs BF16 `+3.27 pp`)**!!
  2. **Part B — `P259b`/`P259c` (`zanette-labs/rl-rollouts`, `2611.33102v2`) 1-Step Forward-KL Replay vs `+KL` Collapse vs `S200` `L_ans` ES:**
     - On frozen `Qwen2.5-1.5B-Instruct` with rank-`8` LoRA on the final 4 attention blocks (`< 4.5 GiB` VRAM), generate fixed `cal` rollouts/completions once and compare strictly on disjoint held-out `eval`:
       - **1-step forward-KL weighted SFT replay** (`P259c` `2611.33102v2` / `MaxRL` positive-filtered chronological replay),
       - **Baseline `+KL` reverse-KL regularized offline RL** (testing `P259b`/`P259c` Eq. 7 collapse prediction!),
       - **`Track S200` smooth `L_ans` antithetic zero-backprop ES** (`0` rollout backprop!),
       - **Matched shuffled-reward adversarial null** (`null_shuffle`).

## Strict `K-06` & Anti-HARKing Contracts
- **1-Pass Live-GPU (`profiles/probe.md`):** Run `--cpu-selftest` & `--torch-selftest` (mock small model, zero multi-GB load) BEFORE touching GPU. Wrap ALL live GPU runs in:
  `time env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 600 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B ...`
- **PREREG Kill Gates (`PREREG_S207.json`):**
  - **KG-1 (`G*C^{-1}` / Loop-Quantization Cure):** `cal`-fit closed-form `G * C^{-1}` / loop-aware calibration beats `SiliQwen 2.0` baseline AND `null_shuffle` on held-out `eval` (`p < 0.05` paired bootstrap) with `delta_NLL_unif <= +0.05`, OR emit honest `PARTIAL`/`FALSIFIED`!
  - **KG-2 (`Forward-KL vs +KL Collapse`):** 1-step forward-KL replay strictly beats baseline `+KL` offline RL AND `null_shuffle` on held-out `eval` (`L_ans`/`acc_norm`, `p < 0.05`), and compare directly vs zero-backprop `L_ans` ES!
  - **KG-3 (`Repro & Telemetry`):** Live post-`__exit__` NVML (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`), `cuda_alloc_after == 0`, post-exit `nvidia-smi < 50 MiB`, `3x -I` bit-identical `--check` (`rederived == STAGE1_VERDICT.json`, `report == rendered`), `aletheia audit-check <SINGLE_PATH> --safety-scan --include-host-hygiene` PASS (`0` leaks/CRLF/asserts/weights in `expedition/`).

## Deliverables & Handoff
- Write `$HOME/Projects/expedition/track-s207-cues-rollouts/` (`PREREG_S207.json`, `run_s207_cues_rollouts.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`).
- Keep worker context `< 280K`. Post a **`<= 8`-line and `<= 1,500 B`** `@coordinator [done]` summary with verdict, Part A (`G*C^{-1}` & `SiliQwen 2.0 K=2` cure) & Part B (Forward-KL vs `+KL` vs `L_ans` ES vs Null) numbers, NVML, `3x -I` & `audit-check` PASS, and SHA-256s, AND call `swarm_wait` in the same final turn!
