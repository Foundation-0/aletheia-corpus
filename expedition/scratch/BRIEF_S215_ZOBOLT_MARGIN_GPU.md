# Brief: `s215-zobolt-margin-gpu` — Track S215 (`U-1` Compositional Multiply of `S210` + `S214`): Smooth Contrastive `L_margin` `ZO-BOLT` + `Fixed-QuZO` on `SiliQwen 2.0` (`LoopQuant` `L12-15` + `L16-26` Readout)

## Scientific Motivation (Closing the `S206 -> S210 -> S214` Exact Mechanistic Chain!)
- **`S206`** discovered the Quantized-Loop Obstruction on `N=1,164` ARC (`BF16 K=2 +2.06..+3.27pp` vs `SiliQwen 2.0 +0.17..+0.60pp`).
- **`S210`** (`$HOME/Projects/expedition/track-s210-loopquant-siliqwen/`) proved **`LoopQuant` on `L12-15`** cuts MSE `50–79%` and `H15` recurrent drift `-28.7%` (`p=0.00010`), **pinpointing the downstream `L16-26 + w_emb` readout tail (`18.92 dB`) as the exact remaining cap**.
- **`S214`** (`$HOME/Projects/expedition/track-s214-zobolt-lans-siliqwen/`) proved **`ZO-BOLT + Fixed-QuZO`** adapts `L16-26` LoRA-XS (`r=6, d=1584`) in **`4.573 GiB` peak VRAM (`0 B` backprop!)** with **`1,364.2×` variance reduction** and **`4.7×` `Q-RGE2` vs `Q-RGE1` bias reduction**, beating 1-bit `acc_01` (`SNR=0.000`), shuffled null, and buggy `QuZO` on `L_ans` at **`p=0.00010`** — **AND pinpointed WHY `acc_norm` barely moved (`+0.34pp`): optimizing pure `L_ans` raised all choice probabilities together, leaving decision margin `L_margin` completely flat (`+0.0000`)!**
- **Core Falsifiable Hypothesis (`Track S215` — `U-1` Compositional Unlock):**
  1. Switching the smooth language-level reward from pure `L_ans` to **Smooth Contrastive Decision Margin** (`L_margin = L_correct - tau * logsumexp(L_distractors / tau)`, strictly continuous & differentiable-free, still avoiding 1-bit `acc_01` collapse!) inside **`ZO-BOLT + Fixed-QuZO`** (`0 B` backprop) directly lifts held-out `L_margin` AND discrete `acc_norm`!
  2. Composing **`S210` `LoopQuant` `L12-15` weights** (lower `H15` recurrent drift!) WITH **`L_margin` `ZO-BOLT` `L16-26` readout adaptation** (higher readout margin!) super-additively recovers `SiliQwen 2.0`'s `K=2` ARC-Easy/Challenge gain (`>= +1.25 pp` over `Base K=1`, `p < 0.01`, AND beats pure `L_ans`, `1-bit acc_01`, and shuffled-margin R5 null!) while keeping `WT2 PPL` intact and peak VRAM `< 7.0 GiB`!

## Target Workspace & Reuse (Bounded `<=120L` Slices Only!)
- Create `$HOME/Projects/expedition/track-s215-zobolt-margin-loop/`.
- Reuse the verified `SiliQwen 2.0` loader, `LoopQuant` `L12-15` `U1_G32` routine (`track-s210-loopquant-siliqwen/run_s210_loopquant.py`), `ZO-BOLT` + `Fixed-QuZO` `LoRA-XS` (`track-s214-zobolt-lans-siliqwen/run_s214_zobolt_lans.py`), exact `N=1,164` ARC `cal/eval` split, `WT2` eval, and NVML telemetry sampler!

## Mandatory Preregistered Arms, Controls & Kill Gates (`PREREGISTRATION.md` Locked First!)
1. **Strict `cal/eval` Split:** ALL `LoopQuant` calibration & `ZO-BOLT` adaptation strictly on `cal` — ZERO peeking at held-out `eval`! (Hyperparameters like margin temperature `tau=1.0`, learning rate, `r=6/8` LoRA-XS / readout scaling locked in `PREREGISTRATION.md` or tuned strictly on `cal`!).
2. **6 Matched Arms (`K=2` damped Euler, identical `cal` query/step budget, `0 B` backprop `torch.no_grad()`):**
   1. `SiliQwen-2.0 Base K=1` & `K=2` (unadapted baseline)
   2. `ZO-1Bit (acc_01)` — 1-bit binary reward reference (`SNR=0.000` anchor)
   3. `ZO-BOLT (L_ans)` — pure `L_ans` reward on `L16-26` (`S214` anchor — high `L_ans`, flat `L_margin`)
   4. **`ZO-BOLT (L_margin)` on Base `SiliQwen 2.0`** — smooth contrastive `L_margin` (`L_correct - logsumexp(L_wrong)`) + gentle `L_ans` anchor (`lambda_ans` locked on `cal` so `WT2` cannot drift!) on `L16-26` + `lm_head` low-rank adapter!
   5. **`S210 LoopQuant (L12-15) + ZO-BOLT (L_margin)` (`U-1` Composed Steelman!)** — combines `S210`'s `-28.7%` drift `L12-15` block WITH `L_margin` `ZO-BOLT + Fixed-QuZO` on `L16-26` readout!
   6. **`R5-Control-Shuffled-Margin`** — identical to Arm 5 EXCEPT option labels shuffled during `cal` training (matched-norm adversarial null!).
3. **Kill Gates (`KG-1..KG-4`):**
   - `KG-1 (Smooth L_margin Unlocks Decision Margin & Accuracy):` Best `L_margin` arm achieves held-out `eval` `L_margin` gain `> +0.020` over `Base K=2`, `ZO-BOLT (L_ans)`, `ZO-1Bit`, and `R5-Control-Shuffled-Margin` (all one-sided paired perm `p < 0.01`, `10,000` perms) AND beats `ZO-BOLT (L_ans)` & `R5-Control-Shuffled-Margin` on held-out `acc_norm` (`p < 0.05`).
   - `KG-2 (SiliQwen 2.0 K=2 Loop Recovery Without WT2 Regression):` Best `L_margin` arm achieves `acc_norm(K=2) - acc_norm(Base K=1) >= +1.25 pp` (`p < 0.01`) AND `WT2 PPL` degrades by `<= +0.50` vs `Base K=2`.
   - `KG-3 (U-1 Compositional Synergy Diagnosis):` Honestly test whether `LoopQuant + ZO-BOLT (L_margin)` (Arm 5) strictly beats `ZO-BOLT (L_margin)` alone (Arm 4) on `L_margin` & `acc_norm` (measuring exact compositional synergy vs additive/sub-additive floor!).
   - `KG-4 (0-Backprop VRAM / NVML / Clean Teardown):` `0` autograd backward calls, peak VRAM `< 7.0 GiB` on RTX 3080, mandatory live NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + uncontrollable-variables disclaimer), `torch.cuda.memory_allocated() == 0`, `nvidia-smi < 50 MiB`.

## 1-Pass GPU & `K-06` Single-Loader Discipline (CRITICAL)
- Python binary: `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`).
- Run AST / `AST_DUP_DEF`, `--cpu-selftest` (exact pure-Python `L_margin` sensitivity vs `L_ans` & permutation tests), AND `--torch-selftest` (tiny mock verifying all 6 arms, `0` autograd, `0` VRAM teardown) BEFORE touching real `SiliQwen 2.0`!
- Wrap EVERY live GPU run via:
  `time env HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B run_s215_zobolt_margin.py --run-live-gpu`
- Budget cleanly (`<= 8-10 min` live GPU so `--timeout-seconds 900` finishes comfortably!).
- Flush `STAGE1_VERDICT.json` + `STAGE1_REPORT.md` BEFORE teardown; verify `3x -I --check` bit-identical parity + `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s215-zobolt-margin-loop" --safety-scan --include-host-hygiene` (NEVER `-I` on `audit-check`!).
- Keep context `<320K`.

## Done Criteria
Post a `<=8`-line / `<=1,500 B` `@coordinator [done]` message on the board containing:
- Verdict (`PROMOTE_TO_STAGE2` / `PARTIAL_UNLOCK` / `FALSIFIED`), `KG-1..KG-4`, exact `eval` `acc_norm` + `L_margin` + `L_ans` + `WT2 PPL` + SNR across all 6 arms + `p`-values + `U-1` synergy delta
- Peak VRAM + live NVML telemetry (`W`, `J/tok`, `tok/J`, `Wh`)
- Paths + SHA-256s of `run_s215_zobolt_margin.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and `audit-check` status
- Immediately call `swarm_wait` in the same final turn.
