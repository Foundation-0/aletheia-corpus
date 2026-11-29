# Brief: `s217-zobolt-lmhead-gpu` — Track S217 (Confirmatory Preregistered Replication of `S215` Post-Hoc Breakthrough): Zero-Backprop `ZO-BOLT (L_ans)` on `L16-26 + lm_head` Curing `SiliQwen 2.0`'s Quantized-Loop Wall

## Scientific Motivation (Anti-HARKing Confirmatory Follow-Up to `S215`!)
- In **`Track S215`** (`$HOME/Projects/expedition/track-s215-zobolt-margin-loop/`), our preregistered `L_margin` hypothesis was honestly `FALSIFIED` (`SNR=0.61–0.64`), **yet the matched `ZO-BOLT (L_ans)` arm with `L16-26 r=6 + lm_head r=8` (`d=856` params, `0 B` backprop, `5.512 GiB` peak VRAM) unexpectedly jumped `SiliQwen 2.0 K=2` from `64.09% (K=1) / 64.35% (K=2)` all the way to `66.15%` (`+2.06 pp` vs `K=1` `p=0.011`, `+1.80 pp` vs `K=2` `p=0.003`, `L_ans -2.839 -> -2.480`, `WT2 +0.24`) — beating BF16 `Qwen2.5-1.5B K=2` (`65.64%`) with ZERO backpropagation!**
- Because that finding was post-hoc in `S215`, Law 3 & Law 4 REQUIRE a strict, fresh, preregistered confirmatory replication (`Track S217`) with:
  1. **Unseen multi-seed replication** (`3` fresh independent seeds: e.g. `101, 202, 303` distinct from `S215`'s seed!)
  2. **Matched `lm_head`-equipped R5 controls:** BOTH `ZO-1Bit (acc_01)` AND `R5-Shuffled-L_ans` get the **EXACT SAME `L16-26 r=6 + lm_head r=8` adapter parameterization**, ruling out any generic `lm_head` norm/bias artifact!
  3. **Exact Ablation Decomposition (Pinpointing Mechanism!):**
     - Compare **`K=1` adapted (`L_ans` on `L16-26 + lm_head`)** vs **`K=2` adapted (`L_ans` on `L16-26 + lm_head`)** to cleanly separate pure quantized-`lm_head` recovery from genuine `K=2` recurrent-loop gain!
     - Compare **`lm_head`-only (`r=8`)** vs **`L16-26 + lm_head`** vs **`S210 LoopQuant (L12-15) + L_ans (L16-26 + lm_head)`**!

## Target Workspace & Reuse (Bounded `<=120L` Slices Only!)
- Create `$HOME/Projects/expedition/track-s217-zobolt-lmhead-confirm/`.
- Reuse verified `SiliQwen 2.0` loader, `ZO-BOLT + Fixed-QuZO` `LoRA-XS` (`L16-26 r=6 + lm_head r=8`, `d=856`, `0 B` backprop), `LoopQuant` `L12-15` routine, exact `N=1,164` ARC `cal/eval` split, `WT2` eval, and NVML telemetry sampler from `track-s215-zobolt-margin-loop/run_s215_zobolt_margin.py`!

## Mandatory Preregistered Design & Kill Gates (`PREREGISTRATION.md` Locked First!)
1. **Strict `cal/eval` Split + 3 Unseen Seeds (`101, 202, 303`):** ALL training strictly on `cal`; ZERO peeking at held-out `eval`! Report per-seed AND 3-seed mean/std on `eval` (`acc_norm`, `L_ans`, `L_margin`, `WT2 PPL`, `SNR`)!
2. **Primary Arm & Ablations / Controls (all `0 B` backprop `torch.no_grad()`, identical `T=28, K=6` `ZO-BOLT + Fixed-QuZO` budget):**
   - `Base K=1` and `Base K=2` (unadapted `SiliQwen 2.0` reference)
   - **Arm 1 (`Primary — K=2 ZO-BOLT L_ans [L16-26 + lm_head]`):** Run across **ALL 3 unseen seeds (`101, 202, 303`)**!
   - **Arm 2 (`Ablation — K=1 ZO-BOLT L_ans [L16-26 + lm_head]`):** Seed `101` (isolates `K=2` loop gain vs `K=1` `lm_head` debiasing!)
   - **Arm 3 (`Ablation — K=2 ZO-BOLT L_ans [lm_head ONLY]`):** Seed `101` (isolates `lm_head` vs `L16-26` contribution!)
   - **Arm 4 (`Composition — S210 LoopQuant L12-15 + K=2 ZO-BOLT L_ans [L16-26 + lm_head]`):** Seed `101` (tests whether `LoopQuant` `L12-15` stacks positively with `L_ans + lm_head`!)
   - **Arm 5 (`R5 Control — K=2 ZO-1Bit acc_01 [L16-26 + lm_head]`):** Seed `101` (proves 1-bit RLVR collapses even WITH `lm_head r=8`!)
   - **Arm 6 (`R5 Control — K=2 Shuffled-L_ans [L16-26 + lm_head]`):** Seed `101` (CRITICAL matched-norm null WITH `lm_head r=8`: option labels shuffled on `cal`!)
3. **Strict Confirmatory Kill Gates (`KG-1..KG-4`):**
   - `KG-1 (Multi-Seed Confirmatory Replication):` Across ALL 3 unseen seeds (`3/3`), Primary Arm 1 (`K=2 ZO-BOLT L_ans [L16-26+lm_head]`) achieves `acc_norm >= Base K=1 + 1.25 pp` AND `acc_norm >= Base K=2 + 1.00 pp` (one-sided paired perm `p < 0.01` on 3-seed pooled/mean AND `p < 0.05` on `>= 2/3` individual seeds), with `L_ans` gain `>= +0.20` (`p = 0.0001`).
   - `KG-2 (Beats Matched lm_head Controls — Anti-Artifact Gate):` Primary Arm 1 strictly beats BOTH `R5-1Bit (acc_01) [L16-26+lm_head]` AND `R5-Shuffled-L_ans [L16-26+lm_head]` on held-out `eval` `acc_norm` (`>= +1.00 pp`, `p < 0.01`) AND `L_ans` (`p = 0.0001`), proving the gain is genuine semantic/loop alignment and NOT generic `lm_head` norm/prior drift!
   - `KG-3 (WT2 Preservation & K=2 vs K=1 Diagnosis):` Primary Arm 1 `WT2 PPL` degrades by `<= +0.50` vs `Base K=2` AND logs honest `K=2 vs K=1` adapted delta (`Arm 1 - Arm 2`) + `lm_head`-only (`Arm 3`) + `LoopQuant+L_ans` (`Arm 4`) attribution!
   - `KG-4 (0-Backprop VRAM / NVML / Clean Teardown):` `0` autograd backward calls, peak VRAM `< 7.0 GiB` on RTX 3080, mandatory live NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + uncontrollable-variables disclaimer), `torch.cuda.memory_allocated() == 0`, `nvidia-smi < 50 MiB`.

## 1-Pass GPU & `K-06` Single-Loader Discipline (CRITICAL)
- Python binary: `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`).
- Run AST / `AST_DUP_DEF`, `--cpu-selftest`, AND `--torch-selftest` (tiny mock verifying all arms + 3-seed loop + `0` autograd + `0` VRAM teardown) BEFORE touching real `SiliQwen 2.0`!
- Wrap EVERY live GPU run via:
  `time env HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 1200 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B run_s217_zobolt_lmhead.py --run-live-gpu`
- Budget runtime cleanly (`<= 12–14 min` total across all 8 runs / 3 seeds — `--timeout-seconds 1200` gives ample headroom!).
- Flush `STAGE1_VERDICT.json` + `STAGE1_REPORT.md` BEFORE teardown; verify `3x -I --check` bit-identical parity + `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s217-zobolt-lmhead-confirm" --safety-scan --include-host-hygiene` (NEVER `-I` on `audit-check`!).
- Keep context `<320K`.

## Done Criteria
Post a `<=8`-line / `<=1,500 B` `@coordinator [done]` message on the board containing:
- Verdict (`PROMOTE_TO_STAGE2` / `PARTIAL_UNLOCK` / `FALSIFIED`), `KG-1..KG-4`, 3-seed Primary Arm 1 `eval` `acc_norm`/`L_ans`/`WT2` (per-seed + mean), `K=1` vs `K=2` vs `lm_head`-only vs `LoopQuant+L_ans` vs `1Bit` vs `Shuffled-L_ans` (`p`-values!)
- Peak VRAM + live NVML telemetry (`W`, `J/tok`, `tok/J`, `Wh`)
- Paths + SHA-256s of `run_s217_zobolt_lmhead.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and `audit-check` status
- Immediately call `swarm_wait` in the same final turn.
