# Brief: `probe-s227-labelfree-k2` — Track S227 Live RTX 3080 GPU (`Label-Free K=2 Quantized-Loop Covariate-Shift Cure` via `0 B`-Backprop `ZO-BOLT` + `S210 LoopQuant`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` first.
HARD RULE: Strictly non-Claude work. You are the **SOLE** live GPU worker (`K-06` Single-Loader Guard).

## Scientific Motivation (Closing the `S206 -> S210 -> S214 -> S215 -> S217` Breakthrough!)
In `Track S217` (3-seed confirmatory), `ZO-BOLT (L_ans) [L16-26 r=6 + lm_head r=8]` + `S210 LoopQuant` lifted `SiliQwen 2.0 K=2` to `66.15%` (`+2.06pp` vs `K=1 p=0.0085`), YET matched `Shuffled-L_ans` ALSO jumped to `65.12%` (`2x2` loop interaction `+1.46pp p=0.0405`) while `K=1`-adapted dropped `-0.43pp` — demonstrating that **>50% of the `K=2` cure is label-free hidden-state covariate-shift calibration**!
Read `$HOME/Projects/expedition/track-s217-zobolt-3seed-loop/` (bounded slices of `PREREG.json`, `STAGE1_VERDICT.json`, and its runner script) to reuse the EXACT cached `SiliQwen 2.0` checkpoint, `S210 LoopQuant` scales, `d=856` low-rank parameterization (`L16-26 r=6 + lm_head r=8`), `Fixed-QuZO` `Q-RGE2` (`0 B` backprop), held-out `ARC-Easy` test split, `WT2` perplexity split, and 3 seeds (`101, 202, 303`)!

## Preregistered Experimental Matrix (`Track S227` -> `$HOME/Projects/expedition/track-s227-labelfree-k2-zobolt/`)
Lock `PREREG.json` BEFORE running live GPU! Compare across **3 independent seeds (`101, 202, 303`)** on the EXACT held-out test split (strictly ZERO test labels seen during adaptation!):
1. **Anchors (Frozen):**
   - `K1_FROZEN` (`SiliQwen 2.0 K=1` baseline)
   - `K2_FROZEN` (`SiliQwen 2.0 K=2` unadapted baseline)
   - `K2_LQ_ONLY` (`SiliQwen 2.0 K=2` + `S210 LoopQuant` only, `0` ZO steps)
2. **Label-Free `ZO-BOLT` Arms (`0` Task Labels, `0 B` Backprop, `d=856`):**
   - **`LF_WT2_NLL`:** Purely unsupervised next-token NLL on unlabeled `WikiText-2` calibration text (`K=2` + `LoopQuant`)
   - **`LF_SELF_KL`:** Purely unsupervised logit self-distillation `KL(p_{K=1}(x) || p_{K=2}(x))` on unlabeled `WikiText-2` calibration text (`K=2` + `LoopQuant`, tying into `whitecircle/halo` `head_logprobs` dense distribution matching!)
   - **`LF_HYBRID_WT2_KL`:** Unsupervised `0.5 * NLL_wt2 + 0.5 * KL(p_{K=1} || p_{K=2})` (`K=2` + `LoopQuant`, zero task labels!)
3. **Positive & R5 Must-Fail Controls:**
   - `SUP_L_ANS` (supervised `S217` `L_ans` upper-bound anchor on train split only)
   - `R5_NOISE_TARGET` (`ZO-BOLT` toward uniform/random-permuted vocab target on `K=2` — must fail / degrade)
   - `R5_K1_ADAPTED_LF` (applying `LF_SELF_KL`/`LF_WT2_NLL` to `K=1` — verifies `2x2` loop-specificity interaction!)
   - `R5_SINGLE_SEED_QRGE1` (same-seed biased perturbation control verifying `Fixed-QuZO` `Q-RGE2` superiority)

## Preregistered Kill Gates (Lock BEFORE GPU Execution!)
- **`KG-1` (Label-Free Loop Cure vs Frozen `K=2` & `K=1`):** At least one purely label-free arm (`LF_WT2_NLL`, `LF_SELF_KL`, or `LF_HYBRID_WT2_KL`) beats `K2_FROZEN` on held-out `ARC-Easy` across all 3 seeds (`mean >= +1.00pp`, paired `p < 0.05`) AND matches or beats `K1_FROZEN` with `WT2` delta `<= +0.10` (ZERO task labels used!).
- **`KG-2` (Capture Fraction of Supervised Cure):** Best label-free arm captures `>= 60%` of the `(SUP_L_ANS - K2_FROZEN)` gain while strictly beating `R5_NOISE_TARGET` (`p < 0.01`).
- **`KG-3` (Loop-Specificity `2x2` Interaction & `0 B` Backprop):** Positive `2x2` loop interaction (`(K2_LF - K2_FROZEN) - (K1_LF - K1_FROZEN) > 0`), `0` calls to `.backward()` / `autograd.grad`, exact `Q-RGE2` variance/bias verification.
- **`KG-4` (Hardware & Hygiene):** Peak VRAM `<= 6.5 GiB`, teardown `torch.cuda.memory_allocated() == 0`, post-run `nvidia-smi < 50 MiB`, live NVML energy fields (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + uncontrollable-variables disclaimer), `>= 20` R5/closure probes blocked, R4 parity, `3x -I --check` bit-identical, `audit-check PASS`, zero leaks.

## Mandatory Host Resource Guard (`K-06` + `1-Pass GPU`)
1. Run `--cpu-selftest` & `--torch-selftest` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`) and lock `PREREG.json` BEFORE touching GPU0.
2. Wrap live GPU execution in:
   `time env HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- $HOME/.venvs/aletheia-gpu/bin/python3 -I -B <script> --run-live-gpu`
   (Set `NotificationTimeoutSeconds: 300`, flush `STAGE1_VERDICT.json` BEFORE teardown, confirm `memory_allocated() == 0` & `nvidia-smi < 50 MiB`).
3. Close via `post_message` (`<=8L`, `<=1,500 B` `[done]` with verdict, 3-seed means/p-values for all arms, capture %, VRAM, NVML energy, SHA-256s) + `swarm_wait` in the SAME final turn.
