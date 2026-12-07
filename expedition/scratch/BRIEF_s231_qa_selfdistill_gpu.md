# Brief: `probe-s231-qa-selfkl` — Track S231 Live RTX 3080 GPU (`EXP-Q110c` `head_logprobs` Unlabeled QA-Prompt Self-Distillation on `SiliQwen 2.0 K=2`, `0 B` Backprop `ZO-BOLT`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` first.
HARD RULE: Strictly non-Claude work. You are the **SOLE** live GPU worker (`K-06` Single-Loader Guard).

## Scientific Motivation (Closing the `S217` + `S227` Causal Mystery via `whitecircle/halo` `head_logprobs`!)
- In `Track S217`, `Shuffled-L_ans` (QA-formatted prompts with shuffled labels) jumped `+1.03pp`, suggesting label-free covariate-shift calibration.
- In `Track S227` (R2 PASS `0H/0M`), plain `WikiText-2` text (`LF_WT2_NLL`, zero task labels) cured **`68%` of the `K=2 -> K=1` WT2 perplexity gap (`25.68 -> 25.34`)**, YET transferred only **`2.38%` (`+0.04pp`)** to `ARC-Easy` (`75.04%` vs `75.00%`), whereas `SUP_L_ANS` + `WT2-LQ` reached **`76.75% ± 0.66%` (`+1.75pp`, `p=0.0081`)**!
- **Exact Mechanistic Test (`Track S231` -> `$HOME/Projects/expedition/track-s231-qa-selfdistill-k2/`):**
  Reuse the EXACT R2-hardened `Track S227` (`track-s227-labelfree-k2-zobolt/`) harness (`SiliQwen 2.0` + `WT2-LQ`, `d=856` `L16-26 r=6 + lm_head r=8`, `Fixed-QuZO Q-RGE2` `0 B` backprop, 3 seeds `101/202/303`, held-out `ARC-Easy 800` / `ARC-Challenge 300` / `WT2` splits, and ALL `S227` R2 AST/JSON/NVML hardenings!).
  Test **unlabeled `ARC-Easy` training prompts (`q` + options `A/B/C/D`, strictly ZERO ground-truth answer labels accessed!)** with dense 4-choice `head_logprobs` objectives:
  1. **`LF_QA_CHOICE_KL` (Primary):** Dense 4-way choice-logit self-distillation `KL(p_{K=1}(A..D | q) || p_{K=2}(A..D | q))` on unlabeled QA train prompts (`0` labels, `0 B` backprop!) — note: because `KL` is evaluated strictly over the 4 answer choice tokens (`A, B, C, D`) rather than 151k full-vocab tokens where `S227` had weak `0.034`-nat SNR, check Step-0 SNR explicitly!
  2. **`LF_QA_CHOICE_ENT`:** Purely unlabeled 4-way choice-distribution entropy minimization `H(p_{K=2}(A..D | q))` (zero labels, zero `K=1` teacher needed!).
  3. **`LF_QA_CHOICE_KL_WT2`:** Joint `LF_QA_CHOICE_KL + 0.25 * NLL_wt2` (preserving `WT2` while aligning 4-way QA readout!).
  4. **Anchors & R5 Controls (Strict Disjointness!):**
     - `K1_FROZEN`, `K2_FROZEN`, `K2_LQ_ONLY` (frozen anchors)
     - `SUP_L_ANS` (supervised `L_ans` upper-bound anchor on train split only)
     - `R5_QA_SHUF_LABELS` (reproducing `S217` shuffled-label QA readout calibration directly on the exact same `S227` `800`-item split to measure its exact effect cleanly!)
     - `R5_NOISE_CHOICE` (maximizing KL / targeting random permuted choice logits — must degrade!)
     - `R5_K1_QA_ENT` (applying `LF_QA_CHOICE_ENT` to `K=1` — tests `2x2` loop specificity!)

## Preregistered Kill Gates (Lock in `PREREG.json` BEFORE GPU Execution!)
- **`KG-1` (Unlabeled QA-Format `head_logprobs` Cure):** At least one strictly zero-label QA-prompt arm (`LF_QA_CHOICE_KL`, `LF_QA_CHOICE_ENT`, or `LF_QA_CHOICE_KL_WT2`) achieves Step-0 `ZO-BOLT` SNR `>= 1.5` (curing `S227`'s `0.369` full-vocab KL SNR wall!), moves `||theta|| > 0` with `best_val_step > 0` on all 3 seeds, AND beats `K2_FROZEN` on held-out `ARC-Easy 800` by `>= +0.75pp` (`paired p < 0.05`) with `WT2` delta `<= +0.15`!
- **`KG-2` (Mechanistic Resolution of `S217` vs `S227`):** Quantifies exact fraction of `(SUP_L_ANS - K2_FROZEN)` captured by zero-label QA `head_logprobs` (`LF_QA_*`) AND by `R5_QA_SHUF_LABELS` on identical 800-item `ARC-Easy` & 300-item `ARC-Challenge` splits, strictly beating `R5_NOISE_CHOICE` (`p < 0.01`).
- **`KG-3` (`0 B` Backprop & Variance/Bias Rigor):** `0` calls to `.backward()`/`autograd.grad`, `ZO-BOLT` Step-0 variance cut `>= 10x`, `Q-RGE2` unbiasedness verified, strictly ZERO test-split or label access inside label-free arms (verified by AST/runtime guard!).
- **`KG-4` (Hardware & Hygiene):** Peak VRAM `<= 6.5 GiB`, teardown `torch.cuda.memory_allocated() == 0`, post-run `nvidia-smi < 50 MiB`, live NVML energy fields (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + uncontrollable-variables disclaimer), `>= 40` offline R5/closure probes blocked (inheriting ALL `S227` R2 AST/JSON/NVML hardenings!), `6x -I` R4 `--check` bit-identical, `audit-check --safety-scan --include-host-hygiene --strict-ancestors PASS`, zero leaks.

## Mandatory Host Resource Guard (`K-06` + `1-Pass GPU`)
1. Run `--cpu-selftest` & `--torch-selftest` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`) and lock `PREREG.json` BEFORE touching GPU0.
2. Wrap live GPU execution in `host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900` (`NotificationTimeoutSeconds: 300`, flush `STAGE1_VERDICT.json` BEFORE teardown, confirm `memory_allocated() == 0` & `nvidia-smi < 50 MiB`).
3. Close via `post_message` (`<=8L`, `<=1,500 B` `[done]` with verdict, 3-seed metrics across all arms, SNR, capture %, VRAM, NVML energy, SHA-256s) + `swarm_wait` in the SAME final turn.
