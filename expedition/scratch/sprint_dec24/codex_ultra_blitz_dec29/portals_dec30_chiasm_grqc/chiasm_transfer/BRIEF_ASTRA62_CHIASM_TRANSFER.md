# ASTRA-62-CHIASM-ASCERTAINMENT-TRANSFER — Bare-Operator Extraction of `openevidence/chiasm` PR #20 & Zero-Tuning SV-Graph Gate -> `ASTRA-58` / `kernels#103`

Output directory (writable):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/portals_dec30_chiasm_grqc/chiasm_transfer`

Primary inputs (read-only):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/portals_dec30_chiasm_grqc/chiasm/` (including `src_main/` and PR `#20` diff / metadata; fetch PR `#20` diff cleanly via `gh api repos/openevidence/chiasm/pulls/20` if not already saved locally)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra58_gpu_prompt_cascade_512k/` (`ASTRA58_GPU_REPORT.md` + cached Stage-1/Stage-2 score/logit dumps if present)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/kernels103_graph_intelligence/` (`KERNELS_103_DIGEST.md`, `ASTRA59_KERNELS103_REPORT.md`, AND our freshly completed live RTX 3080 Stage-1 run `ASTRA61_GPU_KERNELS103_REPORT.md` + `stage1_gpu_run/results.json`!)

## Scientific Mission (Law 5 Stage A -> B, Zero Vocabulary Smuggling)
Our `ASTRA-58` 512K prompt-verified cascade suffered a clean falsification (`1/72`, `6/72`, `0/72`): Stage-1 pre-filtering admitted ~71% of non-facts (`N`), and unconditioned ID-only Neyman-Pearson calibration diverted **70.27% (`1,872/2,664`) of true current facts (`A`) into `RETRACT` (`A -> R`)**.

Meanwhile, `openevidence/chiasm` (C++20/OpenMP zero-tuning unified SNP/indel/SV caller) has an active `+2,597/-134` PR `#20` titled:
`fix(trio): ascertainment-consistent genome-wide parental prior and specific-ALT error model`
alongside a parameter-free cavity-phase + local haplotype assembly + global SV graph placement engine.

## Mandatory Tasks (CPU-Only — Do NOT touch GPU!)
1. **Exact Mathematical Extraction of `chiasm` PR `#20` and Zero-Tuning Engine:**
   - Pull the full diff of `openevidence/chiasm#20` (and inspect `chiasm/src_main/`).
   - Strip genomics labels (Stage A -> Stage B) and write down the **EXACT equations** for:
     (a) The ascertainment-consistent prior (conditioning the decision prior on candidate selection / Stage-1 survival probability rather than unconditional genome/corpus rates),
     (b) The specific-ALT vs generic-error likelihood model (separating a structured specific-alternative error from uniform/background noise),
     (c) How `chiasm` achieves zero-tuning parameter-free calling and reconciles local windowed assembly with global structural-variant graph placement.
2. **Exact-Operator Mapping & Falsifiable Quantitative Test on `ASTRA-58` Cached Telemetry:**
   - Inspect what per-candidate scores / logits / confusion matrices are saved in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra58_gpu_prompt_cascade_512k/`.
   - Implement the exact ascertainment-consistent 3-way (`A` / `R` / `N`) Bayesian decision operator (`ascertainment_gate.py`, pure Python + `fractions.Fraction` where exact / deterministic replay on saved `ASTRA-58` candidate scores) with explicit specific-ALT (`A->R` vs `R->R` vs `N->R`) error separation AND zero-leak LOCO cross-validation across `OOD-37`, `OOD-55`, `OOD-58`!
   - **Pre-registered Kill Gate (`EXP-LPI432B`):**
     - If applying the exact ascertainment-consistent prior + specific-ALT error model to `ASTRA-58`'s saved candidate scores recovers **`>= +20pp` `A->A` recall at `N->A <= 1%`** across all 3 OOD banks -> **CONFIRMED TRANSFER** (post-calibration alone rescues a substantial fraction of the collapse; quantify exact remaining irreducible separability ceiling!).
     - If Stage-2 scores themselves have overlapping `A` vs `R` distributions (irreducible Bayes error even under exact ascertainment-consistent optimal priors) -> **HONEST OBSTRUCTION PROOF**: prove the exact Bayes-optimal ROC/PR ceiling on `ASTRA-58` scores, proving mathematically WHY a dedicated trained `F_local` (`kernels#103`) is strictly necessary rather than better calibration of frozen zero-shot logits!
3. **Architecture Integration into `Moissanite-Labs/kernels#103` (`LPI-431`):**
   - Inspect `ASTRA61_GPU_KERNELS103_REPORT.md` (where live RTX 3080 Stage-1 testing proved Arm 1 typed spans jumped fresh retrieval `11/10 -> 69/63` and `10 -> 84` with fixed decisions, yet scored `0/72` on negations—overwriting all `11/11` solved clean paths—and `2,952` `WRITE -> RETRACT` errors under the clause-only linear 4-way gate, motivating a parameter-matched `124,618`-param proposal-conditioned gate `c + GELU(P [c, s, r, o])`).
   - Formulate a clean, drop-in ascertainment-consistent loss / decision-head module combining `chiasm` PR `#20`'s Stage-1-conditioned prior + specific-alternative (`WRITE` vs `RETRACT` vs explicit negation/denial `REJECT`) likelihood decomposition with `ASTRA-61`'s proposal-conditioned gate (`c + GELU(P [c, s, r, o])`), ready to plug into our next `kernels#103` RTX 3080 Stage-1b rerun!
4. **Verification:**
   - Run 3x R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare `assert`s) and a 100% mutation test (`mutate_ascertainment_gate.py`) on your exact-operator replay script.
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/portals_dec30_chiasm_grqc/chiasm_transfer/ASTRA62_CHIASM_TRANSFER_REPORT.md` + `SHA256SUMS`.
