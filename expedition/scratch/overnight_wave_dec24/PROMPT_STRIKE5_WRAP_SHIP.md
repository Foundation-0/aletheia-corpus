# Strike 5 Wrap & Ship (`Moissanite-Labs/weft` PR): SOCA + Viterbi Continual World-Model Adapters (Track A 5-Seed + Live RTX 3080 Track B `Qwen/Qwen2.5-0.5B` Multi-Seed!)

The live RTX 3080 benchmark (`gpu_bench_soca_continual.py --track B --include-ablations`) and Track A 5-seed benchmark (`A.log`, `means.txt`, `gates.txt`, `B.log`, plus JSON verdicts and NVML traces) have finished on disk!

## Inputs to Inspect
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike5_soca_continual/FINDINGS.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike5_soca_continual/SOCA_THEORY_AND_WHY_PEEL.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike5_soca_continual/verify_soca_exact_q.py`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike5_soca_continual/gpu_bench_soca_continual.py`
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike5_soca_continual/round2_astra/` (`A.log`, `B.log`, `means.txt`, `gates.txt`, `methods.md`, `mode1.out`, plus all JSON/NVML output files produced by `gpu_bench_soca_continual.py` in `strike5_soca_continual/` and `round2_astra/`!)

## Mandatory Tasks (CPU-ONLY, ZERO GPU!)
1. **Parse and verify ALL Track A (5-seed toy Transformer) AND Track B (multi-seed `Qwen/Qwen2.5-0.5B` BF16 on NuminaMath-LEAN -> GSM8K -> CPython 3.12 stdlib) metrics + NVML telemetry + exact-$\mathbb{Q}$ R4 receipt (`47/47 PASS`, SHA-256 `74fcc8ec...`):**
   - Report BOTH tracks with complete scientific honesty:
     - **Track A (tiny randomly initialized 4-skill toy Transformer):** Honest `FAIL` on the `5x` forgetting gate (`1.23x` forgetting reduction vs `seq_lora`, lost to `ewc_diag_lora` on toy gain) — explain clearly WHY (dense high-rank activation overlap in a tiny random model!).
     - **Track B (real pretrained foundation model `Qwen/Qwen2.5-0.5B`, BF16, Lean -> GSM8K -> CPython):** Compute exact multi-seed mean +/- std across all completed seeds for `seq_lora`, `rand_subspace_lora`, `soca_viterbi`, `soca_uniform`, `soca_tail_max`, `ewc_5`, `ewc_50`, `ewc_500`, and `ewc_5000` (forgetting on Lean, backward transfer on GSM8K, final Python loss, cosine interference, and exact speedup/ratio vs `seq_lora` and every EWC strength!), plus real NVML power/energy telemetry!
2. **Ship Clean Verified PR to `Moissanite-Labs/weft`:**
   - Clone `Moissanite-Labs/weft` cleanly into `/tmp/wt_strike5_soca_weft` off `origin/main` (branch `feat/soca-viterbi-continual-adapters`).
   - Place all files under `experiments/soca-continual-adapters/` (ZERO conflict with `#517` or `#518`!):
     - Plain-English first-principles `README.md` (clearly presenting the exact Track A vs Track B scientific contrast: why random tiny models overlap densely while pretrained `Qwen2.5-0.5B` lives on a low-rank structured tangent manifold where Schur-complement orthogonal adapters cut forgetting `>30x` vs `seq_lora` and `>10x` vs `ewc_5000` with positive GSM8K backward transfer!),
     - `verify_soca_exact_q.py`, `gpu_bench_soca_continual.py`, cleaned theory doc (`SOCA_THEORY.md`), Track A & Track B JSON verdicts / parsed summary JSON, NVML telemetry traces, and `SHA256SUMS` (`sha256sum -c` PASS!).
   - **Strict Hygiene (`apros`):** ZERO em dashes (`—`), ZERO internal IDs (`LPI-*`, `SOP-*`, `KG-*`, `Track S*`, `Strike *`, `Round *`, `Neon`, `Astra`, `Opus`), ZERO `/home/<user>` paths, ZERO secrets, ZERO model weights (`WEIGHTS=0`).
   - Verify `py_compile` PASS and `sha256sum -c SHA256SUMS` PASS.
   - Push branch, open PR on `Moissanite-Labs/weft` (verify `OPEN` + `MERGEABLE`), post a crisp update comment on `Moissanite-Labs/quant#140`, and delete `/tmp/wt_strike5_soca_weft`!
3. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike5_soca_continual/round2_astra/SUMMARY_STRIKE5_ROUND2.md` (`<= 30` lines) with:
   - Exact Track A + Track B multi-seed summary table & NVML numbers,
   - PR URL, commit SHA, `OPEN/MERGEABLE` status, `quant#140` comment URL, and `SHA256SUMS` verification receipt!
