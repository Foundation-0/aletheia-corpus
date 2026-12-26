# Brief: Stage-1 CPU Probe — `SiliQuant` `E1` Transported-Covariance Ridge Law & `E3` Signed-View Calibration (`LPI-345` / `LPI-347`)

CPU-only. ZERO GPU usage. ZERO Claude (H4 strictly enforced). Scratch-only probe (zero edits to `[REDACTED_SECRET:unix_home_path]/Projects/siliquant` until Stage-1 PASS).

## Context & Primary Sources (`T^0`)
Read:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_peer1224/STAGE2B_ASTRA_RECEIPT.md` (items E1, E2, E3)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_peer1224/ASTRA_STAGE2B_FRONTIER_SYNTHESIS.md` (sections E1, E2, E3)
- Existing Hessian / calibration / sleep-consolidation fixtures in `[REDACTED_SECRET:unix_home_path]/Projects/siliquant` (especially `studies/siligoedel-v33-sleep-fwht/` and `siliquant/` calibration/ridge/GPTQ modules).

## Exact Operator to Test (Stage B)
1. **E1 Transported-Covariance Ridge Law:**
   $$R(a) = \frac{Aa^2 + B}{(1+a)^2}, \qquad a_* = \frac{B}{A}, \qquad R(a) - R(a_*) = \frac{A(a - a_*)^2}{(1+a)^2(1+a_*)}.$$
   Specifically: reversing the replay-pole sign at fixed magnitude shifts the optimal ridge parameter (e.g., `5/7` vs `5/3`), so any sign-blind / fixed-damping calibration rule suffers an exact irreducible excess risk floor $\frac{A(a-a_*)^2}{(1+a)^2(1+a_*)}$.
2. **E3 Multi-View Clipped-Proxy Fiber Collapse:**
   Clipped magnitude proxy collapses distinct signed views (`2` vs pooled `8/5` vs first `0`), forcing minimax excess error $\ge |\Delta F|/2$ whenever opposite-sign views share the same clipped summary.

## Experiment & Kill Gates (Laws 2, 3, 4, 5)
Build `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/siliquant_e1_ridge_probe/verify_e1_ridge.py` (`fractions.Fraction` exact-$\mathbb{Q}$ oracle + real float64 calibration test on `[REDACTED_SECRET:unix_home_path]/Projects/siliquant` calibration/Hessian/sleep-consolidation operators):
1. **Exact-$\mathbb{Q}$ Oracle Suite:** Independently verify `R(a)`, `a_* = B/A`, exact excess-risk identity, `5/7` vs `5/3` pole-flip gap, `E3` `5`-view clipped (`2`) vs pooled (`8/5`) vs first (`0`), and fiber lower bound $|\Delta F|/2$ with zero floats (`fractions.Fraction`).
2. **Real Calibration / Sleep-Replay Operator Benchmark (CPU):**
   - Construct realistic transported-covariance quantization/consolidation problems drawn from `[REDACTED_SECRET:unix_home_path]/Projects/siliquant`'s own calibration & FWHT/rotation pipelines across 3 deterministic seeds (`101, 202, 303`) and 3 pole regimes (`aligned`, `anti-aligned/sign-flipped`, `mixed-spectrum`) plus **matched quotient-safe scrambled-sign & permuted-view null controls**.
   - Compare: (i) standard fixed damping ($a = 0.01, 0.1, 1.0$), (ii) magnitude-only / clipped-proxy ridge (ignoring cross-sign), and (iii) exact transported-covariance `a_* = B/A` (spectral/per-mode + scalar) ridge.
3. **Strict Stage-1 Kill Gates:**
   - **PASS / PROMOTE_TO_STAGE2** only if: (a) exact-$\mathbb{Q}$ oracle 100% PASS, (b) `a_* = B/A` achieves strictly lower held-out reconstruction/consolidation risk than ALL fixed-damping and clipped-proxy baselines on ALL 3 seeds in anti-aligned and mixed regimes (and matches within `1e-12` on aligned), (c) matched scrambled-sign null destroys the gain (proving sign-specificity, not generic shrinkage), and (d) script is 100% byte-identical across `3x -I -B`, `-I -O -B`, and `-I -B -W error`.
   - Otherwise record an honest **KILL** or **PARTIAL/FRAGILE** with the exact minimal counterexample.

## Deliverables
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/siliquant_e1_ridge_probe/verify_e1_ridge.py`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/siliquant_e1_ridge_probe/STAGE1_VERDICT.json`
3. Concise receipt (`<=25 lines`) at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/siliquant_e1_ridge_probe/E1_RIDGE_RECEIPT.md` with exact verdict, SHA-256 checksums, exact rational & float64 metrics across seeds/controls, and concrete `Moissanite-Labs/quant` integration readiness.
