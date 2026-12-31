# CPU repair receipt

All five P1 and five P2 findings closed. The empirical decisions remain K1 FAIL, K2 FAIL and K3 FAIL. No GPU job ran.

## Verifier and mutation campaign

The verifier now pins per-section tag counts and the full 183,728-check total. Each new mutant failed inside its own verifier section at the predicted first invariant.

| Finding | Repair | Mutant | Observed rejection |
|---|---|---|---|
| P1-1 | Pin dimensions 2–16 and 764 canonical subsets | 45 drops width 16 | `graph_coverage` |
| P1-2 | Require both groups, 144,000 products and 360 standard-module checks per invariant | 46 drops A₆ | `representation_coverage` |
| P1-3 | Require 79 distinct rational parameters | 47 drops numerator +8 | `rational_coverage` |
| P1-4 | Check the signed identity [F₀₁ + F₂₃, F₁₂] = F₀₂ − F₁₃ | 48 swaps the operands | `pooled_sign` |
| P1-5 | Test the smallest degree above one and its predecessor against n−2 | 49 weakens the cutoff to n−3 | `obstruction` |

## Implementation and documentation

- **P2-1** Both texts label established results `N0` and the study-specific combination `N1_prov`. Zero `N2_prov` claims. Nothing refereed.
- **P2-2** The two-vertex factor uses opposite contacts ±(a₀−a₁). CPU interpreter checks passed against dense solves, including equal and unequal weights. The four-shift width-8 test including m=2 gave 1.41e−6 maximum forward error and relative gradient errors below 4e−7. Recorded microbenchmarks used d ≥ 64 and m ≥ 16.
- **P2-3** Each packed pass must be a permutation of 0 through d−1. Nine invalid schedules failed before dispatch. Valid matching outputs and gradients agreed with eager references on CPU. Device-cache invalidation was simulated on CPU.
- **P2-4** R4 scans manuscript, report and packaged Python sources before writing. Zero leaks across the 15 files under both the snapshot and R4 patterns. All 72 injected probes failed as intended in the temporary copy.
- **P2-5** The manuscript attributes 12,490 parquet rows, guard settings, torch version and the 2 MiB final reading to the logs. CPU replay confirmed that seed 831's training pool reaches the structural prefix maxima of 120/120 and 355/360. The five missing A₆ elements require lengths 9, 9, 9, 9 and 10.

## Verification and custody

Ran with `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`. Syntax checks used `ast.parse` and in-memory compilation. Kernel tests used the CPU interpreter. GPU compilation and timings were not repeated.

```sh
python3 -I -B run_r4.py --write --jobs 2
python3 -I -B run_r4.py --check --jobs 2
sha256sum -c SHA256SUMS.txt
find . -name '__pycache__' -o -name '*.pyc'
```

Both the workspace and a temporary copy using `STUDY_GPU_REPORT.md` passed. R4 receipts were byte-identical. All 49/49 mutants hit the predicted invariant, with zero survivors, misattributions or exception-only kills. Three modes agreed, nine usage checks passed, 15/15 hashes matched and zero bytecode entries remained. The temporary directory was deleted. This repair receipt is outside the 15-file study manifest.

Original SHA-256 values verified again after repair

```text
da9c6a3f59baeaa3128fcc05d2d0a61d2680621479c47018fdf98c873d056e6c  TRITON_GPU_BENCH.json
9ebe1557e1acfcaa7c1611663b3f9ab21052e85a764d18307673f2b23296d81d  GROUP_OOD_GPU.json
fd0f5600c4fa901dbe82ef4eaaa7674383c13d74e43ce49a5c2c1a7d589f4eaf  LM_RACE_GPU.json
a02582687f9fed211eb41c1ef70f8d1b4319cd985ab7e750d2a15b3201caee6b  curves.svg
```
