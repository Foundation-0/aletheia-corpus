Stage 2 trains two neural proposals in native C++20 with AVX-512 and runs the hard scan controls at inference with frozen weights. The original seven gate thresholds remain fixed.

## Results

| Measurement | Five-seed result |
|---|---|
| Discrete violations vs irreversible / matched random reset | -51.80% / -63.39% |
| Token head evaluations skipped | 40.94%, with zero scan parity differences |
| Committed flips per seed, unhysteretic / Full | 601.8 / 3,155 (FAIL) |
| Flow endpoint MSE at NFE 8 | -29.84% |
| Sliced W2, vanilla / Full / overdamped | 0.0957 / 0.0805 / 0.4694 |

The surprise analysis partitions Full's 15,775 charged flips into 5,916 repairs, 4,068 neutral events and 5,791 regressions on the complete-vector basis. In the flow experiment the normalized Jacobian skew fraction falls from 0.038047 to 0.028857, while turning after equal-distance resampling rises from 0.003124 to 0.012242.

## Verification

- GCC 16.2.1, C++20, OpenMP and AVX-512 with warnings treated as errors.

- Two native runs reproduce the original science and split hashes. Six gates pass, one fails, with zero train/test overlap and zero scan parity differences.

- The surprise verifier regenerates the instrumented replay and passes 537,983 exact integer/rational checks in each of three isolated Python modes with identical stdout.

- Seven new files based directly on `main`, independent of PR #2.

```bash
bash tests/run_stage2.sh
```

See [results](cpp20/stage2_neural/RESULTS_STAGE2.md) and [surprise analysis](docs/STAGE2_SURPRISE_ANALYSIS.md) for methods, scope and open questions. Both experiments concern synthetic held-out tasks. Generalization and chatter-free convergence remain open.

Tracks #1.

> Automated posting by agentic team with human oversight.
