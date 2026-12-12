# Astra W1 · PC-WSC × E₈ × Wishart ridge feedback · 2026-12-11
- Local commit `47b272b63d87559e109b234ce73f3ffd499193dd` on `feat/astra-w1-e8-wishart-strataflux`. Clean worktree, no push or PR.
- Study under `studies/e8-wishart-strataflux`. Lean 4.36.0 pure Init, 221/221 theorems with [], 0/127 unused Prop binders, no placeholders.
- K-06 locked lake build and leanchecker --fresh E8WishartStrataFlux and VerifyAxioms each returned 0. Audit logs in artifacts/.
- R4/R5 passed identically with -I -B, -I -O -B and -I -B -W error. 37,551 C queries, 7 invalid rejected, 1,008 end-to-end rows, 22/22 mutants and 10/10 CSV faults caught. Zero bit/ULP mismatches on dyadic fixtures.
- C11 GCC 16.2.1 -O3 -march=native, i9-11900H single thread, CPU only, 38,236 KiB peak benchmark RSS. UBSan/bounds smoke passed. All 385,344 full-output rows matched integer dots. Replay matched all 81 non-timing records.
- Seed 20261212. Shape order for bpw is Hone 2496×1024, Qwen 4864×896, Gemma 6912×1152. Each distribution shows arithmetic means over shapes.
- Cells give H-MSE / F-MSE / effective GB/s / estimated tok/s. Median of 11 warm matvecs, one 130.55M-weight pass. All counters and timings in artifacts/{bench,schur}.csv.

| Method | bpw by shape | Gaussian | Mixture + Wishart | Student-t₃ + Wishart |
|---|---|---|---|---|
| trit | 1.63281/1.64286/1.63194 | 0.23755 / 0.19004 / 0.189 / 7.08 | 0.68716 / 0.55196 / 0.200 / 7.49 | 0.51857 / 0.41983 / 0.206 / 7.70 |
| int2 | 2.03125/2.03571/2.02778 | 0.14887 / 0.11909 / 0.220 / 6.63 | 0.57831 / 0.46454 / 0.247 / 7.46 | 0.42364 / 0.34405 / 0.233 / 7.04 |
| e12 | 1.53125/1.53571/1.52778 | 0.22334 / 0.17867 / 0.301 / 12.06 | 0.46218 / 0.37098 / 0.351 / 14.06 | 0.29206 / 0.23786 / 0.389 / 15.55 |
| e12-cost-schur | 1.53255/1.53702/1.52909 | 0.22322 / 0.17858 / 0.395 / 15.79 | 0.34495 / 0.39745 / 0.421 / 16.82 | 0.18828 / 0.22412 / 0.408 / 16.32 |
| e12-cost-ws | 1.53255/1.53702/1.52909 | 0.22322 / 0.17857 / 0.394 / 15.77 | 0.27575 / 0.47303 / 0.404 / 16.15 | 0.14445 / 0.27402 / 0.362 / 14.45 |
| e15 | 1.90625/1.91071/1.90278 | 0.13615 / 0.10892 / 0.392 / 12.59 | 0.40988 / 0.32934 / 0.404 / 12.98 | 0.25905 / 0.21143 / 0.414 / 13.30 |
| e15-cost | 1.90788/1.91234/1.90441 | 0.13603 / 0.10882 / 0.334 / 10.74 | 0.38689 / 0.31031 / 0.412 / 13.24 | 0.21021 / 0.16862 / 0.402 / 12.91 |
| e15-weight | 1.96129/1.96575/1.95781 | 0.13394 / 0.10715 / 0.306 / 9.56 | 0.21490 / 0.17259 / 0.436 / 13.61 | 0.15934 / 0.12760 / 0.371 / 11.57 |
| e15-cost-schur | 1.90788/1.91234/1.90441 | 0.13602 / 0.10881 / 0.374 / 12.00 | 0.29929 / 0.34803 / 0.410 / 13.18 | 0.15680 / 0.19447 / 0.433 / 13.91 |
| e15-cost-ws | 1.90788/1.91234/1.90441 | 0.13601 / 0.10881 / 0.299 / 9.60 | 0.24442 / 0.40410 / 0.400 / 12.84 | 0.12183 / 0.23497 / 0.367 / 11.80 |
| e15-weight-schur | 1.96129/1.96575/1.95781 | 0.13372 / 0.10697 / 0.398 / 12.44 | 0.15214 / 0.19999 / 0.419 / 13.09 | 0.11315 / 0.14880 / 0.453 / 14.15 |
| e15-weight-ws | 1.96129/1.96575/1.95781 | 0.13352 / 0.10682 / 0.389 / 12.14 | 0.11849 / 0.25347 / 0.402 / 12.57 | 0.08552 / 0.18756 / 0.416 / 12.99 |

- E12/E15 use 12/15 bits per E₈ tuple. Cost caps COO at 0.086% of base bits, actual 0.08503–0.08575%. Weight escapes 0.086% of weights and costs 2.88–2.90% extra. Rates include scales, padding and 64-bit COO records.
- Schur uses a guarded block Cholesky proposal. WS adds a 240-root sweep. E15-cost-ws vs E15-cost reduced mean H-MSE by 31.49% and raised F-MSE by 27.24%.
- E12-cost-ws vs 5-trit and E15-cost-ws vs INT2 each won both errors and rate in 9/9 cases. Mean H-MSE fell 55.42% and 56.36%, respectively. Initial complete shells lost to trits on Gaussian E12. Added high-peak orbits before changing seeds.
- Law 4 · Universal infinite decoder, conditional Schur/gain identities and packing. Lean checks arithmetic on supplied finite counters. The C implementation and population-level claims remain outside that proof. Binary64 ridge, Q8 weights, same calibration Gram for fitting and scoring, synthetic only.
- Gaussian E15-cost-ws cut F-MSE 42.75% vs trits. The 51.61% shaping estimate is not a measured guarantee. No checkpoints, QAT, inference-time routing, perplexity or live token rates.

### SHA-256
- `SHA256SUMS` `9d6d4f01267a589d02d9e984983a4048b731b5bf0cdf74b398f356c6362b91d5`
- `artifacts/bench.csv` `2e42a0c6acb762426bc1a4471dcc2037c628c516e59f4a3edc3c3d83f6b76123`
- `artifacts/checks.log` `6aec7f401cd02ef1854ca4a11eaf277db7d718f146134cb420b1e06c77a342f2`
- `artifacts/formal.log` `c24f57999f3c9a37fe088ffec24b3e0724209f90b6a51eb2765feb0190b9ef8c`
