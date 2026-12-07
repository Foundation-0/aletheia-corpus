# Track S154 — Exact-$\mathbb{Q}$ Farkas & Delsarte Dual-Certificate Optimization Benchmark (`EXP-Q25e` Part B)

Pure Python 3 stdlib, zero-float, zero-`ast.Div` verifier and `CS-08` CPU benchmark unifying exact-$\mathbb{Q}$ Delsarte Krawtchouk coding LP bounds (`n in {8, 12, 16, 20}`), 1-Lipschitz Quotient LP + Farkas flow synthesis (`Foundation-0/quotient-lp-bounds`, `N = 48`), `Track S144` fraction-free `fangcheng` elimination, and `Track S149` `AUDIT-010` zero-log Farkas infeasibility certificates, including seeded permutation-obfuscation retention (`100%`) and the `W11-OBS-7` tractable small-instance slowdown control (`23.56×`).

## Quick Verification Commands (CPU-Only, Isolated `-I`)

```bash
# 1. Verify deterministic pure-Z/Q certificate across 3 isolated Python modes
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 CUDA_VISIBLE_DEVICES="" python3 -I -B verify_s154_exact_farkas_delsarte.py --check s154_exact_farkas_delsarte_certificate.json
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 CUDA_VISIBLE_DEVICES="" python3 -I -O -B verify_s154_exact_farkas_delsarte.py --check s154_exact_farkas_delsarte_certificate.json
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 CUDA_VISIBLE_DEVICES="" python3 -I -B -W error verify_s154_exact_farkas_delsarte.py --check s154_exact_farkas_delsarte_certificate.json

# 2. Verify live CS-08 wall-clock timing receipt (or regenerate with --benchmark)
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 CUDA_VISIBLE_DEVICES="" python3 -I -B verify_s154_exact_farkas_delsarte.py --check-bench s154_cs08_timing_benchmark.json

# 3. Run full R5 refusal & AST purity unit test suite
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 CUDA_VISIBLE_DEVICES="" python3 -I -B test_s154_r5.py -v
```

## Files

- `verify_s154_exact_farkas_delsarte.py` — Pure-$\mathbb{Z}/\mathbb{Q}$ verifier & `CS-08` benchmark (`0` `ast.Div`, `0` floats, `0` `Fraction(str)`, `0` bare `assert`s; only `math.gcd` and `math.isqrt`).
- `test_s154_r5.py` — Fail-closed `R5` refusal suite (`134/134 = 100.0%` `aletheia mutate` ×2, `24/24 = 100.0%` AST `BoolOp`).
- `s154_exact_farkas_delsarte_certificate.json` — Deterministic self-hashed pure-$\mathbb{Z}/\mathbb{Q}$ mathematical certificate.
- `s154_cs08_timing_benchmark.json` — Self-hashed `CS-08` pure-integer nanosecond timing benchmark receipt (`energy_power_status = UNCONTROLLED_LAPTOP_NOT_CLAIMED`).
- `REPORT_S154_EXACT_FARKAS_DELSARTE.md` — Complete technical report, preregistered kill-gate verdict (`CONFIRMED`), and SHA-256 manifest.
