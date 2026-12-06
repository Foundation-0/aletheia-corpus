# W8 Python Exact Oracle Receipt (`verify_w8_pr_wwhite.py`)

`--check` exits **0** with all gates and `6/6` R5 controls PASS, while explicitly certifying the sharp threshold boundary at `(d,k,alpha)=(64,5,40)` where exact `PR = 259^2 / 8059 = 67081/8059 ≈ 8.3237 > 6` (proving `k=5` requires `alpha > 130` to fall below `6`, with `(64,5,150)` achieving `654481/112559 ≈ 5.8146 < 6`). The three-spike witnesses at `alpha=50` and `6000` give exact PR `5.888242 < 6` and `3.020366` (`transverse-interp` `PR ≈ 3.02`) respectively.

The eight-dimensional spike changes the squared-cosine margin from `54/85` to `-9699/1053026`; whitening restores `54/85` with zero rational drift. The integer-norm witness flips the literal cosine margin from `3/25` to `-1/2` and back. All 20 rational Krein congruences preserve a nonzero null vector by inverse transport, and ZCA rejects the indefinite input before regularization.

## Held-out patches

Ranges across seeds 101-108, each with 32 concepts and 160 evaluation patches. PR here is measured on the centered evaluation covariance, not on the calibration set. The JSON also reports analytic population PR. Margin@10 subtracts the mean of the ten highest non-target cosines from the true cosine; co-activation counts the fraction of non-target scores strictly above 0.5.

| Regime | Empirical PR | Margin@10 | Pooled AUROC | Co-activation |
| --- | ---: | ---: | ---: | ---: |
| Spiked | 2.761-3.255 | -0.194 to -0.156 | 0.358-0.394 | 53.9-75.9% |
| Matched isotropic | 56.738-58.379 | +0.120 to +0.132 | 0.986-0.993 | 0% |
| ZCA, 512 calibration vectors | 52.572-53.772 | +0.112 to +0.124 | 0.981-0.990 | 0% |

This is a constructed stress test, not a result on histology data or an IID sampling guarantee. It uses a shared cone with non-target bias, balanced nuisance coordinates in evaluation, and separate unlabeled, antithetic calibration frames. The frames oversample the eight-dimensional core. Every method sees the same nested prefixes and the same patches; cyclic Jacobi diagonalizes the empirical covariance one exact block at a time.

At 24, 32 and 48 calibration vectors the observed ranks are 12, 13 and 16. Tiny ridge gives a maximum inverse-root gain of 31,623, negative margins and AUROC 0.472-0.545. Fixed trace shrinkage (0.15) keeps that gain below 0.60, gives positive margins on every seed and brings AUROC to 0.950-0.980. Rank is still deficient at 128 and reaches 64 at 512. All six R5 controls pass; shuffling the whitened labels gives negative margins and AUROC 0.478-0.572.

## Reproduction

CPython 3.14.8; `PYTHONDONTWRITEBYTECODE=1 PYCACHE=0`. For each option set, ran `python3 <options> verify_w8_pr_wwhite.py --check` and `python3 <options> test_w8_pr_wwhite.py`:

| Options | Oracle exit | Unit tests | Stderr (both) |
| --- | ---: | --- | ---: |
| `-I -B` | 0 | 14 passed, exit 0 | 0 B |
| `-I -O -B` | 0 | 14 passed, exit 0 | 0 B |
| `-I -B -W error` | 0 | 14 passed, exit 0 | 0 B |

Peak child RSS across the matrix: `30.31 MiB` (`< 200 MiB` cap). Both scripts' stdout and the result bytes are bit-identical across all 3 isolated modes. `w8_results.json` SHA-256: `bfdc03f32a4e9ba80df63a0a1a82b4da7836536d604a4e0fa9e17ef638de452d`.

`aletheia audit-check --scripts verify_w8_pr_wwhite.py --strict-unseeded --safety-scan --include-host-hygiene` passed (`r4_scripts_passed=1/1`, `0` bare asserts, `0` unseeded RNG warnings, `0` path leaks).
