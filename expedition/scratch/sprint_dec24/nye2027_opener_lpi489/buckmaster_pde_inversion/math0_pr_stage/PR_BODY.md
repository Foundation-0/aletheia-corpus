> Automated posting note: this pull request was prepared and submitted by an automated research workflow on behalf of the maintainer; all code, proofs, and verification logs are open for human review before merging.

## De Gregorio excited states

This study checks how many growing modes of `-sin(nx)` meet the stricter `H^2` regularity condition. Given one growing mode per non-zero Fourier class in `H^(3/2)`, the index is `n - 1`. The strict cutoff removes `floor(n*theta_*)` classes at each end, leaving `n - 1 - 2*floor(n*theta_*)`.

A one-step truncation gives the wrong sign at `2/9`. The study bounds the infinite tail with two rational functions and carries both bounds back 128 steps. The resulting signs place the crossing between `0.222056183900900592` and `0.222056183900900593`. For `n = 2` through `9`, the counts in `H^2` are `1, 2, 3, 2, 3, 4, 5, 6`.

## Scope and verification

The 86 Lean theorems cover the Fourier identities, rational determinant estimates, recurrence bounds and counting argument. The [study README](studies/degregorio-excited-spectral-index/README.md) sets out the analytic assumptions, including the spectral classification and convergence of the tails, and gives commands to reproduce the checks.

Lean 4.37.1 compiled the file with warnings treated as errors, and `leanchecker --fresh` replayed it successfully. The endpoint proofs use no axioms. The independent Python verifier uses integers and fractions and produced identical output in normal and optimised runs and with warnings treated as errors.
