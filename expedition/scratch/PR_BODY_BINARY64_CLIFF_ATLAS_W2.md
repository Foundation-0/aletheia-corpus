### Summary

Adds an independent, add-only Wave 2 study under `studies/binary64-cliff-atlas-w2/` (zero file overlaps with `#61`) implementing and benchmarking an **adaptive two-tier fast-float-to-exact escalation guard** across **10,600 deterministic exact IEEE-754 binary64 cases** (`154,374` entries verified bit-exact with zero rounding between exact rationals and `float64`).

When a symmetric matrix or nonlinear boundary sits inside its IEEE-754 binary64 Wilkinson discriminant tube, running multiple floating-point LAPACK routines and taking a vote does not reliably catch sign flips: `dsyevd`, `dsyevr`, and `dpotrf` routinely agree on the wrong definiteness sign. Paying exact arbitrary-precision cost on every input is the opposite mistake, since well-conditioned interior states dominate operational workloads. The C11 guard in `exact_cliff_guard.c` runs an $O(n)$ exact diagonal check plus a Rump shifted-Cholesky filter ($\alpha = 8(n+2)u\operatorname{tr}(A)$) and a certified Rayleigh negative witness ($v^\top A v < -16(n+2)u\,|v|^\top |A|\,|v|$) in roughly 1.5 microseconds per $29\times 29$ matrix, escalating to the zero-float, zero-heap ISO C11 exact certifier (`exact_tier2_core.{h,c}`) only when Tier 1 cannot prove the input clear of the singularity manifold.

### Measured Results (`w2_10600_benchmark_report.json`)

- **Adaptive guard reliability & cost (`10,600` cases, digest `05d3f33656a4d2f735b5b3263004b0bd6cfa7e1b2abddc894596abde3a3f6d37`):**
  - **0 / 10,600** silent sign flips (`0.000%`).
  - **0 / 2,000** false positives and **0 / 2,000** unnecessary escalations on matched interior and DC M-matrix null controls (`S4`).
  - **2.500%** escalation rate (`25 / 1,000`) and **+2.177% median amortized latency overhead** (`1,528.47 ns` vs `1,495.90 ns` raw C11 Cholesky; **3.29×** faster than SciPy `dpotrf` and **22.29×** faster than SciPy `dsyevd`) on the $29\times 29$ operational power-grid stream (`S5_LATENCY`), eliminating all **13 / 1,000** unanimous 3/3 LAPACK silent flips on that stream.
- **Unanimous 3/3 LAPACK ensemble blindspot (`S1_CORE_1000`, `1,000` cases + 12-bin `S1_TUBE`, `600` cases):**
  - `dsyevd`, `dsyevr`, and `dpotrf` unanimously agree on the wrong sign on **15.20% (`152 / 1,000`: 92 false alarms, 60 false-safe unstable matrices)**—peaking at **28.00% (`84 / 300`)** on ungraded $4\times 4$ Hadamard-conjugated matrices (`S1_HAD4`) and **16.25% (`65 / 400`)** on graded Schur triples (`S1_SCHUR3`).
  - Across the 12-bin Wilkinson tube (`S1_TUBE`), LAPACK flips decay from `70%` any / `16%` unanimous (`B00`) to `0%` (`B05+`), while Tier-2 escalation stays `100%` through `B09`, transitions through `62%` (`B10`), and drops cleanly to `0%` (`B11`).
- **Power-grid near-collapse blind zones (`S2`, `1,000` cases):**
  - On `IEEE57`, all three LAPACK routines unanimously misclassify **10 / 200 (5.0%)** unstable states as SPD (up to `1.38e-9 MW`-equivalent margin; `dsyevd` false-safe up to `1.52e-8 MW`), with further unanimous blindspots on `IEEE30` (`6 / 200`) and `IEEE118` (`6 / 200`).
  - On `S2_ACPF2`, rectangular Newton–Raphson phantom-converges past the exact irrational saddle-node nose $P_{\max} = (-61 + 65\sqrt{57})/128$ on **51 / 100** (`tol=1e-8`), **36 / 100** (`tol=1e-10`), and **21 / 100** (`tol=1e-12`) post-nose loads (`0 / 200` guard errors).
- **Orbital conjunction audit (`S3_ORB`, `5,000` trajectories):**
  - `1 Hz` discrete sampling misses **1,267 / 2,500 (50.68%)** genuine breaches (`100%` of `ST2` and `53.4%` of `ST4`).
  - Float64 ECI matrix-inverse evaluation on a 201-point grid commits **501 / 5,000 (10.02%)** errors (`483` false alarms on `ST3`, `18` missed breaches on `ST4`), whereas the C11 adaptive guard commits **0 / 5,000** errors over continuous $[0, 10]$.

### Verification & Caveats

- `./check.sh` and `.github/workflows/verify-binary64-cliff-atlas-w2.yml` verify `SHA256SUMS`, zero-float/zero-heap/zero-`__int128` C11 Tier-2 purity, zero-float stdlib-only exact Python parity, 5-way byte-identical outputs across Python (`-I -B`, `-I -O -B`, `-I -B -W error`) and C11 (`-O3` and ASan/UBSan) on both the 168-case golden set and the full 10,600-case set, **36 / 36 (100%)** adversarial mutant kills across all engines, 16-shard off-host manifest dry-run parity, and live NumPy/SciPy kill gates (`--scipy`).
- Caveats documented directly in `studies/binary64-cliff-atlas-w2/README.md`: the 57- and 118-bus synthetic meshes match bus counts and sparse branch topology rather than proprietary utility datasets; midpoint-aligned orbital trajectories (`k + 1/2`) explain why 201-point `solve` hits `t*` exactly here while off-grid shifts still fail any finite uniform grid; and the off-host shard runner in `deploy/` is verified in `--dry-run --verify-c11` mode because external cloud tokens were not configured in the test environment.
