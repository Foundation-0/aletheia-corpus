# Brand-New Public Repository Task: `aska-physical/fluid-compressible-shock-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w8b-fluid-compressible-shock-certs`
(target GitHub repo: `aska-physical/fluid-compressible-shock-certs`, license: **Apache-2.0**).

## Scientific & Engineering Objective
Build an exact-rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **Compressible Gas Dynamics, Exact Rankine–Hugoniot Normal/Oblique Shock Jump Relations, Prandtl Relation, Isentropic Choking, Entropy-Condition Obstructions (Expansion-Shock Ban) & Conservative Finite-Volume Flux Conservation**:

1. **Exact-$\mathbb{Q}$ Rankine–Hugoniot Normal Shock, Prandtl Relation & Hugoniot Adiabat Certificates:**
   - For rational polytropic gas indices $\gamma \in \{5/3, 7/5, 4/3, 2\}$ and exact rational upstream Mach numbers $M_1 \in \mathbb{Q}_{>1}$ (plus exact rational shock-speed ratios), certify exact rational post-shock jumps with **zero residual over $\mathbb{Q}$**:
     1. Exact mass, momentum, and total-enthalpy conservation: $\rho_1 u_1 = \rho_2 u_2$, $p_1 + \rho_1 u_1^2 = p_2 + \rho_2 u_2^2$, $\frac{u_1^2}{2} + \frac{\gamma}{\gamma-1}\frac{p_1}{\rho_1} = \frac{u_2^2}{2} + \frac{\gamma}{\gamma-1}\frac{p_2}{\rho_2}$!
     2. Exact Rankine–Hugoniot pressure/density/temperature/Mach-squared ratios: $\frac{p_2}{p_1} = 1 + \frac{2\gamma}{\gamma+1}(M_1^2 - 1)$, $\frac{\rho_2}{\rho_1} = \frac{(\gamma+1)M_1^2}{(\gamma-1)M_1^2 + 2}$, $M_2^2 = \frac{(\gamma-1)M_1^2 + 2}{2\gamma M_1^2 - (\gamma-1)} < 1$, and exact strong-shock density ceiling $\frac{\rho_2}{\rho_1} < \frac{\gamma+1}{\gamma-1}$ (`4` for monatomic `5/3`, `6` for diatomic `7/5`!).
     3. Exact **Prandtl Velocity Identity** $u_1 u_2 = a_*^2$ and **Hugoniot Adiabat** $\frac{p_2}{p_1} = \frac{(\gamma+1)\rho_2 - (\gamma-1)\rho_1}{(\gamma+1)\rho_1 - (\gamma-1)\rho_2}$!
2. **Exact-$\mathbb{Q}$ Isentropic Stagnation, Sonic Choking ($M=1$) & Conservative 1D Finite-Volume Conservation Certificates:**
   - Certify exact rational stagnation ratios $\frac{T_0}{T} = 1 + \frac{\gamma-1}{2} M^2$ and exact rational Area–Mach choking invariants (strict minimum at $M=1$) for $\gamma \in \{5/3, 7/5, 2\}$.
   - Certify exact **Discrete Conservative Finite-Volume Telescoping Law** ($\sum_j U_j^{n+1} \equiv \sum_j U_j^n$ for periodic / zero-flux boundaries across 1D Burgers & Euler-like conservative flux updates $U_j^{n+1} = U_j^n - \frac{\Delta t}{\Delta x}(F_{j+1/2} - F_{j-1/2})$!), contrasting directly with **Non-Conservative Advective Form Shock-Speed Failure**!
3. **Obstruction & Physical/Numerical Failure Contrasts:**
   - Construct explicit adversarial witnesses: (a) **Unphysical Expansion-Shock Obstruction (2nd Law / Lax Entropy Violation)** — construct an exact subsonic-to-supersonic jump ($M_1 < 1 \to M_2 > 1$) that satisfies ALL THREE Rankine–Hugoniot conservation laws with zero residual yet strictly **decreases thermodynamic entropy** ($\frac{p_2}{p_1}\left(\frac{\rho_1}{\rho_2}\right)^\gamma < 1$, verified via exact integer power inequality $p_2^5 \rho_1^7 < p_1^5 \rho_2^7$ for $\gamma = 7/5$!), proving conservation alone is insufficient without the Lax/2nd-Law entropy condition!
   - (b) **Non-Conservative Form Wrong Shock-Speed Obstruction** (discrete Burgers $u(u_j - u_{j-1})$ giving wrong shock speed vs conservative $\frac{1}{2}(u_j^2 - u_{j-1}^2)$ matching exact Rankine–Hugoniot speed $s = \frac{u_L + u_R}{2}$!), (c) **Exceeding Strong-Shock Density Ceiling** ($\rho_2/\rho_1 \ge \frac{\gamma+1}{\gamma-1}$ forged shock!), and (d) **`binary32` Near-Sonic Mach Cancellation & Non-Conservation Drift** across 1,024 conservative steps!
4. **Bit-Exact C11/SIMD Conservative Finite-Volume Rusanov / Lax–Friedrichs Flux Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement a pure C11 SIMD-dispatched (`scalar`, `AVX2`, `AVX-512F`) exact `int64` fixed-point conservative 1D flux-telescoping Lax–Friedrichs / Burgers-Euler solver conserving total discrete mass/momentum/energy to **0 bits** across thousands of cells and steps.
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int`/`Fraction` oracle, with throughput/speedup benchmarks.

## Strict Quality, Verification & Hygiene Requirements
- **Zero-shared-code exact verification:** Independent Python oracle (`int`, `fractions.Fraction`, `math.isqrt` — zero NumPy/PyTorch required) + independent C11 native verifier/kernel compiled with strict flags (`-std=c11 -O3 -Wall -Wextra -Werror`) and sanitizer check.
- **R4 Strict Parity:** Every Python script/test must pass cleanly under:
  1. `python3 -I -B`
  2. `python3 -I -O -B`
  3. `python3 -I -B -W error`
  with **zero bare `assert` statements** anywhere in library or test code.
- **Adversarial Verification:**
  - Dedicated mutation suite (`>=100` targeted mutations — 100% kill rate) + corrupt-record suite (`>=500` adversarial corruptions — 100% rejection rate).
  - Include honest negative/obstruction witnesses for every failure class above.
- **Zero External Leaks / Hygiene:**
  - `WEIGHTS=0`, no `__pycache__`, **ZERO internal IDs** (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`), **ZERO secrets**, **ZERO model/vendor names** in README, comments, docs, or commits.
  - Natural, crisp, direct technical prose in `README.md` with clear scope, honest limitations, exact result tables, and reproducible commands.
- **Self-Contained Tooling:**
  - Full `LICENSE` (Apache-2.0), `Makefile`, `README.md`, `src/`, `csrc/`, `tests/`, `data/`, `SHA256SUMS` covering all tracked files, passing `$HOME/.local/bin/aletheia audit-check <repo> --json` if available, clean git repo initialized on branch `main`.
- **Resource Discipline:** Single-threaded (`OMP_NUM_THREADS=1`), peak RSS well under `2 GiB`.

## Final Deliverable Receipt
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, Rankine-Hugoniot/Prandtl/expansion-shock-entropy/conservative-flux highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W8B_FLUID_COMPRESSIBLE_SHOCK_CERTS_DEC11.md`
