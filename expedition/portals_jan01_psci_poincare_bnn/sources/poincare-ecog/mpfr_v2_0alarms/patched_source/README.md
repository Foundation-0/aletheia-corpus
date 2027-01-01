# ARIP 130+ Digit Ball-Verified MPFR Solver & Sweep Package

Self-contained C99 + OpenMP + MPFR directed-rounding ball solver and Python sweep harness designed to be built and executed on a fast CPU, streaming full-precision results and an immutable SHA-256 receipt directly into ARIP.

> **Honest Scope (Strict `v3.tex` + Phase IV Framing)**
> - **Unconditionally proved:** The **13 Lean 4 theorems** (`Method2PrimeSieve`, `KalmarMobiusDuality`, `PrimeTensionLaplacian`) hold for all $n \ge 2$ and $x > 0$ (zero `sorry`s, Lean 4.33.1 + Mathlib4).
> - **VCU118 S2 report role:** Hardware rulebook guardrail audit only — it did **not** independently prove analytical sections §1.1–§2.13.
> - **Finite-$L$ certification:** Certifies finite $L$ (v3 baseline up to $L = 1.25$; `--extend-L` tests $L = 1.35, 1.50$).
> - **$L \to \infty$ remains OPEN** (equivalent to RH). Nothing in this package claims or assumes $L \to \infty$.
> - **Phase IV separations preserved:** Pole-bearing $\zeta(s)$ and pole-free non-principal $L(s, \chi_5)$ are never conflated. Permanent quarantines (`§2.1–§2.6, §2.8, §2.9, §2.11`) and revivable scopes (`§2.7`, `§2.10`, `§2.12 Part 2`) are explicitly tagged.

---

## Package Contents

| File | Role |
|---|---|
| [Makefile](Makefile) | Builds `libtridiag_newton.so` and `libarip_ball_solver.so` (`-O3 -std=c99 -fopenmp -fPIC`). |
| [tridiag_newton.h](tridiag_newton.h), [tridiag_newton.c](tridiag_newton.c) | Hardened Sturm–Newton symmetric tridiagonal eigensolver (`max_bisect = prec + 128`, pure binary tolerance `2^-(prec-16)`, scale-adaptive inverse iteration, even & odd Slepian/Prolate builders). |
| [mpfr_ball.h](mpfr_ball.h) | Header-only, aliasing-safe, outward-rounded MPFR interval/ball arithmetic (`mball_t`, `cmball_t`) with domain/zero-div/NaN/Inf guards, dual `RNDD`/`RNDU` decimal string parsing, and exact `%.*RDe`/`%.*RUe`/`%.*RNe` JSON serialization. |
| [arip_ball_solver.h](arip_ball_solver.h), [arip_ball_solver.c](arip_ball_solver.c) | 5 exported C ABI entry points: self-test, Step 1 Markovian Slepian-Schur, Step 2 Lehmann–Temple, 7-mode Operator & Dual-Descent Audit (with Nyquist-subpanel parity split), and Global-Line Reflected $D_{\mathrm{PE}}^{(\le P)}$ & L1-Hardened Exterior Wake (Branch 5C smooth window). |
| [arip_130d_sweep.py](arip_130d_sweep.py) | Zero-workspace-import CLI sweep driver binding `libarip_ball_solver.so` via `ctypes` across Suites 0–5 with streaming JSONL ledger, resume support, degeneration alarm scan, and SHA-256 ARIP receipt. |

---

## Build Prerequisites

- **Linux x86_64/arm64**, GCC with OpenMP support (`gcc >= 9`)
- **MPFR** and **GMP** development headers (`libmpfr-dev`, `libgmp-dev`)
- **Python 3.9+** with `mpmath` (`pip install mpmath`)
- Optional: `python-flint` (enables independent FLINT/Arb constant overlap check in Suite 0)

---

## Build & Run

```bash
cd arip_130d_ball_solver

# 1. Build shared libraries (auto-runs automatically from Python unless --no-build is passed)
make

# 2. Fast smoke sweep
python3 arip_130d_sweep.py --profile quick --cert-digits 130 --work-digits 190 --out-dir ./arip_130d_quick

# 3. Standard full 130-digit sweep (default)
python3 arip_130d_sweep.py --profile standard --cert-digits 130 --work-digits 190 --out-dir ./arip_130d_output

# 4. Exhaustive sweep extending past v3 baseline L = 1.25 (resumable)
python3 arip_130d_sweep.py --profile exhaustive --extend-L --strict-rel --resume --cert-digits 130 --work-digits 200 --out-dir ./arip_130d_exhaustive
```

### CLI Options (`arip_130d_sweep.py`)

- `--profile {quick,standard,exhaustive}` — Grid density (default: `standard`).
- `--cert-digits INT` — Target flat certified decimal digits per ball (default: `130`).
- `--work-digits INT` — Working MPFR precision in decimal digits (default: `190`; auto-raised to `>= cert_digits + 60`).
- `--threads INT` — Sets `OMP_NUM_THREADS` (`0` = OpenMP default).
- `--extend-L` — Adds finite $L = 1.35, 1.50$ beyond the v3 baseline $L = 1.25$.
- `--suites 0,1,2,3,4,5` — Comma-separated suite selector.
- `--strict-rel` — Flags an alarm if **any** finite ball falls below `cert_digits` relative precision.
- `--resume` — Skips `case_id`s already recorded in `arip_130d_cases.jsonl`.
- `--no-build` — Fail instead of invoking `make` if `libarip_ball_solver.so` is missing.
- `--out-dir PATH` — Output directory for JSONL ledger and ARIP receipt.

---

## Certification Guarantees & Numerical Architecture

1. **Directed rounding everywhere in C:** Every `mball_t` tracks `[lo, hi]` with `lo` rounded down (`MPFR_RNDD`) and `hi` rounded up (`MPFR_RNDU`). Input decimal strings are parsed twice (`RNDD` + `RNDU`) so zero input bits are lost.
2. **Zero `float64` in certification logic:** Certified digit counts use `mpfr_log10` (avoiding IEEE-754 underflow past `1e-308`). Python audit comparisons use `decimal.Decimal` and `mpmath.iv`.
3. **Interval-Newton Gauss–Legendre:** Nodes and weights are rigorously enclosed via 1-step Interval Newton contraction on $P_n$ / singularity-free $P_n'$.
4. **Analytic Bernstein lag quadrature bounds:** `plan_lag_quadrature` computes an explicit `MPFR_RNDU` Bernstein ellipse error bound and folds it directly into every matrix entry.
5. **Exact special functions:**
   - Tangent-number Bernoulli table $|B_{2m}| = 2m T_m / (4^m(4^m - 1))$ (zero subtractive cancellation) + Olver/DLMF 5.11.2 remainder-bounded complex digamma $\psi(1/4 + i\omega/2)$.
   - Miller backward recurrence + Neumann normalization + ball recurrence-residual enclosure for spherical Bessel $j_m$.
   - Exact rational Legendre log/log² moments for near-wall singular integration in Step 2.
6. **Rump verified linear algebra:**
   - Preconditioned congruence SPD/HPD certificates (`mball_certify_spd_real`, `cmball_certify_hpd`).
   - Verified complex matrix inversion (`cmball_verified_inv`, $\theta_\infty < 1$).
   - Generalized Hermitian Cholesky congruence $C = L^{-1} G_{\mathrm{gap}} L^{-*}$ in `arip_ball_global_wake_and_dpe`, paired with a ball Rayleigh quotient upper bound and Rump HPD lower-bound certification of $G_{\mathrm{gap}} - \mu_{\mathrm{lo}} M_{\mathrm{out}} \succ 0$.
7. **Known honest boundaries:**
   - `arip_ball_global_wake_and_dpe` returns `supported: false` (`rc = -3`) for `mode = 6` (uncontaminated Beurling), because the integer-prime $D_{\mathrm{PE}}$ sieve is not defined on generalized Beurling integers; use `arip_ball_operator_audit(mode=6, ...)` instead.
   - `M_ext` in exterior wake assembly is capped at `50000` and **explicitly flagged** via `"M_ext_truncated": true/false` in JSON and scanned by Suite 5.
   - In Suite 0, `mp.siegelz` / `mp.dirichlet` root polishing runs in high-precision `mp.mp` at `work_digits + 20` with endpoint sign-change / Krawczyk contraction checks (not pure `mp.iv` evaluation of $\zeta$/$L$).

---

## Output & ARIP Receipt Schema

The run directory contains:
1. `arip_130d_cases.jsonl` — Streaming line-delimited JSON record for every case (`suite`, `case_id`, `timestamp_utc`, `rc`, `meta`, `result`).
2. `arip_130d_sweep_receipt.json` — Immutable summary receipt containing:
   - `schema`: `"arip_130d_ball_sweep_receipt_v1"`
   - `honest_scope`: explicit flags for Lean 4 (13 theorems), VCU118 S2 role, `analytical_sections_1_1_to_2_13_proved: false`, `L_to_infinity_status: "OPEN (equivalent to RH)"`, Phase IV quarantines & revivable scopes
   - `host_identity`, `run_config`
   - `metrics`: `total_cases`, `total_balls_audited`, `min_certified_abs_digits`, `min_certified_rel_digits`, `worst_back_res`, `worst_rump_theta_inv`, `worst_pde_W_sub_rel`, `worst_def_id_err`, `worst_fact_err`, `sign_W_vs_S_agree_pct`, `truncated_wake_cases`, `alarm_count`, `degeneration_free`
   - `sha256_manifest`: SHA-256 digests of all source files, `libarip_ball_solver.so`, and `arip_130d_cases.jsonl`.

Exit code is `0` when `degeneration_free == true` (zero alarms) and `2` when any alarm was raised (all alarms are listed in `alarms_sample`).

---

## Verification Note

This package was produced and **statically audited only** (no compilation or execution was performed in the authoring session). Please compile and run `--profile quick` first to confirm clean GCC/MPFR/OpenMP linkage and inspect the initial Suite 0 receipt before launching `--profile standard` or `--profile exhaustive`.
