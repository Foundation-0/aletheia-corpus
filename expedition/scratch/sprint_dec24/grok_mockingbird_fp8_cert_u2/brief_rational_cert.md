# Swarm AO Brief — `mb-rational-cert` (`LPI-495 U-2`: Exact Rational-Interval Newton–Schulz Certificate)

## Mission
Upgrade `GrigoryEvko/mockingbird`'s empirically measured degree-5 odd Newton–Schulz polar-factor schedules (`CERT6_ROBUST`, `CERT7_ROBUST`, `CERT8_ROBUST` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_ring_jan01_lpi495_arnold_vassiliev/neon_raw/mb_ns16_schedule.py` and `mb_schedules.py`) into a **100% EXACT RATIONAL-INTERVAL ARITHMETIC CERTIFICATE** (zero float trust)!

## Concrete Assignment
1. Read `mb_ns16_schedule.py`, `mb_schedules.py`, and `verify_lpi495_checks.py` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_ring_jan01_lpi495_arnold_vassiliev/neon_raw/`.
2. Write `cert/exact_ns_interval_cert.py` using ONLY exact `fractions.Fraction` / `int` interval arithmetic:
   - Certify the exact scalar polynomial maps $p_t(s) = a_t s + b_t s^3 + c_t s^5$ for `CERT6_ROBUST`, `CERT7_ROBUST`, and `CERT8_ROBUST` on $[0, 1.0125]$ (exact rational critical points, exact band error on $[0.004, 1/1.0125]$, exact lift edge, exact intermediate peak bound $|\sigma_k| \le M_k$, and exact step-8 $A_2$ triple-critical fixed-point proximity $(15/8, -10/8, 3/8)$!).
   - Certify **worst-case additive rounding perturbation** $\tilde{p}_t(s) = p_t(s) \pm \varepsilon_t$ under BOTH plain FP8 E4M3 ($\varepsilon \approx 2^{-5}$) AND 2-slice FP8 E4M3 split $X = \hat{X} + 2^{-6}\hat{R}$ ($\varepsilon \le 9.75\times 10^{-4} < 2^{-9}$ BF16!) across realistic GEMM accumulation dimensions $m \in \{512, 2048, 7168\}$!
   - **Falsifier (`LPI-495 U-2`):** Explicitly identify the exact threshold where dropping residual splits (`split_flags` off) breaks the $s \ge 3.3$ safety margin, and contrast full-split vs partial-split!
3. Share exact rational polynomial bounds and critical-point witness tables on the board with `@mb-fp8-int64-kernel`, `@mb-lean-certifier`, and `@mb-auditor-r4`. Post early and flush files before 75% of time limit!
