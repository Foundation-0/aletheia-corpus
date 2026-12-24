CONTINUATION & `SOP-25` POLYNOMIAL DISCOVERY FINISH — Complete, certify, and audit the Track 1A Carry-Harmonic Prime-Lift study already started in `$HOME/Projects/expedition/scratch/track1a_weighted_harmonic_sweep/`!

Working directory: `$HOME/Projects/expedition/scratch/track1a_weighted_harmonic_sweep`
Read existing files FIRST (`explore1.py`, `explore2.py`, `explore2.out`, and `ref_verify_math0_128.py` as needed).

CRITICAL DISCOVERY ALREADY IN `explore2.out` (MUST CERTIFY & EXPLAIN!):
- `s=4, p=7` (`W = -7/24`) lifts `v_7(Delta_1) >= 2` for **EVERY** $m \in \{-2, -1, 0, 1, 2\}$ (UNIFORM in $m$!).
- `s=5, p=23`, `s=6, p=13`, `s=9, p=11`, `s=10, p=11` lift `v_p(Delta_1) = 2` at **`m = 1`**, but DROP BACK to `v_p = 1` at `m = -2, -1, 2`!
- Wieferich hunt ($s = 3..24$): `0` double-lift hits ($v_p(W) \ge 2$ empty).

Exact Tasks (ZERO floats — exact `int` / `fractions.Fraction` ONLY!):
1. **Extract & Certify the Exact Depth-1 Carry Polynomial $P_{s,p}(m) \in \mathbb{F}_p[m]$:**
   - Determine the EXACT dependence of $(\Delta_1 / p) \pmod p$ on $m \in \mathbb{F}_p$ (its exact polynomial coefficients $c_j(s, p) \pmod p$ via exact integer evaluation / Lagrange interpolation over $\mathbb{F}_p$ AND direct derivation from the binomial carry formula!).
   - Verify whether `W(s, p)` is literally $P_{s,p}(1)$ (up to a unit in $\mathbb{F}_p^\times$)!
   - Classify ALL pairs $(s, p)$ with $s \in \{3..12\}$ and primes $5 \le p \le 61$ into:
     - **(A) UNIFORM-IN-$m$ PRIME LIFTS** ($P_{s,p}(m) \equiv 0 \pmod p$ for ALL $m \in \mathbb{F}_p$, i.e., every coefficient $c_j \equiv 0 \pmod p$! Check if `(4, 7)` is unique in this grid or if other uniform pairs exist!),
     - **(B) POINTWISE ROOT LIFTS** ($P_{s,p}(m_0) \equiv 0 \pmod p$ at specific nonzero residues $m_0 \in \mathbb{F}_p^\times$, explicitly confirming `m_0 = 1` for `(5, 23), (6, 13), (9, 11), (10, 11)` AND finding ALL nonzero roots $m_0 \pmod p$ for those pairs!),
     - **(C) Verify higher-depth propagation (`r = 1..4`)** at `(4, 7)`, `(5, 23)`, `(6, 13)`, `(9, 11)`, `(10, 11)` across `m in {-2,-1,0,1,2}`!
   - Also certify the exact **Wieferich negative bound** (`0` $v_p(W_s(p)) \ge 2$ hits for $s \in \{3..24\}$)!
2. **Build Clean Standalone Certified Verifier (`verify_weighted_harmonic_lifts.py`):**
   - ZERO bare `assert`s (use explicit counters + `raise ValueError(...)`), ZERO floats, deterministic sorted-key JSON cert `TRACK1A_WEIGHTED_HARMONIC_CERT.json` with SHA-256.
   - Delete temporary files (`explore1.py`, `explore2.py`, `explore2.out`, `ref_verify_math0_128.py`) AND remove any hidden sandbox dotfiles (`.mcp.json`, `.claude`, etc.) if any appear, BEFORE running `audit-check`!
   - Run `3× -I` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) -> MUST be byte-identical & `FAILURES=0`.
   - Run `$HOME/.local/bin/aletheia audit-check "$HOME/Projects/expedition/scratch/track1a_weighted_harmonic_sweep"` -> MUST `PASS` (`0` JSON/path/syntax errors!).
3. **Write Receipt:**
   Write concise `<=15` line receipt to BOTH:
   - `$HOME/Projects/expedition/scratch/track1a_weighted_harmonic_receipt.txt`
   - `./track1a_weighted_harmonic_receipt.txt`
   with fields: `CHECKS=`, `FAILURES=0`, `CERT_SHA256=`, `PY_3X_PARITY=PASS`, `AUDIT_CHECK=PASS`, `POLYNOMIAL_LAW=`, `UNIFORM_LIFTS=`, `POINTWISE_ROOT_LIFTS=`, `WIEFERICH_HUNT=`, `HIGHER_DEPTH_BEHAVIOR=`, `LEAN_TARGET=`, `VERDICT=`.
