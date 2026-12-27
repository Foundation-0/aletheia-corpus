# BatteryCert-Q Round 2 — Independent Cross-Family Adversarial Audit, Hardening & Final Seal

You are performing Round 2 independent verification and hardening on `BatteryCert-Q` in `./deliverable/`.
Round 1 built an exact-rational grid-scale BESS thermal runaway & propagation firewall suite (`5/5` certs, `147/147` mutations killed, `3x` mode-parity SHA-256 `ea2fbc5d...`).

## Your Mission (Adversarial, Exact, Zero Mercy)
1. **Read Everything in `./deliverable/` First:**
   - Read `THEOREMS.md` (especially sections 7 and 8 — Round 1's explicit caveats and audit points!), `FINDINGS.md`, `README.md`, engine, independent checker, mutation suite, and certificates.
2. **Independent Mathematical & Code Audit:**
   - Audit the exact rational `exp(x)` bracket (Taylor series + remainder proof) inside the independent checker — prove zero rounding leaks or wrong-sign remainder bounds on negative/positive arguments!
   - Verify EVERY continuous-time enclosure step (Picard/Taylor/monotone/Arrhenius bounds), the `4,741 s` onset-free outage bound, the `[7440.5, 7445.5] s` (`0.067%`) runaway bracket, the `430 K` unstoppable-escape lower bound, and the arbitrary-schedule `3.6 MJ` multi-cell passive thermal firewall proof (does it truly hold over ALL measurable release schedules `Q_1(t) >= 0` with `integral Q_1(t) dt <= 3.6 MJ`, or only piecewise-constant/bounded schedules? Audit strictly and tighten if needed!).
   - Check engine AND checker for ANY floating-point calls (`float(`, `math.*`, float literals), bare `assert`s, parser bypasses (floats, exponents, `NaN`/`Inf`, booleans, null, negative integer zero, nested/escaped duplicate keys, Python-version-drift strings `"1_1/2"`, `"1/ 2"`, huge-integer/exponent DoS), or statement-binding loopholes when digests are disabled!
3. **Repair, Tighten & Seal:**
   - Fix ANY defect or looseness found; eliminate any remaining floats from engine/checker if present; add independent arithmetic control checks and extra adversarial mutations for every edge case!
   - Re-verify:
     - `100%` certificate acceptance by zero-shared-code checker
     - `100%` mutation kill rate (both with and without digest pins; `0` false accepts, `0` crashes)
     - `3x` Python interpreter-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical SHA-256
     - `sha256sum -c SHA256SUMS` clean over all files in `deliverable/` (excluding `SHA256SUMS` itself; `0` `__pycache__`)
     - Zero `/home/` paths, zero em-dashes (`—`), zero internal IDs (`R4`, `Track S*`, `EXP-*`, `SOP-*`, `CS-*`, `LPI-*`, `Wave-*`, `Round-*`) in `README.md`, `FINDINGS.md`, `THEOREMS.md`
     - `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/README.md --dupes --strict` (`0/0` PASS) and same on `deliverable/FINDINGS.md`.
4. **Receipt:**
   - Write `./ROUND2_AUDIT_RECEIPT.md` (outside `deliverable/`) summarizing before/after checks, every finding/fix, final mode-parity SHA-256, and PR readiness for `[REDACTED_SECRET:private_org_ref]` (`studies/battery-cert-q/`).
