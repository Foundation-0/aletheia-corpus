You are conducting Round 2 adversarial cross-family audit, strengthening, and sealing of **HydroCert-Q** (`civ_strike11_hydro_cert_q/deliverable/`), an exact-rational (`fractions.Fraction`, ZERO floats) verifier for hydroelectric penstock & municipal aqueduct water hammer, column-separation cavitation, and interval-robust two-stage valve closure.

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike11_hydro_cert_q/`

Adversarial Audit Checklist (try genuinely to break Round 1!):
1. **Physics & Discretization Soundness Audit:**
   - Inspect every governing equation in `deliverable/hydro_cert_q/` and `deliverable/verify_hydro_certs.py`:
     - Verify Courant condition `dx = a * dt`, characteristic equations $C^+$ and $C^-$, sign of quadratic Darcy-Weisbach friction term $-R Q |Q|$ along characteristics, valve orifice equation $Q_v = C_d \tau(t) \sqrt{H_v - H_{\text{atm}}}$ (exact rational square-root sandwich!), and vapor-cavity volume balance $\Delta V_{\text{cav}} = (Q_{\text{out}} - Q_{\text{in}}) \Delta t$ with cavity collapse condition $V_{\text{cav}} \to 0$.
     - Check whether interval arithmetic / tube propagation in Cert 3 (the `±5% a / ±15% f / ±3% H0` parameter box) is **100% sound** for ALL parameter combinations inside the box (including non-monotonic coupling between wave speed $a$, Courant step $dt$, impedance $B = a / (g A)$, and friction $R$!). If ANY subtle interval-wrapping or fixed-$dt$ assumption exists when $a$ varies over $\pm 5\%$, **expose it honestly and either fix it with rigorous Courant/interpolation interval envelopes OR tighten the theorem statement & certificate so it is 100% mathematically airtight!**
2. **Zero-Shared-Code Independent Checker & Loophole Audit:**
   - Audit `verify_hydro_certs.py` for ANY unpinned statement loopholes (e.g., can a forged certificate weaken tolerances, alter boundary head, shorten horizon, or skip steps while still returning `ACCEPT` when SHA-256 pins are turned off?).
   - Audit AST of EVERY Python file in `deliverable/` for ZERO `float`, ZERO `math.sqrt`/`math.exp`/`math.log`, ZERO float literals (`1.0`, `1e-3`), ZERO bare `assert`s, ZERO `__pycache__`.
   - Expand `mutation_tests.py` with any new adversarial unpinned forgery attacks you discover (require `100%` kill rate pinned AND unpinned!).
3. **3-Mode CPython Parity & Sealing:**
   - Re-verify full certificate regeneration, independent checking (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` -> byte-identical SHA-256 digest), and mutation suite.
   - Polish `deliverable/FINDINGS.md` (`<= 40 lines`), `deliverable/METHODS.md`, and `deliverable/README.md` (if present) so all claims match exact audited scope (explicitly noting 1D discrete MOC scope vs continuous PDE/3D FSI), zero internal project tags (`R4`, `Track S*`, `EXP-*`, `SOP-*`, `CS-*`, `LPI-*`, `Wave-*`, `Round-*`), zero `/home/` paths, zero em-dashes, and `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <md> --dupes --strict` passes cleanly (`0` failures)!
   - Regenerate `deliverable/SHA256SUMS` covering every file in `deliverable/` except itself and confirm `sha256sum -c SHA256SUMS` passes `100%`.
   - Do NOT use GPU (`CUDA_VISIBLE_DEVICES=""`).
