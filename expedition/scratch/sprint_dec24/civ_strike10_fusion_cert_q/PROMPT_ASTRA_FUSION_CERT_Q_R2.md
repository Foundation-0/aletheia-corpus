You are conducting Round 2 adversarial cross-family audit, completion, mutation hardening, and sealing of **FusionCert-Q** (`civ_strike10_fusion_cert_q/deliverable/`), an exact-rational (`fractions.Fraction`, ZERO floats!) verifier for **Tokamak Vertical Displacement Event (VDE) Stability, PF-Coil Voltage Saturation Blindness, and Nonlinear Recovery Basins**.

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike10_fusion_cert_q/`

Round 1 (already built in `deliverable/`):
- `deliverable/fusion_cert_engine.py` (22 KB)
- `deliverable/check_fusion_certificate.py` (37 KB)
- `deliverable/certificates/{baseline_basin,linear_blindness,bracket_adverse,recovery_upgrade}.json`

Your mission (Adversarial Round 2 — break any hidden flaws, complete, harden, and seal!):
1. **Physics & Mathematical Soundness Audit:**
   - Inspect EVERY equation in `fusion_cert_engine.py`, `check_fusion_certificate.py`, and all 4 JSON certificates (`baseline_basin`, `linear_blindness`, `bracket_adverse`, `recovery_upgrade`).
   - Verify the exact continuous-time vs discrete-time tokamak vertical instability model (plasma vertical displacement $z$, passive-vessel eddy current $I_w$, active PF-coil current $I_c$, voltage saturation $|V_c| \le V_{\max}$, destabilizing magnetic field decay index / growth rate, nonlinear vessel/coil inductance or saturation bounds).
   - Check every Lyapunov / barrier / exact-rational tube inequality: verify whether `check_fusion_certificate.py` actually proves the claimed continuous-time or discrete-time theorems WITHOUT ANY unpinned statement loopholes, sign errors, or float approximations!
   - If you discover ANY physics/sign bug, missing guard, float call/literal, or unpinned checker loophole, repair it cleanly and regenerate all 4 certificates deterministically.
2. **Zero-Float AST Audit + Pinned & Unpinned Mutation Suite:**
   - Audit EVERY `.py` file in `deliverable/` for ZERO `float`, ZERO float literals, ZERO `math.exp`/`math.sqrt`/`math.log` (only exact `fractions.Fraction` / `int` arithmetic), ZERO bare `assert`s (explicit `if not cond: raise AssertionError(...)`), ZERO `__pycache__`.
   - Build (or expand) `deliverable/mutation_tests.py` testing BOTH pinned AND unpinned adversarial mutations (including forged certificates with weakened saturation bounds, loosened tolerances, shortened horizons, altered initial states, flipped signs, missing steps, and sabotaged engines) plus clean positive/negative controls — require **`100%` kill rate** (`0` false accepts, `0` crashes)!
   - Run full 3-mode CPython parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on `check_fusion_certificate.py` and verify byte-identical SHA-256 verification digest!
3. **Sealing & External-Ready Documentation:**
   - Write `deliverable/FINDINGS.md` (`<= 40 lines`), `deliverable/METHODS.md`, and `deliverable/README.md` (concrete exact numbers, exact rational margins, explicit honest scope limitations of reduced lumped-coil/vessel VDE model vs full 2D free-boundary MHD / halo currents, exact reproduction commands, ZERO internal project tags [`R4`, `Track S*`, `EXP-*`, `SOP-*`, `CS-*`, `LPI-*`, `Wave-*`, `Round-*`], ZERO `/home/` paths, ZERO em-dashes).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <md> --dupes --strict` on `FINDINGS.md` and `README.md` (`0` failures!).
   - Generate `deliverable/SHA256SUMS` covering all deliverable files except itself and verify `sha256sum -c SHA256SUMS` passes `100%`!
   - Do NOT use GPU (`CUDA_VISIBLE_DEVICES=""`).
