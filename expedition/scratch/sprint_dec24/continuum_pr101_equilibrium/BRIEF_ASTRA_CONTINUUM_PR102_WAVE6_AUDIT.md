# Worker Brief — Zero-Shared-Code Adversarial Verification of `Foundation-0/continuum#102` Wave 6 (`ANGULAR_WAVES`, `CLOCK_WALL` Thms 8-9, `MATTER_CLOCK` Thm 4, `QUANTUM_ENERGY` Thm 3)

**Environment & Hygiene Rules (STRICT):**
- CPU-only: `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`. **ZERO GPU use, ZERO repo clones** (keep `/home` disk clean; fetch verbatim files from `Foundation-0/continuum` at exact commit `232730ce7c` using `gh api repos/Foundation-0/continuum/contents/<path>?ref=232730ce7c` or `raw.githubusercontent.com` / `gh pr view 102`, and verify against any local checkout if already present without modifying it).
- Do NOT push to GitHub or post comments directly from this worker; stage all deliverables locally in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/pr102_wave6_audit/`.
- Any Python verification script you write MUST pass R4 3/3 (`-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical stdout, zero bare `assert` statements).
- Any external-facing draft comment MUST follow `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` + `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` and pass `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <file>` with `0/0` (zero em dashes, zero internal IDs like `LPI-`/`SOP-`/`Track S*`, zero `/home/` paths, zero model/vendor/CLI names).

---

## Context
Collaborator `orda-aska` pushed 8 new commits to draft PR `Foundation-0/continuum#102` (`bayan/amazing-sagan-la2z5w`, head `232730ce7c`, latest push `2026-12-29T13:38:11Z`) since our prior audit (`d4782cb`):
1. `15b56c8c`: Corrected regularity claim in `CLOCK_WALL.md` (Theorems 8 & 9: finite-affine-length singularity for `Q != 0, mu = 0`, per-turn contraction ~`0.334-0.337`, vs completeness for `mu > 0`) and added `MATTER_CLOCK.md` (Theorems 2-4: ordinary null-energy matter cannot supply the clock; phase `phi = n*pi/w` rest gives exact Reissner-Nordstrom white hole).
2. `ac42906a`: `QUANTUM_ENERGY.md` (Theorems 1-3: 2D quantum warmth `mu = q*kappa^2 > 0` suffices for completeness; classical equal-mass white hole charges `0 < Q_n < M`).
3. `232730ce` (HEAD, completely unreviewed): `ANGULAR_WAVES.md` + `verify_angular_waves.py` (+346 lines): claims that in 4D, angular quantum waves (large-`ell` effective temperature takeover) cause the quantum energy to diverge at the white-hole horizon even at the equal-mass charges `Q_n`, invalidating the 2D quantum-energy selection of the equal-mass white hole while leaving classical Theorem 3 intact.

## Required Work (Zero-Shared-Code Independent Verification & Bare-Operator Peel)
1. **Fetch & Archive Exact T0 Snapshots** (at commit `232730ce7c`) into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/pr102_wave6_audit/t0_232730ce/`:
   - `studies/entropic-madelung-equilibrium/ANGULAR_WAVES.md` & `verify_angular_waves.py`
   - `studies/entropic-madelung-equilibrium/QUANTUM_ENERGY.md` & `verify_quantum_energy.py`
   - `studies/entropic-madelung-equilibrium/MATTER_CLOCK.md` & `verify_matter_clock.py`
   - `studies/entropic-madelung-equilibrium/CLOCK_WALL.md` (especially the regularity correction & Theorems 8-9)
   - `studies/entropic-madelung-equilibrium/ROTATING_INTERIOR.md` (brief check of the 5D/4D spin affine-length statement)
2. **Audit Target 1 — `ANGULAR_WAVES.md` (`232730ce`, Priority #1):**
   - Independently derive from first principles (zero code copied from `verify_angular_waves.py`) the 4D scalar-field mode equation, angular centrifugal barrier `ell(ell+1)/r^2`, transmission/greybody / Bogoliubov scattering across the clock-wall bounce, and the large-`ell` temperature/stress-energy scaling at the white-hole horizon.
   - Check EVERY hidden assumption:
     - Does the divergence at equal-mass `Q_n` actually follow from the mode-sum / Bogoliubov calculation, or is there an analytic subtlety (UV subtraction / Hadamard state / Boulware vs Unruh vacuum / high-`ell` WKB exponential greybody suppression vs geometric-optics amplification / sign of effective surface gravity)?
     - If the divergence IS genuine (confirming `orda-aska`), derive the sharpest closed-form asymptotic formula for the large-`ell` takeover and the exact condition separating divergent vs finite horizon flux — and check whether `mu > 0` (endless interior) genuinely avoids it or merely pushes the energy growth elsewhere (back-reaction question).
     - If ANY step in `ANGULAR_WAVES.md` or `verify_angular_waves.py` has a bug, overclaim, boundary-condition slip, or missing hypothesis, isolate a minimal concrete counterexample / exact numerical discrepancy!
3. **Audit Target 2 — `CLOCK_WALL.md` Theorems 8 & 9 (Analytic Derivation of Contraction Factor):**
   - `CLOCK_WALL.md` reports per-turn affine-length contraction `0.334-0.337` as COMPUTED (`total ~ 1.10 M` at `Q = 0.9, E_c = 30`).
   - Derive the EXACT analytic formula / tight upper & lower bounds for the per-turn affine-length ratio directly from the ODEs/field equations (turning "COMPUTED" into a tight proof or finding where the ratio depends on `(Q, E_c, M)` and whether any corner breaks the contraction < 1!).
   - Verify Theorem 9 (`mu > 0` completeness, including the small-`mu = 1e-4` regime) independently with a zero-shared-code high-precision ODE integrator.
4. **Audit Target 3 — `MATTER_CLOCK.md` Theorems 2-4 & `QUANTUM_ENERGY.md` Theorem 3:**
   - Independently verify the null-energy obstruction (Theorem 2), the `phi = n*pi/w` vanishing identity (Theorem 3), the Reissner-Nordstrom white-hole junction conditions at clock rest (Theorem 4: check continuity of induced metric + extrinsic curvature / Israel junction conditions — is there a hidden thin shell / distributional stress-energy if the clock abruptly stops, or is it `C^1`/`C^2` smooth?), and the classical equal-mass charge `Q_n` root-finding (`QUANTUM_ENERGY.md` Theorem 3).
5. **Zero-Shared-Code Verification Script + `apros 0/0` Ping-Pong Draft:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/pr102_wave6_audit/verify_pr102_wave6_independent.py` (zero shared code with `orda-aska`'s scripts; stdlib / `mpmath` / `scipy` as available; zero bare `assert`s; passes R4 3/3 byte-identical).
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/pr102_wave6_audit/PR102_WAVE6_PINGPONG_COMMENT_DRAFT.md` (concise, respectful peer-to-peer scientific reply for `Foundation-0/continuum#102` summarizing exact verified confirmations, exact analytic derivations we contribute, and any sharp edge cases/questions, passing `verify_apros_gate.py --dupes --strict` with `0/0`).

## Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/pr102_wave6_audit/PR102_WAVE6_INDEPENDENT_AUDIT_REPORT.md` ending with `# VERDICT: PR102_WAVE6_AUDIT_COMPLETE` (or explicit failure/falsification verdict). Include:
- Executive verdict table across `ANGULAR_WAVES.md` (`232730ce`), `CLOCK_WALL.md` Thms 8-9, `MATTER_CLOCK.md` Thms 2-4, and `QUANTUM_ENERGY.md` Thms 1-3 (`VERIFIED` / `SHARPENED_TO_PROOF` / `PARTIAL` / `FALSIFIED`)
- Exact analytic derivation of the per-turn affine-length contraction factor & Israel junction check at clock rest
- Exact 4D large-`ell` mode/temperature analysis + comparison against `verify_angular_waves.py`
- R4 3/3 checksum + `apros 0/0` confirmation for `PR102_WAVE6_PINGPONG_COMMENT_DRAFT.md`.
