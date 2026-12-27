# Independent Cross-Family Adversarial Audit & Formal Check: Solid-State Battery Dendrite Fracture & CCD Wall

You are an independent cross-family mechanics, electrochemistry, and Lean 4 auditor (`CPU-only`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, max 4 worker processes).
Attempt to BREAK every claim, numerical solver step, fracture weight function, void-stripping model, pulse-charging result, and Lean theorem in this study!

## Deliverable Under Audit
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v8_ssb_dendrite_wall/deliverable/`
Files: `FINDINGS.md`, `README.md`, `THEOREM_AND_LEAN_BLUEPRINT.md`, `CurrentLimit.lean`, `coupled_ccd_solver.py`, `independent_verifier.py`, `run_all.py`, `profiles.json`, `results.json`, `verification.json`, `SHA256SUMS`.

## Mandatory Adversarial Audit Tasks (Write Audit Results Directly Into `deliverable/` And Seal Cleanly)
1. **Run & Inspect Existing Code and Checksums:**
   - Run `sha256sum -c SHA256SUMS` and `run_all.py` under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
   - Audit `coupled_ccd_solver.py` and `independent_verifier.py` for:
     - Near-crack-tip fracture weight function accuracy (Fett/Tada/Bueckner edge-crack weight function — check against exact textbook/Green's-function formulas for finite-thickness plates `0.1 mm` and `0.5 mm`!).
     - The `110` of `216` solved cases where cracks widen with depth and the creep-free bound was NOT analytically proved (only checked numerically at `99.9%` of assumed ceiling): hunt for an adversarial crack geometry or stress profile that BREAKS the claimed creep-free bound!
     - Central tensile stress back-calculation in thin (`0.1 mm`) vs thick (`0.5 mm`) plates: verify force-balance equilibrium $\int_0^H \sigma_{\text{res}}(x)\, dx = 0$ and verify whether `149 MPa` center tension in `0.1 mm` LPSCl really splits a `1.5 um` buried crack (`K_I = sigma * sqrt(pi * a)` vs `K_Ic`).
     - Pulsed charging falsification (`+5%` to `+111%` peak crack loading at equal average current over `0.1-100 s`): test an independent ODE/PDE transient solver and check whether ANY realistic waveform (duty cycle, reverse rest pulse, asymmetric waveform in `0.1-100 s`) can beat DC on peak loading, or prove a sharp convexity/Jensen lower bound explaining WHY DC minimizes peak loading in that regime!
     - Soft interlayer (`5 ohm cm^2`) & interface resistance (`1 ohm cm^2`) & stripping void-formation model (`0.30 / 1.46 mA/cm^2` vs `0.2 / 1.0` LPSCl experiments): audit every physical constant, units, and boundary condition!
2. **Zero-Shared-Code Independent Verifier (`deliverable/audit_verifier.py`):**
   - Write a completely independent pure-Python verifier (ZERO imports from `coupled_ccd_solver.py` or `independent_verifier.py`, ZERO bare `assert`s — explicit `if not cond: raise RuntimeError(...)`) that:
     - Independently recomputes the weight-function $K_I$ integral, force-balance central tension, stripping limit, optimal graded skin compression vs uniform skin (`43%` LLZO / `3%` LPSCl advantage), and pulse-loading peak vs average comparison.
     - Runs explicit negative/tampered controls (broken force balance, flipped pulse inequality, wrong fracture toughness) and verifies 100% rejection.
     - Outputs deterministic `deliverable/audit_receipt.json` passing 3-flag R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`).
3. **Lean 4 Fresh Audit & Extension (`deliverable/CurrentLimit.lean` / `deliverable/lean/`):**
   - Compile `CurrentLimit.lean` with Lean 4 (reusing the locally installed Lean toolchain from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v6_universal_cert_metatheory/deliverable/lean` — zero network downloads!) and run `$HOME/.local/bin/leanchecker --fresh`!
   - Inspect EVERY theorem in `CurrentLimit.lean` for vacuity, unstated hypotheses, or missing edge cases. Strengthen/extend with any sharp algebraic inequality proved during your audit (e.g., force-balance central tension lower bound, Jensen/convexity pulse peak bound, or graded vs uniform compression variational ratio). Save fresh checker output to `deliverable/lean_replay.txt` (MUST exit `0`, ZERO `sorry`, ONLY standard axioms!).
4. **Honest Verdict, External-Clean Prose & Final Seal:**
   - Write `deliverable/AUDIT_FINDINGS.md` (clear `VERIFIED` / `PARTIAL` / `OBSTRUCTION` verdict, every confirmed figure, every caught bug/caveat/counterexample, honest `N0`/`N1` novelty accounting vs Porz/Chiang/Janek/Kazyak/Fett literature).
   - Update `deliverable/FINDINGS.md` (`<=35` lines) and `deliverable/README.md` ONLY if audit fixes/caveats require updating them, keeping ZERO internal IDs (`V8`, `R1`, `R2`, `R4`, `Track S*`, `SOP-*`, `LPI-*`), ZERO `/home/` paths, ZERO em-dashes (U+2014).
   - Verify `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` returns `0/0 PASS` on `README.md`, `FINDINGS.md`, `AUDIT_FINDINGS.md`, and `THEOREM_AND_LEAN_BLUEPRINT.md`.
   - Regenerate `deliverable/SHA256SUMS` (excluding build caches) and verify `sha256sum -c SHA256SUMS` `RC=0` + 3-flag parity on `run_all.py` and `audit_verifier.py`.
