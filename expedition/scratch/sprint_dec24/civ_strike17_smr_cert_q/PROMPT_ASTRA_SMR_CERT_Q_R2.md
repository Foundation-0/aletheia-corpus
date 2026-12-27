# Civilization Strike 17 — SMRCert-Q (Round 2 Cross-Family Adversarial Audit, Hardening & Sealing)

Working directory: `$HOME/Projects/expedition/scratch/sprint_dec24/civ_strike17_smr_cert_q/deliverable/`

Round 1 (Opus 5.6) completed all four exact-rational SMR passive natural-circulation decay-heat removal certificates (`4/4` accepted, `238/238` mutants killed, dual-elevation passive upgrade achieving `>= +76.4%` certified SBO coping gain across all 64 cells and `125.2 h = 91.5%` of the corrected `136.8 h` First-Law ceiling).

## Your Adversarial Audit & Hardening Mission
1. **Deep Physics, Soundness & Zero-Float Audit:**
   - Read `../PROMPT_OPUS56_SMR_CERT_Q_R1.md` and inspect every `.py` script, `certs/*.json`, `FINDINGS.md`, and `README.md` (if present).
   - Adversarially audit the corrected First-Law ceiling (including primary sensible heat storage!), natural-circulation buoyancy-friction closure, HX uncover fraction vs pool mass, CHF/DNBR inequalities, subcooling limits, and every truncation-error bound!
   - Verify the independent verifier shares ZERO code/imports with `smr_engine.py`, uses ONLY `fractions.Fraction` / `int`, ZERO `float`, ZERO `math.*` float calls, ZERO bare `assert` statements (`ast` scan!), ZERO `/home/` paths, ZERO `__pycache__`.
   - Look for any subtle soundness gap, circular assumption, untested verifier fault, or edge-case mutation hole — fix cleanly and regenerate deterministically if needed!
2. **Full 3-Mode Python Parity & Mutation Hardening:**
   - Run the verifier and mutation suite across ALL THREE modes: `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
   - Confirm `100%` of mutations (both certificate mutations AND sabotaged-engine / verifier-fault mutations, in BOTH pinned AND unpinned modes!) fail for the exact expected reason, all positive/negative controls pass, and verifier output/digest is byte-identical across all 3 modes!
3. **Seal Deliverable & Gate Prose:**
   - Ensure `FINDINGS.md` (`<= 40` lines) and `README.md` (`<= 40` lines) exist, match live verified numbers 100%, state honest limitations clearly, and have ZERO em-dashes (U+2014), ZERO `/home/` paths, ZERO internal IDs (`Track S*`, `EXP-*`, `SOP-*`, `CS-*`, `LPI-*`, `R4`, `Wave-*`, `Round-*`).
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" <file> --dupes --strict` on `FINDINGS.md` and `README.md` (and `METHODS.md` if present) and confirm `0/0` PASS on every doc!
   - Regenerate/verify `deliverable/SHA256SUMS` covering all deliverable files (excluding `SHA256SUMS` itself) and confirm `sha256sum -c SHA256SUMS` exits `0`.
   - Write a concise `<= 20` line receipt to `../ASTRA_R2_AUDIT_RECEIPT.md` stating `VERDICT: PASS` (plus any defects caught/fixed), exact check/mutant counts, 3-mode digest, and `SHA256SUMS` count.
