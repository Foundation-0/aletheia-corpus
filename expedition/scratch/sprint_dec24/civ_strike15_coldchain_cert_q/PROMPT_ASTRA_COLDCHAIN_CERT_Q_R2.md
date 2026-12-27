# Civilization Strike 15 — ColdChainCert-Q (Round 2 Cross-Family Adversarial Audit, Hardening & Sealing)

Working directory: `$HOME/Projects/expedition/scratch/sprint_dec24/civ_strike15_coldchain_cert_q/deliverable/`

Round 1 generated `coldchain_engine.py` (25 KB), `verify_coldchain_certs.py` (36 KB), `mutation_tests.py` (28 KB), and all four exact-rational certificates (`certs/cert{1,2,3,4}.json`, 6.2 MB total), hitting its wall-clock cap right before final 3-mode parity confirmation, `FINDINGS.md`, `README.md`, and `SHA256SUMS`.

## Your Adversarial Audit & Hardening Mission
1. **Deep Physics, Soundness & Zero-Float Audit:**
   - Read `../PROMPT_OPUS56_COLDCHAIN_CERT_Q_R1.md` and inspect `coldchain_engine.py`, `verify_coldchain_certs.py`, `mutation_tests.py`, and all 4 `certs/cert{1..4}.json`.
   - Verify `verify_coldchain_certs.py` shares ZERO code/imports with `coldchain_engine.py` and checks EVERY continuous-time Stefan phase-change enthalpy-temperature relation, solid-vs-liquid conductance jump, door-opening pulse, truncation-error enclosure, uncertainty-box cell coverage, thermodynamic upper bound, and SHA-256 digest!
   - Confirm ZERO `float`, ZERO `math.*` float calls, ZERO bare `assert` statements (`ast` scan!), ZERO `/home/` paths, ZERO `__pycache__`.
   - Fix ANY soundness gap, slow check, or mutation edge case cleanly (and regenerate `certs/*.json` deterministically if any engine fix is made).
2. **Full 3-Mode Python Parity & Mutation Verification:**
   - Run `verify_coldchain_certs.py` and `mutation_tests.py` across ALL THREE modes: `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
   - Confirm `100%` of mutations (>= 150 distinct pinned AND unpinned mutations, plus positive/negative controls) are KILLED for the exact expected reason in BOTH pinned and unpinned modes, and identical deterministic verifier digest across all 3 modes!
3. **Seal Deliverable & Gate Prose:**
   - Write `deliverable/FINDINGS.md` (`<= 40` lines) and `deliverable/README.md` (`<= 40` lines) with exact verified rational numbers, holdover hours, efficiency ratio vs thermodynamic ceiling, mutant/check counts, verifier digest, and honest limitations.
   - NO em-dashes (U+2014), NO `/home/` paths, NO internal IDs (`Track S*`, `EXP-*`, `SOP-*`, `CS-*`, `LPI-*`, `R4`, `Wave-*`, `Round-*`).
   - Verify `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" <file> --dupes --strict` passes `0/0` on BOTH `FINDINGS.md` and `README.md`!
   - Generate `deliverable/SHA256SUMS` covering all deliverable files (excluding `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS` exits `0`.
   - Write a concise `<= 20` line audit receipt to `../ASTRA_R2_AUDIT_RECEIPT.md` stating `VERDICT: PASS` (plus any defects caught/fixed), exact check/mutant counts, 3-mode digest, and `SHA256SUMS` count.
