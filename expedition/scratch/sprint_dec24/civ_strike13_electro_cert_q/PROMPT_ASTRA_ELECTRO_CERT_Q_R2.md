# Civilization Strike 13 — ElectroCert-Q (Round 2 Cross-Family Adversarial Audit, Hardening & Sealing)

Working directory: `$HOME/Projects/expedition/scratch/sprint_dec24/civ_strike13_electro_cert_q/deliverable/`

Round 1 built a full exact-rational PEM electrolyzer H2-in-O2 crossover & interlock-trap verifier (`electro_engine.py`, `verify_electro_certs.py`, `mutation_tests.py`, `run_all.py`, `certs/cert{1..4}_*.json`, `FINDINGS.md`, `METHODS.md`, `README.md`, `SHA256SUMS`). Note that Round 1 hit its wall-clock cap right at the tail (`rc=124`), and its last log line printed a `TypeError` inside a sabotaged-engine mutation (`('gas holdup doubled', 'cert4', 'BUILD TypeError(...)')`).

## Your Adversarial Audit & Hardening Mission
1. **Run Everything Fresh from Scratch (3-Mode Python Parity + Zero-Float Audit):**
   - Run `run_all.py`, `verify_electro_certs.py`, and `mutation_tests.py` across ALL THREE modes: `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
   - Confirm ZERO `float`, ZERO `math.*` floating calls, ZERO bare `assert` statements (`ast` scan!), ZERO `/home/` paths, ZERO `__pycache__`.
2. **Adversarial Mathematical & Physical Review of All 4 Certificates + Verifier Independence:**
   - Verify `verify_electro_certs.py` shares ZERO code/imports with `electro_engine.py` and actually checks every continuous-time ODE enclosure, Arrhenius / Henry / Fick / Darcy crossover bound, pressure-bleed/interlock transition, uncertainty-box cell coverage, and SHA-256 digest!
   - Inspect EVERY mutation in `mutation_tests.py` — especially that `'gas holdup doubled'` `BUILD TypeError`! Ensure EVERY sabotaged-engine test tests genuine verifier rejection (not accidental crash on `None`), AND verify BOTH unpinned (`hash_pin=False`) AND pinned (`hash_pin=True`) modes kill `100%` of mutants for the exact expected reason!
   - Check EVERY single number claimed in `FINDINGS.md`, `README.md`, and `METHODS.md` (`0.85%`, `0.81%`, `73.727–73.728 s`, `135.006–135.007 s`, `5.551%–5.553%`, `163.269 vs 163.268 um`, `333.700 vs 333.701 K`, `1.039e-6`, `0.185 vs 0.594906`, `68.9%`, `17.308 s`, `88.733 s`, `2.78 vs 2.79 s`, `85.68 vs 85.69 s`, mutant/check counts, checker digest) against live execution output. Fix any discrepancy or subtle soundness gap cleanly!
3. **Reseal & Gate:**
   - Regenerate `SHA256SUMS` covering all deliverable files (excluding `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS` exits `0`.
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" <file> --dupes --strict` on `FINDINGS.md`, `README.md`, and `METHODS.md` — fix any flag until ALL THREE pass `0/0`!
   - Write a short `<= 25` line audit receipt to `../ASTRA_R2_AUDIT_RECEIPT.md` stating `VERDICT: PASS` (or defects fixed + final `VERDICT: PASS`), exact check/mutant counts, 3-mode digest, and `SHA256SUMS` count.
