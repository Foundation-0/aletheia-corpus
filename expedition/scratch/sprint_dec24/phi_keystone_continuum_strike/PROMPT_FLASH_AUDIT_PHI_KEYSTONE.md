# Cross-Family Adversarial Verification: Golden-Ratio Keystone Continuum Study

You are an independent cross-family verifier auditing `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/phi_keystone_continuum_strike/deliverable/` before shipping it as a PR to `Foundation-0/continuum`.

## Verification Checklist
1. Check `sha256sum -c SHA256SUMS` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/phi_keystone_continuum_strike/deliverable/`.
2. Check Python hygiene: inspect `verify_phi_keystone.py` for bare `assert` statements (`rg -n "^\s*assert\b"`), `/home/` path leaks, internal IDs (`LPI-*`, `Track S*`, `SOP-*`, `CS-*`, `EXP-*`), or model/vendor names.
3. Run `bash replay_python.sh` AND run 3-mode parity (`PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" python3 -I -B verify_phi_keystone.py`, `-I -O -B`, `-I -B -W error`) verifying identical outputs and exit 0.
4. Run `bash replay_lean.sh` (or verify `PhiKeystone.lean` compiles cleanly and passes `leanchecker --fresh` with 0 `sorry`, 0 `native_decide`, 0 `Float`, 0 `#eval`/`#reduce`, and inspect its exact axiom footprint — verify the stated explicit transcendence assumption for the $\pi$ obstruction is honest and non-vacuous!).
5. Write and execute a small zero-shared-code independent exact check script `/tmp/audit_phi_keystone_independent.py` (using Python `int`/`fractions.Fraction`) verifying:
   - $\varphi$ 8-bit Zeckendorf legal word count = 55 (`F_{10} = 55`),
   - $g_{24} = \gcd(F_{24}, F_{23}-1) = 144$ for $m=1$ (gold) and $27720$ for $m=2$ (silver),
   - 12 normalized cyclic triples $(0, \pm 1, \pm \varphi)$ minimum squared chord $= 2 - 2/\sqrt{5}$,
   - Carry-cascade witness (appending `1` to `1010101` forces $\lfloor n/2 \rfloor$ trades),
   - 8-buffer rounded stride counts for $\varphi, \pi, e, \sqrt{2}, 1+\sqrt{2}, \rho$.
6. Check `README.md`, `FINDINGS.md`, `DESIGN.md`, and `PHI_KEYSTONE_CONTINUUM_REPORT.md` with:
   `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict`
   Report any violations cleanly so the shipper can fix them before PR!

## Output
Write a concise audit receipt (`<= 30 lines`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/phi_keystone_continuum_strike/AUDIT_FLASH_VERDICT.md` with:
- Verdict: `PASS` / `PASS_WITH_MINOR_NOTES` / `FAIL`
- Exact check results (`SHA256SUMS`, 3-mode parity, bare-assert count, Lean theorem count & axioms, independent script result, `verify_apros_gate.py` counts per markdown file)
- Any blocking items to fix before opening the `Foundation-0/continuum` PR.
- Clean up `/tmp/audit_phi_keystone_independent.py` after running.
