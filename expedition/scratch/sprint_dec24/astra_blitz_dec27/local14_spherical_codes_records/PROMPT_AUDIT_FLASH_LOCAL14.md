# Independent Blinded Verification Audit — Rational $S^3$ Spherical Codes & Delsarte Certificates (`studies/spherical-codes-exact-certificates/`)

You are an independent adversarial auditor verifying an untrusted submission package before repository publication (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`). Do NOT modify any file inside the source directory `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local14_spherical_codes_records/deliverable`. Copy it to a clean temporary sandbox `$HOME/.cache/aletheia-snaps/audit_s3_spherical/` (`chmod -R u+w` on cleanup, delete the sandbox completely before finishing!).

## Mandatory 7-Point Adversarial Audit Checklist
1. **Archive & Checksum Integrity:** Verify `sha256sum -c SHA256SUMS` exits 0 (`14/14 OK`) in the copied sandbox. Confirm ZERO `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`, or build junk inside `deliverable/`.
2. **Independent Zero-Shared-Code Exact Rational Verification:** Write your OWN fresh short Python verifier in the sandbox (using `fractions.Fraction` / exact `int` arithmetic, reading `points.txt`, `factors.txt`, and `duals.txt` directly — do NOT trust the submission's scripts!) to independently verify:
   - Exact unit-norm rational coordinates on $S^3$ for all three codes (`16`, `32`, `64` points),
   - Exact maximum pairwise inner products (`2288978/5832225`, `78/121`, `6953/8978`) over all distinct pairs (`2,632` pairs total across the three codes),
   - Exact Gram/Delsarte positivity & energy gaps where claimed.
   Run `oracle_a.py` and `oracle_b.py` in all three Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`), confirm byte-identical stdout, and test that perturbing one coordinate triggers rejection (`RC!=0`).
3. **Lean 4.37.1 Clean Rebuild & Fresh Kernel Check (`Init`-only):**
   - Confirm `lean-toolchain` is `v4.37.1`, confirm ONLY `Init` is imported in `Spherical.lean` (NO Mathlib, NO `sorry`, NO custom `axiom`), run `lake build --wfail` (`RC=0`), and run `lake env "$HOME/.local/bin/leanchecker" --fresh -v Spherical` (`RC=0`).
   - **CRITICAL RAM SAFETY RULE:** NEVER run bare `leanchecker`, `leanchecker --help`, or `leanchecker --version`! ONLY run `lake env "$HOME/.local/bin/leanchecker" --fresh -v Spherical` inside the sandbox!
4. **Honest Scope Check:** Confirm `README.md`, `FINDINGS.md`, and `REPORT.md` honestly state that NO N1/N2 unrestricted packing/design table record is claimed and clearly document all baseline comparisons (`24-cell`, `600-cell` subsets).
5. **External Prose & Hygiene Gate:** Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" README.md --dupes --strict` (`0` failures, `0` warnings). Scan all files in `deliverable/` for `/home/`, `/Users/`, internal IDs (`LOCAL14`, `LPI-`, `SOP-`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`), or secrets (`0` hits).
6. **Clean Teardown:** Remove `$HOME/.cache/aletheia-snaps/audit_s3_spherical/` completely (`chmod -R u+w` first, then `rm -rf`) and confirm the source `deliverable/` still passes `sha256sum -c SHA256SUMS` untouched (`14/14 OK`).
7. **Verdict Receipt:** Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local14_spherical_codes_records/AUDIT_FLASH_LOCAL14_VERDICT.md` (`<= 35 lines`) with an explicit `7/7 PASS` or `FAIL` table, exact counts, SHA-256 of `deliverable/SHA256SUMS`, and any defects found.
