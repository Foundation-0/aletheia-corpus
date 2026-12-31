# Close All P1 & P2 Audit Findings and Reseal `quadratic_beta_smith_and_phi_conductor_laws`

## Authoritative Inputs (Read In Full First!)
1. Independent audit report (`VERDICT: PASS_WITH_FIXES | P0:0 | P1:2 | P2:8`):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_OPUS112_QUADRATIC_BETA_R1_VERDICT.md`
2. Target bundle directory (exact 9 files):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/quadratic_beta_smith_and_phi_conductor_laws/`
3. Mandatory external writing skill (READ BEFORE editing `README.md` or `MANUSCRIPT.md`):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
   Gate script: `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py`

## Mission
Address EVERY SINGLE finding (`P1-1`, `P1-2`, and `P2-1` through `P2-8`) in `AUDIT_OPUS112_QUADRATIC_BETA_R1_VERDICT.md` cleanly and thoroughly, preserving 100% exact `int`/`Fraction` arithmetic and zero regressions!

## Key Reminders
- **P1-1:** Scope the opening claim in `MANUSCRIPT.md` (and `README.md`) strictly to metallic quadratic units $\beta^2 = m\beta + 1$ ($m \ge 1$, norm $-1$), and explicitly note the norm-$+1$ contrast ($\beta = \varphi^2$, $\beta^2 = 3\beta - 1$, where both $0$ and $\beta - 2$ are fixed in the same residue class) so zero reader can misread the scope!
- **P1-2:** Give honest, accurate credit to the classical Pisot-unit natural-extension literature (Schmidt 1980, plus Ito & Rao 2005 on purely periodic $\beta$-expansions with Pisot unit base — note: do NOT invent page numbers or DOIs you cannot verify locally; cite only verified facts cleanly!).
- **P2-1 through P2-8:** Read and close EVERY SINGLE P2 finding (including completing the missing prime case in the conductor proof in `MANUSCRIPT.md:91-99` and any code/test/scanner/receipt/timeout refinements cited in `P2-2..P2-8`).

## Strict Hygiene & Reseal Gates (ALL Mandatory!)
1. Keep EXACTLY the 9 public files (`README.md`, `MANUSCRIPT.md`, `verify_quadratic_beta_laws.py`, `independent_oracle.py`, `mutate_quadratic_beta_laws.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`).
2. `PYTHONDONTWRITEBYTECODE=1` everywhere; verify `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`.
3. Zero `/home/` paths, zero internal IDs, zero repo/org names, zero model/vendor/CLI names in ANY of the 9 files.
4. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md` and on `MANUSCRIPT.md` — BOTH must pass `0` failures and `0` warnings!
5. Reseal `BUNDLE_RECEIPT.json` and `SHA256SUMS.txt` (LF-only, `8/8` non-manifest files), then run ALL 3 modes AFTER final reseal:
   - `PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -B verify_bundle.py --root . --check`
   - `PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -O -B verify_bundle.py --root . --check`
   - `PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -B -W error verify_bundle.py --root . --check`
   All 3 must exit `0`, empty stderr, byte-identical stdout!
6. Test a fresh `0444/0555` RO copy in `/dev/shm/ro_test_quadratic_beta_r1` matching exact stdout SHA-256 and empty stderr, then clean up (`chmod -R u+w /dev/shm/ro_test_quadratic_beta_r1 && rm -rf /dev/shm/ro_test_quadratic_beta_r1`).
7. Write a concise `<= 22`-line fix receipt summarizing every closed P1/P2, exact counts, 3-mode stdout SHA-256, RO copy parity, `8/8` SHA, `apros 0/0`, and `PYCACHE=0` to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/FIX_QUADRATIC_BETA_R1_RECEIPT.md`
