# Close ALL Referee Findings (P0:0, P1:5, P2:9) & Reseal `frobenius_chain_ring_defect_moving_legs_and_kdv_cusp_kernel/`

## Authoritative Inputs (Read In Full First!)
1. Referee verdict (MUST close ALL 5 P1s and ALL 9 P2s completely — zero partial fixes!):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_OPUS127_FROBENIUS_KDV_R1_VERDICT.md`
2. Target 9-file study bundle:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/frobenius_chain_ring_defect_moving_legs_and_kdv_cusp_kernel/`
3. Mandatory external writing skill (`apros` — READ BEFORE editing `README.md` or `MANUSCRIPT.md`!):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
   Gate: `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md`

## Mandatory Standards After Closing ALL 5 P1s + 9 P2s
- **P1-1:** Expand/update the census in BOTH `verify_frobenius_kdv.py` and `independent_oracle.py` (with distinct exact algorithms!) so it genuinely tests the "largest $r$" rule (with distinct cyclic lengths where largest-$r$ differs from other subsets) AND tests the direction of $\sigma$ (non-involutive / asymmetric cases!).
- **P1-2:** Compute `two_row_optimum` genuinely as an optimum from first principles in BOTH engines via distinct exact algorithms (zero typed lookup constants!).
- **P1-3:** Extend/fix the clock census so it genuinely tests non-determinant-1 matrices (or exact full $\mathrm{GL}_2$ scope matching the claim, with exact counts documented cleanly in `MANUSCRIPT.md` and `CERTIFICATES.json`!).
- **P1-4:** Replace/upgrade EVERY semantic mutant so 100% of paired semantic mutants genuinely break upstream mathematical derivations and are rejected with `crash_as_kill == 0` across math & cert stages + live intentionally-wrong-scorer control.
- **P1-5:** Fix outer/inner timeout handling (`pthread_sigmask` blocking `SIGTERM` across spawn+handle assignment, `start_new_session=True`, `SIGTERM` then unconditional `SIGKILL` to the process group on teardown/timeout in BOTH suite and `verify_bundle.py`, inner deadline < outer deadline, and live descendant-sleeper PID-death verification!).
- **Close ALL 9 P2 findings cleanly** across `README.md`, `MANUSCRIPT.md`, Python files, `CERTIFICATES.json`, and `BUNDLE_RECEIPT.json`.
- **100% exact `int` / `from fractions import Fraction` arithmetic** (zero floats, zero `ast.Pow`/`pow`, zero `import fractions`, strict `parse_float=reject_float`).
- **Exact 9 files, `PYCACHE=0`, zero `/home/` paths, zero internal IDs or model/vendor names!**
- **Run full `--seal` + verification:**
  1. `TMPDIR=/dev/shm PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --root . --seal`
  2. `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` (`0 failures, 0 warnings`)
  3. `sha256sum -c SHA256SUMS.txt` (`8/8 OK`)
  4. 3-mode `--check` parity (`-I -B`, `-I -O -B`, `-I -B -W error`): exit 0, `0 B` stderr each, byte-identical stdout SHA-256!
  5. `0444`/`0555` read-only copy replay in `/dev/shm/ro_frobenius_kdv_check_$$`: exit 0, `0 B` stderr, IDENTICAL stdout SHA-256, then `chmod -R u+w` and delete `/dev/shm/ro_frobenius_kdv_check_$$`.
  6. Confirm `PYCACHE=0`, exact `9` files, zero orphans.
- Write a concise `<=26`-line fix receipt at:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/FIX_FROBENIUS_KDV_R1_RECEIPT.md`
  explicitly mapping every P1 (1–5) and P2 (1–9) closure, exact counts, `apros 0/0`, `8/8` SHA, `PYCACHE=0`, and the shared 4-replay stdout SHA-256!
