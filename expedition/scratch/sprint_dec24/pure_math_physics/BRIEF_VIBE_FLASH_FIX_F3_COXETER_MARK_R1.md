# Close ALL Referee Findings (P0:0, P1:5, P2:10) & Reseal `signed_f3_coxeter_mark_connecting_rank_and_nine_node_grid/`

## Authoritative Inputs (Read In Full First!)
1. Referee verdict (MUST close ALL 5 P1s and ALL 10 P2s completely — zero partial fixes!):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_OPUS124_F3_COXETER_MARK_R1_VERDICT.md`
2. Target 9-file study bundle:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/signed_f3_coxeter_mark_connecting_rank_and_nine_node_grid/`
3. Mandatory external writing skill (`apros` — READ BEFORE editing `README.md` or `MANUSCRIPT.md`!):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
   Gate: `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md`

## Mandatory Standards After Closing ALL 5 P1s + 10 P2s
- **P1-1 (Oracle sign-reversal tautology):** Replace the tautological check in `independent_oracle.py` so BOTH `D` and `E` are computed independently from first principles via a genuinely distinct exact algorithm (and verified against each other without circularity!).
- **P1-2 (Typed constants masquerading as derivations):** Eliminate ALL typed lookup constants presented as derivations in BOTH `verify_f3_coxeter_mark.py` and `independent_oracle.py`; derive every certified value from first principles via distinct exact algorithms!
- **P1-3 (Three oracle fields evaluating the result under test):** Rewrite those three oracle fields so they independently reconstruct the mathematical objects/values from scratch rather than re-checking primary outputs.
- **P1-4 (Timeout reaping in real runners):** Wire the hardened `pthread_sigmask` + `start_new_session=True` + `SIGTERM`-then-unconditional-`SIGKILL` process-group reaper into the ACTUAL runners (`verify_bundle.py` AND `mutate_f3_coxeter_mark.py` child execution!), with inner deadline < outer deadline, AND keep the live descendant-sleeper PID-death verification control!
- **P1-5 (Mutation coverage of headline fields & non-bookkeeping mutants):** Ensure EVERY headline theorem/certificate field is covered by strictly paired upstream-derivation semantic mutants (eliminating bookkeeping-only mutants), ALL rejected with `crash_as_kill == 0` across math & cert stages + live intentionally-wrong-scorer self-check!
- **Close ALL 10 P2 findings cleanly** across `README.md`, `MANUSCRIPT.md`, Python files, `CERTIFICATES.json`, and `BUNDLE_RECEIPT.json`.
- **100% exact `int` / `from fractions import Fraction` arithmetic** (zero floats, zero `ast.Pow`/`pow`, zero `import fractions`, strict `parse_float=reject_float`).
- **Exact 9 files, `PYCACHE=0`, zero `/home/` paths, zero internal IDs or model/vendor names!**
- **Run full `--seal` + verification:**
  1. `TMPDIR=/dev/shm PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --root . --seal`
  2. `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` (`0 failures, 0 warnings`)
  3. `sha256sum -c SHA256SUMS.txt` (`8/8 OK`)
  4. 3-mode `--check` parity (`-I -B`, `-I -O -B`, `-I -B -W error`): exit 0, `0 B` stderr each, byte-identical stdout SHA-256!
  5. `0444`/`0555` read-only copy replay in `/dev/shm/ro_f3_coxeter_check_$$`: exit 0, `0 B` stderr, IDENTICAL stdout SHA-256, then `chmod -R u+w` and delete `/dev/shm/ro_f3_coxeter_check_$$`.
  6. Confirm `PYCACHE=0`, exact `9` files, zero orphans.
- Write a concise `<=26`-line fix receipt at:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/FIX_F3_COXETER_MARK_R1_RECEIPT.md`
  explicitly mapping every P1 (1–5) and P2 (1–10) closure, exact counts, `apros 0/0`, `8/8` SHA, `PYCACHE=0`, and the shared 4-replay stdout SHA-256!
