# Close ALL Referee Findings (P0:0, P1:2, P2:3) & Reseal `binary_and_ternary_witt_carry_thresholds/`

## Authoritative Inputs (Read In Full First!)
1. Referee verdict (MUST close ALL 2 P1s and ALL 3 P2s completely — zero partial fixes!):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_QWEN129_WITT_CARRY_16_28_VERDICT.md`
2. Target 9-file study bundle:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/binary_and_ternary_witt_carry_thresholds/`
3. Mandatory external writing skill (`apros` — READ BEFORE editing `README.md` or `MANUSCRIPT.md`!):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
   Gate: `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md`

## Mandatory Standards After Closing ALL 2 P1s + 3 P2s
- **P1-1 (Enumeration completeness semantic mutants):** Upgrade `mutate_witt_carry.py` (and `verify_bundle.py` assertions if applicable) so paired upstream semantic mutants genuinely test enumeration completeness of production covers (not just isolated witnesses), with `crash_as_kill == 0` across math & cert stages + live intentionally-wrong-scorer self-check!
- **P1-2 (Hardened SIGTERM-grace + `pthread_sigmask` timeout reaping):** Upgrade BOTH `mutate_witt_carry.py` AND `verify_bundle.py` so real child execution uses `signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGTERM})` across `Popen(..., start_new_session=True)` + handle assignment, followed by `SIGTERM` grace period then unconditional `SIGKILL` to the process group via `os.killpg` on teardown/timeout, with inner deadline < outer deadline AND a live SIGTERM-ignoring grandchild sleeper PID-death verification!
- **P2-1 (`fractions` import guard consistency):** Ensure `static_checks` cleanly and consistently bans `import fractions` while allowing (or rejecting if unused) `from fractions import Fraction` without any ambiguity or loophole, and matches prose claims!
- **P2-2 (Expand compressed general lemmas):** Expand the Schur-complement / §1 reduction and §2 pencil-lemma lifting steps in `MANUSCRIPT.md` clearly in Raz's voice (`apros 0/0`) so every derivation step is self-contained.
- **P2-3 (Strict receipt schema):** Tighten `strict_json` / `check_receipt` in `verify_bundle.py` so arbitrary unexpected extra keys in `BUNDLE_RECEIPT.json` are rejected fail-closed!
- **100% exact `int` / `from fractions import Fraction` arithmetic** (zero floats, zero `ast.Pow`/`pow`, strict `parse_float=reject_float`).
- **Exact 9 files, `PYCACHE=0`, zero `/home/` paths, zero internal IDs or model/vendor names!**
- **Run full `--seal` + verification:**
  1. `TMPDIR=/dev/shm PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --root . --seal`
  2. `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` (`0 failures, 0 warnings`)
  3. `sha256sum -c SHA256SUMS.txt` (`8/8 OK`)
  4. 3-mode `--check` parity (`-I -B`, `-I -O -B`, `-I -B -W error`): exit 0, `0 B` stderr each, byte-identical stdout SHA-256!
  5. `0444`/`0555` read-only copy replay in `/dev/shm/ro_witt_carry_check_$$`: exit 0, `0 B` stderr, IDENTICAL stdout SHA-256, then `chmod -R u+w` and delete `/dev/shm/ro_witt_carry_check_$$`.
  6. Confirm `PYCACHE=0`, exact `9` files, zero orphans.
- Write a concise `<=24`-line fix receipt at:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/FIX_WITT_CARRY_R1_RECEIPT.md`
  explicitly mapping every P1 (1–2) and P2 (1–3) closure, exact mutant counts, `apros 0/0`, `8/8` SHA, `PYCACHE=0`, and the shared 4-replay stdout SHA-256!
