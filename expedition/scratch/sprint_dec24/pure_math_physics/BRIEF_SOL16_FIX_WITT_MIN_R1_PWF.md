# SOL-16 · Close ALL 7 Final Audit Findings (P0:0, P1:3, P2:4) in `witt_carry_minimality_and_separation/`

## Mandatory Inputs (Read In Full First!)
1. Full blinded R1 audit report (`11 KB`, `PASS_WITH_FIXES | P0:0 | P1:3 | P2:4` — close EVERY SINGLE FINDING!):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_ASTRA103_WITT_MIN_R1_VERDICT.md`
2. Target bundle directory to fix & re-seal:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/witt_carry_minimality_and_separation/`
3. External writing discipline (MANDATORY for ALL `.md` files):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Exact Fixes Required (Close ALL 3 P1s & ALL 4 P2s!)
- **P1-1:** Strictly enforce the mutation coverage requirement (follow the exact repair in `AUDIT_ASTRA103_WITT_MIN_R1_VERDICT.md` under P1-1 — require every registered semantic mutant to be killed cleanly on BOTH primary verifier and independent checker with `crash_as_kill == 0` and zero skipped/untested mutants).
- **P1-2:** Fix unconditional filesystem read-only operation in `--check` (ensure zero disk writes inside the bundle and address the temp-file issue raised in P1-2 cleanly — e.g., in-memory checks or documented optional probe mode so `--check` works with zero writes anywhere if read-only fs, while still verifying every refusal!).
- **P1-3:** Satisfy the algorithmic-independence criterion genuinely between `verify_witt_minimality.py` and `independent_checks.py` (rewrite any mirrored logic using genuinely distinct exact algorithms as flagged in P1-3, AND make prose match the exact implementation honestly!).
- **P2-1:** Restore the missing membership symbols in `MANUSCRIPT.md`.
- **P2-2:** Qualify the divided-trace lift quantifier accurately in `MANUSCRIPT.md`.
- **P2-3:** Reject root symlinks cleanly (`os.path.islink` / `lstat` on `--root` as well as nested entries).
- **P2-4:** Tighten literature attribution and scope clarification in `README.md` and `MANUSCRIPT.md`.

## Mandatory Verification Before Writing Receipt (Under `PYTHONDONTWRITEBYTECODE=1`)
1. `apros` gate on ALL `.md` files:
   `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md`
   MUST exit 0 with **`0` failure(s), `0` warning(s)**!
2. Fresh seal & 3-mode parity:
   - `python3 -I -B run_r4.py --write` -> exit 0.
   - `run_r4.py --check` under `-I -B`, `-I -O -B`, and `-I -B -W error` -> ALL exit 0, byte-identical stdout, empty stderr, ZERO file/mtime/SHA changes!
   - Test `--check` on a real `chmod -R a-w` (`0444/0555`) read-only temp copy (then `chmod -R u+w && rm -rf` temp copy!) AND test relative `--root` AND root symlink refusal!
   - `sha256sum -c SHA256SUMS.txt` -> 100% OK covering EVERY file except `SHA256SUMS.txt` itself.
   - Confirm `PYCACHE=0` (`find . -name '__pycache__' -o -name '*.pyc' | wc -l == 0`).
   - NEVER run `leanchecker --help`.
   - Do NOT push branches or open a PR yet (PR shipper runs next!).
3. Write a concise `<= 20`-line receipt mapping all 7 findings (`P1-1..3`, `P2-1..4`) to exact fixes + exact 3-mode stdout SHA256, `SHA256SUMS.txt` count, `apros 0/0`, `0444` RO check, and `PYCACHE=0` to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SOL16_FIX_WITT_MIN_R1_PWF_RECEIPT.md`
