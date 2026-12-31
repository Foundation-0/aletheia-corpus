# VIBE-FLASH-FIX-LPI443-PWF · Close 3 Material P1s & 14 Minor P2s From Blinded R2 PASS_WITH_FIXES Audit

## Primary Audit Report (Read Every Single Line Before Editing)
Read:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_OPUS85_LPI443_R2_VERDICT.md`

Note: The blinded R2 audit ALREADY confirmed **`P0: 0`** ("no false theorem, wrong certificate value or fabricated check", `VERDICT: PASS_WITH_FIXES | P0:0 | P1:3 | P2:14`).

## Working Tree
All edits happen directly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/lpi443_hg_frontier_clean/`.

## Mission
Resolve EVERY remaining finding cleanly and accurately:
1. **`P1-1` (`Q(i)` vs `Q` claim + alternating form check):**
   - Update `MANUSCRIPT.md:41` (and any mirror line in `STUDY_REPORT.md`/`README.md`) to state accurately what is computed over `Q(i)` vs re-derived over `Q`.
   - Fix `vector1_positivity.py:198` so the alternating test actually checks skew-symmetry `S(u, v) + S(v, u) == 0` for all basis pairs (plus `S(u, u) == 0`), rejecting symmetric forms like `[[0, 1], [1, 0]]`!
2. **`P1-2` (Honest unit-corner evidence count):**
   - Reconcile `vector1_unitcorner.py` and `MANUSCRIPT.md` / `STUDY_REPORT.md` so guard checks are NEVER inflated into mathematical check counts and the stated count matches the exact mathematical test items!
3. **`P1-3` (`--check` running unsealed code):**
   - Fix `run_r4.py` (and `test_poly_pure_upgrade.py` / `compute_3a.py` / inventory checks) so `--check` enforces complete sealed inventory and CANNOT pass if ANY executed file or directory file is unsealed or unlisted in `SHA256SUMS.txt`!
4. **All 14 `P2` items:** Resolve every single P2 cleanly.

## Final Sealing & Quality Gates (ALL Mandatory Under `PYTHONDONTWRITEBYTECODE=1`)
1. `python3 -I -B run_r4.py --write --jobs 2` -> exit 0
2. `python3 -I -B run_r4.py --check --jobs 2`, `python3 -I -O -B run_r4.py --check --jobs 2`, and `python3 -I -B -W error run_r4.py --check --jobs 2` -> ALL exit 0, byte-identical stdout, empty stderr, ZERO file/mtime/SHA mutations during `--check`!
3. `sha256sum -c SHA256SUMS.txt` -> 100% OK covering the complete file inventory (every file in the bundle except `SHA256SUMS.txt` itself).
4. `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md STUDY_REPORT.md` -> **`0` failures, `0` warnings**! (Follow `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`: Raz's voice, zero em/en dashes or spaced `--`, zero internal IDs, zero `/home/` paths, zero `@`-mentions).
5. Confirm `PYCACHE=0` (`find . -name '__pycache__' -o -name '*.pyc' | wc -l == 0`).
6. Do NOT push to GitHub or open a PR yet (shipping happens immediately after receipt check).
7. Write a concise `<= 25`-line executive receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/VIBE_FLASH_FIX_LPI443_PWF_RECEIPT.md` mapping `P1-1..P1-3` and `P2-1..P2-14` to `file:line`, plus exact 3-mode R4 stdout SHA, `SHA256SUMS.txt` count/SHA, `apros 0/0`, and `PYCACHE=0`.
