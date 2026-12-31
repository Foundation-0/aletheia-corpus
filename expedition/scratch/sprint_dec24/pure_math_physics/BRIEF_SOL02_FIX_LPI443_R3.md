# SOL-02 · Complete Mathematical & Verification Repair of lpi443_hg_frontier_clean Against Blinded Audit (P0:1, P1:13, P2:11)

## Primary Audit Report (Read Every Single Line Before Editing)
Read:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_OPUS79_LPI443_R3_VERDICT.md`

## Working Tree
All edits happen directly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/lpi443_hg_frontier_clean/`.

## Mission
Resolve EVERY SINGLE finding in `AUDIT_OPUS79_LPI443_R3_VERDICT.md` (P0-1, all 13 P1s `P1-1..P1-13`, and all 11 P2s `P2-1..P2-11`) with total mathematical honesty and rigor:
1. **P0-1 (Uniform `(D)` test in truth table):** Fix ONE mathematically precise, uniform definition of `A_alg` and `(D)` across ALL rows (`GOOD`, `W1`, `W2`, etc.) in `tannakian_core.py`, `verify_hg_frontier.py`, `verify_vector3.py`, `MANUSCRIPT.md`, and `STUDY_REPORT.md`, removing the false claim attributing `W1` to `Hdg_2` failing if `GOOD` shares the same isotropic nilpotent. Update the truth table and prose to match the exact uniform theorem!
2. **P1-1 .. P1-13 (All 13 material mathematical & verification defects):**
   - `P1-1`: Make `(W)` and `(C)` columns measure exactly what their definitions claim (or align definitions & checks honestly).
   - `P1-2`: Fix the positive cone definition in `MANUSCRIPT.md` so it is mathematically exact and consistent with usage.
   - `P1-3`: Supply all missing hypotheses and close the proof gap in Theorem `V2.1` (both `MANUSCRIPT.md` and `STUDY_REPORT.md`).
   - `P1-4`: Make the negative certificate actually refute the exact stated implication (or scope the claim honestly to what is actually refuted).
   - `P1-5`: State the exact admissible $\kappa$ set accurately in `MANUSCRIPT.md` and `STUDY_REPORT.md`.
   - `P1-6` & `P1-7`: Either prove/verify the exact claims ("Exactly EVEN / exactly ODD", V1.T2 four combinations, etc.) with real machine-checked exact code in the bundle, OR strictly narrow the manuscript statements to exactly what this bundle verifies! Zero unsupported claims.
   - `P1-8` & `P1-9`: Eliminate tautological checks counted as verification, eliminate fail-open artifact folds, and remove any reliance on a disowned reducer.
   - `P1-10` & `P1-11`: Rewrite `mutate_hg_frontier.py` so mutations edit the underlying MATHEMATICS/LOGIC (not the assertions!), never count unexpected crashes as semantic kills, and give all refusal tests genuine discriminating power!
   - `P1-12`: Fix `--check` so it NEVER overwrites the certificate file it is verifying (pure read-only verification comparing freshly recomputed data against the sealed on-disk certificate!).
   - `P1-13`: Report honest, uninflated verified-item counts in code, `STUDY_REPORT.md`, and `MANUSCRIPT.md` (not inflated by internal guard checks).
3. **P2-1 .. P2-11:** Resolve every single P2 nit cleanly.

## Final Sealing & Quality Gates (ALL Mandatory Under `PYTHONDONTWRITEBYTECODE=1`)
1. `python3 -I -B run_r4.py --write --jobs 2` -> exit 0
2. `python3 -I -B run_r4.py --check --jobs 2` -> exit 0 (and verify certificate file mtime/SHA is UNCHANGED by `--check`!)
3. `python3 -I -O -B run_r4.py --check --jobs 2` -> exit 0
4. `python3 -I -B -W error run_r4.py --check --jobs 2` -> exit 0
   (Confirm byte-identical stdout across all 3 modes and empty stderr!)
5. `sha256sum -c SHA256SUMS.txt` -> 100% OK.
6. `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict MANUSCRIPT.md STUDY_REPORT.md` -> **`0` failures, `0` warnings**! (Follow `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`: Raz's voice, zero em/en dashes or spaced `--`, zero internal IDs like `LPI-*`/`OPUS-*`/`SOL-*`/`SOP-*`, zero `/home/` paths, zero `@`-mentions).
7. Confirm `PYCACHE=0` (`find . -name '__pycache__' -o -name '*.pyc' | wc -l == 0`).
8. Do NOT push to GitHub or open a PR yet (cross-family blinded R2 audit comes next).
9. Write a concise `<= 30`-line executive receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SOL02_FIX_LPI443_R3_RECEIPT.md` mapping P0-1, P1-1..P1-13, and P2-1..P2-11 to exact `file:line`, plus exact R4 summary, `SHA256SUMS.txt` count/digest, `apros 0/0` status, and `PYCACHE=0`.
