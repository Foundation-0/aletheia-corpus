# SOL-03 · Complete Mathematical & Verification Repair of allprime_witt_carry_obstruction Against Blinded Audit (P0:4, P1:8, P2:5)

## Primary Sources (Read Completely Before Editing)
1. Audit Report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_ASTRA99_WITT_CARRY_VERDICT.md`
2. Primary Math Proofs Reference (for complete algebraic proofs of thin-mode lifting, global-locus converse, and odd-prime codimension-1):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra92_fallback_witt_mod4/ASTRA92_BATCH2_FULL_REPORT.md`

## Working Tree
All edits happen directly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/allprime_witt_carry_obstruction/`.

## Mission
Resolve EVERY SINGLE finding in `AUDIT_ASTRA99_WITT_CARRY_VERDICT.md` (all 4 P0s `P0.1..P0.4`, all 8 P1s `P1.1..P1.8`, and all 5 P2s) cleanly, rigorously, and honestly:
1. **P0.1 (Carry class & tangent space definition):** Define the invariant Witt-carry obstruction strictly as the quotient residue `[K] in V / T` (never the lift-dependent representative `K`), and distinguish the differential image `T` cleanly from the secant-variety tangent space in `MANUSCRIPT.md`, `README.md`, and code comments.
2. **P0.2 (Global-locus converse refutation):** Supply the complete, self-contained mathematical argument establishing why both global loci are full despite `[K] != 0`, matching the exact verifier checks.
3. **P0.3 (Eliminate vacuous verification & unsupported certificate claims):** Remove every vacuous check and ensure every certificate field is genuinely recomputed and checked against the exact witness.
4. **P0.4 (Complete universal thin-mode lifting proof):** Supply the complete, rigorous proof of the universal `dim <= 2` lifting theorem (not just finite enumeration of 2048 binary pencils — clearly distinguish what is proved universally vs what is verified explicitly!).
5. **P1.1 .. P1.8 (All 8 material defects):**
   - `P1.1`: Reconcile the binary carry weight with the exact stated integer lifts so code and manuscript agree 100%.
   - `P1.2`: Supply the complete general-`p` proof of the odd-prime codimension-1 theorem (or prove it cleanly for all odd primes `p >= 3` and verify explicitly on `p in {3, 5, 7, 11, 13, 17}`!).
   - `P1.3`: Make `independent_checks.py` and its documentation accurately describe its actual methods and full independent coverage.
   - `P1.4`: Harden both vanishing checks against silent coverage loss (exact combinatorial counts, zero skipped cases).
   - `P1.5` & `P1.6`: Replace inflated/trivial mutants with genuine mathematical/logic mutants and ensure unexpected exceptions (`ZeroDivisionError`, `TypeError`, `KeyError`, `RuntimeError`, etc.) can NEVER count as semantic kills (`0` crash-as-kill!).
   - `P1.7`: Make `run_r4.py --check` strictly READ-ONLY (never overwrite certificates, receipts, or manifests during `--check` — verify mtime & SHA unchanged!).
   - `P1.8`: Enforce complete file-inventory coverage in `SHA256SUMS.txt` and authentic receipt verification in `run_r4.py`.
6. **P2 (All 5 minor defects):** Fix every P2 nit cleanly.

## Final Sealing & Quality Gates (ALL Mandatory Under `PYTHONDONTWRITEBYTECODE=1`)
1. `python3 -I -B run_r4.py --write` -> exit 0
2. `python3 -I -B run_r4.py --check` -> exit 0 (strictly read-only!)
3. `python3 -I -O -B run_r4.py --check` -> exit 0
4. `python3 -I -B -W error run_r4.py --check` -> exit 0
   (Confirm byte-identical stdout across all 3 modes and empty stderr!)
5. `sha256sum -c SHA256SUMS.txt` -> 100% OK covering complete bundle inventory.
6. `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict MANUSCRIPT.md README.md` -> **`0` failures, `0` warnings**! (Follow `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`: Raz's voice, zero em/en dashes or spaced `--`, zero internal IDs like `LPI-*`/`ASTRA-*`/`SOL-*`/`VIBE-*`/`SOP-*`, zero `/home/` paths, zero `@`-mentions).
7. Confirm `PYCACHE=0` (`find . -name '__pycache__' -o -name '*.pyc' | wc -l == 0`).
8. Do NOT push to GitHub or open a PR yet (blinded R2 audit comes next).
9. Write a concise `<= 30`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SOL03_FIX_WITT_CARRY_RECEIPT.md` mapping P0.1..P0.4, P1.1..P1.8, and P2.1..P2.5 to exact `file:line`, plus exact R4 summary, mutation kill counts, `SHA256SUMS.txt` count/digest, `apros 0/0`, and `PYCACHE=0`.
