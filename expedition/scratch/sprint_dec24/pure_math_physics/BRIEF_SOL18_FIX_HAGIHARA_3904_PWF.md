# SOL-18 · Close All 8 Blinded Audit Findings (`3 P1 + 5 P2`) on `hagihara_3904_exact_positivity/`

## Primary Sources (Read In Full First!)
1. Full blinded R1 audit report (`PASS_WITH_FIXES | P0:0 | P1:3 | P2:5` — close EVERY SINGLE FINDING!):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_OPUS93_HAGIHARA_3904_R1_VERDICT.md`
2. Target bundle directory to fix & re-seal:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hagihara_3904_exact_positivity/`
3. Source reference for exact errata attribution (only to quote the exact prior statements accurately in P1-3; keep zero internal IDs in bundle!):
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra94_opus55_batch4/ASTRA94_BATCH4_FULL_REPORT.md` (Section 8)
   - Any merged Hagihara study under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0/studies/` (read-only lookup for exact prior Lemma L5 / continuation wording).
4. External writing discipline (MANDATORY for ALL `.md` files):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Exact Fixes Required (Close ALL 3 P1s & ALL 5 P2s!)
- **P1-1:** Eliminate every "compare typed expression with itself" check in BOTH `verify_hagihara_positivity.py` and `independent_oracle.py`. Expand `r * lambda(r(c + i y))` from first principles and reduce with `y^2 = 1 - c^2` to derive the real part `2r + 2c - t r^3 + c D` and imaginary part `y * D`; in the oracle compute `radial_c` via exact finite difference in `c` (exact since linear in `c`), compute endpoint slope and value by direct evaluation/differentiation, and compute branch order as `deg(phi) - 1` from the reversed numerator. Fix EVERY self-comparison item listed in P1-1!
- **P1-2:** Report `semantic_mutants` strictly as the **source-logic mutant count** (do NOT add certificate-tamper edits into `semantic_mutants`!). Report `certificate_mutants` (refusals) separately with their own explicit counts in `mutate_hagihara_positivity.py`, `run_r4.py`, receipts, and `README.md`. Replace the two weak mutants ("Radial derivative in c" and "Imaginary contour sign") with genuine source-logic mutations (e.g. mutating the coefficient of `t * w^2` in `lambda`, etc.) that are killed by the newly derived checks in BOTH primary and independent oracle (`crash_as_kill == 0`).
- **P1-3:** Explicitly state and quote the exact prior claims corrected by both errata (including "Lemma L5" and the exact earlier statement corrected by Erratum 2, and clarify the wording around the earlier study's continuation statement accurately with zero internal tracking IDs).
- **P2-1:** Make `verify_hagihara_positivity.py` and `independent_oracle.py` use genuinely independent algorithms for the large witnesses (zero shared formula/implementation path).
- **P2-2:** Reject a symlinked `--root` (and any symlink component if appropriate) via `os.lstat` BEFORE calling `.resolve()` in `run_r4.py`, and add a refusal test for symlinked root.
- **P2-3:** Add an explicit `OSError` crash control in `mutate_hagihara_positivity.py` alongside the existing exception controls, verifying `crash_as_kill == 0` across all exception controls.
- **P2-4:** Remove all internal tracking-vocabulary lists / split internal tokens from `run_r4.py` (keep the public code cleanly focused on mathematical & manifest verification without embedding internal project tracking prefixes!).
- **P2-5:** Disambiguate every reused symbol in `MANUSCRIPT.md` flagged in P2-5 so notation is unambiguous throughout.

## Mandatory Verification Before Writing Receipt (Under `PYTHONDONTWRITEBYTECODE=1`)
1. `apros` gate on ALL `.md` files:
   `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md`
   MUST exit 0 with **`0` failure(s), `0` warning(s)**!
2. Fresh seal & 3-mode parity:
   - `python3 -I -B run_r4.py --write` -> exit 0.
   - `run_r4.py --check` under `-I -B`, `-I -O -B`, and `-I -B -W error` -> ALL exit 0, byte-identical stdout, empty stderr, ZERO file/mtime/SHA changes!
   - Test `--check` on a real `chmod -R a-w` (`0444/0555`) read-only temp copy (then `chmod -R u+w && rm -rf` temp copy!) AND test relative `--root` AND symlinked `--root` refusal!
   - `sha256sum -c SHA256SUMS.txt` -> 100% OK covering EVERY file except `SHA256SUMS.txt` itself.
   - Confirm `PYCACHE=0` (`find . -name '__pycache__' -o -name '*.pyc' | wc -l == 0`).
   - Do NOT push branches or open a PR yet (PR shipper runs next!).
3. Write a concise `<= 22`-line receipt mapping all 8 findings (`P1-1..3`, `P2-1..5`) to exact fixes + exact 3-mode stdout SHA256, `SHA256SUMS.txt` count, separate `semantic_mutants` vs `certificate_mutants` & `crash_as_kill=0` counts, `apros 0/0`, `0444` RO + symlink-root refusal checks, and `PYCACHE=0` to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SOL18_FIX_HAGIHARA_3904_PWF_RECEIPT.md`
