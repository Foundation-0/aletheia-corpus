# Fix P1-1 + All 6 P2 Findings from Blinded Audit on `huang_rao_and_kneser_poulsen_repairs/`

## Inputs (Read In Full Before Editing)
1. Audit verdict (`VERDICT: PASS_WITH_FIXES | P0:0 | P1:1 | P2:6`):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_OPUS103_HR_KP_REPAIRS_R1_VERDICT.md`
2. Mathematical context for exact statement of the repaired claims (READ §§11–12 ONLY to state the exact mathematical propositions cleanly — DO NOT copy any internal IDs like `OPUS55`/`OPUS58`/`ASTRA`/`C1` into the public bundle!):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra94_opus55_batch4/ASTRA94_BATCH4_FULL_REPORT.md` (lines 207–224)
3. Target bundle directory (9 files):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/huang_rao_and_kneser_poulsen_repairs/`
4. External writing gate (MANDATORY before editing `.md` files):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Instructions
1. Address EVERY single finding (`P1-1` and `P2-1` through `P2-6`) listed in `AUDIT_OPUS103_HR_KP_REPAIRS_R1_VERDICT.md` cleanly and thoroughly, without introducing any regression, float/inexact arithmetic, internal tracking prefixes/IDs (`OPUS`, `ASTRA`, `SOL-`, `LPI`, `SOP`, `AUDIT`, `Track S`, `R4`, `P0`/`P1`/`P2`, or unexplained `C1`), em/en dashes (`—`/`–`), spaced `--`, or host paths (`/home/`):
   - **`P1-1`:** Explicitly state each repaired mathematical claim in full inside `MANUSCRIPT.md` (and `README.md` if referenced): the full wording of the failed inference in Part I (tetrahedron counterexample), the exact proposed equivalence/converse condition in Part II (replacing the opaque label `"C1"` everywhere with a clear descriptive mathematical name, e.g., "the pairwise-distance-contraction converse" or exact hypothesis statement), and the exact statement of the monotonicity/volume lemma being counterexampled (instead of bare "Lemma 3.4" with no statement/source). Cite mathematical sources honestly and accurately without referencing internal working notes!
   - **`P2-1`:** Supply the missing mathematical step before applying the volume criterion in `MANUSCRIPT.md:200-202`.
   - **`P2-2`:** Replace the literal-arithmetic-only mutant pair (`mutate_repairs.py:31-33`) with a genuine mathematical logic mutation in BOTH `verify_repairs.py` and `independent_oracle.py`.
   - **`P2-3`:** Harden the AST exactness scanner in `mutate_repairs.py` against all bypasses identified in `P2-3` and add live AST negative controls.
   - **`P2-4`:** Fix the temp-directory guard in BOTH `verify_bundle.py` and `mutate_repairs.py` so it validates unresolved + resolved path containment purely BEFORE creating any file or temp directory (never writing inside `--root` even briefly!).
   - **`P2-5`:** Raise the coverage floors in `verify_bundle.py` to match actual exact counts.
   - **`P2-6`:** Derive the two reported results directly in `verify_repairs.py` (`lines 279, 405`) rather than merely asserting them.
2. Keep the 9 clean public filenames intact (`README.md`, `MANUSCRIPT.md`, `verify_repairs.py`, `independent_oracle.py`, `mutate_repairs.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`).
3. Re-seal and run ALL mandatory verification checks inside `huang_rao_and_kneser_poulsen_repairs/`:
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --write`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --check > /dev/shm/hrkp_m1.out 2> /dev/shm/hrkp_m1.err`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_bundle.py --check > /dev/shm/hrkp_m2.out 2> /dev/shm/hrkp_m2.err`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_bundle.py --check > /dev/shm/hrkp_m3.out 2> /dev/shm/hrkp_m3.err`
   - Confirm ALL 3 modes exit `0`, have BYTE-IDENTICAL stdout SHA-256, EMPTY stderr, and leave `sha256sum -c SHA256SUMS.txt` `8/8` OK! Remove `/dev/shm/hrkp_m*.{out,err}`.
   - Test read-only execution (`cp -a` to `/dev/shm/hrkp_ro_test`, `chmod 0444` files, `chmod 0555` dir, run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B /dev/shm/hrkp_ro_test/verify_bundle.py --check`, verify exit `0` + identical stdout digest + empty stderr, then `chmod -R u+w` and `rm -rf /dev/shm/hrkp_ro_test`).
   - Verify `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`.
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` -> MUST pass `0` failures, `0` warnings!
   - Confirm zero `/home/` paths and zero internal tracking IDs across all 9 files.
4. Write a concise `<= 20`-line receipt listing exact fixes for `P1-1` and `P2-1..P2-6`, mutant/tamper/crash/guard counts, 3-mode stdout SHA-256, `8/8` SHA-256, RO check PASS, `apros 0/0`, and `PYCACHE=0` to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/FLASH_FIX_HR_KP_REPAIRS_RECEIPT.md`
