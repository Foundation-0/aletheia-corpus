# SOL-12 · Close ALL 11 Blinded Audit Findings (P0:0, P1:4, P2:7) in `junglew_d16_rigidity_upgrade/`

## Mandatory Inputs (Read In Full First!)
1. Full blinded R1 audit report (`7.8 KB`, `PASS_WITH_FIXES | P0:0 | P1:4 | P2:7` — close EVERY SINGLE FINDING!):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_OPUS89_JUNGLEW_D16_R1_VERDICT.md`
2. Target bundle directory to fix & re-seal:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/junglew_d16_rigidity_upgrade/`
3. External writing discipline (MANDATORY for all `.md` files):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Exact Fixes Required (Close ALL 4 P1s & ALL 7 P2s!)
- **P1-1:** Extend `mutate_junglew_d16.py` so genuine semantic source-logic mutants explicitly test and verify kills on BOTH `verify_junglew_d16.py` (including its classifier logic!) AND `independent_oracle.py` (cannot pass if either side has zero kills!).
- **P1-2:** Report source-logic semantic kills and certificate-tamper checks as distinct counters (never lump certificate edits into "semantic logic kills"; keep `>= 25` genuine source-logic semantic kills + explicit tamper checks + `crash_as_kill == 0` with injected-exception controls).
- **P1-3:** Update `run_r4.py --check` to reject unlisted extra files, unlisted subdirectories, and dangling/unexpected symlinks anywhere under the bundle root (add explicit refusal probes testing unlisted directory & symlink rejection!).
- **P1-4:** Add accurate, honest literature attribution to `STUDY_REPORT.md` and `README.md` (crediting Jung–Lew / Kalai / rigidity-matroid background and separating prior art from the new dimension-16 classification and triple-overlap theorem — zero fabricated citations!).
- **P2-1:** Add the missing hypothesis check to the large-graph step in `STUDY_REPORT.md` (and verify in code if applicable).
- **P2-2:** Explicitly define `N` before first use.
- **P2-3:** Fix the reversed boundary "lower bound" check direction.
- **P2-4:** Make `verify_junglew_d16.py --check` refuse symlinked certificates cleanly (`os.path.islink` / `lstat`).
- **P2-5:** Scrub ALL residual internal tracking vocabulary across all files and widen the host-path filter (`/home/`, `/Users/`, `/tmp/`, drive/UNC paths).
- **P2-6:** Make the float and bare-`assert` AST scan cover ALL Python files in the bundle completely.
- **P2-7:** Compute the refusal count dynamically from the executed refusal probes instead of typing a constant integer.

## Mandatory Verification Before Writing Receipt (Under `PYTHONDONTWRITEBYTECODE=1`)
1. `apros` gate on ALL `.md` files:
   `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md STUDY_REPORT.md`
   MUST exit 0 with **`0` failure(s), `0` warning(s)**!
2. Fresh seal & 3-mode R4 parity:
   - `python3 -I -B run_r4.py --write` -> exit 0.
   - `run_r4.py --check` under `-I -B`, `-I -O -B`, and `-I -B -W error` -> ALL exit 0, byte-identical stdout, empty stderr, ZERO file/mtime/SHA changes!
   - Test `--check` on a real `chmod -R a-w` (`0444/0555`) read-only temp copy (then `chmod -R u+w && rm -rf` temp copy!).
   - `sha256sum -c SHA256SUMS.txt` -> 100% OK covering EVERY regular file except `SHA256SUMS.txt` itself.
   - Confirm `PYCACHE=0` (`find . -name '__pycache__' -o -name '*.pyc' | wc -l == 0`).
   - NEVER run `leanchecker --help`.
   - Do NOT push branches or open a PR yet (PR shipper runs next!).
3. Write a concise `<= 22`-line receipt mapping EVERY finding (`P1-1..4`, `P2-1..7`) to its exact fix + exact 3-mode R4 stdout SHA256, `SHA256SUMS.txt` count, `apros 0/0`, `0444` RO check, and `PYCACHE=0` to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SOL12_FIX_JUNGLEW_D16_PWF_RECEIPT.md`
