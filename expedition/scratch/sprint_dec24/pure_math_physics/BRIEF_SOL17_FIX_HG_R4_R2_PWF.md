# SOL-17 · Close ALL 15 Final Audit Findings (P0:0, P1:6, P2:9) in `hodge_grothendieck_r4_clean/`

## Mandatory Inputs (Read In Full First!)
1. Full blinded R2 audit report (`10 KB`, `PASS_WITH_FIXES | P0:0 | P1:6 | P2:9` — close EVERY SINGLE FINDING!):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_OPUS92_HG_R4_R2_VERDICT.md`
2. Target bundle directory to fix & re-seal:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hodge_grothendieck_r4_clean/`
3. External writing discipline (MANDATORY for ALL `.md` files):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Exact Fixes Required (Close ALL 6 P1s & ALL 9 P2s!)
- **P1-1:** Explicitly define the exact open moment-matrix witness problem behind Vector 1 `PARTIAL` status in `MANUSCRIPT.md`.
- **P1-2:** Explicitly state the claim that is scoped at `MANUSCRIPT.md:248-250`.
- **P1-3:** Explicitly define "the normal matrix" and specify the exact basis/scaling choice producing determinant `640` (stating clearly that `640` depends on that explicit choice of scaled rows, NOT claiming basis-invariance!).
- **P1-4:** Write out the explicit octonion multiplication table / Fano triple orientations directly inside `MANUSCRIPT.md`.
- **P1-5:** Fix `independent_checks.py:888-890` so I/O failures (`OSError`, etc.) are classified as crashes/errors and NEVER counted as semantic kills (`crash_as_kill == 0`).
- **P1-6:** Fix `mutate_hg_r4.py:236-240` so generator-mutant kills are genuinely detected by the verifier/independent checker rather than created by the harness itself!
- **P2-1:** Read `SHA256SUMS.txt` in binary (`read_bytes`) so CRLF newline tampering of the manifest is rejected cleanly (add a probe if appropriate).
- **P2-2:** Guard against `TMPDIR` pointing inside the bundle root so read-only purity is unconditional.
- **P2-3:** Document Python 3.11+ and POSIX (`fcntl`) requirements clearly in `README.md`.
- **P2-4:** Increase or scale the mutation-suite timeout so `--jobs 1` on a slow host never hits a spurious timeout.
- **P2-5:** Align `STUDY_REPORT.md` certificate description 1-to-1 with what is stored vs computed live.
- **P2-6:** Compute `gram_signature` live from the Gram matrix eigenvalues/LDL inertia in BOTH `verify_hg_r4.py` and `independent_checks.py` instead of typing literal `[1, 1, 0]`!
- **P2-7:** Tighten all undefined or loose wording flagged in P2-7.
- **P2-8:** Tighten the Coxeter citation / facet-completeness scope as flagged in P2-8 (zero fabricated page numbers — cite accurately or state scope honestly!).
- **P2-9:** Close the AST exactness scan gaps (`int ** negative`, `math.sqrt`, float-returning builtins/calls) across ALL Python files.

## Mandatory Verification Before Writing Receipt (Under `PYTHONDONTWRITEBYTECODE=1`)
1. `apros` gate on ALL `.md` files:
   `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md STUDY_REPORT.md`
   MUST exit 0 with **`0` failure(s), `0` warning(s)**!
2. Fresh seal & 3-mode parity:
   - `python3 -I -B run_r4.py --write` -> exit 0.
   - `run_r4.py --check` under `-I -B`, `-I -O -B`, and `-I -B -W error` -> ALL exit 0, byte-identical stdout, empty stderr, ZERO file/mtime/SHA changes!
   - Test `--check` on a real `chmod -R a-w` (`0444/0555`) read-only temp copy (then `chmod -R u+w && rm -rf` temp copy!) AND test relative `--root`!
   - `sha256sum -c SHA256SUMS.txt` -> 100% OK covering EVERY file except `SHA256SUMS.txt` itself.
   - Confirm `PYCACHE=0` (`find . -name '__pycache__' -o -name '*.pyc' | wc -l == 0`).
   - NEVER run `leanchecker --help`.
   - Do NOT push branches or open a PR yet (PR shipper runs next!).
3. Write a concise `<= 22`-line receipt mapping all 15 findings (`P1-1..6`, `P2-1..9`) to exact fixes + exact 3-mode stdout SHA256, `SHA256SUMS.txt` count, `apros 0/0`, `0444` RO check, and `PYCACHE=0` to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SOL17_FIX_HG_R4_R2_PWF_RECEIPT.md`
