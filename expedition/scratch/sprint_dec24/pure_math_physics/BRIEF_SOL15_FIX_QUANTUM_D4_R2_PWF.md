# SOL-15 · Close ALL 6 Final Audit Findings (P0:0, P1:2, P2:4) in `quantum_d4_and_a18_6_records/`

## Mandatory Inputs (Read In Full First!)
1. Full blinded R2 audit report (`13 KB`, `PASS_WITH_FIXES | P0:0 | P1:2 | P2:4` — close EVERY SINGLE FINDING!):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_ASTRA104_QUANTUM_D4_R2_VERDICT.md`
2. Target bundle directory to fix & re-seal:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/quantum_d4_and_a18_6_records/`
3. External writing discipline (MANDATORY for all `.md` files):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Exact Fixes Required (Close ALL 2 P1s & ALL 4 P2s!)
- **P1-1:** Eliminate the remaining shared code/helper violation between `verify_quantum_d4_and_a18_6.py` and `independent_oracle.py` (rewrite any shared helper independently so there is genuinely zero shared code AND prose matches reality 1-to-1!).
- **P1-2:** Fix mutant `m17` in `mutate_records.py` so it preserves canonical JSON/number encoding and is genuinely killed by the numerical gap comparison itself (not rejected earlier by canonical-encoding parsing!). Verify all 60 registered mutants are killed by BOTH primary and independent oracle (`crash_as_kill=0`, 10 exception controls still clean!).
- **P2-1:** Distinguish endpoint failure from negative numerical gap cleanly in prose/code diagnostics.
- **P2-2:** Fix the two docstrings misdescribing the meaning of `D` (clearly state `D=4` is the fourth-moment parameter for **distance-two** quantum detection codes, NOT distance-4!).
- **P2-3:** Explicitly retain forbidden distances in the spectral LP description in `MANUSCRIPT.md` / `README.md`.
- **P2-4:** Specify the minimum Python version cleanly in `README.md`.

## Mandatory Verification Before Writing Receipt (Under `PYTHONDONTWRITEBYTECODE=1`)
1. `apros` gate on ALL `.md` files:
   `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md`
   MUST exit 0 with **`0` failure(s), `0` warning(s)**!
2. Fresh seal & 3-mode parity:
   - `python3 -I -B run_r4.py --write` -> exit 0.
   - `run_r4.py --check` under `-I -B`, `-I -O -B`, and `-I -B -W error` -> ALL exit 0, byte-identical stdout, empty stderr, ZERO file/mtime/SHA changes!
   - Test `--check` on a real `chmod -R a-w` (`0444/0555`) read-only temp copy (then `chmod -R u+w && rm -rf` temp copy!).
   - `sha256sum -c SHA256SUMS.txt` -> 100% OK covering EVERY file except `SHA256SUMS.txt` itself.
   - Confirm `PYCACHE=0` (`find . -name '__pycache__' -o -name '*.pyc' | wc -l == 0`).
   - NEVER run `leanchecker --help`.
   - Do NOT push branches or open a PR yet (PR shipper runs next!).
3. Write a concise `<= 20`-line receipt mapping all 6 findings (`P1-1..2`, `P2-1..4`) to exact fixes + exact 3-mode stdout SHA256, `SHA256SUMS.txt` count, `apros 0/0`, `0444` RO check, and `PYCACHE=0` to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SOL15_FIX_QUANTUM_D4_R2_PWF_RECEIPT.md`
