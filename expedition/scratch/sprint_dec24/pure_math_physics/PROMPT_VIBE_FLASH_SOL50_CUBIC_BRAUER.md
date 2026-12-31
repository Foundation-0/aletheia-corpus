# Package Audited Pure-Math Study for `Foundation-0/math0`: Height-15 Diagonal Cubic Brauer-Manin Census & Quadratic-Field Elliptic Torsion

Source files (read in full):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_cloud_blitz_dec31/CLOUD12_CUBIC_SURFACE_BRAUER_AND_QUADRATIC_TORSION_RESULT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_cloud_blitz_dec31/verify_cloud12_cubic_brauer_torsion.py`
- Blinded audit findings to CLOSE 100% (`P1-1` + all `6` P2s): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_cloud_blitz_dec31/AUDIT_OPUS_CUBIC_BRAUER_VERDICT.md`
- Style skill (read FIRST): `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

Target directory (your CWD): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/diagonal_cubic_brauer_manin_height15_and_quadratic_torsion`

## Required 9-File Self-Contained Bundle (Closing Audit P1-1 + All 6 P2s!)
1. `README.md`
2. `MANUSCRIPT.md` (complete theorems, height-15 census of 2,380 cube-free tuples, 2,292 ELS, 2,290 points<=100, exact 2 Brauer-Manin obstructions `(5,9,10,12)` & `(3,4,10,15)` conductor `7,873,200`, all `C_13, C_16, C_18, C_3^2, C_4^2` models with bad-prime Kodaira/Tamagawa rows, honest N0/N1/N2 tags!)
3. `CERTIFICATES.json` (self-contained exact certificates + table assertions)
4. `verify_cubic_brauer_torsion.py` (100% exact stdlib `int`/`Fraction`, ZERO floats, ZERO bare `assert`s — MUST explicitly assert EVERY table count, family count, and all 14 Kodaira/Tamagawa rows to close `P1-1`!)
5. `independent_oracle.py` (zero-shared-code exact recomputation!)
6. `mutate_cubic_brauer_torsion.py` (paired semantic mutants + negative control, `crash_as_kill=0`, identical in `-I -B` and `-I -O -B`!)
7. `verify_bundle.py` (`--root <dir> --check`, deterministic stdout, `0 B` stderr, works cleanly on read-only `0444/0555` copy!)
8. `BUNDLE_RECEIPT.json`
9. `SHA256SUMS.txt` (`sha256sum -c SHA256SUMS.txt` -> `8/8 OK`)

## Mandatory Gates (Confirm ALL Before Exiting!)
- `verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` -> `0 failure(s), 0 warning(s)`
- Zero leaks (`rg -i -l '/home/|CLOUD12|ASTRA|OPUS|QWEN|SOL-|LPI-|SOP-|claude|anthropic|openai|mistral|qwen|gemini|codex|vibe' .` -> 0 files)
- 3-mode byte-identical parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_bundle.py --root . --check`, `0 B` stderr, `PYCACHE=0`, `FILES=9`!
- Write `<=12`-line receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SOL50_CUBIC_BRAUER_RECEIPT.md`.
