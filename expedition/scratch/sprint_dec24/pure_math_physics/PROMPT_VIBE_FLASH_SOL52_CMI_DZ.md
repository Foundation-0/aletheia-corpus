# Package Audited Study for `Foundation-0/math0`: Sharp CMI Constants, Golden-Ratio Fast Rate & Dales-Zelazko Obstructions

Source files (read in full):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_cloud_blitz_dec31/CLOUD9_CMI_AND_DALES_ZELAZKO_RESULT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_cloud_blitz_dec31/verify_cloud9_cmi_dales_zelazko.py`
- Blinded audit findings to CLOSE 100% (`P1-1` + all `5` P2s): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_cloud_blitz_dec31/AUDIT_QWEN132_CMI_DZ_VERDICT.md`
- Style skill (read FIRST): `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

Target directory (your CWD): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/sharp_cmi_constants_golden_ratio_and_dales_zelazko`

## Required 9-File Self-Contained Bundle (Closing Audit P1-1 + All 5 P2s!)
1. `README.md`
2. `MANUSCRIPT.md` (complete proofs including expanded necessity proof for `tau K_n(a) <= 1` closing `P1-1`, refutation of `383/100`, sharp hypercube `sqrt(2)`, sharp i.i.d. `1/sqrt(ln 2)`, zero-loss `R <= I/(n ln 2)`, golden-ratio fast rate `R <= 2T + I/[n ln((1+sqrt(5))/2)]`, `120d` improper evaluated-CMI VC bound, Dales-Zelazko Artinian semisimple-top formula, `M_3(Lambda^4)` amplification, commutative Banach theorem, honest `NO_FORCED_LINK` & `N0`/`N1`/`N2` tags!)
3. `CERTIFICATES.json` (self-contained exact rational/integer certificates)
4. `verify_cmi_dales_zelazko.py` (100% exact stdlib `int`/`Fraction`, ZERO floats, ZERO bare `assert`s — explicit `if not cond: raise RuntimeError(...)` so `-O` passes identically!)
5. `independent_oracle.py` (zero-shared-code exact recomputation!)
6. `mutate_cmi_dales_zelazko.py` (paired semantic mutants + negative control, `crash_as_kill=0`, identical in `-I -B` and `-I -O -B`!)
7. `verify_bundle.py` (`--root <dir> --check`, deterministic stdout, `0 B` stderr, works cleanly on read-only `0444/0555` copy!)
8. `BUNDLE_RECEIPT.json`
9. `SHA256SUMS.txt` (`sha256sum -c SHA256SUMS.txt` -> `8/8 OK`)

## Mandatory Gates (Confirm ALL Before Exiting!)
- `verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` -> `0 failure(s), 0 warning(s)`
- Zero leaks (`rg -i -l '/home/|CLOUD9|ASTRA|OPUS|QWEN|SOL-|LPI-|SOP-|claude|anthropic|openai|mistral|qwen|gemini|codex|vibe' .` -> 0 files)
- 4-mode byte-identical parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `RO`) on `verify_bundle.py --root . --check`, `0 B` stderr, `PYCACHE=0`, `FILES=9`!
- Write `<=12`-line receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SOL52_CMI_DZ_RECEIPT.md`.
