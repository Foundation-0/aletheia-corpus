# Package Audited Pure-Math Study for `Foundation-0/math0`: Exact Bridge Obstructions Between Leg-Modification Shtukas (`ShtukaCondition`) and Local-Lattice Shtukas (`ShtukaOf`)

Source files (read in full):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_cloud_blitz_dec31/CLOUD16B_SHTUKA_BRIDGE_RESULT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_cloud_blitz_dec31/verify_cloud16b_shtuka_bridge.py`
- Blinded audit findings to CLOSE 100% (`P1-1` + ALL 6 P2s!): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_cloud_blitz_dec31/AUDIT_QWEN133_SHTUKA_BRIDGE_VERDICT.md`
- Style skill (read FIRST): `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

Target directory (your CWD): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/shtuka_condition_to_shtuka_of_bridge_obstructions`

## Required 9-File Self-Contained Bundle (MUST CLOSE Audit P1-1 & All 6 P2s!)
1. `README.md`
2. `MANUSCRIPT.md` (CRITICAL: fix P1-1 completely — replace the unbalanced §1.3 counterexamples with genuine total-balance-zero impossible leg sequences proved via exact algebraic/poset obstruction, verify every arithmetic claim, close all 6 P2s, honest `N0`/`N1`/`N2` tags!)
3. `CERTIFICATES.json`
4. `verify_shtuka_bridge.py` (100% exact stdlib `int`/`Fraction`, ZERO floats, ZERO bare `assert`s — explicit `if not cond: raise RuntimeError(...)` so `-O` passes identically!)
5. `independent_oracle.py` (zero-shared-code exact recomputation!)
6. `mutate_shtuka_bridge.py` (paired semantic mutants + negative control, `crash_as_kill=0`, identical in `-I -B` and `-I -O -B`!)
7. `verify_bundle.py` (`--root <dir> --check`, deterministic stdout, `0 B` stderr, works on RO `0444/0555` copy!)
8. `BUNDLE_RECEIPT.json`
9. `SHA256SUMS.txt` (`sha256sum -c SHA256SUMS.txt` -> `8/8 OK`)

## Mandatory Gates (Confirm ALL Before Exiting!)
- `verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` -> `0 failure(s), 0 warning(s)`
- Zero leaks (`rg -i -l '/home/|CLOUD16|ASTRA|OPUS|QWEN|SOL-|LPI-|SOP-|claude|anthropic|openai|mistral|qwen|gemini|codex|vibe' .` -> 0 files)
- 4-mode byte-identical parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `RO`) on `verify_bundle.py --root . --check`, `0 B` stderr, `PYCACHE=0`, `FILES=9`!
- Write <=12-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SOL53_SHTUKA_BRIDGE_RECEIPT.md`.
