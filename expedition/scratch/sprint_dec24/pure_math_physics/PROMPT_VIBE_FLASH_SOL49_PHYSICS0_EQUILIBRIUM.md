# Package Verified Physics Study for `Foundation-0/physics0`: Exact Equilibrium, Finite Reconstruction & Observer Inversion

Source files (read in full):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_cloud_blitz_dec31/CLOUD4_EQUILIBRIUM_OBSERVER_RESULT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_cloud_blitz_dec31/verify_cloud4_equilibrium_observer.py`
- Style/prose skill (read FIRST): `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
- Reference bundle layout (optional): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/binary_and_ternary_witt_carry_thresholds`

Target directory (your CWD): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/exact_equilibrium_finite_reconstruction_observer_inversion`

## Required 9-File Self-Contained Bundle
1. `README.md` (concise overview, exact headline theorems/obstructions, verification command)
2. `MANUSCRIPT.md` (complete proofs, exact finite-resolution equilibrium/reconstruction/observer-inversion statements, honest N0/N1/N2 scope accounting, explicit minimal counterexamples)
3. `CERTIFICATES.json` (self-contained exact rational/integer certificates generated/checked by verifiers)
4. `verify_equilibrium_observer.py` (100% exact stdlib `int`/`Fraction`, ZERO floats, ZERO bare `assert`s — use explicit `if not cond: raise RuntimeError(...)` so `-O` passes identically!)
5. `independent_oracle.py` (zero-shared-code independent exact recomputation of every theorem & counterexample!)
6. `mutate_equilibrium_observer.py` (paired semantic mutation suite + negative control, `crash_as_kill=0`, running identically in `-I -B` and `-I -O -B`!)
7. `verify_bundle.py` (supports `--root <dir> --check`, verifies all 3 scripts, checks `SHA256SUMS.txt` and `BUNDLE_RECEIPT.json`, emits deterministic stdout with `0 B` stderr, works cleanly on a read-only `0444/0555` directory!)
8. `BUNDLE_RECEIPT.json` (exact hashes, counts, verification summary)
9. `SHA256SUMS.txt` (sorted SHA-256 of the other 8 files; `sha256sum -c SHA256SUMS.txt` -> `8/8 OK`)

## Mandatory Quality Gates (Run & Confirm ALL Before Exiting!)
- `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` -> `0 failure(s), 0 warning(s)` (British spelling, zero em/en dashes, zero hype!)
- Zero leaks: `rg -i -l '/home/|CLOUD4|ASTRA|OPUS|QWEN|SOL-|LPI-|SOP-|claude|anthropic|openai|mistral|qwen|gemini|codex|vibe' .` -> 0 files!
- 3-mode byte-identical parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_bundle.py --root . --check` with `0 B` stderr, `PYCACHE=0`, `FILES=9`!
- Write a `<=12`-line receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SOL49_PHYSICS0_EQUILIBRIUM_RECEIPT.md`.
