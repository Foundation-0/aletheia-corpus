Resume and seal the nearly complete deliverable in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v12_reversible_pebbling_thermo/deliverable/`.

## Already Completed on Disk (DO NOT Rewrite From Scratch)
Your prior pass timed out at 1800s right while executing `lean/check.sh`! Already on disk:
- `deliverable/lean/ReversiblePebblingThermo.lean` (`167,682 B`, `Init`-only Lean 4!)
- `deliverable/lean/check.sh`, `lakefile.lean`, `lean-toolchain`, `lake-manifest.json`
- `deliverable/reversible_thermo_checker.py` (`9,499 B`)
- `deliverable/verify_reversible_thermo.py` (`28,921 B`)
- `deliverable/receipt.json` (`14,368 B`)

## Immediate Finish Steps
1. Read `PROMPT_OPUS56_V12_REVERSIBLE_PEBBLING_THERMO.md` and verify `deliverable/lean/check.sh` completes cleanly (`lake build`, `lake env leanchecker --fresh`, explicit `#print axioms` covering EVERY single named theorem — only `[propext, Classical.choice, Quot.sound]`, zero `sorryAx`, zero custom axioms). Fix any build/axiom issue if any exists, and save complete replay output to `deliverable/lean_replay.txt`. NEVER run `leanchecker --help`, `pkill`, or `killall`.
2. Run 3-mode Python parity on `deliverable/verify_reversible_thermo.py` (`-I -B`, `-I -O -B`, `-I -B -W error`): exit 0, empty stderr, byte-identical stdout, zero bare `assert`s, reproducible `deliverable/receipt.json`.
3. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and write `deliverable/README.md`, `deliverable/REVERSIBLE_PEBBLING_THERMO_REPORT.md`, and `deliverable/FINDINGS.md` (`<=35` lines) with exact theorem counts, Lean line anchors, witness numbers, honest `N0`/`N1` scope & physical assumptions, ZERO internal IDs (`V6`, `V11`, `V12`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`), ZERO `/home/` paths or usernames, ZERO em-dashes (U+2014), ZERO model/vendor/CLI names.
4. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/README.md deliverable/FINDINGS.md deliverable/REVERSIBLE_PEBBLING_THERMO_REPORT.md --dupes --strict` until `0` failures and `0` warnings.
5. Delete `deliverable/lean/.lake/`, `__pycache__/`, `.pyc`, and any temporary files from `deliverable/`, generate `deliverable/SHA256SUMS` covering every file in `deliverable/` (excluding `SHA256SUMS`), and confirm `(cd deliverable && sha256sum -c SHA256SUMS)` passes `100% OK`.
