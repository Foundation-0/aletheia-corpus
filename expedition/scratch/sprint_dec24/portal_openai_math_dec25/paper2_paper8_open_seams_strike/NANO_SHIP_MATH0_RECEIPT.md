# Shipping Receipt: P2/P8 Open Seams to Foundation-0/math0

- **PR URL**: https://github.com/Foundation-0/math0/pull/373
- **Branch**: `study/p2-p8-open-seams`
- **Commit SHA**: `d3b8cbdd3a65cc019df197b6484de15d2d8685c7`
- **Target path**: `studies/openai-dec25-p2-p8-seams/`
- **Files**: 13 (12 covered by SHA256SUMS + SHA256SUMS itself)

## Audit Hygiene Fixes Applied

Five lines in `PAPER2_PAPER8_SEAMS_REPORT.md` cleaned per audit verdict:
- Line 50: removed `Why-Peel 1-4` and `Cross-Family Audit` codename references
- Line 271: replaced `Why-Peel 1-4:130-145` with "a prior construction"
- Line 340: replaced `Why-Peel 5-8:281` with "a finite experiment"
- Line 423: removed `[REDACTED_SECRET:unix_home_path]/...` SiliQuant path and `Why-Peel 5-8:304-320`; replaced with clean conceptual description
- Line 425: removed `[REDACTED_SECRET:unix_home_path]/...` Weft path and `Weft` codename; replaced with "a separate codebase"

## Verification Results

- **SHA256SUMS**: 12/12 files OK, `sha256sum -c` exit 0 (regenerated after report edits)
- **3-mode Python parity**: all three modes (`-I -B`, `-I -O -B`, `-I -B -W error`) exit 0, empty stderr, byte-identical output matching `receipt.json`
- **Lean replay**: `./replay_lean.sh` exit 0, byte-identical to sealed `lean_replay.txt`, zero `sorry`/`axiom`/`native_decide`/`unsafe`
- **Bare asserts**: zero in all `.py` files
- **Banned pattern scan**: zero matches for `/home/`, `shahid`, `LPI-`, `SOP-`, `Track S`, `Why-Peel`, `Cross-Family`, `SiliQuant`, `Weft`, `EXP-Q`, `KG-`, `CS-` across the entire study directory
- **Em-dash scan**: zero U+2014 in all `.md` files

## Apros Gate Results

- **Local (all 3 markdown files)**: `README.md` 0/0, `FINDINGS.md` 0 failures, `PAPER2_PAPER8_SEAMS_REPORT.md` 0 failures (paragraph-length warnings only, not violations)
- **PR body (staged)**: 0 failures, exit 0
- **PR body (live read-back)**: 0 failures, exit 0

## CI Status

All checks pass on PR #373:
- Analyze (actions): pass
- Analyze (python): pass
- CodeQL: pass

## Cleanup

`/tmp/ship_math0_p2p8`, `/tmp/ship_math0_p2p8_pr_body.md`, `/tmp/live_pr_body.md` and all temp verification files removed.
