# NANO SHIP RECEIPT: weft-loom blind-primitive 1-bit study

## PR

- URL: https://github.com/Moissanite-Labs/weft-loom/pull/60
- Repo: Moissanite-Labs/weft-loom
- Branch: `study/blind-primitive-1bit-local-learning` (off `main`)
- Commit: `795021a9eb51b2b91912ad3e2ab442abd1d6b5dd`
- Target path: `studies/blind-primitive-1bit-local-learning/`
- Files committed: 23 (22 sealed deliverable files + study-local `.gitignore` for `lean/.lake/`, `__pycache__/`, objects)

## Integrity

- `sha256sum -c SHA256SUMS` in target dir: 21/21 OK
- No `.lake/`, `.olean`, `__pycache__/`, `.pyc`, or binaries committed
- Hygiene grep (`/home/`, `shahid`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-`, `KG-`, em-dash U+2014, `&mdash;`, spaced en-dash): 0 matches

## apros gate (verify_apros_gate.py --dupes --strict)

- Local, 7 markdown files (README, FINDINGS, METHODS, PROTOCOL, CONFIRMATION, REPRODUCE, WHY_PEEL_AND_THEOREMS): 0 failures each, exit 0 (A8 paragraph-length warnings only, cosmetic, same as audit)
- PR body staged: 0 failures, 0 warnings, exit 0
- PR body live read-back (`gh pr view 60 --json body`): 0 failures, 0 warnings, exit 0; content identical to staged file (trailing newline only); "Automated posting by agentic team with human oversight." present exactly once

## Python parity and Lean

- `verify_exact_q.py` under `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`: all exit 0, byte-identical output, md5 `f84bacf2f8c02b5054a9c74a8ae6ed80` (matches audit): "Exact checks passed for 91520 scalar transitions and 176 binary trajectories."
- Bare `assert` scan across all `.py` files: 0 matches
- Lean check not re-run in the clone (avoids `lean/.lake/` build cache); sealed state preserved, no `.lake` committed

## CI status (PR #60)

All 8 checks pass:

- Analyze (actions), Analyze (c-cpp), Analyze (javascript-typescript), Analyze (python): pass
- CodeQL: pass
- audit-ledger-tooling: pass
- indexes: pass
- siliconcordat-cut-bundle: pass

## Cleanup

- `/tmp/ship_weft_loom_1bit`, `/tmp/ship_weft_loom_1bit_pr_body.md`, `/tmp/live_weft_loom_pr_body.md` removed
