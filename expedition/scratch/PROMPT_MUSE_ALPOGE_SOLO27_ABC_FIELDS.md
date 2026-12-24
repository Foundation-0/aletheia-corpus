# Task: Upgrade `Guides/AbcInequalityFields.md` in `alpoge-lean-deobfuscated` (Solo PR #27)

Working directory: `$HOME/.cache/aletheia-work/alpoge_solo27` (already on branch `guide/abc-inequality-fields-assembly`).

## Goal
Inspect `Guides/AbcInequalityFields.md` alongside EVERY `Edition/P/...` Lean file it cites (and check if any cited line numbers drifted from earlier MIT source offsets!). Identify places where `Guides/AbcInequalityFields.md` skims over an explicit quantitative bound, constant/exponent assembly, radical/height reduction, or line-range/declaration reference—or has any wording inaccuracy relative to the actual Lean proofs—and tighten/enrich `Guides/AbcInequalityFields.md` directly so a mathematical reader can trace every step from the cited Lean declarations.

## Strict Rules (Match Maintainer Style of Merged PRs #365, #368, #373, #378)
1. **SINGLE agent; ZERO workflow tools.** Edit ONLY `Guides/AbcInequalityFields.md`.
2. **NO local `lake build`** (toolchain is `v4.34.1`, maintainer CI verifies Lean). Run `python3 -B scripts/check.py` and verify exit code `0`.
3. **Every declaration name, formula, inequality, constant, exponent, and `#L...` line link you write MUST be verified directly against the actual Lean files on disk.** Never invent or approximate formulas.
4. Keep prose crisp, mathematical, plain scholarly tone matching the existing guide (no hype, no meta-commentary, no AI/tool mentions, no internal tags). Keep the diff focused and tight (~30-80 net lines of genuinely informative derivation/correction).
5. Do NOT commit or push — leave the clean edited file in place, verify `python3 -B scripts/check.py` passes (`RC=0`), and write a concise `<=15`-line receipt to `$HOME/Projects/expedition/scratch/v0_alpoge_solo27_receipt.txt` (or print summary at end if cwd-scoped) listing exact sections/lines changed, verified Lean files + line ranges, and `scripts/check.py` exit status.
