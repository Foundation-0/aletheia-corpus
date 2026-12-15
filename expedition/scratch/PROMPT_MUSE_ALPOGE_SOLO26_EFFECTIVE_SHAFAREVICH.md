# Task: Upgrade `Guides/EffectiveShafarevich.md` in `alpoge-lean-deobfuscated` (Solo PR #26)

Working directory: `$HOME/.cache/aletheia-work/alpoge_solo26` (already on branch `guide/effective-shafarevich-assembly`).

## Goal
Inspect `Guides/EffectiveShafarevich.md` alongside every `Edition/P/...` Lean file it links (especially `Edition/P/Curves/S/ShafarevichReductionToGeometricData.lean`, `Edition/P/GeometricBounds/F/FunctionFieldDifferentialBounds.lean`, `Edition/P/AdditionalResults/F/FunctionFieldPlacesDivisorsAndMorphisms.lean`, `Edition/P/AdditionalResults/F/FunctionFieldGenusAndDivisorSpaces.lean`, `Edition/P/Arithmetic/F/FrameHeightFromTraceCoefficients.lean`, `Edition/P/Arithmetic/R/RootBoundsFromPowerSums.lean`, `Edition/P/Arithmetic/L/LinearFactorNewtonIdentities.lean`, `Edition/P/Arithmetic/F/FrameNormBoundsViaMonomialMatrices.lean`, and any adjacent `Shafarevich*` files in `Edition/P/` and `EntryPoints/`).

Identify any place where `Guides/EffectiveShafarevich.md` skims over an explicit quantitative bound, constant/exponent assembly, parameter substitution, or line-range/declaration reference—or has any subtle wording inaccuracy relative to the actual Lean proofs—and tighten/enrich `Guides/EffectiveShafarevich.md` directly so a mathematical reader can follow the exact algebraic derivation step by step from the cited Lean declarations.

## Rules (Strict — Match Maintainer Style of Merged PRs #365, #368, #373)
1. **SINGLE agent; ZERO workflow tools.** Edit ONLY `Guides/EffectiveShafarevich.md`.
2. **NO local `lake build`** (toolchain is `v4.34.1`, maintainer CI verifies Lean). Instead run `python3 scripts/check.py` and verify exit code `0`.
3. **Every declaration name, formula, inequality, constant, exponent, and `#L...` line link you write MUST be verified directly against the actual Lean files on disk.** Never invent or approximate formulas.
4. Keep prose crisp, mathematical, British/plain scholarly tone matching the existing guide (no hype, no meta-commentary, no AI/tool mentions, no internal tags). Keep the diff focused and tight (~30-80 net lines of genuinely informative derivation/correction).
5. Do NOT commit or push — leave the clean edited file in place, verify `python3 scripts/check.py` passes (`RC=0`), and write a concise `<=15`-line summary to `$HOME/Projects/expedition/scratch/v0_alpoge_solo26_receipt.txt` listing:
   - exact sections/lines changed
   - exact Lean files + line ranges verified
   - `scripts/check.py` exit status
   - suggested 1-line PR title & 3-line PR summary.
