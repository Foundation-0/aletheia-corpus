# Task: Fast 2-Turn Verification & Receipt for `arm_a_lean/` (Pure-Init Lean 4)

Work strictly as ONE agent. Use `PYTHONDONTWRITEBYTECODE=1`. Zero raw user home paths (`$HOME/...` or relative paths only).
ALL 5 files already exist in `$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_a_lean/`:
`S256Resistance.lean`, `VerifyAxioms.lean`, `test_arm_a_lean.py`, `ARM_A_VERDICT.json`, `ARM_A_REPORT.md`.

## Exact 2-Turn Verification
1. Run in ONE shell command:
   - Live `lean "$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_a_lean/S256Resistance.lean"` and `VerifyAxioms.lean` (or `lake env lean` if `lakefile.toml` is present — ensure zero `.lake`/ELF binaries remain afterward!).
   - `3x -I` on `test_arm_a_lean.py`: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`.
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_a_lean" --safety-scan`.
   If ANY check fails, fix ONLY that failure cleanly and re-run until ALL PASS!
2. Write `<=18` line receipt `$HOME/Projects/expedition/scratch/S256_ARM_A_LEAN_RECEIPT.md` containing:
   - Total machine-checked theorem count & exact theorem names
   - Live `#print axioms` exact axiom set (confirming `0` `sorryAx`, `0` `ofReduceBool`, `0` `trustCompiler`, `0` `Mathlib`)
   - R5 negative control result (`series a b <= a` rejected by live Lean!)
   - Exact Python `fractions.Fraction` oracle cross-check result
   - `3x -I` pass counts + `audit-check --safety-scan` status
   - SHA-256 hashes of `S256Resistance.lean`, `VerifyAxioms.lean`, `test_arm_a_lean.py`, `ARM_A_VERDICT.json`, `ARM_A_REPORT.md`.
