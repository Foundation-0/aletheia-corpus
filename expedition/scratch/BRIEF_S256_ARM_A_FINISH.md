# Task: Finish & Verify Pure-Init Lean 4 Package `arm_a_lean/` (Exact Positive Rational Series-Parallel Resistance)

Work strictly as ONE agent on pure formal mathematics in Lean 4 (`Init`-only; zero Mathlib, zero Float, zero `sorry`, zero `axiom`, zero `native_decide`).
Use `PYTHONDONTWRITEBYTECODE=1`. Zero raw user home paths (`$HOME/...` or relative paths only).
Target directory ONLY: `$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_a_lean/`.

## Current State
`$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_a_lean/S256Resistance.lean` (`21,397 B`) was drafted by a prior run before hitting wall-clock.

## Exact Steps to Finish Cleanly
1. Inspect what exists in `arm_a_lean/` and run live `lean` (or `lake env lean` if `lakefile.toml` exists) on `S256Resistance.lean`.
2. Fix any remaining Lean 4 compilation/proof errors in `S256Resistance.lean` (keeping 100% pure `Init`, `0` `sorry`, `0` `admit`, `0` `axiom`, `0` `native_decide`, `0` `Float`) so ALL core theorems compile cleanly:
   - `PosRat` order (`le_refl`, `le_trans`, `lt_imp_le`)
   - `series_comm`, `parallel_comm`, `series_assoc`, `parallel_assoc`
   - `parallel_lt_left`, `parallel_lt_right`, `parallel_le_left`, `parallel_le_right`
   - `series_gt_left`, `series_gt_right`
   - `series_mono`, `parallel_mono`, `effRes_mono` (Thomson-Rayleigh monotonicity on arbitrary finite AND-OR trees `RTree`)
   - Strict back-pressure / Lyapunov theorems (`backpressure_strict_and`, `backpressure_lyapunov_or` or equivalent strict leaf-increase & strict leaf-erosion descent theorems on arbitrary `RTree`).
3. Create/verify `VerifyAxioms.lean` printing `#print axioms` for EVERY exported theorem in `S256Resistance.lean`, run live `lean`/`lake env lean` on it, and confirm ONLY standard `Init` axioms (`propext`, `Quot.sound`, `Classical.choice`, or empty — ZERO `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`).
4. Write `test_arm_a_lean.py` (`unittest`, `0` bare `assert`s) verifying:
   - Live `lean`/`lake env lean` returns `rc == 0` on both `S256Resistance.lean` and `VerifyAxioms.lean`.
   - Zero forbidden tokens (`sorry`, `admit`, `native_decide`, `Float`, `Mathlib`, `axiom `) in `.lean` files.
   - Parsed `#print axioms` output strictly subset of `{propext, Quot.sound, Classical.choice}` for all listed theorems.
   - **R5 Negative Control:** Generate an ephemeral `.lean` file in `/tmp` attempting to prove `PosRat.le (series a b) a` (swapping `parallel` for `series`) and verify live `lean` REJECTS it (`rc != 0`).
   - Independent Python `fractions.Fraction` oracle cross-checking `effRes` on 50 deterministic random finite AND-OR trees against exact formula & Lean `#eval` check.
   - Verify `3x -I` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) ALL PASS!
5. Remove any `.lake` build cache binaries (`ELF=0` inside `expedition/`) if generated, then write `ARM_A_VERDICT.json` and concise publication-grade `ARM_A_REPORT.md` (theorem table, live `#print axioms` log, R5 negative control, `3x -I` counts, Law-4 `N0` attribution to Thomson 1848 / Doyle-Snell 1984).
6. Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_a_lean" --safety-scan` and confirm PASS!
7. Write `<=18` line receipt `$HOME/Projects/expedition/scratch/S256_ARM_A_LEAN_RECEIPT.md` with exact theorem count, live `#print axioms` set, R5 negative control result, `3x -I` pass count, `audit-check` PASS, and SHA-256 hashes.
