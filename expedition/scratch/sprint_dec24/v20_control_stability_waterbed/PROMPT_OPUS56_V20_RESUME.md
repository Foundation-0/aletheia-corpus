# Resume & Seal: Exact Control Theory, Stability, Switched Systems & Discrete Waterbed Laws

You are resuming and completing the pure-mathematics & control-theory formalization in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v20_control_stability_waterbed`

Read `PROMPT_OPUS56_V20_CONTROL_STABILITY_WATERBED.md` in this directory for the full original specification and requirements.

## Preserved Existing Progress (DO NOT DELETE OR REWRITE WORKING MODULES!)
Pass 1 already created 20 clean `Init`-only Lean 4.37.1 modules totaling **427 proven theorems with 0 `sorry`/`admit`/`axiom`** inside `deliverable/lean/ControlWaterbed/` (`Rational`: 50, `Matrix`: 51, `Complex`: 36, `Kalman`: 35, `Observer`: 34, `Delay`: 28, `Sum`: 25, `Planar`: 23, `Sensitivity`: 22, `Lyapunov`: 20, `Stein`: 19, `Discretize`: 16, `Energy`: 13, `Passivity`: 13, `Undershoot`: 13, `Hidden`: 9, `LinAlg`: 9, `Switching`: 8, `Loop`: 3, plus root `ControlWaterbed.lean`).

## Remaining Work to Complete & Seal Cleanly
1. **Verify existing modules build** (`cd deliverable/lean && lake build`), preserving all working proofs intact.
2. **Complete decidable certificate checkers, falsified-shortcut witnesses, and verdict modules** (plus any remaining theorems requested in `PROMPT_OPUS56_V20_CONTROL_STABILITY_WATERBED.md`), keeping everything 100% `Init`-only Lean 4.37.1, 0 `sorry`/`admit`/`axiom`.
3. **Full Lean Verification:**
   - Run `lake build` (`rc=0`) and `$HOME/.local/bin/leanchecker --fresh` (`rc=0`).
   - Run an axiom audit verifying every theorem depends only on standard `Init` axioms (`propext`, `Quot.sound`, `Classical.choice` or empty).
4. **Independent Exact Python Oracle & Parity Testing:**
   - Build the standalone exact stdlib Python (`int`, `fractions.Fraction`, `math.isqrt`) oracle + genuine/tampered/malformed + random-mutant exact Lean==Python parity suite.
   - Verify all 3 Python execution modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`, 0 bare `assert`s) pass with byte-identical outputs.
5. **Clean Documentation & `apros` Gate:**
   - Write `deliverable/README.md`, `deliverable/FINDINGS.md` (`<= 30` lines, crisp, exact counts), and the full technical report following `PROMPT_OPUS56_V20_CONTROL_STABILITY_WATERBED.md`.
   - Zero internal IDs (`V1`..`V20`, `LPI-`, `SOP-`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`), zero `/home/` host paths, zero em-dashes (U+2014), zero `.html` files.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on every markdown deliverable file and fix until `0` failures and `0` warnings!
6. **Clean & Seal Manifest:**
   - Remove `.lake/`, `__pycache__/`, `.pyc`, and any temp scripts from `deliverable/` (keep `work/` outside `deliverable/` cleanly).
   - Generate `deliverable/SHA256SUMS` covering every deliverable file (excluding `SHA256SUMS` itself) and verify `cd deliverable && sha256sum -c SHA256SUMS` passes `100%` (`0` failures).
   - Never run `pkill`, `killall`, or `leanchecker --help`. Cap parallel jobs `<= 4`.
