# Resume & Seal: Exact Packing, Golden-Ratio Diophantine, Gyroscopes & Fabrication Obstructions

You are resuming and completing the pure-mathematics & mechanics formalization in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v19_packing_gyro_fabrication`

Read `PROMPT_OPUS56_V19_PACKING_GYRO_FABRICATION.md` in this directory for the full original specification and requirements.

## Preserved Existing Progress (DO NOT DELETE OR REWRITE WORKING MODULES!)
Pass 1 already created 9 clean `Init`-only Lean 4.37.1 modules totaling **280 proven theorems with 0 `sorry`/`admit`/`axiom`** inside `deliverable/lean/PackingGyroFab/`:
- `Basic.lean` (60), `Golden.lean` (56), `GoldenGaps.lean` (29), `Lattice.lean` (36), `Kissing.lean` (12), `Bearing.lean` (16), `Rigid.lean` (27), `Rotation.lean` (16), `Flip.lean` (28).

## Remaining Work to Complete & Seal Cleanly
1. **Verify existing modules build** (`cd deliverable/lean && lake build`), preserving all working proofs intact.
2. **Complete Pillar 4 (Exact Additive-vs-Reductive Fabrication Geometric Obstructions & Non-Containment Duality)** plus the root import file, decidable certificate checkers / falsified-shortcut witnesses / verdict modules, and any remaining exact theorems from `PROMPT_OPUS56_V19_PACKING_GYRO_FABRICATION.md` (keep everything 100% `Init`-only Lean 4.37.1, 0 `sorry`/`admit`/`axiom`).
3. **Full Lean Verification:**
   - Run `lake build` (`rc=0`) and `$HOME/.local/bin/leanchecker --fresh` (`rc=0`).
   - Run an axiom audit verifying every theorem depends only on standard `Init` axioms (`propext`, `Quot.sound`, `Classical.choice` or empty).
4. **Independent Exact Python Oracle & Parity Testing:**
   - Build the standalone exact stdlib Python (`int`, `fractions.Fraction`, `math.isqrt`) oracle + genuine/tampered/malformed + random-mutant exact Lean==Python parity suite.
   - Verify all 3 Python execution modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`, 0 bare `assert`s) pass with byte-identical outputs.
5. **Clean Documentation & `apros` Gate:**
   - Write `deliverable/README.md`, `deliverable/FINDINGS.md` (`<= 30` lines, crisp, exact counts), and the full technical report following `PROMPT_OPUS56_V19_PACKING_GYRO_FABRICATION.md`.
   - Zero internal IDs (`V1`..`V20`, `LPI-`, `SOP-`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`), zero `/home/` host paths, zero em-dashes (U+2014), zero `.html` files.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on every markdown deliverable file and fix until `0` failures and `0` warnings!
6. **Clean & Seal Manifest:**
   - Remove `.lake/`, `__pycache__/`, `.pyc`, and any temp scripts from `deliverable/` (keep `work/` outside `deliverable/` cleanly).
   - Generate `deliverable/SHA256SUMS` covering every deliverable file (excluding `SHA256SUMS` itself) and verify `cd deliverable && sha256sum -c SHA256SUMS` passes `100%` (`0` failures).
   - Never run `pkill`, `killall`, or `leanchecker --help`. Cap parallel jobs `<= 4`.
