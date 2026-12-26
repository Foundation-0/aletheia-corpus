# LPI-355 Wrap-Up: Verify & Seal Already-Written `Unlocks1337.lean` (`226K`) + `verify_1337_unlocks.py` (`41K`)

**Context:** The previous run already wrote:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/unlocks_1337_dec25/Unlocks1337.lean` (226 KB)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/unlocks_1337_dec25/verify_1337_unlocks.py` (41 KB)
including the Lean-checked sharpening of `BapatGurvitsStability` from `e^{V/48}`/`e^{V/50}` to `e^{V/39}`, the `t^3` vs `t^4` stronger local move on `#2929` (Erdős 36 34-cell word), and the 32-state certified sum jump `203/2 -> 217/2` with a matching optimal dual flow! It hit `--timeout 900` right before final verification and writing the synthesis/receipt.

**Do NOT rewrite completed proofs from scratch.** Execute these exact wrap-up steps cleanly:
1. **Verify `Unlocks1337.lean`:**
   - Check that `Unlocks1337.lean` has ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `implemented_by`, ZERO `opaque`.
   - Compile it cleanly (in an isolated `/tmp/lpi355_lean_check` directory using the same Lean/Mathlib toolchain as `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/math0` or `[REDACTED_SECRET:unix_home_path]/Projects/quotient-lp-bounds`, WITHOUT dirtying any repo checkout!) with warnings treated as errors, verify `#print axioms` on every main theorem shows only standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and run `$HOME/.local/bin/leanchecker --fresh` if the built `.olean` supports it! Fix any minor trailing edit if the file was mid-save at timeout.
2. **Verify `verify_1337_unlocks.py`:**
   - Check ZERO bare `assert`s, ZERO floats (exact `int`/`fractions.Fraction` only).
   - Run 3-mode isolated parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and confirm exit 0, empty stderr, byte-identical stdout + SHA-256!
   - Confirm every number reported in the synthesis matches the verifier stdout AND Lean theorems verbatim (0 drift!).
3. **Write `UNLOCKS_1337_SYNTHESIS.md`** in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/unlocks_1337_dec25/`:
   - Open with a **crisp, jargon-free first-principles human explanation** (what `1337isnot1337`'s Dec 23–25 work gave us, why `e^{V/39}` beats `e^{V/48}`/`e^{V/50}`, why `t^3` beats `t^4` on Erdős 36, why `217/2` with matching dual flow is tight, plus any other unlocks in `Unlocks1337.lean`!).
   - Follow with exact formal theorem statements (matching `Unlocks1337.lean` declaration names & verbatim equations!), `SOP-27` Why-Peel (T1–T4), honest Law-4 `N0`/`N1` table (explicitly separating what came from `1337isnot1337` vs our exact sharpenings/extensions!), and exact target repo recommendations (`Foundation-0/quotient-lp-bounds`, `Foundation-0/math0`, and whether to share back with `1337isnot1337/solved-conjectures` under PI sign-off).
4. **Write compact receipt (`<=30L`)** to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/unlocks_1337_dec25/LPI355_UNLOCKS_RECEIPT.md` with exact file SHA-256s, Lean theorem count & axiom audit, 3-mode verifier stdout SHA-256, and headline breakthroughs.
