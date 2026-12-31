# VIBE-PKG-ASTRA96-WITT-MIN · Package Witt-Carry Minimality, Global-Union Separation & 7-Label Seidel Obstruction into a 5-Rule-Hardened R4 Bundle

## Primary Sources (Read In Full Before Writing Anything)
1. Proofs & theorems:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra96_witt_carry_frontier/ASTRA96_FULL_PROOFS.md`
2. Exact verified oracle:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra96_witt_carry_frontier/verify_astra96_frontier.py`
3. Reference output:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra96_witt_carry_frontier/ASTRA96_VERIFIER.stdout`
4. External writing gate:
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Target Directory
Create a clean, self-contained, PR-ready R4 verification bundle inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/witt_carry_minimality_and_separation/`

## Mission (Bake ALL 5 Hardened R4 Rules In From Step 1!)
Build a crisp, completely self-contained bundle certifying all four verified breakthroughs from `ASTRA96_FULL_PROOFS.md`:
- (1) Binary Witt-carry minimum length floor raised from `8` to `13` (`L_2^* in [13, 28]`): exact connected-span bound + exhaustive `38,813` simultaneous lift checks proving vanishing for all `L <= 12`.
- (2) Exact minimum **`28`** proved whenever one tensor mode has dimension `3`, forcing both remaining dimensions `>= 7` (showing the Fano `3 x 7 x 7` length-28 witness is exact-minimal).
- (3) Global-union separation resolved: explicit incomparable binary tensors in `28 x 28 x 28` (weight `541` Witt-only vs weight `396` degree-one-only), plus universal prime cube separation theorem (for every prime `p` and length `L`, nonzero carry in some shape forces separation in `L^3`).
- (4) 7-label projector extension: both marked and ordinary laws pass all 4-anchor projector blocks and the 5-anchor conditional cubic, while Outcome II persists (`tr = 20475 == 3 mod 4` vs Seidel residue `2 mod 4`).

Deliverables inside `witt_carry_minimality_and_separation/`:
1. **`verify_witt_minimality.py`** — Exact-arithmetic verifier (`int`, `fractions.Fraction`, `math.isqrt` ONLY; zero floats, zero bare `assert`s, zero external dependencies). Strictly READ-ONLY in default / `--check` mode (NEVER writes/modifies certificate JSON unless `--write` is passed; fails cleanly on `{}`/`null`/tampered certificates!).
2. **`independent_checks.py`** — Genuinely independent zero-shared-code exact verifier independently recomputing the connected-span obstruction, exact `L<=12` lift vanishing, 3D-mode exact minimum `28`, `28^3` incomparable witnesses (`541`/`396`), universal prime cube check, and 7-label 4-anchor/5-anchor/mod-4 Outcome II trace (`20475 == 3 mod 4`).
3. **`mutate_witt_minimality.py`** — `>= 24` genuine semantic mathematical/logic mutations (NEVER editing assertions! Every mutant alters underlying tensor coordinates, spans, lift bounds, carry arithmetic, weight-541/396 witness entries, or mod-4 Seidel trace logic) + explicit crash-classifier controls confirming unexpected exceptions (`RuntimeError`, `TypeError`, `KeyError`, `ZeroDivisionError`, etc.) NEVER count as semantic kills (`0` crash-as-kill!).
4. **`run_r4.py`** supporting `--write` and `--check`:
   - **`--check` MUST be 100% READ-ONLY** (never writes/truncates/touches any file, certificate, receipt, or `SHA256SUMS.txt`; preserves exact mtimes & digests; works cleanly even on a `chmod -R a-w` read-only tree!).
   - Enforces byte-identical stdout and empty stderr across `-I -B`, `-I -O -B`, and `-I -B -W error` on primary verifier, independent checker, and mutation suite.
   - Enforces COMPLETE bundle file inventory in `SHA256SUMS.txt` (every file in the directory except `SHA256SUMS.txt` itself) + strict canonical non-null `R4_RECEIPT.json`.
   - Includes a real host-path (`/home/`, `/Users/`) and internal-ID (`LPI-`, `ASTRA-`, `OPUS-`, `VIBE-`, `SOL-`, `SOP-`, `EXP-Q`, `CS-`, `AUDIT-`, `Track S`) hygiene scanner + refusal tests (making temp copies writable if invoked from a `0444` read-only tree!).
5. **`README.md` & `MANUSCRIPT.md`** — Rigorous, honest publication-grade writeup (following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`: Raz's voice, zero em/en dashes or spaced `--`, zero internal IDs, zero `/home/` paths, zero `@`-mentions, clear scope statements separating proved universal theorems from finite replays). Run:
   `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md`
   and confirm **`0` failures, `0` warnings**!
6. **Seal & Verify (Under `PYTHONDONTWRITEBYTECODE=1`):**
   - `python3 -I -B run_r4.py --write` -> exit 0
   - `python3 -I -B run_r4.py --check`, `-O -B`, `-W error` -> all exit 0, byte-identical stdout, empty stderr, ZERO file/mtime/SHA changes!
   - Test `--check` on a real `chmod -R a-w` read-only temp copy (then `chmod -R u+w && rm -rf` the temp copy!).
   - `sha256sum -c SHA256SUMS.txt` -> 100% OK.
   - `PYCACHE=0` (`find . -name '__pycache__' -o -name '*.pyc' | wc -l == 0`).
   - Do NOT push branches or open a GitHub PR yet (blinded cross-family audit comes next!).
7. Write a concise `<= 22`-line executive receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/WITT_MINIMALITY_PKG_RECEIPT.md`.
