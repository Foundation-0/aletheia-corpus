# SOL-10 · Complete & Seal `witt_carry_minimality_and_separation/` (All 5 Hardened R4 Rules)

## Context & Primary Sources (Read Before Editing)
You are completing `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/witt_carry_minimality_and_separation/`, where `verify_witt_minimality.py` (`40 KB`), `independent_checks.py` (`35 KB`), and `witt_minimality_certificates.json` (`4.8 KB`) are already drafted (along with 4 dot-scratch files `.probe_odd3.py`, `.search_odd.py`, `.timing_probe.log`, `.timing_probe.py` that MUST be removed!).

Primary reference sources (read directly):
1. Proofs & theorems:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra96_witt_carry_frontier/ASTRA96_FULL_PROOFS.md`
2. Exact reference oracle & stdout:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra96_witt_carry_frontier/verify_astra96_frontier.py`
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra96_witt_carry_frontier/ASTRA96_VERIFIER.stdout`
3. External writing discipline (MANDATORY for all `.md` files):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Mission (Bake ALL 5 Hardened R4 Rules + Audit Lessons In From Step 1!)
Certify all four verified breakthroughs cleanly with ZERO typed-in lookup results and ZERO overclaims:
- (1) Binary Witt-carry minimum length floor raised from `8` to `13` (`L_2^* in [13, 28]`): exact connected-span bound + exhaustive `38,813` simultaneous lift checks proving vanishing for all `L <= 12`.
- (2) Exact minimum `28` proved whenever one tensor mode has dimension `3`, forcing both remaining dimensions `>= 7` (Fano `3 x 7 x 7` length-28 witness is exact-minimal).
- (3) Global-union separation resolved: explicit incomparable binary tensors in `28 x 28 x 28` (weight `541` Witt-only vs weight `396` degree-one-only), plus universal prime cube separation theorem (for every prime `p` and length `L`, nonzero carry in some shape forces separation in `L^3`).
- (4) 7-label projector extension: both marked and ordinary laws pass all 4-anchor projector blocks and the 5-anchor conditional cubic, while Outcome II persists (`tr = 20475 == 3 mod 4` vs Seidel residue `2 mod 4`).

## Deliverables & Hardening Rules
1. **Clean hidden scratch files first:** Remove `.probe_odd3.py`, `.search_odd.py`, `.timing_probe.log`, `.timing_probe.py` (ensure ZERO stray dotfiles remain in the bundle!).
2. **Audit & harden `verify_witt_minimality.py` & `independent_checks.py`:**
   - Exact integer/rational arithmetic (`int`, `fractions.Fraction`, `math.isqrt` ONLY; zero floats, zero bare `assert`s, zero external deps).
   - **Genuinely independent algorithms** in `independent_checks.py` (zero shared imports, zero copied helper functions, distinct mathematical computation paths; recompute every certificate numeral live from scratch — NEVER trust precomputed values or typed-in constants!).
   - Strictly READ-ONLY in default / `--check` mode (NEVER writes/touches certificates unless `--write` is passed; rejects `{}`/`null`/tampered certificates!).
3. **Write `mutate_witt_minimality.py`:**
   - `>= 25` genuine semantic mathematical/logic mutations (NEVER editing assertions! Mutate underlying tensor coordinates, span bounds, carry equations, lift checks, weight-541/396 witness entries, prime-cube construction, or mod-4 Seidel trace logic).
   - Verify kills on **BOTH** `verify_witt_minimality.py` AND `independent_checks.py` (cannot pass with zero independent-oracle kills!).
   - Explicit structured crash accounting: unexpected exceptions (`ValueError`, `TypeError`, `KeyError`, `RuntimeError`, `ZeroDivisionError`, etc.) MUST NEVER count as semantic kills! Dynamically compute `crash_as_kill == 0` AND include explicit injected-exception crash-classifier controls.
4. **Write `run_r4.py`** supporting `--write`, `--check`, and `--root` (working cleanly with BOTH relative and absolute `--root`!):
   - **`--check` MUST be 100% unconditionally READ-ONLY** (zero mtime/SHA changes to any file; works cleanly on a real `chmod -R a-w` `0444/0555` tree!).
   - **`--write` tamper refusal:** if an existing receipt/manifest is inconsistent with the tree, refuse unless cleanly initialized/forced (document exact behavior honestly).
   - Enforces byte-identical stdout and empty stderr across `-I -B`, `-I -O -B`, and `-I -B -W error` on primary verifier, independent checker, and mutation suite.
   - Enforces COMPLETE file inventory in `SHA256SUMS.txt` (every regular file except `SHA256SUMS.txt` itself, AND rejects unlisted extra files, unlisted subdirectories, and dangling symlinks!) + canonical non-null `R4_RECEIPT.json`.
   - Includes a real host-path (`/home/`, `/Users/`, `/tmp/`, drive/UNC paths) and internal-ID (`LPI-`, `ASTRA-`, `OPUS-`, `VIBE-`, `SOL-`, `SOP-`, `EXP-Q`, `CS-`, `AUDIT-`, `Track S`) hygiene scanner + `--check` mutation/refusal probes (making temp copies `chmod u+w` first if invoked from a `0444` RO tree!).
5. **Write `README.md` & `MANUSCRIPT.md`:**
   - Complete, self-contained, rigorous mathematical proofs and honest scope (separating proved universal theorems from finite exhaustive checks and open `L_2^* in [13, 28]` gap) following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (Raz's voice, zero em/en dashes or spaced `--`, zero internal IDs, zero `/home/` paths, zero `@`-mentions).
   - Verify:
     `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md`
     exits 0 with **`0` failure(s), `0` warning(s)**!
6. **Seal & Verify (Under `PYTHONDONTWRITEBYTECODE=1`):**
   - `python3 -I -B run_r4.py --write` -> exit 0.
   - `run_r4.py --check` under `-I -B`, `-I -O -B`, `-I -B -W error` -> ALL exit 0, byte-identical stdout, empty stderr, ZERO file/mtime/SHA changes!
   - Test `--check` on a real `chmod -R a-w` (`0444/0555`) read-only temp copy (then `chmod -R u+w && rm -rf` the temp copy!), and test relative `--root`.
   - `sha256sum -c SHA256SUMS.txt` -> 100% OK.
   - Confirm `PYCACHE=0` (`find . -name '__pycache__' -o -name '*.pyc' | wc -l == 0`).
   - NEVER run `leanchecker --help`.
   - Do NOT push branches or open a PR yet (blinded cross-family audit comes next).
7. Write a concise `<= 22`-line executive receipt (file inventory count, 3-mode R4 stdout SHA256, primary+oracle mutant kill counts, `crash_as_kill=0`, `apros 0/0`, `0444` RO check, `PYCACHE=0`) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/WITT_MINIMALITY_PKG_RECEIPT.md`
