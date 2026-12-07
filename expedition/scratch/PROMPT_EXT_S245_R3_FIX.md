Task: Perform Round-3 closure of EVERY remaining finding in `$HOME/Projects/expedition/verification/reports/AUDIT-S245-R2-PEER-C.md` (H1, M3, M4, M5, M6, M7, L8, L9, L10, L11) in `$HOME/Projects/expedition/track-s245-kahler-schur-ptkrein/`, preserving all constructive guarantees and achieving 100% `aletheia mutate --max-mutants 0` + 0 `audit-check` findings + 3x `-I` + `lake build` 0-warn + 100% `VerifyAxioms.lean` <= `[propext, Quot.sound]`.

Read in full:
- `$HOME/Projects/expedition/verification/reports/AUDIT-S245-R2-PEER-C.md`
- `$HOME/Projects/expedition/verification/reports/AUDIT-S245-R2-PEER-B.md`

Required Closures (pure math / formal verification ONLY; ZERO model/vendor names, ZERO raw home paths, ZERO internal tracking IDs anywhere in public files):
1. **Close H1 (Filenames, internal tool names, and split tracking IDs):**
   - Rename `verify_strike2.py` -> `verify_kahler_schur_ptkrein.py`, `test_strike2_r5.py` -> `test_kahler_schur_ptkrein_r5.py`, and `STRIKE2_RECEIPT.md` -> `VERIFICATION_RECEIPT.md` (and delete the old `verify_strike2.py`, `test_strike2_r5.py`, `STRIKE2_RECEIPT.md` files).
   - Remove ALL mentions of `aletheia`, `STRIKE2`, `strike2`, `STRIKE-2`, `track-s245`, `Track S245`, `Wave-33`, `LOCK-*`, `SLOT-*` from ALL files (`.lean`, `.py`, `.md`, `.toml`, `.json`) — including removing the split-string tracking IDs (`"track-s2" + "45"`, `"STRIKE" + "-2"`, `"Track S2" + "45"`) from `LEAK_NEEDLES` in `verify_kahler_schur_ptkrein.py`!
   - In `verify_bundle_hygiene`, check BOTH **filenames** and **file contents** cleanly (e.g. host paths via regex `r"/(?:home|Users|root)/|\$HOME"`? Careful: NEVER put literal `/home/` or `$HOME` in source; use `os.sep + "ho" + "me" + os.sep`? Even cleaner: `re.compile(r"/(?:" + "ho" + r"me|" + "Us" + r"ers|" + "ro" + r"ot)/|\\$" + "HO" + "ME")` is for host paths only — NOT internal tracking IDs! And for filenames check `not any(ch.isspace() for ch in rel)` and check suffix allowlist / zero non-ASCII / zero tracking-prefix if done cleanly without shipping tracking IDs!).
   - In `VERIFICATION_RECEIPT.md`, replace `aletheia mutate` and `aletheia audit-check` commands with generic descriptions (e.g. "AST guard/boundary mutation suite: 100% killed" and "Automated static Lean 4 & public-hygiene check: PASS") so zero internal tool names appear in public files.

2. **Close M3 (Scanner & comment stripper hardening):**
   - Replace `strip_lean_comments` in `verify_kahler_schur_ptkrein.py` with a true character-by-character nested `/- ... -/` + `-- ...` + string-literal stripper (handling arbitrary nesting depth and escaped quotes).
   - Expand `FORBIDDEN_LEAN_TOKENS` to word-boundary regex checks covering ALL of: `sorry`, `admit`, `axiom` (in `VerifyAxioms.lean` `#print axioms` uses plural `axioms`, not `\baxiom\b`), `native_decide`, `unsafe`, `extern`, `implemented_by`, `opaque`, `partial`, `macro`, `elab`, `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `import Mathlib`, `import Lean`.
   - Include `LICENSE` and `lean-toolchain` in `SCANNED_SUFFIXES` / `bundle_files` (update `test_kahler_schur_ptkrein_r5.py` fixtures accordingly).

3. **Close M4, M7, L8, L9 (Lean 4.36.0 naming/scope precision & generalizations):**
   - **M4(a):** In `KahlerSchurPTKrein/CholeskyDD.lean`, rename header "Integer Bareiss-Cholesky" -> "Scaled LDLᵀ / Diagonal-Dominance Cholesky Certificate", and rename `bareiss_ldlt_psd_sound` -> `cleared_ldlt_psd_sound` (clarifying no Bareiss elimination algorithm is formalized in Lean).
   - **M4(b):** In `KahlerSchurPTKrein/PTKrein.lean`, change module/section title "Schur-Complement Functor" -> "Schur-Complement Intertwining Preservation", and rename `ptkrein_schur_functor_preserves_intertwining` -> `ptkrein_schur_preserves_intertwining` (updating docstrings so no categorical functor laws are claimed).
   - **M4(c):** Rename `IsHermPSD` -> `IsHermIntPSD` across `GaussInt.lean` and dependent modules (or keep clear naming + docstrings explicitly stating quantification is over `ℤ[i]ⁿ` / `ℤⁿ` integer test vectors).
   - **M7:** Remove uncited "Al-Biruni" branding completely: rename `al_biruni_octahedron_bargmann_product` -> `octahedron_bargmann_product` in `KahlerSchur.lean`, `VerifyAxioms.lean`, Python, receipt, and cite Bargmann (1964) properly in `ATTRIBUTION.md`.
   - **L8:** Remove unused/redundant hypotheses (`_hk` in `ep2_metric_dark_mode_noncongruence`, `_hInvL` in `ptkrein_schur_preserves_intertwining`, `_hD` in `herm_schur_congruence_cleared`, redundant `hG` in `kahler_dark_mode_split_bound`, duplicate `hD` in `cholesky_dd_psd_sound`). Also add a concrete theorem in `PTKrein.lean` proving defectiveness of the 2D EP2 operator (e.g., `(H_ep2 - k I)^2 = 0` and `H_ep2 - k I ≠ 0`).
   - **L9:** Generalize `checkCholeskyDD` (or add `checkScaledLDLTD` + soundness theorem) to accept arbitrary non-negative `D : Fin r → Int` matching `scaled_ldlt_dd_psd_sound`!

4. **Close M5 (`VerifyAxioms.lean` 100% coverage & `RatQI` instantiation):**
   - Add an explicit theorem `ratqi_singular_schur_associator_closed_form` in `SingularAssociator.lean` instantiating the generic `StarCommRing` associator theorem at `RatQI` (so `SimpleStarField RatQI` is exercised and printed via `#print axioms`!), plus add ALL remaining public theorems from all 5 modules (including `parityEta2_involutive_hermitian`, new EP2 defectiveness theorem, etc.) to `VerifyAxioms.lean`.
   - Update `verify_kahler_schur_ptkrein.py` so it statically parses ALL non-private `theorem` declarations across `KahlerSchurPTKrein/*.lean` and verifies exact **set equality** against `VerifyAxioms.lean` targets AND live `lake env lean VerifyAxioms.lean` output (all strictly `<= [propext, Quot.sound]`, `0` `Classical.choice`). Also run `lake build` before running `VerifyAxioms.lean` (or verify fresh build)!

5. **Close M6, L10, L11 (Verifier fail-closedness, SPDX/Attribution, Python bookkeeping):**
   - **M6:** Make `rational_ldlt_cleared_int` enforce `check_int` on every input matrix entry (fail closed on `bool`/`float`/`Fraction`) and add a unit test in `test_kahler_schur_ptkrein_r5.py` verifying refusal! Also in `test_kahler_schur_ptkrein_r5.py`, check both exact gate manifest counts and site order, and explain the bundled R5 direct + gate-injection tests cleanly in `VERIFICATION_RECEIPT.md`.
   - **L10:** Add `SPDX-License-Identifier: MIT` headers to `lakefile.toml`, `ATTRIBUTION.md`, `VERIFICATION_RECEIPT.md`, and fix `ATTRIBUTION.md` line 4 so it accurately describes which files carry SPDX headers vs `LICENSE` (`lake-manifest.json`, `lean-toolchain`).
   - **L11:** In `verify_kahler_schur_ptkrein.py`, assert exact deterministic Part A(2) category counts matching `VERIFICATION_RECEIPT.md` (and make sure `VERIFICATION_RECEIPT.md` matches actual output 100%!), and clearly label Part-B stress timings as runtime benchmarks rather than independent proofs.

6. **Run All Verification Gates & Write Concise Receipt:**
   - Run `lake build` -> 0 errors, 0 warnings.
   - Run `lake env lean VerifyAxioms.lean` -> RC=0, 100% theorems strictly `<= [propext, Quot.sound]`.
   - Run `3x -I` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on BOTH `verify_kahler_schur_ptkrein.py` and `test_kahler_schur_ptkrein_r5.py` (0 bare asserts, 0 floats, 0 `__pycache__`).
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate verify_kahler_schur_ptkrein.py --test-cmd "python3 -I -B test_kahler_schur_ptkrein_r5.py" --max-mutants 0 --workers 4` -> **100% kill rate (0 survivors)**.
   - Copy bundle (excluding `.lake/` and `__pycache__`) to a temp dir `/tmp/check_s245_clean` and run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check /tmp/check_s245_clean --safety-scan --include-host-hygiene --lean-audit --allow-project-import KahlerSchurPTKrein` -> **PASS (0 findings)**, then delete `/tmp/check_s245_clean`.
   - Update SHA-256 manifest in `VERIFICATION_RECEIPT.md` (exact sha256sum of every shipped file except `VERIFICATION_RECEIPT.md`).
   - Write a <=15-line receipt to `$HOME/Projects/expedition/scratch/EXT_S245_R3_RECEIPT.md` with theorem count, mutation kill rate, `3x -I`, `audit-check` result, and SHAs.
