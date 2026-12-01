# R1 audit report: S241 Taylor-AD, Stage 1

**Snapshot:** `~/.cache/aletheia-snaps/s241_audit/` (19 files, all read)
**Method:** Static review only. I read the files but did not run them, as you instructed: no shell, no `lake`, no Python, no hashing. So the build result, the axiom output, the test runs, the mutation score and the SHA-256 values in the report are taken from the artifacts and not re-checked. I did re-derive every number in the stored verdict (gradients, Hessians, series coefficients, determinant, Schur complement) by hand, and all of them are correct.

**File names:** `verify_s241.py` and `test_s241_cpu.py` from your request don't exist. The actual files are `verify_s241_eshkol_taylor_ad.py` and `test_s241_eshkol_taylor_ad.py`, and I audited those.

## Verdict: `PASS WITH FINDINGS`
## Counts: `0 Critical / 2 High / 5 Medium / 6 Low`

**What came back clean:**
- **Banned constructs:** none in the Lean code. No `sorry`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `trustCompiler`, `implemented_by`, `unsafe`, Mathlib or `variable`/`include`. `lake-manifest.json` has no packages.
- **Axiom coverage:** `VerifyAxioms.lean` prints axioms for all 58 comparator theorems plus the 5 bridges (63 lines). The verifier's allowlist is `[propext]` or `[propext, Quot.sound]`. Any extra axiom, including `ofReduceBool`, fails that check.
- **Lean theorems:** the Taylor-ring laws, reciprocal uniqueness and Schur PSD/obstruction theorems are mathematically correct.
- **Exactness:** the Python core and oracle accept only exact `int` or `Fraction` values, and `bool` is rejected because they test `type(v) is int`.
- **Independence:** the oracle imports nothing from the core.
- **`--check` fails closed** on malformed JSON, NaN/Inf, `true` vs `1` (because `json.dumps` keeps them distinct), tampered values, and a missing `lake` (`FileNotFoundError` is not caught).
- **Consistency:** the 4 file hashes match between `STAGE1_VERDICT.json` and `STAGE1_REPORT.md`, the test count (14) is right, and the 63/58 axiom figures agree.

---

## High

### R1-H1: `schur_psd2` gives the wrong PSD answer on singular-pivot matrices and disagrees with the oracle; a test locks in the wrong answer
- **Where:** `s241_taylor_ad_core.py:235-241` (`if m[0][0] <= 0: return False`); `oracle_s241_independent.py:190-197` (allows a ≥ 0, c ≥ 0, det ≥ 0); `test_s241_eshkol_taylor_ad.py:146-148` (`assertFalse(schur_psd2(zero_a))` with `zero_a = ((0,0),(0,1))`).
- **Failure:** `((0,0),(0,1))` is positive semidefinite. The core returns `False` and the oracle returns `True`. That is a core/oracle disagreement, which `PREREGISTRATION.json` lists under `kill_if`. The corpus never hits it: all three Hessians in the verdict have a > 0 and are indefinite, and no corpus Hessian is PSD. `verify_schur_psd_cert(zero_a, True)` therefore rejects a correct certificate. The Lean side (`schur2_psd` needs `0 < a`) only proves a sufficient condition, so the name "psd" overstates what is checked.
- **Fix:** Use the full 2×2 test: symmetric, a ≥ 0, c ≥ 0 and ac − b² ≥ 0. Alternatively, rename the function to `schur_psd2_sufficient` and return a three-way result (`PSD` / `NOT_PSD` / `UNDECIDED`) when a = 0. Change the test to expect `True`. Add corpus cases that are PSD with a = 0, a < 0, and a PSD Hessian, each checked against the oracle.

### R1-H2: The Lean theorem statements are not pinned; most comparator theorems could be weakened without any check noticing
- **Where:** `lean/comparator.json:2-63`, `lean/S241/Challenge.lean` (whole file), `verify_s241_eshkol_taylor_ad.py:325-334`.
- **Failure:** `Challenge.lean` contains only definitions and no theorem statements, so the comparator has nothing to compare the 58 `theorem_names` against. The verdict hashes only the 4 Python files. No `lean/**/*.lean` file is hashed, including `Challenge.lean` (the report lists a hash for `VerifyAxioms.lean`, but the verifier never checks it).
- **Exploit:** Rewrite, for example, `recip_unique`, `schur2_obstruction`, `hessian_schur_obstruction_bridge`, `useOk_false_of_not_mem` or `cauchy_coeff_two` so the statement is just `True`. The build and axiom output stay clean, the theorem names are unchanged, and `--check` still passes byte-for-byte. Only the theorems used by the 5 bridges, and `smul_assoc`/`smul_comm` (used by `div_cleared_identity`), are tied down indirectly.
- **Fix:** Put every exported statement into `Challenge.lean` as a `theorem … := sorry` stub, or as a `def …Spec : Prop`. Prove `Solution.X : Challenge.XSpec` for every name in the comparator list. Add SHA-256 hashes of every `lean/**/*.lean`, `lakefile.toml`, `lean-toolchain` and `comparator.json` to the verdict.

---

## Medium

### R1-M1: The R5 "float" probes don't use floats, and one hides dead code
- **Where:** `verify_s241_eshkol_taylor_ad.py:212`, `:237`, `:253-256`.
- **Failure:** `float_coeff` calls `make_ser(Fraction(1, 10) if False else _float_probe(), …)`. `_float_probe()` returns the string `"0.1"`, and the `if False` branch can never run. `bareiss_float` uses the same string. So the verdict's R5 list includes two float controls that never pass a float. The unit tests do test `0.1` and `1.0`, but the recorded verdict does not.
- **Why the string was used:** the AST auditor is applied only to the core and the oracle, so a float literal is allowed in the verifier.
- **Fix:** Build a real float without a literal (for example `int.__truediv__(1, 10)`), or move the probe into a module the AST audit doesn't cover. Remove the `if False` expression. Keep the string probe too, under a correct name such as `str_coeff`.

### R1-M2: The epoch guard only promises "not currently live", not "never used", so popped epoch numbers can be reused
- **Where:** `s241_taylor_ad_core.py:306-310`, `:335-343`; `lean/S241/EpochRegion.lean:48-52`; `Challenge.lean:29-30`.
- **Failure:** `epoch_fresh(live, bound)` returns `bound + 1`, and `bound` is supplied by the caller and checked only against the live set. Suppose region 5 is popped while a tower tagged epoch 5 is kept, and later `epoch_fresh((1, 2, 4), 4)` returns 5 again. The old tower and the new one then combine through `epoch_combine_mul`, which compares only the epoch numbers and never checks liveness. That is exactly the perturbation confusion the guard is meant to stop. The Lean `fresh_epoch_not_live` has the same weakness.
- **Fix:** Keep a monotonic counter of the highest epoch ever issued (or pass the history in), and prove `fresh ∉ everIssued`. Make `epoch_combine_mul` take `live` and require both epochs to be live.

### R1-M3: The link from the Taylor ring to the Hessian is only by definition
- **Where:** `lean/S241/GuwHessian.lean:17-29`.
- **Failure:** `quadSer` is written directly as `(0, 0, quadDirC2 …)`, and `second_deriv_extraction` is `rfl`. No theorem shows that evaluating `a·x² + 2b·xy + c·y²` with `smul`/`sadd` on the seeded series `(x0, u, 0)`, `(y0, v, 0)` gives `quadDirC2 a b c u v` as the ε² coefficient. So the claim of "Taylor-recovered Hessians" in the module comment and the report is not formalized. The Hessian theorems are polynomial identities in Int that don't involve AD.
- **Fix:** Prove `(smul … (seedDir x0 u) …).2.2 = quadDirC2 a b c u v + (terms from x0, y0)` for the quadratic built from the ring operations, then derive the polarization result from it.

### R1-M4: The AST exactness audit has gaps
- **Where:** `verify_s241_eshkol_taylor_ad.py:52-82`.
- **Failure:** Several things are not banned:
  - The builtin `pow`: `pow(x, Fraction(1, 2))` returns a float with no `**` and no float literal.
  - `ast.FloorDiv`: `Fraction // Fraction` truncates to an int.
  - `round`, `divmod`, `getattr` (`getattr(q, "__float__")` gets past the dunder-attribute check), `int()`, `math` through `importlib` (`sys` is allowed, so `sys.modules` is reachable).
  
  Separately, `verify_*.py` and `test_*.py` are never audited. The `AugAssign` branch (lines 63-66) does nothing extra, because `ast.walk` already visits the operator node.
- **Fix:** Add `pow`, `round`, `divmod`, `getattr`, `setattr`, `globals`, `vars` and `type` to `BANNED_NAMES`. Ban `ast.FloorDiv` and `ast.Mod` on Fraction code paths (or whitelist `//` only inside `bareiss_det_int`). Ban `ast.Subscript` on `sys.modules`. Remove the redundant branch.

### R1-M5: The Lean audit trusts its environment, and its output checks are weak
- **Where:** `verify_s241_eshkol_taylor_ad.py:135-190`.
- **Failures:**
  - **Toolchain and binary:** `lake` is taken from `PATH`, and nothing checks that `lean --version` reports v4.36.0. A shim or a different toolchain is accepted.
  - **Stale build output:** `shutil.copytree(lean_src, dst)` also copies any `lean/.lake/`. Planted `.olean` files make `lake build` do nothing.
  - **Output names:** line 182-184 checks only that each short name appears somewhere in the output. `recip_unique` is satisfied by the line for `recip_unique_c0`.
  - **Line count:** `checked` is never compared with `len(names) + 5`. It is only stored and compared with itself.
  - **Allowlist file:** `comparator.json`'s `permitted_axioms` is never checked.
  - **To confirm on a live run:** `globs = ["S241.*"]` (`lakefile.toml:7`) may not build the root `S241` module that `VerifyAxioms.lean` imports. If it doesn't, this fails closed, but it should be checked.
- **Fix:**
  - Pin the toolchain: run `lake env lean --version` and match it exactly.
  - Clean the build directory: `copytree(..., ignore=ignore_patterns(".lake", "build"))`.
  - Parse the axiom lines with the regex ``^'([\w.]+)' (depends on axioms: \[(.*)\]|does not depend on any axioms)$`` and require an exact set match against the theorem names plus the bridges. Assert `checked == len(names) + 5`.
  - Check `comp["permitted_axioms"] == ["propext", "Quot.sound"]`.
  - Use `globs = ["S241", "S241.*"]` or `S241.+`.

---

## Low

### R1-L1: Some theorem names overstate what is proved, and the 58 count is padded
- `GuwHessian.lean:47` `hessian_symmetry` swaps variables (`quadDirC2 c b a v u = …`); it does not prove H₁₂ = H₂₁.
- `SchurInertia.lean:77` `bareiss_det3_minor` only evaluates `det3` at `(0, 0, 1)`; no Bareiss algorithm is formalized.
- "Inertia" is never computed, in Lean or Python. There is only a PSD/PD yes/no.
- These are definition unfoldings (`rfl` or trivial) that add to the 58: `smul_c1_leibniz`, `smul_c2_cauchy`, `spow_zero`, `spow_succ`, `lift_epoch_eq`, `lift_deriv_zero`, `lift_preserves_c0`, `pop_restores_parent`, `second_deriv_extraction`, `epoch_mono_separation`.
- **Fix:** Rename `hessian_symmetry` → `quadDirC2_swap` and `bareiss_det3_minor` → `det3_leading_minor_eval`. Either drop the word "inertia" or compute (n₊, n₋, n₀). Report substantive theorems separately from definition unfoldings.

### R1-L2: Some Challenge specs are dead or circular
- `Challenge.lean:8` `ser3Tuple` is never used.
- `recipClearedSpec` (`:24-27`) has `w0 ≠ 0` as a conclusion, and the bridge takes that same fact as a hypothesis. The other two parts are ring identities that hold even without it.
- `hessianSchurSpec` (`:32-34`) repeats its hypotheses `0 < a ∧ 0 ≤ ac − b²` in its conclusion.
- `polarizationSpec` and `epochSeparatedSpec` are plain arithmetic facts (4b = 4b; b+1 > b).
- **Fix:** Delete `ser3Tuple`. Write the specs as implications (`w0 ≠ 0 → …`, `0 < a → … → ∀ x y, …`). Add the obstruction direction as a spec.

### R1-L3: Edge cases in the core
- `bareiss_det_int` (`core:269-278`) raises `bmat_singular_column` instead of returning 0 for singular inputs such as `((0,0),(0,1))`, or a 3×3 whose second pivot column is zero after elimination.
- `dir_second_deriv_dag` (`:167`) is public but has no `x_name != y_name` guard. With equal names, the dictionary silently drops one seed.
- **Fix:** Return `0` when no pivot exists in the column. Move the same-variable guard into `dir_second_deriv_dag`.

### R1-L4: The R5 must-fail checks are too loose
- **Where:** `verify:193-198`.
- **Failure:** `_must_fail` accepts any `ValueError` or `TypeError`, with any message. An accidental `TypeError` from a bug counts as a correct rejection, and a rejection for the wrong reason still passes.
- **Fix:** Have each probe give the expected message, and require `str(e) == expected`. Remove `TypeError` from the caught exceptions.

### R1-L5: Report claims that are wrong or can't be reproduced
- **Where:** `STAGE1_REPORT.md`.
- "58 theorems … each with a positive NonVacuity witness" (line 11): there are only 5 non-vacuity theorems, one per module.
- The oracle is described as using a "trace-free 2x2 PSD criterion" (line 23). It actually checks the diagonal entries and the determinant.
- `aletheia mutate 83/83` and `audit-check PASS` cannot be reproduced from the snapshot.
- `oracle_series_quotient` uses the same triangular recurrence as the core, and its `_div` is identical to `q_div`, so the quotient check is only weakly independent.
- `oracle_univariate_derivs` takes ascending coefficients but its parameter is named `coeffs_desc`.
- **Fix:** Correct the wording, include the mutation and audit logs, rename `coeffs_desc`, and add an oracle quotient built a different way (for example, by checking that `s * w` truncated equals `u`).

### R1-L6: Hardcoded values and host paths
- `verify:319` hardcodes `"psd": True`. It is guarded by line 303, but it is still not computed.
- `verify:324` has a `{"skipped": True}` branch that `main` can never reach. Remove it, or make `--check` reject it.
- `PREREGISTRATION.json:4` and `STAGE1_REPORT.md:7` contain `$HOME/Projects/expedition/...` paths. These reveal the directory layout. They are not secrets.
- **Fix:** Compute `psd` from `schur_psd2(psd_m) and oracle_psd2(psd_m)`, delete the skip branch, and use repo-relative paths.

---

### Recommended fix order
1. **R1-H2:** pin the statements and hash all Lean files.
2. **R1-H1:** fix the PSD test and the incorrect unit test, then add PSD and a ≤ 0 corpus cases.
3. **R1-M2:** move the epoch guard to "never issued".
4. **R1-M5 and R1-M4:** harden the verifier.
5. **R1-M1:** replace the fake float probes.

After that, re-run `--run`/`--check` and the mutation pass, then send it for an R2 audit.
