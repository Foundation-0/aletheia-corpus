All 14 files (14 = 5 root + 5 `lean/` + 4 `lean/NimbusSheaf/`) are now fully read, and the directory listings confirm the exact file set (which also reconciles the hygiene count: 14 files − 2 generated artifacts = 12 scanned, matching `STAGE1_VERDICT.json`). Audit complete.

# R1 Adversarial Audit Report — NimbusSheaf (Pure-Init Lean 4.36.0)

## 1. Verdict

**PASS** — `P0: 0 | P1: 1 | P2: 4`

No mathematical unsoundness, no axiom violation, no vacuous core theorem, no verifier/security bypass, and no scope overclaim was found. All numeric witnesses in the Lean sources independently recompute to the exact values recorded in `STAGE1_VERDICT.json` / `STAGE1_REPORT.md`. One P1 verifier-coverage gap (Unicode-named declarations invisible to the static decl regex) is mitigated by the full-environment `Lean.collectAxioms` audit.

## 2. Enumerated Findings

### P0 — none.

### P1

- **[P1-1] `VerifyAxioms.lean` 1-to-1 `#print axioms` coverage gap for Unicode-named public theorems.**
  - Location: `verify_nimbus_sheaf.py:889` (`DECL_HEAD_RE` name charset `[A-Za-z0-9_']*`), `lean/NimbusSheaf/RatQ.lean:447-460` (`theorem indOn₂`, `theorem indOn₃`, both public, no `private`), `lean/VerifyAxioms.lean:57-61` (only `NimbusSheaf.RatQ.indOn` is listed; no `#print axioms NimbusSheaf.RatQ.indOn₂/indOn₃`).
  - Root cause: the static auditor's declaration regex is ASCII-only, so `indOn₂`/`indOn₃` are neither counted in the "268/432 public declarations" totals nor required in `VerifyAxioms.lean`; the headline "1-to-1 `#print axioms` for all 432 public declarations" is literally true only for the regex-visible set (the true public count is 434).
  - Impact: limited. Both are `@Quot.ind` wrappers depending at most on `Quot.sound`, and the full-environment `Lean.collectAxioms` audit (`verify_nimbus_sheaf.py`, `run_live_lean_verification` step 3; 742 constants, 0 forbidden, all public decls required present) independently covers them, so no forbidden axiom can hide there.
  - Fix: widen `DECL_HEAD_RE` to Unicode identifiers (`[^\\W\\d]`-style or `\\w` with `re.UNICODE` minus leading digit), add the two `#print axioms` lines, and bump expected counts to 434/300 (or mark the two theorems `private`).

### P2

- **[P2-1] `_open_dir_chain` double-close can mask the original error.** `verify_nimbus_sheaf.py:396-418`. In the `except Exception` path, `os.close(dfd)` runs even if the fd was already closed inside the loop (e.g., if `os.close` or a `require` after reassignment raises), turning a clean `VerifierError` into a bare `OSError`. Fix: track `owned` flag or guard with `try/except OSError`.
- **[P2-2] Exit-code/docstring mismatch for `--static-lean --test`.** `verify_nimbus_sheaf.py:2638-2642` (`main` return expression) vs module docstring line 27 ("--static-lean exits 1"). A bare `--static-lean --test` run (no `--check`/`--generate`) returns exit 0 while printing `overall_pass=false`. Fix: make any static-only invocation exit 1.
- **[P2-3] `getattr` with non-constant attribute escapes the AST ban.** `verify_nimbus_sheaf.py:1790-1800`: the `AST_FOLDED_GETATTR` check only fires when `_const_str_fold` can fold the second argument; `getattr(x, dynamic_name)` passes. `getattr` itself is not in `BANNED_CALL_NAMES`. Low risk here (no such call exists in the file), but add `"getattr"` to the banned-builtin set for defense in depth.
- **[P2-4] `power_tower_on_line_stable` is near-tautological.** `lean/NimbusSheaf/StepanovWeilToy.lean:681-684`: `0 ≤ C - 0 * q^k` reduces to its hypothesis `0 ≤ C`. It is honest (non-vacuous hypothesis, correct converse-mode statement) and harmless, but the prose could note it is the trivial `eps = 0` boundary case.

## 3. Verification Matrix

| Batch | Files | Lines | Status |
|---|---|---|---|
| 1 | README.md, STAGE1_REPORT.md, STAGE1_VERDICT.json, LICENSE, lean-toolchain, lakefile.toml, lake-manifest.json, NimbusSheaf.lean, VerifyAxioms.lean | 92+52+175+202+1+9+6+25+452 | Complete |
| 2 | RatQ.lean (4 chunks), StepanovWeilToy.lean (2 chunks) | 1965+755 | Complete |
| 3 | NimbusVietaCollapse.lean (3 chunks), CellularSheafNormality.lean (2 chunks) | 1124+898 | Complete |
| 4 | verify_nimbus_sheaf.py (6 chunks) | 2653 | Complete |

Per-module soundness:

- **Packaging / axiom boundary (A):** `lean-toolchain` = `leanprover/lean4:v4.36.0`; `lake-manifest.json` has `"packages": []`; `lakefile.toml` has exactly one `lean_lib` with no `require`/`leanOptions`. `VerifyAxioms.lean` contains 432 `#print axioms` lines in four labeled sections (268/63/60/41 = 432) with no stray statements. Permitted-axiom set is exactly `{propext, Quot.sound}`; no `Classical.choice`, `sorryAx`, `ofReduceBool/Nat`, `trustCompiler`, or custom `axiom` appears anywhere in the sources. `PreRat.eqv` is a genuine equivalence relation (refl/symm/trans proved); quotient operations are all `Quot.lift`/`lift₂` guarded by `*_resp` lemmas; `inv 0 = 0` is defined but never exploited — every inverse/division theorem carries a `≠ 0` hypothesis (e.g. `mul_inv_cancel`, `normalizedFaceBezier_peak_one` uses `ofNat_ne_zero` under `0 < r`). Bernoulli and Archimedean (`exists_nat_gt`) are constructive. Sound, modulo P1-1.
- **NimbusVietaCollapse (B.1):** `chooseMasks_length`/`mem_chooseMasks_iff`/`chooseMasks_nodup` proved by induction with an injectivity lemma; `vieta_collapse_general` is a real identity (sum over all C(n,r) faces = r^r·e_r(w)·P), with r=1,2,3 specializations (1, 4, 27 coefficients); generating identity and Newton e1/e2/e3 all genuine. Vertex interpolation requires r≥2 (non-vacuous), and `curved_simplex_not_affine` has a satisfiable hypothesis (`g2 * P2 c ≠ 0`). Witness numbers recompute exactly: midpoint 4·(1/4)+27·0 = 1, centroid 4·(1/3)+27·(1/27) = 7/3, e2=1/3, e3=1/27 — matching the verdict JSON.
- **CellularSheafNormality (B.2):** Δ=BᵀB symmetry, `⟨x,Δx⟩=‖Bx‖²`, PSD, zero commutator/Henrici/skew all follow from proven matrix lemmas; `nonnormal_not_sheafLaplacian` is a clean contrapositive. Jordan shear: defect = 2α⁴ (=32 for α=2) and transient norms for the 3-chain recompute to 1 < 4 < 16 then 0, matching `['1','4','16','0']` and `32`. Cayley SO(2) verified algebraically; C₃ non-flat holonomy = so2Mat(−117/125, 44/125) (correct triple-angle of 3-4-5 rotation), defect 968/125; C₄ Möbius = −I with defect 8 — both match the verdict exactly. No degenerate witnesses; flat witnesses exhibit explicit nonzero harmonic sections, non-flat ones prove none exist via `so2_no_nonzero_fixed_point`.
- **StepanovWeilToy (B.3, scope):** Header, README, report, and verdict all carry the identical strict finite-dimensional-over-RatQ scope disclosure; zero claims of analytic RH/adelic forms/infinite determinants anywhere. `quadPoly_nonneg_iff_det2_nonneg` is the genuine 2×2 discriminant equivalence (both directions proved, including the d=0 edge); Kronecker tower det₂ values recompute to 4, 48, 448 = (ad)^k − (b²)^k; sig(1,2): a=d=3, b=4, det=−7, violator −7/3; sig(2,2): det=−13, lead-3 minor=−1, violator −13; crossing k\*=49 for C=1, ε=1/100, q=11/10 — all match `STAGE1_VERDICT.json`.
- **Verifier integrity (C):** `_open_dir_chain` (O_DIRECTORY|O_NOFOLLOW walk, try/finally), `safe_read_bytes` (pre/post `fstat` dev/ino/size parity + TOCTOU cap), `safe_write_lf_utf8` (O_CREAT|O_EXCL|O_NOFOLLOW, fsync fd + dirfd, atomic `os.replace`), `safe_path_exists_reg`, strict JSON (float/NaN/Infinity rejection incl. `-0.0`, `1e999`, `1e-999`, dup-key hook, 1000-digit int bound, type-strict `strict_json_eq` with bool≠int, lone-`\r` rejection), nested-comment/raw-string/interpolated-string Lean lexer with `interp_stack`, 39 banned Lean tokens, instance whitelist, 1-to-1 VerifyAxioms bijection check, 18 kernel-pinned milestone type signatures (spot-checked against source — all match), zero-float self-AST audit (ast.Div/Pow/float/assert/banned imports & attrs, nested `AST_DUP_DEF`), and 4 scientific + 26 negative/tamper R5 controls (T01–T26) all fail-closed. Hygiene counts (12 files, 0 CRLF/ELF/symlink/stray dirs) reconcile exactly with the 14-file snapshot listing.

**Bottom line:** the library is mathematically sound within its declared finite rational scope, axiom-clean up to the two-identifier coverage gap (P1-1), and the verifier is fail-closed with only minor hardening nits (P2-1…P2-4).
