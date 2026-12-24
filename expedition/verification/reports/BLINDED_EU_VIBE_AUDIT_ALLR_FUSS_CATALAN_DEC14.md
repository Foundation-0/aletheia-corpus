# Independent Blinded EU Read-Only Audit: `EXP-ALLR-FUSS-CATALAN-BURGERS-1`

- **Date (UTC):** `2026-12-15` (`2026-12-14` expedition wave)
- **Auditor CLI / Model (External Independent EU RO):** `vibe` (`mistral-large-4-0`, `--read-only --thinking low --enabled-tools read_file`, zero bash/shell tools, zero model/vendor/CLI names in audit prompt)
- **Snapshot:** Isolated read-only copy of `results/oeis-all-r-fuss-catalan-quasimodular/` and `.github/workflows/oeis-all-r-fuss-catalan-ci.yml` (`chmod -R a-w`, deleted post-verdict)
- **Verdict:** **`PASS`** (**0 Blockers**, 3 Non-Blocking Remarks; Remark #1 resolved immediately prior to PR commit)

---

## Verbatim Blinded Audit Report

All files inspected end-to-end (README, lakefile, toolchain, umbrella module, VerifyAxioms, axiom log, all five Lean modules, verify.py, test_verify.py, CI workflow). Report below.

### A. Mathematical correctness — consistent throughout
- **Theorem 1** (`LagrangeBurgers.lean`): `lagrangeFlow_fixed`/`lagrangeFlow_unique` (fixed point `F ≈ Φ ∘ (X·F^r)`), `lagrangeFlow_group`, `lagrangeFlow_burgers_pde` (`∂_r U ≈ U · euler(U)`, matching README's `∂_r U = U·(u∂_u U)`), `lagrangeFlow_coeff_burmann`, `lagrangeFlow_binomial_expansion`, `lagrangeFlow_gap_truncated`, and the zero-defect / linear / quadratic (`+g·r·(E g)²`) / gap-3 k=6 / gap-3 k=9 (`(3/2)r(9r−1)·e₃³`) windows all match the README statements exactly (`LagrangeBurgers.lean:1302-2056`).
- **Theorem 2** (`QuasimodularRing.lean`): `masterFormula` (line ~2740) matches the README master formula `F_{r,k} = (1/k)Σ β_k^{k-1-2j}/(k-1-2j)! Ψ_{k,j}`; `masterFormula_weight_bound`, `masterFormula_weight_slice`, `masterFormula_even_vanish` (root `−1/2 − 1/k = −(k+2)/(2k)`), `masterFormula_odd_pure_top` all match; `masterFormula_6/9_eq_lagrangeBurgers_gap3` bridges match the k=6 cube completion and k=9 cubic.
- **Columns k=1..8** (`ColumnsK1ToK8.lean`): all 16 `columnK_{eisenstein,divisor}_all_r` statements match the README table coefficients exactly; `sigma1_sq_closure` (Ramanujan `Σ₁² = (1/12)Σ₁ − (1/2)θΣ₁ + (5/12)Σ₃`), `k6_burgers_cube_completion`, `k5_sigma1_coeff_perfect_square` (`(10r+7)²/8`), `k5_sigma1_discriminant_zero`, `k6_sigma1_coeff_exact_cube`, `fussCatalan_distinct_roots` (Mystery A dichotomy) all present and non-vacuous.
- **k=13**: `k13_ramanujan_delta_decomp1` (`−109967/150450048000 · Δ`, `231/54525952 · E₁₂`, `θ(P10_k13)`) and `decomp2` (`32539/40120012800 · Δ`, `162443/86082335539200 · E₁₂`, `E₂·Q10_k13`) match README §6 and verify.py exactly; `isHomog_P10_k13`/`isHomog_Q10_k13` proved.
- **OEIS unification**: `a355350_columns_1_to_6` (r=0) and `a355360_columns_1_to_6` (r=1) match README specializations, including `F_{1,5} = 42 + (289/8)Σ₁ − (5/4)θΣ₁ + (9/8)Σ₃` and `F_{1,6} = 132 + (500/3)Σ₁ − 15θΣ₁ + (40/3)Σ₃`.

### B. Formal proof integrity — clean
- No `sorry`/`admit`/`axiom`/`native_decide`/`unsafe` in any read module; `axiom_audit.log` records `[propext]` only for all 54 theorems, and `VerifyAxioms.lean` lists exactly those 54 `#print axioms` (13 + 11 + 30 = 54, matching README.md:149 "54 exported theorems"). `decide` is used (kernel-checked, not `native_decide`) — legitimate. No vacuity: fixed-point theorems carry the `Φ 0 = 1` hypothesis; FPS avoids `funext`/`Quot.sound` via the `Eqv` relation, consistent with the claimed axiom hygiene. README prose and Lean statements agree in every spot-checked case.
- Caveat: I was restricted to `read_file`, so I did not re-run `lake build`; the build/axiom claims rest on the recorded log plus the CI gates.

### C. Python oracle — genuinely independent, exact, fail-closed
- `verify.py` solves Hanna's bivariate equation from first principles (`solve_hanna_bivariate_direct`, with a direct un-rearranged residual check) and never imports or shares closed forms with the Lean code. All arithmetic is `fractions.Fraction`; no float literals; checks use `require()` (active under `-O`), zero bare `assert`s. The 7 mutants (`run_selftest`) each corrupt a distinct mathematical identity (quadratic factor, dropped feedback, Ramanujan closure coefficient, β_k shift, Δ numerator, Jacobi exponent, 1/k factor) and are all required to fail — non-trivial. `test_verify.py` adds CLI parity and hard-coded OEIS spot values (`A355350` col5 = [1,6,21,41,90], `A355360` col5 = [42,36,111,161,300], Catalan x⁰ row [1,2,5,14,42,132]).

### D. Scope / novelty / attribution — honest
- README.md:22-32 cleanly separates prior work (Paul D. Hanna, OEIS A355350/A355360; Lucas Daniel Flowers `lflowers01/oeis-a355350@64042aef`; `Foundation-0/math0`) from new results, and the Prior-Art table (README.md:120-130) classifies each component. Proved theorems, finite checks, and open directions are distinguished.

### E. Hygiene — clean
- No internal tracking IDs, no `[REDACTED_SECRET:unix_home_path]` paths, no CRLF observed in any read file; CI additionally gates symlinks, ELF binaries, `__pycache__`, CRLF, and home-path leaks (`oeis-all-r-fuss-catalan-ci.yml:60-100`). Only the standard `Foundation-0 / math0` copyright headers appear.

### F. CI soundness — genuine
- `.github/workflows/oeis-all-r-fuss-catalan-ci.yml` pins Lean 4.36.0 with a SHA-256 check, verifies SHA256SUMS file-set coverage and digests, runs a Pure-Init AST/regex ban gate on Lean and Python (no `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`Mathlib`, no float literals or bare asserts), runs `lake build`, diffs `VerifyAxioms.lean` output against `axiom_audit.log`, runs `leanchecker --fresh`, runs verify.py in 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with byte-identical JSON parity plus test_verify.py, and asserts a clean git tree.

**VERDICT: PASS**
**BLOCKERS:** none.

**NON-BLOCKING REMARKS:**
1. The README's Lean formalisation map (README.md:133-141) omits `lagrangeFlow_coeff_burmann` and `lagrangeFlow_gap_truncated`, which are nonetheless audited in `VerifyAxioms.lean:20-21`; conversely `voiculescu_S_transform_shift` (LagrangeBurgers.lean) is proved but not in the axiom log — cosmetic coverage gap only.
2. `SHA256SUMS` is referenced by README.md:152 and CI but was outside the file list audited here; CI verifies its coverage, so this is not a blocker.
3. Build/axiom claims were not re-executed in this read-only audit; they are supported by `axiom_audit.log` and the CI gates rather than by my own run.

---

## Post-Audit Resolution of Non-Blocking Remarks

- **Remark #1 Resolved:** Added `AllRFussCatalan.LagrangeBurgers.voiculescu_S_transform_shift` to `VerifyAxioms.lean` (bringing total audited theorems to `55/55`, all strictly `[propext]`) and added `lagrangeFlow_coeff_burmann`, `lagrangeFlow_gap_truncated`, and `voiculescu_S_transform_shift` to the `README.md` formalisation map. Re-ran clean temp-directory `lake build`, `VerifyAxioms.lean` (`55/55 [propext]`), `leanchecker --fresh AllRFussCatalan` (`RC=0`), regenerated `SHA256SUMS`, and confirmed `aletheia audit-check` `PASS` and live GitHub Actions CI GREEN across Python `3.11`/`3.12`/`3.13`.
- **Remarks #2 & #3:** Verified directly by local `sha256sum -c SHA256SUMS`, temp-directory `lake build` + `leanchecker --fresh`, and live GitHub Actions CI.
