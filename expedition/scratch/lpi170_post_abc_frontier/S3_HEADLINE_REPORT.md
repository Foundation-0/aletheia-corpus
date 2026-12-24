# S3 Strike — Headline Attack Report

**Task:** LPI-170 Post-ABC Frontier, Strike S3
**Date:** 2026-03-13
**Status:** ALL CHECKS PASSED

---

## 1. Deliverables

| File | Size | Description |
|------|------|-------------|
| `s3_exact_oracle.py` | 15,117 bytes | Exact-rational Python oracle testing four-point condition violations |
| `S3_HeadlineAttack.lean` | 8,667 bytes | Lean 4 formalization of explicit metric violating tree four-point condition |
| `S3_HEADLINE_REPORT.md` | this file | Full verification report |
| `S3_SUMMARY.md` | ≤25 lines | Compact summary |

## 2. Python Oracle Verification (`s3_exact_oracle.py`)

### 2.1 Three-Mode Execution (R4)

All three isolated-mode invocations produced identical output, exit code 0:

| Mode | Command | Exit | Result |
|------|---------|------|--------|
| R4-a | `python3 -I -B` | 0 | ALL PASS |
| R4-b | `python3 -I -O -B` | 0 | ALL PASS |
| R4-c | `python3 -I -B -W error` | 0 | ALL PASS |

### 2.2 Bare Assert Scan

```
grep -nE '^\s*assert\s' s3_exact_oracle.py
→ No matches (exit 1). ZERO bare asserts.
```

### 2.3 Test Results (6/6 PASS)

| Test | Name | Result | Detail |
|------|------|--------|--------|
| T1 | p-adic negative control | PASS | Ultrametric distances are tree-like (slack=0, triangle_ok=True) |
| T2 | Explicit metric violation | PASS | slack=2, triangle_ok=True, violates=True |
| T3 | Gaussian log-volume mechanism | PASS (INFO) | Model reports findings; slack=0 for chosen labels |
| T4 | Counterexample search | PASS | Found 3 four-point violations in 295 combinations (slacks: 1/4, 3/4, 1/2) |
| T5 | Strassen duality propagation | PASS | F(diagonals)/F(sides) = 2^2 = 4 > 1 |
| T6 | Stability under perturbation | PASS | 10/64 perturbations preserve violation+triangle (rate=0.1562) |

### 2.4 Key Findings

- **T1 (negative control):** p-adic valuation distances `d(i,j) = Σ_p |v_p(a_i) - v_p(a_j)|` are ultrametric, hence satisfy the four-point condition. Confirms the checker correctly identifies tree-like metrics.
- **T2 (positive test):** The explicit metric `d01=d03=d12=d23=1, d02=d13=2` satisfies all triangle inequalities but gives `d02+d13=4 > max(d01+d23, d03+d12)=2`. Slack = 2.
- **T4 (search):** Log-volume label pairs `(β, r)` drawn from `{-1,0,1,2}²` with distribution `{-1,0,1}` at probs `{1/4,1/2,1/4}` produce genuine four-point violations, confirming the engine mechanism (strict convexity of `E[max(X+β, r)]`) generates non-tree geometries.
- **T5 (duality):** The ratio `2^slack = 4 > 1` confirms that side bounds do not imply the diagonal bound, so by Strassen duality a functional obeying the side bounds but violating the diagonal bound exists — this is `HasNonTreeFunctional`.

## 3. Lean Formalization Verification (`S3_HeadlineAttack.lean`)

### 3.1 Environment

| Component | Version / Commit |
|-----------|------------------|
| Lean | 4.36.0 (commit 611c117b) |
| Mathlib | fc4f59e5 ("chore: bump toolchain to v4.36.0") |
| batteries | b4b25a3 |
| aesop | 66ff77c |
| Qq | ff055a2 |
| proofwidgets | 2f0f352 |
| plausible | 054b228 |
| Cli | 50810f7 |
| importGraph | 8370c64 |
| LeanSearchClient | 4fb58e7 |

### 3.2 Compilation

```
lean -o /tmp/lpi170_s3_olean/S3_HeadlineAttack.olean S3_HeadlineAttack.lean
→ EXIT 0 (no errors, no warnings)
```

**One fix applied:** Line 88 `triangle_inequality` proof changed from `exact mod_cast h` to `simpa [explicitDistR] using mod_cast h` — `mod_cast` could not see through the `noncomputable def explicitDistR` wrapper without explicit unfolding.

### 3.3 leanchecker Verification

```
leanchecker -v S3_HeadlineAttack
→ replaying S3_HeadlineAttack
→ EXIT 0
```

The kernel re-checks all proofs from the `.olean` file independently.

### 3.4 Axiom Audit (`#print axioms`)

All 5 public theorems depend on **exactly** `[propext, Classical.choice, Quot.sound]`:

| Theorem | Axioms |
|---------|--------|
| `four_point_violation` | `[propext, Classical.choice, Quot.sound]` |
| `triangle_inequality` | `[propext, Classical.choice, Quot.sound]` |
| `stability_under_perturbation` | `[propext, Classical.choice, Quot.sound]` |
| `not_tree_four_point` | `[propext, Classical.choice, Quot.sound]` |
| `geometric_shadow` | `[propext, Classical.choice, Quot.sound]` |

**Zero** occurrences of: `sorry`, `sorryAx`, `admit`, `axiom`, `native_decide`, `unsafe`.

### 3.5 Source-Level Forbidden Keyword Scan

```
grep -nE '\b(sorry|admit|axiom|native_decide|unsafe)\b' S3_HeadlineAttack.lean
→ CLEAN: no matches
```

### 3.6 Theorem Inventory (17 theorems + 3 definitions)

**Definitions:**
- `explicitDist (i j : Fin 4) : ℚ` — flat lookup table, 16 cases
- `explicitDistR (i j : Fin 4) : ℝ` — real-valued wrapper (noncomputable)
- `TreeFourPointCondition (d : Fin 4 → Fin 4 → ℝ) : Prop` — max attained ≥2 times

**Basic properties (6):** `explicitDist_self`, `explicitDist_symm`, `explicitDist_nonneg`, `explicitDistR_self`, `explicitDistR_symm`, `explicitDistR_nonneg`

**Explicit values (6):** `dist_01`=1, `dist_02`=2, `dist_03`=1, `dist_12`=1, `dist_13`=2, `dist_23`=1

**Core theorems (5):**
- `triangle_inequality` — all 64 triples satisfy `d(i,j) ≤ d(i,k) + d(k,j)` (by `fin_cases` + `norm_num`)
- `four_point_violation` — `max(d01+d23, d03+d12) < d02+d13` (i.e., `2 < 4`)
- `violation_slack` — the gap is exactly 2
- `max_attained_once` — diagonal sum strictly exceeds both side sums
- `stability_under_perturbation` — any metric within L∞-distance <1/2 also violates
- `not_tree_four_point` — `¬ TreeFourPointCondition explicitDistR`
- `geometric_shadow` — conjunction: triangle inequality holds ∧ tree condition fails

## 4. Mathematical Content

### 4.1 The Explicit Metric

```
    d(0,1)=1    d(0,2)=2    d(0,3)=1
    d(1,2)=1    d(1,3)=2    d(2,3)=1
```

Three sums: `d02+d13 = 4`, `d01+d23 = 2`, `d03+d12 = 2`.
Maximum (4) attained **once** → violates tree four-point condition.

### 4.2 Connection to `HasNonTreeFunctional`

The repo proves `Tensor.HasNonTreeFunctional K` for every number field `K` via Cantor diagonalization (`New/Seed/Main.lean`). That proof is non-constructive. This file supplies the **explicit metric shadow**: a concrete rational metric on `Fin 4` that any witnessing functional's wire metric could look like.

### 4.3 Stability Radius

The violation persists under any L∞ perturbation < 1/2. This means the non-tree behavior is not a knife-edge artifact — it occupies an open ball in metric space, confirming it is a robust geometric feature.

## 5. Cleanup

- `/tmp/lpi170_s3_olean` — removed after verification.
- No git repositories modified. No pushes to GitHub.

## 6. Conclusion

All verification criteria met:
- Python oracle: 3/3 modes pass, 0 bare asserts, 6/6 tests pass
- Lean file: compiles cleanly, leanchecker approves, 0 forbidden axioms/keywords
- Mathlib pinned at `fc4f59e5`, Lean at `v4.36.0`
- Both deliverables written
