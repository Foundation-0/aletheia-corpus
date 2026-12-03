I've completed the full static read of all 8 files (with the two large files read in ≤500-line slices) plus targeted greps. Here is my audit.

---

# R2 Confirmation & Regression Audit — `EXP-P387-H4-HAD16-LIFT`

## 1. Overall Verdict: **PASS**

**`P0: 0 | P1: 0 | P2: 2`**

All 7 Round-1 findings are cleanly closed. The 102-theorem Lean formalization is internally consistent, the Python logic is correct, and `results.json ↔ REPORT.md` reconcile exactly. Two non-blocking P2 hygiene/robustness findings remain (detailed in §3); neither affects any reported number, the kill-gate verdict, or R1 closure.

---

## 2. R1 Closure Matrix

| ID | Status | Evidence (`file:line`) |
| :--- | :---: | :--- |
| **P1-1** (25-seed CLI/JSON/REPORT path) | **CLOSED** | `DIAGNOSTIC_25_SEEDS` `verify_h4_had16_lift.py:52`; `_run_regime_suite` `:985`; `run_diagnostic_25seed` `:1187`; `--include-25seed`/`--no-25seed` `:1510–1524`; `results.json["diagnostic_25seed"]` `results.json:779–1011`; `REPORT.md` §3.5 `:157–163` + §4 Caveat 1 `:181`; `verify_report_parity` §3.5 checks `:1424–1447` and `REPORT_DIAG25_TOKEN` checks `:1482–1491`. `canonical_sha256` covers `diagnostic_25seed` (`:1554`); `--selftest` is cleanly excluded (`:1537`) and `--check-report`+`--selftest` is rejected (`:1574`). §3.5 figures match `results.json` exactly (`22.683/22.681/0.01292/0.01325/−2.484%/13/25`, `21.552/21.564/0.01754/0.01808/−2.984%/15/25`, `21.195/17.539/0.00810/0.02404/−66.303%/25/25`). |
| **P2-1** (NVFP4 = approx FP8 E4M3) | **CLOSED** | `REPORT.md:88` "E2M1 with `g=16` approximate FP8 E4M3 micro-block scales"; matches `quant_fp8_e4m3_scale` docstring `verify_h4_had16_lift.py:637–638` and `quant_nvfp4_g16` `:656`. |
| **P2-2** (helper rename) | **CLOSED** | `H4Had16Lift.lean:1238` `private theorem H16_rm14_div8_in_2D16` — proves `/ 8` and even-sum `% 2 = 0`, used by `H16_rm14_div4_BW16` `:1244`. |
| **P2-3** (§1.2 item 5 dependency wording) | **CLOSED** | `REPORT.md:51–52` correctly distinguishes `Had163_walsh_cross_coherence_half` (rows 9..15, `|·| ≤ 8`) from `H4_kron_Had163_walshMode9_capped` (via `Had163_walshMode9_16_capped` by `decide` on `k=9`), using "Independently verified". No false direct-deduction claim. |
| **P2-4** (gaussian_4bit key naming) | **CLOSED** | `results.json:199–200` `"has_outlier_mask": false`, `"mse_metric_scope": "full_tensor"`; arms store `mse_mean`/`worst_sq_err_mean` (not `outlier_mse_*`); `compute_metrics` `:696–706`; `REPORT.md:144` documents it. |
| **P2-5** (kill-gate pooling precision) | **CLOSED** | `evaluate_kill_gate` pools full-precision (8-dp) arm means `:1240–1262` before rounding to 6-dp/3-dp `:1295–1300`; `results.json:1058–1060` = `0.013882 / 0.015344 / −9.525%`, matching `REPORT.md:176` exactly. |
| **P2-6** (RSS qualification, commands, log refs) | **CLOSED** | `REPORT.md:5` + `:191–194` qualify RSS as host-dependent (`~50–57 MiB <= 100.0 MiB`), record `--check-report`/`--scripts` commands, and reference `../../scratch/FIX_P387_LIFT_R1_RECEIPT.md`. |

---

## 3. New / Regression Findings

**P0: None. P1: None.**

**P2-A — Dead duplicate `run_benchmark` definition (code-hygiene regression).**
- `verify_h4_had16_lift.py:903` defines `run_benchmark` (body `:904–952`) that runs parity/CVP/automorphism/R5 checks but **never calls `_run_regime_suite` and never `return`s**, and ignores its `seeds`/`n_rows` params.
- `verify_h4_had16_lift.py:1110` redefines the *same* name with the complete body (`:1110–1184`, including the regime suite + `return`).
- Impact: none at runtime — Python resolves `run_benchmark` to the second (live) definition at call time (`main()` `:1535`). It is 50 lines of shadowed dead code and a refactor-integrity hazard. Fix: delete `:903–952`.

**P2-B — `verify_report_parity` has silent-pass and coverage gaps.**
- **No uniqueness/completeness check** on the BF16 table (`:1356–1369`), the §3.5 diag table (`:1427–1447`), or the §4 kill-gate table (`:1452–1480`). Each only checks `len(rows)` and per-row membership. A duplicated row replacing a missing row (e.g., two `bf16_ortho_err_zero` rows and one operator dropped) would still pass. Contrast §3.1–3.4, which guard duplicates via `len(set(seen_arms)) == len(expected_arms)` (`:1422`).
- **Coverage gap:** prose-derived statistics are not auto-verified — §3.1/§3.2 gap-closure bullets (`99.504%`, `−16.753%`, `4/5`; `96.666%`, `−4.132%`, `2/5`), §3.4 bullet (`+3.679 dB`, `−65.370%`, `5/5`), §2 exact-Q bullets (`4096`, `64/64`, `32/32`, `256/256`, machine-epsilon values), and §1 theorem/axiom counts (`102/102`, `3/12/87`). I independently verified all of these match `results.json` by hand — the issue is purely that `--check-report` would not catch a future drift in them.
- Fix: add a `len(set(seen)) == len(expected)` assertion per table, and (optionally) extend the verifier to the derived bullet tokens.

---

## 4. 102-Theorem Lean + Python Parity Summary

**Lean 4.36.0 formalization — PASS (static):**
- `H4Had16Lift.lean` contains **102 public `theorem`s** (grep count = 102) and 49 `private theorem`/`private def` helpers.
- `VerifyAxioms.lean` contains **102 `#print axioms` lines** (`:3–104`) that match the 102 public theorems **1-to-1 in exact namespace/order**, zero omissions, zero duplicates (verified by full enumeration).
- **Zero forbidden tokens** in actual code — the only grep hit is the docstring `H4Had16Lift.lean:10` ("zero `Classical.choice` / `sorryAx`"). No `sorry/admit/axiom/opaque/native_decide/implemented_by/unsafe/Classical.choice/Lean.ofReduceBool/Lean.trustCompiler`.
- **Pure `Init`:** zero `import` lines in `H4Had16Lift.lean`; `VerifyAxioms.lean:1` only `import H4Had16Lift`. `lake-manifest.json:3` `"packages": []`; `lean-toolchain:1` = `leanprover/lean4:v4.36.0`.
- The private rename is clean: `H16_rm14_div8_in_2D16` (`:1238`) → `H16_rm14_div4_BW16` (`:1244`) → `H16_automorphism_BW16` (`:1432`).

**Python logic & parity — PASS (static):**
- **Zero bare `assert`** (grep = none); all checks use `require(...)` → `RuntimeError`, so `-O` cannot silently disable them.
- **`canonical_sha256` is cleanly separated from `runtime_telemetry`:** the canonical payload (`:1545–1556`, includes `exact_q_oracle`, `bf16_orthogonality_probe`, `benchmark`, `diagnostic_25seed`, `kill_gate`) is hashed at `:1557` *before* `wall_seconds`/`peak_rss_mib` are attached at `:1561–1565`. Wall/RSS never pollute the hash.
- **Invariants enforced:** `"torch" not in sys.modules` pre/post (`:1527`, `:1542`), RSS `<= 100.0 MiB` (`:1543`), deterministic per-seed `default_rng(seed)` (`:1011`), fixed RNGs for CVP/auto/BF16 (`:846`, `:1121`, `:537`). `--include-25seed`/`--no-25seed` conflict rejected (`:1524`).
- **Exact arithmetic reconciliation (hand-verified):**
  - 5-seed kill gate: `99.504%`, `96.666%`, pooled `98.085%`, `0.015344`, `0.013882`, `−9.525%` — all recomputed from 8-dp arm means and match `results.json:1054–1060` and `REPORT.md:172–176`.
  - §2 BF16 table (8 rows), §3.1–3.4 regime tables (11/11/11/4 arms), §3.5 (3 rows), §4 (7 rows) — every cell reconciles with the format strings in `verify_report_parity`.
  - `canonical_sha256 = 4fd7f6a3…1231f` appears exactly twice in `REPORT.md` (`:59`, `:192`), satisfying the `>= 2` parity requirement.

**Runtime gates (not re-executed — read-only scope):** `lake build` (7/7, 0 warn), `leanchecker --fresh` RC=0, and the `3/12/87` axiom split are asserted by `REPORT.md:23–31,190` and deferred to the external receipt at `../../scratch/FIX_P387_LIFT_R1_RECEIPT.md`; these are consistent with the proof techniques observed (pure `decide`/`omega`/`rfl`/`funext`, zero imports) but cannot be re-derived from static inspection alone.

**Bottom line:** R2 confirms full R1 closure with no correctness regressions. The only remaining items are two P2 hygiene/robustness issues (dead duplicate function; parity-verifier uniqueness/coverage gaps) that do not affect the snapshot's numbers or the **`PROMOTE`** kill-gate verdict.
