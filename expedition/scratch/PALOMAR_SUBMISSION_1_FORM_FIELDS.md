# Palomar Registry Submission #1 — Exact Copy-Paste Form Sheet

**Submission URL:** `https://submit.palomar-registry.org/`
**Live Public Repository:** `https://github.com/Foundation-0/all-r-fuss-catalan-quasimodular`
**Palomar Preflight CI (100% GREEN, 0 warnings, 0 errors):** `https://github.com/Foundation-0/all-r-fuss-catalan-quasimodular/actions/runs/49458055366`

---

## Exact Copy-Paste Values for Every Field on `https://submit.palomar-registry.org/`

| Form Field | Exact Copy-Paste Value |
|---|---|
| **Repository** | `Foundation-0/all-r-fuss-catalan-quasimodular` |
| **Commit** | `85ca9598acc1bba13a7851db9a6b5d3a6993f722` |
| **Comparator configuration** | `comparator.json` |
| **Project directory** | *(leave blank)* |
| **Formalization metadata** | `formalization.yaml` |
| **Existing Palomar ID** | *(leave blank)* |
| **Your relationship** | Select: **`I am a responsible author or maintainer of it`** |
| **How that approval was given** | *(leave blank)* |

### **Notes** *(optional private note for Palomar editors — copy-paste verbatim)*

```text
Pure Lean 4.36.0 (Init only, zero external dependencies) standalone formalisation of the all-r Fuss-Catalan quasimodular Master Formula, the general commutative Q-algebra Lagrange-Burgers spectral-gap threshold law, exact all-r Columns 1-8, k = 6 Burgers cube completion, and the sharp k = 13 Ramanujan Delta cusp-form onset in weight 12.

Full Palomar mechanical preflight (palomar-standard-v1, pipeline commit e54accd4d2753bddebc7a485cad6f6ca73ec6df5) passed with status "pass", 0 warnings, 0 errors, trust_level "high", Apache-2.0 detected, and all 12 theorems verified across Lean 4.36.0, con-ron (--verified), and nanoda_bin:
https://github.com/Foundation-0/all-r-fuss-catalan-quasimodular/actions/runs/49458055366

Scope disclosure (also recorded in Challenge.lean, README.md, and formalization.yaml): all theorems hold in the formal graded Ramanujan differential algebra Q[[E2, E4, E6]] or over arbitrary commutative Q-algebras; the analytic q-series evaluation map and Jacobi's 1829 cube identity are not formalised here and are explicitly isolated via covariant_ladder_from_diff_alg.
```

---

## Verified Preflight & Metadata Reference (Auto-Read by Palomar from `formalization.yaml` & `comparator.json`)

- **Title (`project.name`):** `All-r Fuss-Catalan Quasimodular Master Formula, Lagrange-Burgers Spectral-Gap Threshold, and k = 13 Ramanujan Delta Onset`
- **Author & Responsible Maintainer:** `Ahraz Arifuddin` (sole human author & maintainer; Leiden Declaration compliant)
- **Licence (`LICENSE` + `project.license`):** `Apache-2.0` (verified by `licensee`: `declared == detected == Apache-2.0`, SHA-256 `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30`)
- **Toolchain:** `leanprover/lean4:v4.36.0` (pure `Init`, `dependencies: []`, `direct_imports: []`, `untrusted_sources: []`, `trust_level: "high"`)
- **Classification:** arXiv `["math.NT", "math.CO"]`; MSC 2020 `["11F11", "11P81", "05A15", "05A17", "13F25", "68V20"]`
- **Challenge File:** `Challenge.lean` — `297` lines, `19,237` bytes (strictly under Palomar's `<= 300` lines / `<= 32 KiB` auditability soft cap), SHA-256 `03beb113567441c68ed87742be13e843cb6fc424e17e0d94440ade5994fac559`
- **Solution File:** `Solution.lean` — `0` `sorry`, `0` `native_decide`, SHA-256 `b2752fc787ab67362d9b5520194418364a14e04e9b4350f6a7e564928c04e36d`
- **Permitted Axioms (`comparator.json`):** `["propext", "Classical.choice", "Quot.sound"]`
- **Kernels Verified:** Lean `v4.36.0` default kernel (`lake build` + `leanchecker --fresh`), `con-ron --jobs=2 --verified` (`v4.37.0-rc2` pinned release), `nanoda_bin`
- **Local Hygiene Audits:** `aletheia audit-check --safety-scan --include-host-hygiene` = `PASS` (`0` leaks, `0` host paths, `0` internal IDs, `0` AI names); `--lean-audit` = `PASS` (`0` findings)

### All 12 Audited Theorems (`comparator.json`, Namespace `FussCatalanQuasimodular`)

1. `FussCatalanQuasimodular.lagrangeFlow_exists_unique_and_group`
2. `FussCatalanQuasimodular.lagrangeFlow_spectral_gap_threshold`
3. `FussCatalanQuasimodular.qpoly_commQAlg_and_ramanujan_derivation`
4. `FussCatalanQuasimodular.covariant_ladder_from_diff_alg`
5. `FussCatalanQuasimodular.masterFormula_eq_lagrangeFlow`
6. `FussCatalanQuasimodular.masterFormula_weight_grading_and_critical_parity`
7. `FussCatalanQuasimodular.columns_1_to_5_all_r`
8. `FussCatalanQuasimodular.columns_6_to_8_all_r`
9. `FussCatalanQuasimodular.k6_burgers_cube_completion`
10. `FussCatalanQuasimodular.root_collapse_dichotomy_vs_fussCatalan`
11. `FussCatalanQuasimodular.k13_ramanujan_delta_decomp1`
12. `FussCatalanQuasimodular.k13_ramanujan_delta_decomp2`

---

## Follow-Up / Submission #2 Note

Once Submission #1 is filed, the newly pushed `WeierstrassPadic.lean` theorems on `Foundation-0/math0#112` (`98cc62adb0882405243905c843f5a41dd55a0dab` — Weierstrass–Eisenstein exponential and all-primes mod-$p^2$ cusp theorems) can be packaged cleanly as either a follow-up update to this entry (using the assigned Palomar ID) or a dedicated Submission #2 repo so `Challenge.lean` stays strictly under Palomar's 300-line auditability threshold.
