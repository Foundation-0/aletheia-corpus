# Palomar Registry Submission #1 — Exact Copy-Paste Form Sheet

**Submission URL:** `https://submit.palomar-registry.org/`
**Live Public Repository (Original Provenance & Full Git History Preserved):** `https://github.com/Foundation-0/math0` *(branch `palomar/all-r-fcq` branched directly off PR `#112` `feat/oeis-all-r-fuss-catalan-quasimodular@3c672c41f4605d2b0d8b77f5710aa5c25a25c9bf`, preserving original `2026-12-14` discovery commits `b4ae0884`, `c4fb241e`, and `98cc62ad` in `git log`!)*
**Submission Commit SHA:** `d012f2d8dd89798dc98d0f4e7432f11f53446596`
**Project Directory:** `results/oeis-all-r-fuss-catalan-quasimodular`
**Palomar Preflight CI on `palomar/all-r-fcq` (100% GREEN, `mode: full`, `status: "pass"`, 0 warnings, 0 errors):** `https://github.com/Foundation-0/math0/actions/runs/49492910532`
**Backported PR `#112` Verification CI (`feat/oeis-all-r-fuss-catalan-quasimodular@3c672c41...`, 100% GREEN across Python 3.11/3.12/3.13 + Lean + `leanchecker --fresh` + 10/10 mutants):** `https://github.com/Foundation-0/math0/actions/runs/49491586597`
**Standalone Mirror Reference (Untouched, Also 100% GREEN):** `Foundation-0/all-r-fcq` @ `05f784b1d63dcad45b80f4e74c2b20dfa38ea96b` (`Palomar preflight` `runs/49484475412`, `CI` `runs/49484475433`; bit-for-bit identical `Challenge.lean`, `Solution.lean`, `comparator.json`, and `canonical_olean_sha256`)

---

## Exact Copy-Paste Values for Every Field on `https://submit.palomar-registry.org/`

| Form Field | Exact Copy-Paste Value |
|---|---|
| **Repository** | `Foundation-0/math0` |
| **Commit** | `d012f2d8dd89798dc98d0f4e7432f11f53446596` |
| **Comparator configuration** | `results/oeis-all-r-fuss-catalan-quasimodular/comparator.json` |
| **Project directory** | `results/oeis-all-r-fuss-catalan-quasimodular` |
| **Formalization metadata** | `results/oeis-all-r-fuss-catalan-quasimodular/formalization.yaml` *(or leave blank to default to `formalization.yaml` inside Project directory)* |
| **Existing Palomar ID** | *(leave blank)* |
| **Your relationship** | Select: **`I am a responsible author or maintainer of it`** |
| **How that approval was given** | *(leave blank)* |

### **Notes** *(optional private note for Palomar editors — copy-paste verbatim)*

```text
Pure Lean 4.36.0 (Init only, zero external dependencies) formalisation of the all-r Fuss-Catalan quasimodular Master Formula, the general commutative Q-algebra Lagrange-Burgers spectral-gap threshold law, exact all-r Columns 1-8, k = 6 Burgers cube completion, the universal Sigma_1-coefficient law, exact Fuss-Catalan root characterisation, and the sharp k = 13 Ramanujan Delta cusp-form onset in weight 12 (with direct-sum uniqueness across both canonical weight-12 complements).

Submitted directly from the original repository Foundation-0/math0 at results/oeis-all-r-fuss-catalan-quasimodular/ on branch palomar/all-r-fcq (branched directly off PR #112 commit 3c672c41f4605d2b0d8b77f5710aa5c25a25c9bf so full commit history back to the initial 2026-12-14 commit b4ae0884 remains intact; unrelated .lean files outside results/oeis-all-r-fuss-catalan-quasimodular/ are pruned on this submission branch only so whole-repository Lean module source checks stay clean without touching main or PR #112).

Full Palomar mechanical preflight (palomar-standard-v1, pipeline commit e54accd4d2753bddebc7a485cad6f6ca73ec6df5) passed with status "pass", 0 warnings, 0 errors, trust_level "high", Apache-2.0 detected, 13 Lean module files checked via lean --deps-json, and all 16 theorems accepted across Lean 4.36.0 (comparator), con-ron (--jobs=2 --verified, 5,244 declarations), and nanoda_bin:
https://github.com/Foundation-0/math0/actions/runs/49492910532

The backported PR #112 verification CI (full Lean build, leanchecker --fresh AllRFussCatalan, three-mode R4 Python exact-arithmetic checks, and 10/10 mutation tests across Python 3.11, 3.12, and 3.13) also passes in full:
https://github.com/Foundation-0/math0/actions/runs/49491586597
Locally on palomar/all-r-fcq, scripts/check.sh confirms 16-theorem exact kernel Expr + levelParams parity across 85 transitive local dependencies, 3,432/3,432 constructive core declarations <= propext across all six internal modules, and lake env leanchecker --fresh Solution (RC=0).

Companion module note: AllRFussCatalan/WeierstrassPadic.lean (8,250 lines, module-clean, <= propext) lives in the same project directory as a companion library module for the Weierstrass-Eisenstein exponential identity and all-primes mod-p^2 cusp theorems, while Challenge.lean stays at the 16 audited theorems (295 lines, 21,160 bytes) so the challenge file remains strictly under the 300-line / 32 KiB auditability cap; those companion theorems can be exposed cleanly in a follow-up update once a Palomar ID is assigned.

Scope disclosure (also recorded in Challenge.lean, README.md, and formalization.yaml): all theorems hold in the formal graded Ramanujan differential algebra Q[[E2, E4, E6]] (every element in a theorem statement has bounded weight and lies in Q[E2, E4, E6]) or over arbitrary commutative Q-algebras, with qModToQPoly proved an injective homomorphism rather than a surjection onto Q[[E2, E4, E6]]. The analytic q-series evaluation map, Jacobi's 1829 cube identity, and the bivariate identification A_r(x, y) = sum_k F_{r,k}(x) (x y / (x; x)^3)^k with Hanna's series are not formalised here and are explicitly isolated via covariant_ladder_from_diff_alg (documented in README.md and tested in exact rational arithmetic in verification/).
```

---

## Verified Preflight & Metadata Reference (Auto-Read by Palomar from `formalization.yaml` & `comparator.json`)

- **Title (`project.name`):** `All-r Fuss-Catalan Quasimodular Master Formula, Lagrange-Burgers Spectral-Gap Threshold, and k = 13 Ramanujan Delta Onset`
- **Author & Responsible Maintainer:** `Ahraz Arifuddin` (sole human author & maintainer; Leiden Declaration compliant)
- **Licence (`LICENSE` + `project.license`):** `Apache-2.0` (verified by `licensee`: `declared == detected == Apache-2.0`, SHA-256 `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30`)
- **Toolchain:** `leanprover/lean4:v4.36.0` (pure `Init`, `dependencies: []`, `direct_imports: []`, `untrusted_sources: []`, `trust_level: "high"`, `13` `.lean` files checked via `lean --deps-json`, `module_required: true`, `maximum_lines: 10000`, repo checkout `95,073,222` bytes / `90.67 MiB <= 500 MiB`)
- **Classification:** arXiv `["math.NT", "math.CO"]`; MSC 2020 `["11F11", "11P81", "05A15", "05A17", "13F25", "68V20"]`
- **Challenge File:** `results/oeis-all-r-fuss-catalan-quasimodular/Challenge.lean` — `295` lines, `21,160` bytes (strictly under Palomar's `<= 300` lines / `<= 32 KiB` auditability soft cap), SHA-256 `581f0dff965907738520bf8943c1d85491efc846bcb3a5d9400763d0415e4550` (`canonical_olean_sha256: 92de7b1a916d7f6fd894cbcba1f7dcdced6ccd946be290c56987077432e3fdb1`)
- **Solution File:** `results/oeis-all-r-fuss-catalan-quasimodular/Solution.lean` — `0` `sorry`, `0` `native_decide`, SHA-256 `fd8ede0d44ddaad10faaf266114b10e0c26f31dcb046cd536d4ba0c0d2170c78`
- **Comparator Config:** `results/oeis-all-r-fuss-catalan-quasimodular/comparator.json` — SHA-256 `a0d8dd1c17f34109f2c650c583547b301164d35f678deb7366b15d7e28b5a3ec`
- **Formalization Metadata:** `results/oeis-all-r-fuss-catalan-quasimodular/formalization.yaml` — SHA-256 `f83ab4a2374096d4eaeb025b2e3a4d9c6283c0f9f548a2a08c9909b9856acc44`
- **Permitted Axioms (`comparator.json`):** `["propext", "Classical.choice", "Quot.sound"]` (internal computational core `RatQ`–`WeierstrassPadic`, `3,432` declarations across 6 modules, uses `<= ["propext"]`)
- **Kernels Verified:** Lean `v4.36.0` default kernel (`lake build` + `comparator` + `leanchecker --fresh Solution` + `leanchecker --fresh AllRFussCatalan`), `con-ron --jobs=2 --verified` (`v4.37.0-rc2` maintainer-pinned release, `5,244` declarations accepted, `rc=0`), `nanoda_bin` (`accepted`, `rc=0`)
- **Local Hygiene Audits:** `aletheia audit-check --safety-scan --include-host-hygiene` = `PASS` (`31` package files + workflow file, `0` leaks, `0` bare `assert`s, `0` unseeded RNG, `0` host paths, `0` internal IDs, `0` AI names); `--lean-audit --allow-project-import AllRFussCatalan` = `PASS` (`0` findings across `AllRFussCatalan/` and `Solution.lean`); `sha256sum -c SHA256SUMS` = `30/30 OK`

### All 16 Audited Theorems (`comparator.json`, Namespace `FussCatalanQuasimodular`)

1. `FussCatalanQuasimodular.lagrangeFlow_exists_unique_and_group` (1a)
2. `FussCatalanQuasimodular.lagrangeFlow_spectral_gap_threshold` (1b)
3. `FussCatalanQuasimodular.qpoly_commQAlg_and_ramanujan_derivation` (2a)
4. `FussCatalanQuasimodular.covariant_ladder_from_diff_alg` (2b)
5. `FussCatalanQuasimodular.masterFormula_eq_lagrangeFlow` (2c)
6. `FussCatalanQuasimodular.masterFormula_weight_grading_and_critical_parity` (2d)
7. `FussCatalanQuasimodular.columns_1_to_5_all_r` (3a)
8. `FussCatalanQuasimodular.columns_6_to_8_all_r` (3b)
9. `FussCatalanQuasimodular.k6_burgers_cube_completion` (3c)
10. `FussCatalanQuasimodular.root_collapse_dichotomy_vs_fussCatalan` (3d — exact `↔` root characterisation)
11. `FussCatalanQuasimodular.sigma1_coefficient_all_columns` (3e — universal all-`k` `Σ₁`-coefficient law)
12. `FussCatalanQuasimodular.quasimodular_seed_spectral_gap` (3f — exact seed spectral gap `g = 3` and `k = 6` Burgers link)
13. `FussCatalanQuasimodular.k13_ramanujan_delta_decomp1` (4a — parameter-free Kaneko–Zagier decomposition of `(1/13) Ψ_{13,6}`)
14. `FussCatalanQuasimodular.k13_ramanujan_delta_decomp2` (4b — parameter-free depth-filtration decomposition of `(1/13) Ψ_{13,6}`)
15. `FussCatalanQuasimodular.weight12_decompositions_unique` (4c — direct-sum uniqueness for both weight-12 decompositions)
16. `FussCatalanQuasimodular.k13_delta_onset_sharp` (4d — sharpness at `k = 13`: `k ≤ 12` has weight `≤ 10`, `r`-free weight-12 slice, forced coefficients)

---

## Follow-Up Update Note

Once Submission #1 is filed and assigned a Palomar ID, the companion `AllRFussCatalan/WeierstrassPadic.lean` module (`+52` theorems: Weierstrass–Eisenstein exponential identity and all-primes mod-$p^2$ cusp congruences, already `module`-ported and `<= propext` inside this exact directory) can be packaged cleanly as either a follow-up update to this entry (using the assigned Palomar ID) or a companion submission so `Challenge.lean` stays strictly under Palomar's 300-line auditability cap.
