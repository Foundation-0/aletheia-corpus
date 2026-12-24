# Palomar Registry Submission #7 — Exact Copy-Paste Form Sheet

**Submission URL:** `https://submit.palomar-registry.org/`
**Live Public Repository (Original Provenance & Full Git History Preserved):** `https://github.com/Foundation-0/continuum` *(branch `palomar/kahler-schur` branched directly off `main` `627d439d8fffb84f8cb450203fa789cae8dd0b8c`, preserving original `2026-12-01` discovery commit `43f4e0a8e83d2ccb0096b3efd0e8438bacec78dd` in `git log`; zero new repos)*
**Submission Commit SHA:** `df217b9c93c519b2e2b3d916b72ffd52966218db`
**Project Directory:** `packages/kahler-schur-ptkrein`
**Palomar Preflight CI on `palomar/kahler-schur` (100% GREEN, `mode: full`, `status: "pass"`, 0 warnings, 0 errors):** `https://github.com/Foundation-0/continuum/actions/runs/49503072531`
**Self-Contained Repo CI on `palomar/kahler-schur` (`scripts/check.sh`, 100% GREEN):** `https://github.com/Foundation-0/continuum/actions/runs/49503071166`

---

## Exact Copy-Paste Values for Every Field on `https://submit.palomar-registry.org/`

| Form Field | Exact Copy-Paste Value |
|---|---|
| **Repository** | `Foundation-0/continuum` |
| **Commit** | `df217b9c93c519b2e2b3d916b72ffd52966218db` |
| **Comparator configuration** | `packages/kahler-schur-ptkrein/comparator.json` |
| **Project directory** | `packages/kahler-schur-ptkrein` |
| **Formalization metadata** | `packages/kahler-schur-ptkrein/formalization.yaml` |
| **Existing Palomar ID** | *(leave blank)* |
| **Your relationship** | Select: **`I am a responsible author or maintainer of it`** |
| **How that approval was given** | *(leave blank)* |

### **Notes** *(optional private note for Palomar editors — copy-paste verbatim)*

```text
Pure Lean 4.36.0 (Init only, zero external dependencies, axioms [propext, Quot.sound] only, zero Classical.choice) formalisation of exact Hermitian Kähler–Schur–Plücker identities, singular 3-block Schur associators, scaled LDL^T/LDL* and diagonal-dominance PSD certificates, and PT-Krein spectral invariants over the Gaussian integers Z[i] and Gaussian rationals Q(i). Every theorem in Challenge.lean is stated directly over Lean's core Init types (Int, Int x Int, Fin) with no custom number encoding in the public interface, and bridged transparently to the internal GaussInt/RatQI algebraic proof library. The twenty-eight audited theorems establish the 2x2 Kähler–Berry PSD biconditional and Lagrange–Plücker sum-of-squares characterisation, cleared-denominator and singular Hermitian Schur congruences with dark-mode positivity and a split 2D Berry bound, an exact closed form for the singular 3-block Schur associator with an explicit 4x4 dark-mode leakage witness, soundness and non-vacuity/sharpness witnesses for integer scaled LDL^T/LDL* + diagonal-dominance PSD certificates, and Krein spectral laws together with exact PT-symmetric 2x2 unbroken, broken, and EP2 defective-Jordan characterisations. All results are exact finite-dimensional algebraic identities over Z[i] and Q(i) rather than analytic statements on continuous Kähler manifolds or infinite-dimensional Hilbert spaces, and the octahedral Bargmann product, PSD certificate verifier, single-step Schur intertwining, and split 2D bound carry explicit scope disclosures without claiming continuous Chern integrals, Bareiss elimination, categorical functor laws, or improvement over the standard Kähler bound. Classical Schur complements, Hermitian diagonal dominance, Krein spaces, and Bender–Boettcher PT-symmetric Hamiltonians are cited as background with no claim of priority beyond this formal presentation.
```

*Reference outside the Notes box (do not paste): submitted from `Foundation-0/continuum` on branch `palomar/kahler-schur`; 28 audited theorems, Apache-2.0, axioms `["propext", "Quot.sound"]` (`27` theorems use `[propext, Quot.sound]`; `octahedron_bargmann_product` uses `[propext]`; zero `Classical.choice` across all `1,334` local declarations). Scope details are in `README.md` and `formalization.yaml`.*
- Palomar preflight: https://github.com/Foundation-0/continuum/actions/runs/49503072531
- Self-contained CI: https://github.com/Foundation-0/continuum/actions/runs/49503071166

---

## Verified Preflight & Metadata Reference (Auto-Read by Palomar from `formalization.yaml` & `comparator.json`)

- **Title (`project.name`):** `Exact Z[i]/Q(i) Kahler-Schur-Plucker, Singular 3-Block Schur Associator, Scaled LDL*/DD & PT-Krein Invariants`
- **Author & Responsible Maintainer:** `Ahraz Arifuddin` (sole human author & maintainer; Leiden Declaration compliant)
- **Licence (`LICENSE` + `project.license`):** `Apache-2.0` (verified by `licensee`: `declared == detected == Apache-2.0`, root `LICENSE` SHA-256 `c95bae1d1ce0235ecccd3560b772ec1efb97f348a79f0fbe0a634f0c2ccefe2c`)
- **Toolchain:** `leanprover/lean4:v4.36.0` (pure `Init`, `project_dependencies: []`, `direct_imports: []`, `untrusted_sources: []`, `trust_level: "high"`, `10` `.lean` files checked / `6,379` total lines, `module_required: true`, package source `478,199` bytes)
- **Classification:** arXiv `["math.RA", "math-ph", "math.FA"]`; MSC 2020 `["15A09", "15A23", "15A45", "15B57", "46C20", "47B50", "81Q12", "68V20"]`
- **Challenge File:** `packages/kahler-schur-ptkrein/Challenge.lean` — `300` lines, `23,996` bytes (`<= 300` lines / `<= 32 KiB`), SHA-256 `7f55bc5d05d0301ecbb18dffa3f5831baacfb24ad37d295af660865034e7876d` (`canonical_olean_sha256: 9c8f6cce001c32e281f03a0dcd0e344191350be4b137c0fb3ed44b47ebc54494`)
- **Solution File:** `packages/kahler-schur-ptkrein/Solution.lean` — `0` `sorry`, `0` `native_decide`, SHA-256 `6acceef62f266f43aa986f56c85889aeabd48b4922e5080c96f7f4cf73d44a28`
- **Comparator Config:** `packages/kahler-schur-ptkrein/comparator.json` — SHA-256 `2fbbd735a1aa497a5fa1b39bdcb86c46926398855febcfb30140477a956366cf`
- **Formalization Metadata:** `packages/kahler-schur-ptkrein/formalization.yaml` — SHA-256 `a82c4869fd3a858430f5136bc1db1bb0a65c16961fac535fd6d644682bf2aec9`
- **Actual Axioms Used:** `["propext", "Quot.sound"]` (`27` exported theorems use `[propext, Quot.sound]`, `octahedron_bargmann_product` uses `[propext]`; exact union across all `1,334` local declarations across all `9` package modules is `["propext", "Quot.sound"]`; zero `Classical.choice`, zero `sorryAx`, zero `Lean.ofReduceBool`)
- **Kernels Verified:** Lean `v4.36.0` default kernel (`lake build` + `lake comparator` + `leanchecker --fresh Solution`), `con-ron --jobs=2 --verified` (`2543` declarations accepted, `rc=0`), `nanoda_bin` (`accepted`, `rc=0`)
- **Local Hygiene & Independent Sharpness Audits:** `aletheia audit-check --safety-scan --include-host-hygiene` = `PASS` (`23` files, `0` leaks, `0` bare `assert`s, `0` host paths); `--lean-audit --allow-project-import KahlerSchurPTKrein` on all `9` proof files = `PASS` (`0` findings); blinded EU RO sharpness pre-audit = `PASS_WITH_MINOR_NOTES` (`0` blockers; cosmetic banner note in `scripts/check.sh:18` resolved prior to commit); 3-mode R4 Python exact-arithmetic & mutation parity = `PASS` (`12/12` test groups, `294` public theorems inventoried)

### All 28 Audited Theorems (`comparator.json`, Namespace `KahlerSchurPTKrein`)

1. `KahlerSchurPTKrein.kahler_split_sym_skew` — Hermitian $\mathbb{Z}[i]$ split into symmetric real metric `metricRe` and skew-symmetric imaginary form `berryOmega`, with vanishing imaginary quadratic form
2. `KahlerSchurPTKrein.kahler_uncertainty_2x2_psd_iff` — exact 2×2 Kähler–Berry PSD biconditional `Ω₀₁² ≤ 4(g₀₀ g₁₁ - g₀₁²) ↔ PSD`
3. `KahlerSchurPTKrein.kahler_schur_lagrange_sos` — exact Lagrange–Plücker sum-of-squares identity `4(|u|²|v|² - |⟨u,v⟩|²) = 4 ∑ |u_p v_q - u_q v_p|²`
4. `KahlerSchurPTKrein.kahler_saturation_iff_plucker_zero` — exact Kähler–Berry saturation iff every 2×2 Plücker minor vanishes
5. `KahlerSchurPTKrein.herm_schur_congruence_cleared` — cleared-denominator Hermitian Schur congruence for arbitrary block dimensions
6. `KahlerSchurPTKrein.herm_schur_psd_iff` — exact cleared-denominator Hermitian Schur PSD biconditional for `d > 0`
7. `KahlerSchurPTKrein.dark_mode_correction_psd` — nonnegativity of the Hermitian dark-mode Schur correction quadratic form
8. `KahlerSchurPTKrein.kahler_dark_mode_split_bound` — split 2D Kähler–Berry bound `Ω(S_d)² + Ω(L_d)² ≤ 4 d² det g_A`
9. `KahlerSchurPTKrein.octahedron_bargmann_product` — finite octahedral 8-triangle Bargmann product witness `(1+i)⁸ = 16` and hemisphere `(1+i)⁴ = -4` (`[propext]` only)
10. `KahlerSchurPTKrein.qi_field_inverse` — exact multiplicative inverse over cleared-denominator Gaussian rationals $\mathbb{Q}(i)$
11. `KahlerSchurPTKrein.zi_singular_schur_associator_closed_form` — exact $\mathbb{Z}[i]$ singular 3-block Schur associator closed form and vanishing when dark-sector cross-coupling defects `U = V = 0`
12. `KahlerSchurPTKrein.qi_singular_schur_associator` — exact $\mathbb{Q}(i)$ singular 3-block Schur associator identity and vanishing under `U = V = 0`
13. `KahlerSchurPTKrein.singular_herm_schur_congruence` — singular Hermitian Schur congruence under generalized-inverse dark-block range inclusion
14. `KahlerSchurPTKrein.singular_herm_schur_psd_and_dark_correction` — singular Hermitian Schur PSD equivalence and dark-mode correction positivity
15. `KahlerSchurPTKrein.dark_mode_berry_leakage_witness_4x4` — explicit 4×4 non-vacuity and sharpness witness with `U = V = (1, 0) ≠ 0` and nonzero Berry leakage `ΔΩ₀₁ = -2`
16. `KahlerSchurPTKrein.scaled_ldlt_dd_psd_sound` — soundness of integer scaled $LDL^\top$ + diagonal-dominance PSD certificates over $\mathbb{Z}$
17. `KahlerSchurPTKrein.cleared_ldlt_psd_sound` — soundness of cleared-denominator $LDL^\top$ PSD certificates over $\mathbb{Z}$
18. `KahlerSchurPTKrein.cholesky_dd_psd_sound` — soundness of integer Cholesky + diagonal-dominance PSD certificates over $\mathbb{Z}$
19. `KahlerSchurPTKrein.herm_scaled_ldlt_dd_psd_sound` — soundness of Hermitian scaled $LDL^*$ + diagonal-dominance PSD certificates over $\mathbb{Z}[i]$
20. `KahlerSchurPTKrein.herm_cholesky_dd_psd_sound` — soundness of Hermitian Cholesky + diagonal-dominance PSD certificates over $\mathbb{Z}[i]$
21. `KahlerSchurPTKrein.cholesky_dd_nonvacuity_and_sharpness` — explicit acceptance witnesses (including off-diagonal nonzero and zero-residual `d = 2`) and positive-diagonal non-PSD refusal witnesses with negative quadratic-form vectors
22. `KahlerSchurPTKrein.krein_spectral_laws` — Krein $\eta$-pseudo-Hermitian reality of eigenvalues on non-null vectors and $\eta$-orthogonality across distinct eigenvalues
23. `KahlerSchurPTKrein.ep2_jordan_obstruction_2d` — 2D exceptional-point (EP2) Jordan obstruction forcing every eigenvector to be Krein-null
24. `KahlerSchurPTKrein.krein_dark_mode_separates_ep2` — Krein dark-mode non-nullness separates diagonalisable from EP2 defective regimes
25. `KahlerSchurPTKrein.ptkrein_schur_preserves_intertwining` — single-step cleared-denominator Schur reduction preserves $\eta$-pseudo-Hermitian intertwining
26. `KahlerSchurPTKrein.pt2_unbroken_metric_posdef_iff` — exact 2×2 $\mathcal{PT}$-unbroken positive-definite metric biconditional `0 < κ ∧ γ² < κ²`
27. `KahlerSchurPTKrein.pt2_broken_metric_indefinite_iff` — exact 2×2 $\mathcal{PT}$-broken indefinite metric biconditional `κ² < γ²`
28. `KahlerSchurPTKrein.ep2_dark_mode_and_defective_iff` — exact 2×2 EP2 dark-mode and square-zero defective biconditional `γ = ±κ ∧ κ ≠ 0`
