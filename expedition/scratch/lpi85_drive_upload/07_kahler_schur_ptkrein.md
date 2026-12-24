# Palomar Registry Submission #7 — kahler-schur-ptkrein

**Status:** `READY_TO_SUBMIT`
**Submission URL:** https://submit.palomar-registry.org/
**Repository:** `Foundation-0/continuum` on branch `palomar/kahler-schur` (no new repository; preserves `2026-12-01` discovery commit `43f4e0a8e83d2ccb0096b3efd0e8438bacec78dd`)
**Commit:** `df217b9c93c519b2e2b3d916b72ffd52966218db`
**Project directory:** `packages/kahler-schur-ptkrein`

## Copy-paste form fields

| Form Field | Exact Copy-Paste Value |
|---|---|
| Repository | `Foundation-0/continuum` |
| Commit | `df217b9c93c519b2e2b3d916b72ffd52966218db` |
| Comparator configuration | `packages/kahler-schur-ptkrein/comparator.json` |
| Project directory | `packages/kahler-schur-ptkrein` |
| Formalization metadata | `packages/kahler-schur-ptkrein/formalization.yaml` |
| Existing Palomar ID | *(leave blank)* |
| Your relationship | I am a responsible author or maintainer of it |
| How that approval was given | *(leave blank)* |

### Notes (copy-paste verbatim, one paragraph)

```text
Pure Lean 4.36.0 (Init only, zero external dependencies, axioms [propext, Quot.sound] only, zero Classical.choice) formalisation of exact Hermitian Kähler–Schur–Plücker identities, singular 3-block Schur associators, scaled LDL^T/LDL* and diagonal-dominance PSD certificates, and PT-Krein spectral invariants over the Gaussian integers Z[i] and Gaussian rationals Q(i). Every theorem in Challenge.lean is stated directly over Lean's core Init types (Int, Int x Int, Fin) with no custom number encoding in the public interface, and bridged transparently to the internal GaussInt/RatQI algebraic proof library. The twenty-eight audited theorems establish the 2x2 Kähler–Berry PSD biconditional and Lagrange–Plücker sum-of-squares characterisation, cleared-denominator and singular Hermitian Schur congruences with dark-mode positivity and a split 2D Berry bound, an exact closed form for the singular 3-block Schur associator with an explicit 4x4 dark-mode leakage witness, soundness and non-vacuity/sharpness witnesses for integer scaled LDL^T/LDL* + diagonal-dominance PSD certificates, and Krein spectral laws together with exact PT-symmetric 2x2 unbroken, broken, and EP2 defective-Jordan characterisations. All results are exact finite-dimensional algebraic identities over Z[i] and Q(i) rather than analytic statements on continuous Kähler manifolds or infinite-dimensional Hilbert spaces, and the octahedral Bargmann product, PSD certificate verifier, single-step Schur intertwining, and split 2D bound carry explicit scope disclosures without claiming continuous Chern integrals, Bareiss elimination, categorical functor laws, or improvement over the standard Kähler bound. Classical Schur complements, Hermitian diagonal dominance, Krein spaces, and Bender–Boettcher PT-symmetric Hamiltonians are cited as background with no claim of priority beyond this formal presentation.
```

---
Reference outside the Notes box (do not paste): Exact Z[i]/Q(i) Kahler-Schur-Plucker, Singular 3-Block Schur Associator, Scaled LDL*/DD & PT-Krein Invariants. 28 audited theorems; Apache-2.0 (`licensee` match); permitted_axioms `["propext", "Quot.sound"]` (`27` theorems use `[propext, Quot.sound]`, `octahedron_bargmann_product` uses `[propext]`; zero `Classical.choice` across all `1,334` local declarations); `canonical_olean_sha256` `9c8f6cce001c32e281f03a0dcd0e344191350be4b137c0fb3ed44b47ebc54494`; `con-ron --verified` accepted `2543` declarations; `nanoda_bin` accepted; `trust_level: high`; `0` warnings, `0` errors.
- Palomar preflight: https://github.com/Foundation-0/continuum/actions/runs/49503072531
- Self-contained CI: https://github.com/Foundation-0/continuum/actions/runs/49503071166
