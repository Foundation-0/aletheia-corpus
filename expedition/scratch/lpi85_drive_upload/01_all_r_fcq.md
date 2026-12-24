# Palomar Registry Submission #1 — all-r-fcq

**Status:** `SUBMITTED`
**Submission URL:** https://submit.palomar-registry.org/
**Repository:** `Foundation-0/math0` on branch `palomar/all-r-fcq` (no new repository)
**Commit:** `d012f2d8dd89798dc98d0f4e7432f11f53446596`
**Project directory:** `results/oeis-all-r-fuss-catalan-quasimodular`

## Copy-paste form fields

| Form Field | Exact Copy-Paste Value |
|---|---|
| Repository | `Foundation-0/math0` |
| Commit | `d012f2d8dd89798dc98d0f4e7432f11f53446596` |
| Comparator configuration | `results/oeis-all-r-fuss-catalan-quasimodular/comparator.json` |
| Project directory | `results/oeis-all-r-fuss-catalan-quasimodular` |
| Formalization metadata | `results/oeis-all-r-fuss-catalan-quasimodular/formalization.yaml` |
| Existing Palomar ID | *(leave blank)* |
| Your relationship | I am a responsible author or maintainer of it |
| How that approval was given | *(leave blank)* |

### Notes (copy-paste verbatim, one paragraph)

```text
Pure Lean 4.36.0 (Init only, zero external dependencies) formalisation of the all-r Fuss-Catalan quasimodular Master Formula, the general commutative Q-algebra Lagrange-Burgers spectral-gap threshold law, exact all-r Columns 1-8, the k = 6 Burgers cube completion, the universal Sigma_1-coefficient law, the exact Fuss-Catalan root characterisation, and the sharp k = 13 Ramanujan Delta cusp-form onset in weight 12 with direct-sum uniqueness across both canonical weight-12 complements. All theorems hold in the formal graded Ramanujan differential algebra Q[[E2, E4, E6]], where every element in a theorem statement has bounded weight and lies in Q[E2, E4, E6], or over arbitrary commutative Q-algebras. The map qModToQPoly is proved injective rather than surjective onto Q[[E2, E4, E6]]. The analytic q-series evaluation map, Jacobi's 1829 cube identity, and the bivariate identification with Hanna's series are not formalised here and are isolated explicitly as stated boundaries.
```

---
Reference outside the Notes box (do not paste): All-r Fuss-Catalan Quasimodular Master Formula, Lagrange-Burgers Spectral-Gap Threshold, and k = 13 Ramanujan Delta Onset. 16 audited theorems; Apache-2.0; permitted axioms ["propext", "Classical.choice", "Quot.sound"].
- Palomar preflight: https://github.com/Foundation-0/math0/actions/runs/49492910532
- Backported PR verification: https://github.com/Foundation-0/math0/actions/runs/49491586597
