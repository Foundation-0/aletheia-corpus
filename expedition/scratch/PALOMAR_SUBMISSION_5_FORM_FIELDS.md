# Palomar Registry Submission #5 — gf7-delsarte-wall

**Status:** `READY_TO_SUBMIT`
**Submission URL:** https://submit.palomar-registry.org/
**Repository:** `Foundation-0/gfq-codes` on branch `palomar/gf7-delsarte-wall` (no new repository)
**Commit:** `ed771a315aaad87800fd5d4b0fa47ebb16ab27c5`
**Project directory:** `packages/gf7-delsarte-sharpness-lean`

## Copy-paste form fields

| Form Field | Exact Copy-Paste Value |
|---|---|
| Repository | `Foundation-0/gfq-codes` |
| Commit | `ed771a315aaad87800fd5d4b0fa47ebb16ab27c5` |
| Comparator configuration | `packages/gf7-delsarte-sharpness-lean/comparator.json` |
| Project directory | `packages/gf7-delsarte-sharpness-lean` |
| Formalization metadata | `packages/gf7-delsarte-sharpness-lean/formalization.yaml` |
| Existing Palomar ID | *(leave blank)* |
| Your relationship | I am a responsible author or maintainer of it |
| How that approval was given | *(leave blank)* |

### Notes (copy-paste verbatim, one paragraph)

```text
Pure Lean 4.36.0 (Init only, zero external dependencies, literal [] zero axioms across all 14 exported theorems and 470 local declarations) formalisation of the Delsarte linear-programming bound over finite Hamming schemes H(n, q) together with exact rational primal-dual optimality certificates over GF(7). The library establishes the Krawtchouk boundary and shortening identities, bilinear Fubini symmetry, weak LP duality, the dual LP impossibility wall, dual shortening under degree reduction, and a direct finite-code character-orthogonality bridge showing that every non-empty code in {0, ..., q - 1}^n satisfies non-negative Krawtchouk moments and obeys both the full Delsarte bound and its shortened form. Instantiated at q = 7, matched exact primal and dual certificates prove the exact degree-55 LP optima M_LP(55, 7, 40) = 317755831120/1357 < 7^10 (excluding every [55, 10, 40]_7 code), M_LP(55, 7, 39) = 889630678664/277 > 7^11 (proving that the degree-55 Delsarte LP alone cannot rule out [55, 10, 39]_7), and M_LP(53, 7, 39) = 18155728136/277 with the exact 49x shortening ratio M_LP(55, 7, 39) = 49 * M_LP(53, 7, 39). Companion dual certificates also exclude [55, 9, 41]_7, [55, 11, 39]_7, [56, 10, 41]_7, [57, 10, 42]_7, and [56, 9, 42]_7 alongside non-vacuity witnesses for concrete finite codes. Classical Delsarte LP theory, MacWilliams identities, and the GF(7) code tables follow Delsarte (1973), MacWilliams (1963), and Grassl with no claim of priority on the general framework; the external rational simplex script used to discover the certificate vectors sits outside the Lean proof.
```

---
Reference outside the Notes box (do not paste): Delsarte Linear-Programming Bounds over Finite Hamming Schemes and Exact GF(7) Primal-Dual Sharpness Certificates. 14 audited theorems (470 local declarations); Apache-2.0; literal [] axioms used (comparator permitted_axioms ["propext"] for Lean Init primitives).
- Palomar preflight: https://github.com/Foundation-0/gfq-codes/actions/runs/49510177052
- Self-contained CI: https://github.com/Foundation-0/gfq-codes/actions/runs/49510176453
- Repo regression CI (Check upper bounds): https://github.com/Foundation-0/gfq-codes/actions/runs/49510175988
