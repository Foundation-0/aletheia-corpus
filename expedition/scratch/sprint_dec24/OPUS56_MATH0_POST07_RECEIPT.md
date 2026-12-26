# Receipt: math0 blog post 07

- PR: https://github.com/Foundation-0/math0/pull/331 (OPEN)
- Base: `content/blog-06-tusi-schur-clebsch-unity` (PR 327, `28d21f20bdfe182d894916305a7aedf0ae2e2be7`). Merge 327 first.
- Branch: `content/blog-07-spherical-contraction-dihedral-selectivity`
- Commit: `c9d581b4b199b8ace0754e6b99c3c0ab18de908a` (live PR head = local commit, checked)
- Post: `content/blog/07-spherical-contraction-dihedral-blocks-resonant-selectivity.md`, status `draft`, about 18 min
- Also changed: `content/blog/INDEX.md`, `scripts/test_heroes.js`, `scripts/test_build_blog.py`
- Figures (`site/js/heroes/`): `llg-sphere-cap`, `banach-escape-gate`, `causal-expsum-kernel`, `d4-isotypic-blocks`, `escapement-resonance`

## Where the post differs from the brief

1. **3/64516 is not below 4.65e-5.** It is 4.6500093e-5. The post says "about 4.65001e-5". The bound is strict: three odd squares are 3 mod 8, and 254^2 is 4 mod 8.
2. **`K*delta` and 17% are separate facts.** `K*delta` is a proved worst case with an outward error along the axis. 17.3% is an exact computation with a changing field. In a steady field cutting off stalls at a loss of about 0.1%.
3. **Round-to-nearest "cancels" drift** is an observation, not a theorem: at most 0.011% off over all 4,096 steps of that run.
4. **`delta/(1-q)` is optimal for the general theorem**, by the example `x -> qx + delta`. It isn't shown to be sharp on the sphere, where the run ends at 2.3e-5 against a bound of 3.25e-4.
5. **The recurrence is exact for a sum of exponentials, not for the power law.** Largest relative error for 1/j over lags 1..4096: 11.5%, 0.22%, 0.0026% with 4, 8, 12 terms. For 1/sqrt(j): 4.4%, 0.059%, 0.00057%.
6. **The resonance is a preference of 2h over h, not a global peak.** With h = 12 and gamma = 0.05, a push at every step gives 3.86 and one per full turn 1.43.
7. **The product of m spheres is a subset of S^(3m-1)**, of dimension 2m against 3m-1. The post states that cost.
8. **The general determinant theorem is stated for positive definite matrices**, as in the Lean file.

The study's printouts cut digits off rather than rounding them: `q < 6.744e-01` stands for q = 0.67448, and 3.24e-04 for 3.2476e-04. The post uses q < 0.675 and 3.25e-4.

## Checks on the final commit

| Check | Result |
|---|---|
| `build_blog.py` | 7 posts, 34 figures, 0 warnings |
| `test_build_blog.py` | 37 tests OK (36 before) |
| `test_heroes.js` | 34 figures, 13,685 checks passed (12,160 before) |
| `verify_apros_gate.py --dupes`, live post | exit 0, 0 errors, 0 warnings |
| `verify_apros_gate.py --dupes`, live PR body | exit 0, 0 errors, 0 warnings |
| `verify_apros_gate.py --dupes`, `INDEX.md` | exit 0, 2 paragraph-length warnings (the base version also has 2) |
| Added lines scanned for home paths, internal IDs, model and CLI names, em dashes | 0 hits |
| CI on the PR | no checks reported when this was written |

## Headless Chromium, 1280 px and 390 px (touch)

| | Result |
|---|---|
| Script, console, request and KaTeX errors | 0 at both widths |
| Page overflow | none (1280/1280, 390/390), before and after using each figure |
| Buttons, sliders, taps or clicks, arrow keys and Enter | work on all 5 figures at both widths |
| Pause out of view, resume in view | both moving figures (1 and 5) at both widths |
| Display formulas wider than a 390 px column | 4, which scroll inside their own box (existing site behaviour) |

One earlier run reported figure 5 as not pausing. That check waited a fixed 200 ms while ten browsers ran at once. With a check that waits for the stop and then confirms the clock stays still for 500 ms, both later full runs passed, with stops within 50 ms in the run that was timed.

## Sources, re-run on 25 December 2026

| Source | Re-run | Result |
|---|---|---|
| `opus56_llg_ewald_lean/` (now PR 329, `9204b4e7`; Lean, oracle and fit files identical, only README, PROOFS and SHA256SUMS differ) | `verify_all.sh` | build (cached), axiom audit, kernel replay, oracle in 3 modes, checksums pass. 217 declarations, 118 listed theorems, 103,414 checks, 395 controls |
| `opus56_d4_schureig_lean/` (PR 328, `d0dc6caa`; all but `.gitignore` and SHA256SUMS identical) | build, axioms, 8 module replays, oracle in 3 modes, seeds 1, 2, 3 | all pass. 424 declarations, 165 named theorems, 673 checks per seed |
| Source C (pulses, crest, rounding) | own exact Python check before writing, then again in `test_heroes.js` | 5,478 checks pass |

| Claim in the post | Lean name or method |
|---|---|
| Step keeps the length | `rodrigues_normSq` |
| Not a contraction of the sphere | `llgMap_not_contraction_sphere` |
| Exact factor rho(z) | `poleStep_dist_sq` |
| Outward error adds up to K delta | `llgMap_radial_drift` |
| Bound on the cap | `q115_llg_uniform` |
| Trap and escape | `rounding_error_uniform`, `contracting_witness_tendsto`, `expanding_escape` |
| Exact recurrence | `expSum_recurrence_exact` |
| 10 orbits, 10 x 10 matrix, what it misses | `board_compression`, `board_compression_not_faithful` |
| 2048/83 and 2048/51 | exact fractions, `board_cubic_cost_ratio` |
| Determinant rule | `schur_factorization_finite_group`, `schur_factorization_D4` |
| Averaged linear program | `lp_optimum_on_invariants`, `board_lp_reduction` |
| Losses 0.27%, 2.3%, 17.3% | oracle output, and all 4,096 states again in whole numbers |
| 37/17 near the far pole; what each rounding does there | formula for rho; numerical check in `test_heroes.js` |

`fit_expsum.py --check` (regenerating the fits) was not re-run; only the errors of the stored fits were.
The Lean builds used the cached build products, not a clean rebuild.
