# Robust acceleration and exact perturbation checks
PR https://github.com/Foundation-0/gravity/pull/35
Commit e54466fcae5cccb7e5c57cb9038655898f58cb52
CI queued for GitHub runner https://github.com/Foundation-0/gravity/actions/runs/49036026348
Local checks passed on Python 3.12 and 3.14 in all three requested modes, 33 new tests per run. The 34 existing tests passed normally and with warnings as errors. Both regeneration suites, acceleration checks and formal verifier passed. Existing convergence and value-assessment negative controls fail under extra -O on main and here because Python removes assertions. Peak new-suite child RSS 60,504 KiB.

## EMPIRICAL-FIT
| Held-out MAE in dex | WLS | Huber | Robust |
|---|---:|---:|---:|
| SPARC MLS | 0.01461 | 0.01428 | 0.01591 |
| SPARC simple MOND | 0.01800 | 0.01781 | 0.01907 |
| Catalogue power | 0.19020 | 0.18854 | 0.18519 |
| Catalogue Hill | 0.21494 | 0.21472 | 0.20585 |

MUSE has two fitted curves on the same 79 galaxies. No independent redshift rows for OLS, robust fits or CV. Constant / H-tracking minimax factors are 1.46886 / 1.06510 (DC14) and 1.39071 / 1.02440 (MOND).
Matched swaps on 14 bins or 124 object groups, B=16,383 plus identity, Holm m=90. 46 conditional rejections, zero with whole sources. MLS beats baryons (adjusted p=.01941), robust power beats trapped dust (.00549), power vs Hill unresolved.
EXACT-Q simple and superfluid share the positive root. MLS vs simple adjusted p=1, prediction-overlap radii 0.7822 / 0.7622 / 1.0655 working scales. Non-rejection alone cannot establish equivalence.

| Gross shifts, WLS / Huber / robust | Mean worst absolute Δa₀ in 10⁻¹⁰ SI | Mean worst absolute slope shift |
|---|---|---|
| 0% | 0 / 0 / 0 | 0 / 0 / 0 |
| 5% | .742 / .024 / .022 | .173 / .023 / .026 |
| 10% | 1.726 / .056 / .056 | .345 / .045 / .052 |
| 15% | 2.965 / .098 / .100 | .509 / .102 / .089 |
| 25% | 6.667 / .679 / .209 | .731 / .630 / .302 |

EXACT-Q three arbitrary replacements keep the 14-bin Theil–Sen slope in [13/22,16/21]. Four allow unbounded slopes. Two suffice in the seven low bins.

## EXACT-Q
22 boxes, 24 leaves, five universal passes, two marginal witnesses, 15 violations, zero unknown. Expanding AeST K positive and fast c²=3/4 throughout k/Q₀∈[6,24], z∈[−1/2,0] at B=λ=1.
Cold baryon–AeST growth determinant stays negative on both boxes. No coupled finite Jeans zero there. Vacuum k(1+z)=√8 is a binding threshold. Constant-speed Jeans k_J(0)≈0.25036 Mpc⁻¹, knot enclosures of width 2⁻⁴⁸.
16², 32² and 64² centres miss negative Schur at (2.827,0). Endpoint grids catch it. Binary64 factored tests miss near-luminal and rounded vacuum/Jeans controls. NumPy flags the rounded vacuum endpoint.
C11/GMP 26,000 cells at 44,503 cells/s, peak 2,440 KiB. ASan and UBSan passed. CPU only, WEIGHTS=0.
Takeaway — Median fits limit some gross shifts. Survey dependence limits discrimination. Exact signs resolve boundary errors within the stated reductions only.
