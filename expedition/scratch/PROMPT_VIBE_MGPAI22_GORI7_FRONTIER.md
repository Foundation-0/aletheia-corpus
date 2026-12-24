# Stage-1 Frontier Probe: Gori Conjecture 1.9 Unequal Lengths (Outside 503/500) & n=8 Helix in `mgpai22/math`

Working directory: `$HOME/Projects/expedition`
Read-only portal tree: `$HOME/.cache/aletheia-work/mgpai22_math_portal/math-sprint/results/` (`gori-two/`, `gori-six/`, `gori-seven/`)

## Open Frontier Question (`gori-seven/README.md`)
`gori-seven` proves Gori's Conjecture 1.9 for `n = 7` connected segments in `d = 3` only when `503 * G^6 >= 500 * R^6` (and in `d = 4` when `503 * G^8 >= 500 * R^8`), explicitly stating:
> "Seven arbitrary lengths and the general conjecture remain unresolved by this draft."

## Goal (Exact-Operator Analysis & Exact-Q / Exact-Algebraic Verification — Stdlib Only!)
1. Inspect `gori-seven/README.md`, `gori-seven/REVIEW.md`, `gori-seven/checks/paths.py`, `gori-seven/checks/seven.py` (bounded slices), `gori-six/README.md`, and `gori-two/README.md` to extract:
   - The EXACT statement of Gori's Conjecture 1.9 for arbitrary positive lengths `(l_1, ..., l_n)` (is it the path-optimality conjecture, the cyclic/alternating ordering conjecture, and the exact closed-form upper bound formula?).
   - The EXACT source of the `503/500` constant in `gori-seven` (which inequality in `seven.py` / `seven4.py` / `GoriSeven.lean` creates the `503/500` bottleneck?).
2. Test TWO high-value questions via pure-stdlib exact rational/algebraic Python (ZERO floats in exact certificates; optional float exploration clearly separated and every candidate certified in exact `Fraction` / integer Gram determinants `det(G) = (d! * Vol)^2`!):
   - **(A) Extreme Unequal-Length Stress Test (`n = 5, 6, 7` in `d = 3`, `n = 7` in `d = 4`):**
     Test extreme length ratios well outside `503 G^6 >= 500 R^6` — e.g. `(10, 10, 10, 1, 1, 1, 1)`, `(100, 1, 1, 1, 1, 1, 1)`, `(10, 10, 1, 1, 1, 1, 1)`, `(1, 2, 4, 8, 16, 32, 64)` — comparing:
     (i) all non-isomorphic connected trees (paths, stars, spiders, double-stars, caterpillars, Y-trees) with exact integer/rational vertex coordinates & exact convex-hull 3D/4D signed simplex volumes, vs
     (ii) the Gori helical path benchmark AND the `gori-seven` upper bound `U(l)` and lower bound `L(l)`!
     Does ANY branched tree beat the best simple path for extreme unequal lengths (potential counterexample to path optimality!), OR does a path always win while ONLY the `503/500` algebraic slack breaks?
   - **(B) Exact Sharpness of the `503/500` Bottleneck & Exact `n = 8, d = 3` Helical Formula:**
     - Pinpoint the exact algebraic mechanism behind `503/500` in `gori-seven` and check whether a tighter exact quadratic/Gram-determinant weighting widens the provable `G/R` cone significantly beyond `503/500` (e.g. `10/9` or `2/1` or all lengths!).
     - Derive & verify in exact algebra over `Q(sqrt(2), sqrt(3))` the exact `n = 8, d = 3` connected unit-segment regular-octagon helix volume (`Vol_3(8) = ?`, exact rational / `Q(sqrt(2), sqrt(3))` minimal polynomial) and check if any branched 8-segment tree beats it!
3. Write a clean self-contained pure-stdlib verifier `$HOME/Projects/expedition/scratch/mgpai22_gori7_frontier/verify_gori7_frontier.py` (ZERO bare `assert`s, ZERO personal/home paths inside the script, `3x -I` clean) + certificate `$HOME/Projects/expedition/scratch/mgpai22_gori7_frontier/GORI7_FRONTIER_CERT.json` with `CERT_SHA256`.
4. Verify identical exit `0` under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
5. Write a concise `<=18`-line summary receipt to `$HOME/Projects/expedition/scratch/mgpai22_gori7_frontier_receipt.txt` with exact findings, exact `G/R` bottleneck analysis, exact `n=8` formula, any counterexample or tightening found, `CERT_SHA256`, and honest Law-4 novelty assessment!
