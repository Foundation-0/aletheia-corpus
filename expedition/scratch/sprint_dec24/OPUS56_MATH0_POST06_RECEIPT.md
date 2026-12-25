# Receipt: math0 blog post 06

- PR: https://github.com/Foundation-0/math0/pull/327 (OPEN, mergeable)
- Base: `content/blog-eim1-mathematical-patterns` = head of PR 326 (still open, `c51150148ae974fdd49645bb2319ff76f446aefc`). Merge 326 first, then point 327 at `main`.
- Branch: `content/blog-06-tusi-schur-clebsch-unity`
- Commit: `28d21f20bdfe182d894916305a7aedf0ae2e2be7` (live PR head = local commit, checked)
- Post: `content/blog/06-tusi-couple-incentre-cones-clebsch-cut-schur-quotients.md`, status `draft`, about 19 min
- Also changed: `content/blog/INDEX.md`, `scripts/test_heroes.js`, `scripts/test_build_blog.py`

## Figures (all new, `site/js/heroes/`)

1. `tusi-coupler`  2. `incentre-cone-defect`  3. `heptagon-join`  4. `clebsch-cut`  5. `woodbury-schur`  6. `quotient-lp-bridge`

## Checks

| Check | Result |
|---|---|
| `build_blog.py` | 6 posts, 29 figures, 0 warnings |
| `test_build_blog.py` | 36 tests OK (35 before) |
| `test_heroes.js` | 29 figures, 12,160 checks passed (8,948 before) |
| `verify_apros_gate.py --dupes`, live post | exit 0, 0 errors, 0 warnings |
| `verify_apros_gate.py --dupes`, live PR body | exit 0, 0 errors, 0 warnings |
| `verify_apros_gate.py --dupes`, `INDEX.md` | exit 0, 1 warning (its bullet list counts as one long paragraph; the base version has the same warning) |
| Headless Chromium, 1280 px and 390 px | 6 figures, taps and keys work in all, figure 1 stops out of view, 0 script errors, 0 KaTeX errors, no page overflow |

On a 390 px screen 12 display formulas are wider than the column and scroll inside their own box, which is the site's existing behaviour.

## Sources, each re-run on 24 or 25 December 2026

| Used for | Source | Commit | Names or numbers | Re-run |
|---|---|---|---|---|
| Couple, sphere | bayt-al-hikma main, `heritage-exact-operators/HeritageExactOperators.lean` | b6e008cddf75fcbd802c14f9efe248894749c5d3 | `tusi_planar_curl_annihilation`, `tusi_spherical_hippopede_obstruction`, `tusi_spherical_rotation_norm_preserved`; 288/3125 | Lean compiles |
| Date and place in the Tadhkira | bayt-al-hikma main, `polymath-lineage/BAYT_AL_HIKMA_POLYMATH_REPORT.md` | same | Ragep 1993, II.11; 1201-1274 | read |
| Sharaf al-Din's cubic | bayt-al-hikma PR 35, `studies/haytham-tusi-faulhaber-discriminant` | d662925047c65b70eb5b78f0dd5e252026e33291 | 4a^3 - 27x^2(a-x) = (3x-2a)^2(3x+a) | Lean and Python pass |
| Envelope | continuum PR 96, `studies/trace-one-gram-moment-envelope` | c454f27f7b2e44e430edb7ef456c625aed48bf33 | `envelope_trace_one`, `envelope_tight_iff` | Lean and 52 checks pass |
| Incentre square | incentre-lattices PR 138, `studies/cubic-gram-envelope-duality` | e9c9f5103c1e60b11e409287caa3e4d22902bb2b | r_k, D3 to -1/256, shares to 3/8, 3/8, 1/4 | 1,315 checks pass |
| `LiftedConeDefect` | definition PR 13, `studies/lifted-cone-defect-and-pr12-lifting` | ac3b686c86ec2a997def938944aa4de8c758ee27 | +669790, -261387886, -1, +9 | 295 and 5,933 checks pass |
| All clique numbers | math0 PR 314, `studies/weighted-spectral-turan-rank3/universal_all_omega` | cb552937d910743cadfef218e9b02415925641ad | 107/85050, `joinStrict`, `everyWidth`, 14 theorems with no axioms | Lean and Python pass |
| Clebsch 1/32 | math0 PR 314, `studies/odd-girth-uniform-bound-and-cut-redundancy/clebsch_2k2_cut_and_cone` | same | 8 of 40 edges, 480 tuples, 135/2816, 27/512, 215/4096, 11671/250000, U | Python passes |
| Schur determinant, congruence | continuum PR 95, `studies/kirchhoff-schur-foster` | ae71e3e3875c88677c3a04714adfe4a5977c9f83 | `schur_det`, `haynsworth_congruence` | Lean and 90,378 checks pass |
| Measurements | exact-obstructions PR 1, `ExactObstructions/SchurEig` | ca12e9708af590f9bee3cb88f80dfeed41bb9f16 | `gains_eq_det_ratio`, `best_score`, `best_is_max`, 124 theorems, 2648306/8281, 1002001/2001 | Lean and 30 checks pass |
| Faddeev-LeVerrier, d = 3, 4 | continuum main, `studies/caelis-sleep-resolvent` | origin/main | generating identity | Lean and Python pass |
| Reduced quotient | math0 main, `studies/reduced-quotient-inertia-equivalence` | origin/main | inertia of the reduced quotient | Python passes |
| Quotient LP | quotient-lp-bounds main, `README.md`, `PROOF.md`, `certificate.json` | 0b490a456caf0bb81157b758ef9528699796d906 | 155, 717/2, 80 | both checkers pass |
| Two loops | quotient-lp-bounds PR 22, `certificates/trio_quotient_dichotomy` | e72a6d697c65851fdf22eec8794f99249095ed05 | `two_loops_defeat_minimum` | Lean compiles |

## Things to know

- New in the post: a derivation of the incentre-square conductances, which PR 138 took as input. `test_heroes.js` rebuilds rounds 0 to 5 in exact fractions and agrees.
- The link from the couple to three shares is an identity (the trigonometric solution of a cubic). The post says it is not historical influence, and that no single theorem covers all six sections.
- Not in Lean, and labelled so in the post: Sylvester's law (so the inertia count), the heptagon graph construction and its spectrum, Faddeev-LeVerrier beyond d = 4.
- Open, and labelled so: n^2/25 for triangle-free graphs, and the unweighted three-eigenvalue question. erdosproblems.com refused an automated fetch, so "open" rests on the study report and on post 1.
- Eight linked studies are open PRs. `INDEX.md` lists them.

## CI

The repository's `build` check on PR 327 was still pending when this receipt was written. Run: https://github.com/Foundation-0/math0/actions/runs/51737825583
