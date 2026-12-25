# Receipt: math0 blog post 08

- PR: https://github.com/Foundation-0/math0/pull/335 (OPEN)
- Base: `content/blog-07-spherical-contraction-dihedral-selectivity` (PR 331, `c9d581b4b199b8ace0754e6b99c3c0ab18de908a`). Merge 331 first.
- Branch: `content/blog-08-pushforward-moments-chirality-wy`
- Commit: `b15ff1e367931f6f5773e79e9eda5dcb95f152ae` (live PR head = local commit, checked)
- Added: `content/blog/08-pushforward-moments-chirality-blindness-and-block-reflections.md`, status `draft`, about 15 min
- Added: five figures in `site/js/heroes/`: `cauchy-binet-pushforward`, `faddeev-leverrier-resolvent`, `chirality-reflection-blindness`, `householder-wy-block`, `real-multiplier-obstruction`. Each is in the section that explains it.
- Changed: `content/blog/INDEX.md`, `scripts/test_heroes.js`, `scripts/test_build_blog.py`

## Differences from the brief's instructions

1. **Base branch name.** The brief's `...-dihedral-blocks-resonant-selectivity` doesn't exist. PR 331's branch is `...-dihedral-selectivity`. Its head is the SHA in the brief.
2. **Prose gate.** The skill folder has no `scripts/`. The gate used is the one the skill points to, `expedition/scripts/verify_apros_gate.py`.
3. **Python tests.** `python3 -I -B -m unittest scripts/test_build_blog.py` can't import the file, because `-I` takes the current folder off the path. The system Python also lacks the Markdown packages. In a venv, `-I -B scripts/test_build_blog.py` and `-B -m unittest scripts/test_build_blog.py` both pass.
4. **Commit message.** It has no co-author trailer, because that line names a model and the brief bans model names. PR 331's commit has none either.

## Where the post differs from the brief's mathematics

1. **`1/p!` belongs to the sum over ordered lists.** A sum over subsets has no such factor.
2. **`O(N^p)` to `O(N d^2)` counts terms.** For pairs it gains only when N > 2d^2 + 1. N = 1000, d = 3: 499,500 pairs against 9,000 products. Nothing was timed.
3. **The resolvent identity needs I + lambda S to be invertible.** The polynomial side and the rank-one rule don't.
4. **"Strictly requires one invariant and one equivariant factor" is too strong.** Blindness is proved for two plain-arrow factors. In 3D, an arrow paired with a cross product also flips the sign (paper argument, tested numerically).
5. **det M = 0 proves nothing.** Alternate corners of a 2 x 4 x 6 box are handed and give 0. A nonzero value does prove handedness.
6. **The u_1 = 0 failure has an exact size, 2 Re(tau_1).** So the T-rule survives a zero vector when Re(tau_1) = 0. The block form I - U T U* and unitarity aren't affected. The Lean example is off by 2, the figure by 4 (tau_1 = 2).
7. **Lean proves only H_1...H_r with upper-triangular T.** The reversed, lower-triangular form is a paper consequence, rebuilt independently in the tests.
8. **The real-multiplier limit is about one nonzero linear multiplier.** At lambda = 0 waits of 2 and 3 tie. A real 2 x 2 matrix gets past the limit, and x -> x^2 - 29/16 has the exact 3-cycle -1/4, -7/4, 5/4.
9. **Complex phase is needed for P >= 3 but isn't always enough.** At 60 degrees, a wait of 6 wins only from |lambda| of about 0.695 (numerical). At |lambda| = 1/2 a push at every step wins, 1.155 against 1.016.

## Checks

| Check | Result |
|---|---|
| `build_blog.py` | 8 posts, 39 figures, 0 warnings |
| `test_build_blog.py` | 38 tests OK (37 before) |
| `test_heroes.js` | 39 figures, 16,839 checks passed (13,685 before) |
| `verify_apros_gate.py --dupes`, post, live PR title, live PR body | exit 0, 0 failures, 0 warnings each |
| `verify_apros_gate.py --dupes`, `INDEX.md` | exit 0, 0 failures, 2 paragraph-length warnings |
| Leak scan of 781 added lines, PR title and body | 0 hits (home paths, internal IDs, model, vendor and CLI names, em dashes) |
| CI on the PR | `build` passed, `deploy` skipped, as on PR 331 |

The new tests found one real bug, now fixed: Figure 3 stopped drawing before its mirror animation ended, so the picture showed -22 while the text said -24.

## Headless Chromium on the built page, 1280 x 900 and 390 x 844 (touch)

278 checks, 0 failures, on the committed text.

| | Result |
|---|---|
| Console errors, uncaught exceptions, failed requests, KaTeX errors | 0 at both widths |
| Page overflow, before and after using each figure | none |
| Canvas sizes at 1280 | 818x419, 818x528, 818x454, 818x454, 818x454 |
| Canvas sizes at 390 | 390x574, 390x574, 390x542, 390x557, 390x557 |
| Every button and slider, and the arrow keys | work on all 5 figures at both widths |
| Clicks or taps on the canvas | work on 4 figures. Figure 3 is dragged instead, also checked |
| Figure 5 pauses by button and out of view | yes, at both widths |

- The pixel reads of the check itself make the browser log performance warnings. They were filtered out there. A separate pass without pixel reads, which scrolls the page and presses every button, logged no message of any kind.
- Frame rate for Figure 5 at 1280 was 42 and 35 per second in early runs and 4 to 6 later, when other jobs had the machine at load 24 to 27. Post 07's Figure 5 was equally slow then. Script time was 16 ms per second at 1280 and 82 at 390 in the final run. There was no measurement on an idle machine or a real phone.

## Sources, re-run on 25 December 2026

| Source | Result |
|---|---|
| `opus56_cauchy_binet_faddeev_lean/` (PR 330, `bf1be7c7`) | build (cached), axiom audit, 8 kernel replays, oracle in 3 modes, checksums: all pass. 837 exact checks |
| `opus56_householder_wy_escapement_lean/` (PR 332, `49de7547`) | build (cached), axiom audit, 7 kernel replays, oracle in 3 modes, checksums: all pass. 2,871 exact checks for each of 3 seeds |

The local study folders differ from the two PRs only in README, PROOFS and SHA256SUMS. All 28 Lean names quoted in the post exist.
