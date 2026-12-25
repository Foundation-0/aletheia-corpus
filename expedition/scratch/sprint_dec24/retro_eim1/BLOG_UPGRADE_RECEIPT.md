# Blog upgrade receipt: math0 post 05 (2026-12-25)

- Commit `7c81241707d2928311dafc5b94d57cf371c1125f`, branch `content/blog-eim1-lossless-math-upgrade`. Not pushed, no PR opened.
- 25 files: the post, `content/blog/INDEX.md`, `scripts/test_build_blog.py`, `scripts/test_heroes.js`, `site/js/heroes.js`, and 20 new `site/js/heroes/` files: batch-waves, block-cost, context-phase, cost-tree, darwin-grid, dial-states, gini-curve, glass-stage, lag-map, late-return, lear-cube, letter-lens, name-arcs, queue-fiber, queue-price, relay-map, return-grid, theme-flow, vow-decoder, who-waited.

| Gate | Result |
|---|---|
| lossless_coverage_gate.py | PUBLISHED_MATCHED=52 EXPLICITLY_ACCOUNTED=41 SILENTLY_DROPPED=0, exit 0 |
| verify_apros_gate.py --dupes, post | 0 failures, 0 warnings, exit 0 |
| verify_apros_gate.py --dupes, PR body | 0 failures, 0 warnings, exit 0 |
| node --check | 57 of 57 page scripts parse |
| build_blog.py | 6 posts, 49 figures, no warnings; output is git-ignored |
| test_build_blog.py / test_heroes.js | 36 tests OK / 49 figures, 14,151 checks |
| Hygiene scan of the diff | No home paths, internal IDs, model or vendor names, or secrets |

Accounting: 34 rows OUT_OF_SCOPE (web assets, table headers, drafter engineering); 7 mixed rows DEFERRED, maths published and drafter part left for an ML write-up that does not exist yet.

Corrections made in this pass:
- Second-dip example was false (lengths 1 and 2 beat 32). Now independent voices, p = 3/20: a doubling search stops at 4, 64 is better. The upstream `queue.part.md` and `ASTRA_STAGE1B_BEYOND_CORPUS.md` still say the optimum is 32.
- PR 325 holds 15 theorems. Its own description still says 13.
- Common-direction figures 0.371, 0.757, 0.704 have no saved output and did not repeat. The post prints 0.386, 0.839, 0.706.
- 18 figures stood before their first link; the text now leads into each one.
