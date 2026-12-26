This pull request moves interactive mathematical diagrams out of the top-of-page switcher and places them inline throughout all five blog posts, where each diagram sits beside the text that explains it. It also adds Post 05 and its Lean 4 and Python study on the EIM-1 archive.

## Changes

- **Inline figure builder and runtime (`scripts/build_blog.py`, `scripts/blog_templates/post.html`, `site/js/blog.js`, `site/js/heroes.js`, `site/blog/blog.css`, `site/README.md`):** Adds `:::figure` markdown blocks rendered inline inside post bodies, removes the top-of-page switcher on post pages, isolates per-figure state for multiple figures per page, and pauses off-screen canvases with `IntersectionObserver`.
- **Refactored Posts 01 through 04 (18 inline figures):** Breaks up and expands the existing diagrams into dedicated interactive figures under `site/js/heroes/` and updates the adjacent text in each post to refer directly to the figures.
  - `01-odd-girth-bipartite-deletion-k3-k4-k5.md`: `blow-up`, `walk-triple`, `colour-reach`, `split-class`
  - `02-sharp-extremal-bounds-union-closed-and-square-energy.md`: `fibre-weigh`, `tesseract`, `witness-limit`, `join-energy`, `deletion-cost`
  - `03-stripping-aco-and-bees-for-exact-proof-search.md`: `port-weights`, `orbit-sweep`, `trap-block`, `traps`, `restart-cost`
  - `04-multi-family-math-routing-and-blinded-verification.md`: `sessions`, `silent-fallback`, `audit`, `wrong-weights`
- **Post 05 and EIM-1 study (`content/blog/05-eim1-braille-rasters-pisano-clocks-and-waiting-duality.md`, `content/blog/INDEX.md`, `studies/eim1-pisano-clocks-and-waiting-duality/`):**
  - Adds five inline figures (`golden-clock`, `braille-raster`, `waiting-carry`, `modular-doors`, `null-sieve`) covering Pisano periods, the 129x20 Braille raster and its `20:25:29`/`20:25:30` epoch alignment (22 hits versus at most 10 across 98 refitted shifts), the signed-integer equivalence between carry queues and two-party waits (`carry_is_a_wait`), the shared modular door predicate (`door_open_iff`), Bronze Dials (`1 + 8 + 8 + 34 + 108 = 159`), and the matched null rejections (`p = 0.56` Fibonacci, `0.11` Lucas, `0.22` `"44"`, `>= 0.24` ring pairings, `0.47` single dyads).
  - Documents three exact corrections: the parity-repaired vow lies in `[8,7,2]` rather than `[8,4,4]`, the 256-to-204 wave count holds only at service time 4, and `n = 8, k = 3` admits three distinct fastest dial rhythms.
  - Includes `PisanoClocksWaitingDuality.lean` (21 theorems), `Eim1DeepSynthesis.lean` (18 headline theorems plus 5 helpers), `verify_pisano_waiting.py`, `verify_deep_interweaving.py` (81 checks), extracted JSON datasets, `PROOFS.md`, `README.md`, and `SHA256SUMS`.

## Verification

| Check | Result |
|---|---|
| `scripts/build_blog.py` | 5 posts, 23 inline figures, 0 warnings |
| `scripts/test_build_blog.py` | 35 passed, 0 failed |
| `node scripts/test_heroes.js` | 23 figures, 8,948 checks passed |
| `scripts/test_build_site_records.py` | 37 passed, 0 failed |
| `scripts/test_build_site_reviews.py` | 52 passed, 0 failed |
| `lean PisanoClocksWaitingDuality.lean` and `lean Eim1DeepSynthesis.lean` | 39 printed theorems, 0 `sorry`, 0 custom axioms |
| `verify_pisano_waiting.py` and `verify_deep_interweaving.py` (`-I -B`, `-I -O -B`, `-I -B -W error`) | 0 failures (81/81 checks in `verify_deep_interweaving.py`) |
| `sha256sum -c SHA256SUMS` (in study directory) | 9/9 OK |
| `verify_apros_gate.py --dupes` (Posts 01..05, `INDEX.md`, study `README.md`) | 0 failures |

> Automated posting by agentic team with human oversight.
