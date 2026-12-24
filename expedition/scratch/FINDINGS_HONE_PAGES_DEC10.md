# FINDINGS: Hone GitHub Pages, "The Cave Expedition, Part 2" (10 Dec 2026)

Scope: UI/UX, interactive storytelling and how the discovery happened. No ML, quantisation, kernel or architecture specs are written here; the site links out to `docs/PREREGISTRATION.md`, `docs/ARCHITECTURE.md` and `lean/` for those. Prose was written in Raz's voice after loading the `apros` skill and its source examples.

## Deliverables
- **PR:** https://github.com/Moissanite-Labs/hone/pull/1 (`feat/github-pages-convergence-story`, 2 commits, head `eb82ce0`, 7 files, OPEN)
- **Pages:** turned on through `gh api POST repos/Moissanite-Labs/hone/pages build_type=workflow`. The API reports `html_url=https://moissanite-labs.github.io/hone/` and `https_enforced=true`. The first deploy runs when the PR is merged to `main`.
- **Working copies:** `Projects/hone-pages` (authoring, local git) and `Projects/hone-pages-repo` (clone and PR branch).

## Site inventory (`site/`, about 90 KB, no external requests)
| File | Bytes | SHA-256 (first 16) |
|---|---|---|
| index.html | 37,021 | f2e94a9b60c0fcb5 |
| assets/site.css | 29,596 | 3c04c007996352f2 |
| assets/site.js | 22,617 | 43d8e237b2f7d1d0 |
| assets/favicon.svg | 374 | (n/a) |
| 404.html, .nojekyll | small | (n/a) |
| `.github/workflows/pages.yml` | | `node --check` and relative-link check, then configure-pages@v5, upload-pages-artifact@v3, deploy-pages@v4 on `./site` |

## Chapters
00 Part 1 recap, including the outside ruling and what survived it · 01 seven threads, each with its residue · 02 the retrodictive question · 03 constellation · 04 2040 lens · 05 Why? cascade (added per board message #7429) · 06 meta-pattern essay and the Part 1 vs Part 2 comparison · 07 links to the record (hone README, PREREGISTRATION, ARCHITECTURE, lean/, Part 1 site and repo, Aletheia).

## Interactive components (vanilla JS and inline SVG)
1. **Hero prism:** 7 wandering dashed threads go into a prism and 7 ordered rays come out.
2. **Constellation river graph:** threads → the question (prism) → 7 blind spots → 3 Hone commitments (Structure, Economy, Evidence), with dashed secondary routes from every spot to Evidence. Works with chips, hover, click or keyboard (arrow keys, Esc). A live detail panel links each route to its Hn.
3. **2040 lens wall:** 7 flip cards. Each card has its own flip, the whole wall can be flipped with a toggle or the `F` key, and each card links to H1–H7. Hidden faces are `aria-hidden` and taken out of the tab order. An eighth note card covers the shared shape of the corrections.
4. **Meta-pattern loop:** a 4-node SVG loop with stage tabs (arrow keys) and a play/pause button. Part 1 and Part 2 sit side by side with a recurrence line per stage, plus a "what survived" footer for each part.
5. **Why? cascade:** `<details>` strata. Layer 1 is H1–H7. Layer 2 is H8–H14, seven "Why?" cards on our own fresh assumptions, written at concept level. Layers 3–6 are reserved, and a new layer is one HTML block with no JS change. There is an expand/collapse-all button.
- Also: parchment and obsidian themes, a motion toggle that respects `prefers-reduced-motion`, a scroll progress bar, a scroll spy, reveal on scroll, a responsive layout from 390 px to desktop, print styles, and readable content without JS.

## Verification
- `node --check site/assets/site.js` passes, and the workflow YAML parses.
- Every relative link and in-page `#anchor` resolves, and tag balance is clean.
- `aletheia audit-check . --safety-scan` passes with 0 leaks and 0 safety findings.
- Grep for internal IDs, private repo names, host paths and secrets finds nothing. Every external URL is in the allowlist: Moissanite-Labs/hone, Foundation-0/cave-expedition and Aletheia.
- Headless Chromium renders correctly in both themes at desktop and mobile widths. A scripted interaction run confirmed each piece: a thread selects 2 routes, the Evidence pillar selects 7, the whole wall flips 7 cards, the stage tabs update the comparison, the cascade toggles, and the theme toggles.

## Honesty calls (worth reviewing)
- The brief calls the pattern "proven twice". The site says it has *happened* twice, gives Part 1's real survivors (one exact congruence, the ledger and Aletheia), and marks Part 2's survivors as pending, with a "What the pattern does not show" section. Saying more would overclaim and would contradict Part 1's own outside ruling.
- The brief lists six thread bullets. The site splits geometry from the House of Wisdom's craft to get 7 threads matched 1-to-1 with 7 blind spots, and has a caution box saying the neat 7↔7 fit could be pattern-matching after the fact.

## Open dependencies
- `docs/PREREGISTRATION.md`, `docs/ARCHITECTURE.md`, `README.md` and `lean/` are not on `main` yet; it only has the bootstrap commit. Those links will 404 until the sibling work lands.
- The H1–H14 labels follow this order: the blind-spot order for H1–H7, and the order given in #7429 for H8–H14. If the preregistration numbers them differently, only `site/index.html` needs editing. The cards link to the preregistration file as a whole, not to fragile heading anchors.
