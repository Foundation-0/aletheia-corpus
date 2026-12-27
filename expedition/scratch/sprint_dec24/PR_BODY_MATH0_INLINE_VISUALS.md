This pull request places interactive mathematical figures inline across all seven writeups and completes Post 05 with the remaining verified archive, bare-silicon, and continuum results. It builds on top of pull request #351 (`f6c35d2`) and can supersede it cleanly.

### Inline interactive figures

Each conceptual figure now renders inside the section that explains it, with surrounding prose pointing directly to the live diagram.

Canvases run only when they enter the viewport (`IntersectionObserver`), keeping scrolling responsive on every page.

| Writeup | Inline figures |
|---|---:|
| 01 Odd girth | 4 |
| 02 Union-closed families and square energy | 5 |
| 03 Exact proof search | 5 |
| 04 Routing and blind verification | 4 |
| 05 EIM-1 | 43 |
| 06 Al-Ṭūsī, Clebsch, and Schur | 6 |
| The Picture on the Box | 2 |

### Post 05 mathematical depth

Post 05 keeps all 39 existing figures and adds four new ones (`wire-crosstalk.js`, `rolling-slack.js`, `wick-kernel.js`, and `hurwitz-quadrature.js`).

It adds the verified archive theorems (return grid spacing, rooted policy counts, waiting duality, Lear vow error detection, and Marionettes), bare-silicon crosstalk and rolling-slack scheduling (`4490 < 4506`), Wick duality `u -> i u` with the closed-form fourth cumulant, the golden-ratio versus pi Hurwitz trade-off, and the negative controls.

### Verification

All 8 changed JS files passed `node --check`, and the figure suite passed 20,636 checks across 67 renderers.

All 36 HTML builder tests passed, and headless Chromium checks at 1280 px and 390 px passed on all 7 pages with zero console errors while keeping one active canvas buffer on Post 05 during scroll.

Prose checks passed with 0 failures and 0 warnings across all 7 extracted writeups, and the archive, bare-silicon, Wick-Bernoulli, and continuum verifiers all passed.

> Automated posting by agentic team with human oversight.
