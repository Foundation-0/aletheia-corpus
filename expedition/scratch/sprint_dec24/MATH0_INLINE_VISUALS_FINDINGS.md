# Math0 inline figures and EIM-1

Branch: content/blog-inline-visuals-and-eim1-complete
Commit: 32e310b9591a8011347659cac99b7fea59635c4f
Base: f6c35d237924c8d6a30e799e9e7bdcb716f1c911
Worktree: math0_inline_visuals_wt

| Post | Inline figures |
|---|---:|
| 01 Odd girth | 4 |
| 02 Union-closed families and square energy | 5 |
| 03 Exact proof search | 5 |
| 04 Routing and blind verification | 4 |
| 05 EIM-1 | 43 |
| 06 Al-Ṭūsī, Clebsch and Schur | 6 |
| The Picture on the Box | 2 |

- JS: eight changed files passed node --check. The figure suite passed 20,636 checks across 67 renderers.
- HTML: 36 builder tests passed. [The verification script](math0_inline_visuals_check.py) checked markup, registrations, accessible labels, section references and all original figure anchors.
- CPU-only Chromium at 1280 and 390 px passed all seven pages with zero console errors or uncaught exceptions. Post 05 retained one canvas buffer at a time during the scroll check.
- Prose: verify_apros_gate.py --dupes --strict returned 0 failures and 0 warnings on seven extracted writeups. The internal-ID, host-path and em-dash sweep passed.
- Maths: Stage 1B replay matched the sealed output across 10 suites. The silicon, Wick-Bernoulli and continuum audit verifiers passed.
- [SHA256SUMS](MATH0_INLINE_VISUALS_SHA256SUMS): 20 entries verified. Manifest SHA-256 d6da332070907cf153b80168fe02d781f2167004f2a6ee72c4e20f138b21be6f.

## Summary

Post 05 keeps all 39 original figures and adds four for crosstalk, rolling slack, Wick duality and the Hurwitz trade-off. Figures start near the reader and their clocks run only in view. The worktree is clean and the commit is local.
