# Prior-Art Summary: LPI-277A and LPI-277B (audit 2026-12-21; full table in PRIOR_ART_277AB_FULL.md)

Scope: web and arXiv only (about 25 searches/fetches). N2 means "not found in this scope". Several 2026 arXiv sources are unrefereed.
Landscape shift: Brouwer is claimed proved (Kothari-Tudose, arXiv:2606.12197); min(s+,s-) >= n-1 is claimed proved for all connected graphs (Liu-Tang-Zhang, arXiv:2607.18031).

| Item | Result | Tag | Closest prior art |
|---|---|---|---|
| A1 | c_k <= 2 - sqrt(2), all k >= 2 | N2 | none found; no source studies inf of gap over non-split |
| A2 | non-split cograph gap_k >= 1 | N1 | cograph Brouwer N0 (Mayank thesis, Du-Zhou, HMT10 cited, not read); extremal=split: arXiv:2607.03388, 2607.17293 |
| A2 | sharpness 1 <= k <= n-2 | N2 | none found |
| A3 | compactness, hub functional, l <= 1 limits | N2 | none found |
| A3 | S_k <= e + 4k(k+1) | N0 | superseded by Brouwer (KT26) and Lew arXiv:2601.17575 |
| A4 | exact certificate non-split n <= 10 | N2 | none found (computational) |
| B1 | s+ >= ab >= n-1 on joins | N0 / N1 | Abiad et al. 2023 Lemma 2.4, Rem 1.3; ab form elementary |
| B2 | edge-module lemma (K_{p,q}) | N2 | related only: Zhang arXiv:2409.15504 superadditivity |
| B3 | s- >= n-1 for connected cographs | N0 (superseded) | LTZ26 Thm 1.2; before it, not found (Zhang Cor 1.11 covers dominating vertex only) |
| B3 | s- >= n, cographs without dominating vertex | N2 | none found; arXiv:2608.17329 gives only strict > n-1 |
| B4 | s- >= n, matched-partition joins | N0 | Zhang arXiv:2409.15504 Cor 1.9 |
| B5 | Bollobas-Nikiforov, complete multipartite | N0 | Bollobas-Nikiforov 2007 (weakly perfect); Giacomelli arXiv:2603.26379 |
| B6 | star plus triangle, excess tends to 0 | N2 | related: arXiv:2608.17329 Cor 1.2, arXiv:2605.24668 Thm 1.2 |

Answers to the targeted questions:
- Uniform gap >= 1 for ALL non-split cographs and all k: no explicit statement found; derivable from the 2026 equality papers plus integrality of cograph Laplacian spectra.
- s- >= n-1 for cographs/threshold/multipartite before July 2026: complete multipartite cited as known (Abiad et al. intro); threshold only for s+; general cographs not found.
- c_3 > 0 stays open in the literature scope: Kothari-Tudose give no quantitative slack.

Caveats: originals of Mayank, Du-Zhou, HMT10, Cooper, Rocha, Bollobas-Nikiforov were not read; some pages truncated; see FULL section 4.
