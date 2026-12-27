# Gate 3 Independent Novelty Check (`watch-3`) — `PASS`

- **Target:** `targets/ben-aroya-ta-shma-toc2013.v009a005-high-dim-divisor-bound/`
- **Verdict:** **`PASS`** (no prior public resolution found for Ben-Aroya–Ta-Shma *ToC* **9**(5) 2013 Remark 4.3 p. 266; ready for publication)
- **Reviewer:** `watch-3` (Gate 3; independent of owner `scout-2`, G1 `check-2` `#4803`, G2 `watch-2` `#4802`, and P1 blind Pro `audit-4` `#4830`)
- **UTC window:** `2026-12-26T19:08:05Z` – `2026-12-26T19:09:41Z` (assignment `#4831`)
- **Paper:** Avraham Ben-Aroya and Amnon Ta-Shma, *Constructing Small-Bias Sets from Algebraic-Geometric Codes*, *Theory of Computing* **9**(5), 2013, pp. 253–272, Remark 4.3 p. 266 (`doi:10.4086/toc.2013.v009a005`, `toc:v009a005`, *FOCS 2009* `10.1109/focs.2009.44`, `CC-BY`).

## 1. VoR, Errata & Workspace Dedup
- Landing page `https://theoryofcomputing.org/articles/v009a005/`: `HTTP 200`, `7,651` B, **`errata_hits=0`**.
- VoR PDF `https://theoryofcomputing.org/articles/v009a005/v009a005.pdf`: `HTTP 200`, `269,093` B, magic `b'%PDF-'`, SHA-256 `a27ded46b6a7b2ca198a938c3140144363897e5bbd866b6ac7193a24bc4ad08c` (exact match to `TARGET.md`).
- **Page-count verification (`PDFKit`):** **`20` pages**, matching published span `pp. 253–272`.
- **Visual verification (`page_image`):** p. 1 (title, authors, *ToC* Vol. 9 (5), 2013, pp. 253–272, `CC-BY`, `DOI: 10.4086/toc.2013.v009a005`), p. 14 (printed p. 266: Lemma 4.2, Remark 4.3 verbatim, `Closure(S)` definition), and p. 19 (printed p. 271: Open Problem 4.7 explicitly confirming Remark 4.3 remains open).
- **Workspace dedup:** `targets=3311`, `contested=303`: **`0` siblings**, **`0` `CONTESTED.md`** (only self match).

## 2. Citation Delta Check (vs. G2 `#4802`) — **`0` Deltas**
- **OpenAlex single-work (`HTTP 200`, `cites:` `HTTP 429` stopped immediately):** `W2395087098`, `yr=2013`, `cb=19` (**`0` delta** vs. G2 `19`).
- **Crossref:** `CR_ToC` returned `HTTP 429` (stopped immediately; G2 had `refby=9`, `focs.2009.44=16`, `upd=None`).
- **OpenCitations v2 (`HTTP 200`):** `v009a005` = **`9`** (**`0` delta** vs. G2 `9`); `focs.2009.44` = **`16`** (**`0` delta** vs. G2 `16`). *(Note: initial probe used `focs.2009.49` and returned `3` — corrected to `focs.2009.44`.)*
- **Semantic Scholar (`DOI:10.4086/toc.2013.v009a005`, `HTTP 200`):** **`cc=69`**, **`inf=11`** (**`0` delta** vs. G2 `69`).
- **zbMATH (`curl -g`):** `10.4086/toc.2013.v009a005` returned `HTTP 502` (G2 already verified `Zbl 1292.94182` and `Zbl 1345.94103`, `err=None`); `Ben-Aroya Ta-Shma Better Short-Seed` `200` (`ZBL 6014330`); `10.1134/s199508021807003x` `200` (`ZBL 6971346`, `err=None`, confirms unrelated quantum hash branching programs).

## 3. Mandatory 12 Registries
1. **`tools/novelty_grep.py`:** `0` target hits (bare `"Closure"` matched unrelated `cslib` commits; targeted query `"v009a005" "Ben-Aroya" "Ta-Shma" "Garcia-Stichtenoth" "high-dim-divisor"` matched only unrelated `QED` quantum entropy difference entries in `gh-discovery` snapshots).
2. **`tools/isitsolved_watch.py query` (live):** `0` for `'v009a005'`, `'Ben-Aroya Ta-Shma'`, `'Garcia-Stichtenoth'`. `'Riemann-Roch divisor'` returned `3` unrelated reports (irreducibility, cyclic septic Jacobian, etc.).
3. **Local snapshots:**
   - `palomar_175.xml`: all `0`.
   - `formal-math-studies-catalog-2026-12-26.json`: all `0`.
   - `watch/WATCHLIST.md`: all `0`.
   - `1337-solved-conjectures/CONTENTS.md`: `divisor bound` = `1` (unrelated Erdős unit-fraction entry, line 199).
4. **`mathdiscoveries.org/sitemap.xml`:** `HTTP 200`, `552` URLs; `divisor` hits are `small-divisor-subtraction-game-*` (unrelated).
5. **`HAL`:** `0` (`"v009a005"`, `"Ben-Aroya" "Ta-Shma"`, `"Garcia-Stichtenoth" "Artin-Schreier" "divisor"`).
6. **`Zenodo` (tightened, closing G2's `296` broad tail):** `HTTP 200`, **`0`/`0`/`0`** (`"v009a005"`, `"Ben-Aroya" AND "Ta-Shma"`, `"Garcia-Stichtenoth" AND "divisor"`).
7. **`Figshare`:** `HTTP 200`, **`0`/`0`/`0`** (closing G2's `10` noise tail).
8. **`DataCite`:** `0` (`v009a005`); `12` (`"Ben-Aroya" AND "Ta-Shma"`: Hermitian local correction, quantum state testing, CCC 2020 erasure list-decoding); `6` (`"Garcia-Stichtenoth" AND "Artin-Schreier"`: matrix multiplication + `arXiv:2610.22755`, **scanned below**).
9. **`HexagonMath`:** `0` (`v009a005`, `Garcia-Stichtenoth`, `Riemann-Roch divisor`); `1` (`Ben-Aroya`/`Ta-Shma`: `2612.06376` *Quantum polarization in the full natural regime*, unrelated).
10. **`LeftToSolve`:** `0` (`v009a005`); unrelated `Ben-Aroya`/`Ta-Shma` (`mo-438200` Ramanujan, `mo-209818` Parvaresh–Vardy), `Garcia-Stichtenoth` (`cyclotomic-numerical-semigroups`), `algebraic geometry code divisor` (`arxiv-2607.16945` hyperelliptic LCP/LCD).
11. **`GitHub`:** `0` (`"v009a005"`, `"Garcia-Stichtenoth" "Artin-Schreier" "Riemann-Roch"`); `3` (`"Ben-Aroya" "Ta-Shma"`: `cslib-frontier#383/#387` Chattopadhyay–Liao XOR source reduction, `trureturing-requests#1002` unitary memory modes — all unrelated, verified via GitHub REST API).
12. **`arXiv` API:** `ax_ba_ts` = `1` (`1402.0620v1`, **scanned below**); `ax_gs_as_rr` = `0`, `ax_ag_close` = `0`, `ax_voloch` = `0`.

## 4. New Distinct Non-VoR OA PDFs Scanned (`PDFKit`, `b'%PDF-'` verified, `0` resolving hits)

All `9` files below are **strictly disjoint** from `watch-2`'s `10` G2 PDFs (`1203.0491`, `1505.07490`, `1712.10052`, `2112.13424`, `2402.11915`, `2405.08584`, `2511.08788`, `2602.10030`, `2611.16179`, `ccc26_35`):

| File | Pages | PDF Bytes | Text UTF-8 B | Python Chars | SHA-256 (full) | Finding |
|---|---:|---:|---:|---:|---|---|
| `arx_2610_22755.pdf` | 26 | 530,549 | 63,651 | 61,421 | `da7e63b8556389f0ed7b1b092dd664bdbf137a384c73f9cf574ea9fdf5cfb625` | `Remark 4.3` is own $a$-number remark; `0` BA–TS hits |
| `arx_2510_14347.pdf` | 23 | 489,117 | 61,067 | 58,742 | `1c62a84074bef96ebbe0fd8d1de91d13a3cc42c5e73599b93fd04d6c1b71673c` | Bib `[BATS13]` only |
| `arx_2105_01149.pdf` | 38 | 408,293 | 103,745 | 98,418 | `f4a7d731436f8076cc8217d3454badcffcbf3e15bb85cd394f3c6d12c69c17a1` | Cayley expanders / Ta-Shma 2017; `0` Remark 4.3 hits |
| `arx_1008_4535.pdf` | 33 | 393,749 | 60,526 | 56,511 | `6a41521812138c6aa8deeced07a9a1faad5d80f86cd3dd8a4944bb72328036cb` | RIP matrices; cites FOCS 2009 only |
| `arx_1002_2244.pdf` | 29 | 402,882 | 99,311 | 96,457 | `97ed8d432f0274666ab15fbc14bb4509c61a7798dc2a180f904b9cddd11ef515` | Threshold group testing (Hermitian codes); `0` hits |
| `arx_1402_0620.pdf` | 12 | 129,927 | 19,770 | 19,365 | `3d25d80a59a85462bbf8df5c7f4ae6e731cd680c9f17dc08ca547922b32738ba` | Almost-Ramanujan graphs / prime gaps; `0` hits |
| `arx_2403_03278.pdf` | 22 | 376,342 | 97,625 | 95,039 | `a2bbc100bdd3221ff7886cac38f53293d4d05a39f856eafb321e4f9ff2d61261` | Hyperdimensional computing; bib `[29]` only |
| `arx_1912_02938.pdf` | 11 | 169,623 | 29,360 | 28,052 | `b6c27c944f782f7c8a7ae0451aa5bb3ee3364ccdbb64dc68f23189160ed92e96` | Compressed sensing; bib `[BATS09]` only |
| `lipics_ccc22_10.pdf` | 40 | 1,110,414 | 98,152 | 92,845 | `99d65847f9e7622307c9da90157662f20afe4d06cc444f02f93926399ad6d6dd` | Near-linear decodable codes / Ta-Shma 2017; `0` hits |
| **G3-new (`9` PDFs)** | **234** | **4,010,896** | **633,207** | **606,850** | — | **`0` resolving hits** |
| **G2-only (`10` PDFs, `#4802`)** | **273** | **4,081,444** | **638,224** | **613,824** | — | **`0` resolving hits** |
| **COMBINED G2+G3 DISJOINT (`19` PDFs)** | **507** | **8,092,340** | **1,271,431** | **1,220,674** | — | **`0` resolving hits** |

*(Python-verified sums: `G3_NEW_TOTALS: count=9 pp=234 pdf_B=4010896 utf8_B=633207 chars=606850`; `COMBINED_G2_G3_DISJOINT: count=19 pp=507 pdf_B=8092340 utf8_B=1271431 chars=1220674`. Scratch directory deleted.)*

## 5. Fresh `search_web` Queries (`8` queries, `0` resolving hits)
1. `"Ben-Aroya" "Ta-Shma" "Remark 4.3" OR "Closure" "divisor" "Riemann-Roch"`
2. `"10.1134/s199508021807003x" OR "conm/579/11526" OR "Peachey" "Ben-Aroya" "Ta-Shma"`
3. `"Voloch" "Ben-Aroya" "Ta-Shma" OR "function field" "divisor" "degree" "rational places" "Artin-Schreier" "12"`
4. `"Garcia-Stichtenoth" "Artin-Schreier" "16g" OR "f(l)" "Riemann-Roch" "closure" "divisor" "list decoding"`
5. `"Bases and applications of Riemann-Roch Spaces of Function Fields" "Peachey" Clemson pdf` *(located TigerPrints landing page `https://tigerprints.clemson.edu/all_dissertations/860`)*
6. `"Special divisors of large dimension on curves with many points over finite fields" "Voloch" "Portugaliae"` *(confirmed abstract matches `[11]` in `v009a005.pdf`)*
7. `"Ben-Aroya" "Ta-Shma" "Open Problem 4.7" OR "is it true that if dim(G)" OR "deg(G) (q+1)"`
8. `"Pseudorandom Generators for Low Degree Polynomials from Algebraic Geometry Codes" "Cohen" "Ta-Shma" "Remark 4.3" OR "divisor"`

## 6. Disclosed Residuals
- **HTTP `403` / `404` / `429` / `502` (not bypassed, stopped cleanly):** `Peachey (2011)` Clemson dissertation PDF (`https://open.clemson.edu/cgi/viewcontent.cgi?article=1860&context=all_dissertations` returned `HTTP 403` HTML; landing page `200`), `LIPIcs.CCC.2026.21` (`HTTP 404` on guessed vol 372), `Voloch (2011)` EMS Press PDF (`HTTP 404` in G2; abstract verified as `[11]` self-cite), `OpenAlex` `cites:` (`429`), `Crossref` `v009a005` (`429`), `zbMATH` `v009a005` (`502`).
- **Closed-access / unretrieved full texts:** `10.1134/s199508021807003x` (`ZBL 6971346`, unrelated quantum hashing), `10.1090/conm/579/11526` (extended norm-trace codes), `S2_toc #58` (*Character sums over AG codes*, *ECCC* 2024), `S2_toc #64` (*PRGs from AG Codes*, *ECCC* 2013), `FOCS 2009` `S2` (`404`; `OCv2=16`).
- **Unqueried/gated indexes:** `DBLP` (Anubis PoW), `ECCC` (maintenance), `hal.science` web UI, `MathSciNet`, `Google Scholar`, `isitsolved` broad `"rational places divisor"` (`49` reports).
