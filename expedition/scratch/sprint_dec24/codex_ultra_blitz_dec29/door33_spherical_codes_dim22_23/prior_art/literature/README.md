# Prior-art checks for dimensions 21–24

The [source manifest](sources.csv) records the UTC request and completion times, effective URLs, byte counts and SHA-256 digests of the HTTP response bodies. HTML and table metadata are included. PDF and Crawford README rows record the copies examined without redistributing them. For the locally compressed JSON the digest and length apply after decompression. This is a targeted review of the requested sources and relevant references found through the table and arXiv. It cannot establish priority over every unpublished or unindexed code.

## Scope of the tables

* [N. J. A. Sloane, with R. H. Hardin, W. D. Smith and others, Tables of Spherical Codes](https://neilsloane.com/packings/) has systematic comparisons for dimensions 3–5. In the [pinned Part 2](sloane.html#DIM21), the lists for dimensions 21, 22 and 23 are empty. Dimension 24 lists the 196,560 Leech minimal vectors. An empty list supplies no benchmark.
* [Henry Cohn, Table of spherical codes, MIT archive](https://dspace.mit.edu/handle/1721.1/153543) is the requested citation for the [live table](https://spherical-codes.org/). Its displayed cosines are upper bounds rounded upward. At an omitted size, deleting points of a larger code in the same dimension yields an upper bound on the best achievable cosine. Such an inherited comparison should identify the actual source size.
* The [pinned table](../cohn.html#22-79) gives Ericson and Zinoviev's orthogonal pole extensions at [22,79](https://spherical-codes.org/code/22/79) and [23,102](https://spherical-codes.org/code/23/102), with exact 1/12 and 1/11, both flagged as suboptimal. Their ceilings are 0.083333333334 and 0.090909090910. Reproducing either fraction beats the written decimal but makes no geometric improvement. At [22,80](https://spherical-codes.org/code/22/80), compare with Cohn's root of $550x^3-410x^2+66x-3$ near 0.086876541301. The [table's upload rule](https://spherical-codes.org/upload-code) requires a strictly smaller twelve-place ceiling, including inherited benchmarks.

## Published constructions and upper bounds

| Source | Relevance |
|---|---|
| [Ballinger, Blekherman, Cohn, Giansiracusa, Kelly and Schürmann, 2009](https://arxiv.org/pdf/math/0611451v3), Table 1 and §3.7 | The catalogue includes Higman–Sims (22,100,1/11), McLaughlin (22,275,1/6), the 552 signed points on 276 lines in dimension 23 at 1/5, (23,4600,1/3) and the Leech shell. The authors describe a 100-point facet of the 552-point configuration. Their energy study covers selected packings. |
| [Boyvalenkov et al.](https://arxiv.org/pdf/2211.00092v2), §3.5 | The Golay construction of the 1 + 22 + 77 Higman–Sims code with inner products −4/11 and 1/11 is known. |
| [Cohn, de Laat and Leijenhorst, 2024, revised December 2026](https://arxiv.org/pdf/2403.16874v2), Tables 1.1–1.2, Theorems 1.1 and 1.3, Appendix A | The 77-point M₂₂ graph code has intrinsic dimension **21**, inner products −3/8 and 1/12, and is unique up to isometry at the optimum. Their three-point bound is sharp here. The two-point bound in Table A.1 is 86.3902… for the size at 1/12. The optimality theorem for 77 points does not transfer to dimension 22 by adding a coordinate. |
| [Ma et al., 2025, revised September 2026](https://arxiv.org/pdf/2511.13391v5), Table 1 and Theorems 1–2 | The 567-point code in dimension 21 at 1/4 and the 352-point code in dimension 22 at 1/5 have optimality results **under the stated inner-product restrictions**. In particular, restricting to −1 and ±1/5 matters for the latter. |
| [Borodachov et al., 2025, revised October 2026](https://arxiv.org/pdf/2512.25037v2), Table 1 and §§5.2–5.6 | The polar configurations attached to the Leech sections, including the 552-point code and symmetrized Higman–Sims code, are established constructions. Polar potential optimality is a separate question from minimizing the largest off-diagonal inner product at arbitrary sizes. |
| [Vahteristo, 2026](https://arxiv.org/pdf/2610.19988v1), data availability and Table B1 | The combined table was submitted to Cohn. Its historical baseline was 2 August 2026. Examples with exact certificates include (21,78,13/145) and (24,52,1/22). See the numerical screen below. |

Constructing a code shows feasibility, hence a **lower** bound on its attainable size at that cosine. An LP or SDP upper bound requires its own proof. As a cross-check for the known (22,100) case, take $f(x)=(x+4/11)^2(x-1/11)$. It is nonpositive on $[-1,1/11]$. In the dimension-22 basis $1,x,(22x^2-1)/21,(24x^3-3x)/21$, the coefficients are $(45/2662,185/968,147/242,7/8)$. The Delsarte quotient $f(1)/f_0$ equals 100, so the known code already meets this bound.

## Numerical prior-art screen

[Ilmari Vahteristo, Three tables of spherical codes, 2026](https://doi.org/10.5281/zenodo.23270586) publishes a combined table that keeps the best result across runs. Its [data dictionary](vahteristo-README.md) states that the reported cosine was computed in double precision. The archive licenses the coordinates and cosine values under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and excludes Cohn's public fields from that grant. The stored JSON is losslessly compressed. No individual coordinate ZIP was needed for this historical screen.

Two additional unchanged ledgers, [Arhan Canli's 2026 submission manifest](https://github.com/arhancanli/quantavane-spherical-codes/blob/main/codes/MANIFEST.tsv) and [Chance Kremer's 9 December 2026 certified ledger](https://doi.org/10.5281/zenodo.25018945), are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The corresponding fields are `uploaded_max_cos` and `certified_upper`. [Joseph Ryan Crawford's public project](https://github.com/jrc-exp/spherical-codes-records) already describes refining published configurations and checking the resulting scores exactly. The general method therefore has prior art. The screen uses Cohn's published values for Crawford's entries. It does not purport to compare unpublished runs.

Run `CUDA_VISIBLE_DEVICES="" python -I -B prior_art/literature/screen.py` from the project root. The script compares the recorded decimal strings as exact fractions. For each $2d<N\le1024$, it takes each source's smallest available cosine at any size at least $N$ in that dimension, allowing deletions. The coverage count includes sizes reachable by those deletions. It compares this number with the first size at least $N$ in the [pinned Cohn plain table](../cohn.txt). Put $g=t_{\rm Cohn}-t_{\rm archive}$ and $u=10^{-12}$.

| Source | Dimension | Rows | Coverage | g ≥ u | 0 < g < u | g ≤ 0 |
|---|---:|---:|---:|---:|---:|---:|
| Vahteristo | 21 | 982 | 982 | 0 | 44 | 938 |
| Vahteristo | 22 | 980 | 980 | 0 | 27 | 953 |
| Vahteristo | 23 | 978 | 978 | 0 | 12 | 966 |
| Vahteristo | 24 | 976 | 976 | 0 | 8 | 968 |
| Canli | 21 | 17 | 195 | 0 | 0 | 195 |
| Canli | 22 | 12 | 159 | 0 | 1 | 158 |
| Canli | 23 | 27 | 263 | 0 | 0 | 263 |
| Canli | 24 | 17 | 127 | 0 | 1 | 126 |
| Kremer | 21 | 91 | 933 | 0 | 0 | 933 |
| Kremer | 22 | 29 | 533 | 0 | 0 | 533 |
| Kremer | 23 | 22 | 876 | 0 | 0 | 876 |
| Kremer | 24 | 60 | 919 | 0 | 0 | 919 |

Across 4,191 source rows, no recorded value in this screen lowers the pinned table by even one last-place unit. This observation concerns the published metadata. It gives no rigorous lower bound on prior codes and cannot certify new records.
