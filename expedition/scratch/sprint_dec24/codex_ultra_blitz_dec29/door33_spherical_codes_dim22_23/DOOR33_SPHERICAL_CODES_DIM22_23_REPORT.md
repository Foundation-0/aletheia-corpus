# Door 33 · Exact spherical codes in dimensions 21–24

**80 distinct sizes improve the pinned twelve-place bounds.** They include 11 sizes in dimension 22 and 62 in dimension 23. The Witt and Higman–Sims constructions account for 10 improvements. The other 70 refine publicly posted coordinates. All 80 have rational unit coordinates and passed an independent check of every pair. These are candidate improvements as of December 29, 2026. Public priority, acceptance by the table and global optimality remain unestablished.

[Comparison data](comparisons.csv) · [Exact coordinates](codes/) · [Review ZIP](review_integer_directions.zip) · [Independent verifier](verify_door33_spherical_codes.py) · [Verification receipt](receipts/R4.txt)

| Dimension | Explicit rows improved | Inherited bounds improved | Total sizes | Nonredundant for review | Pairs in improvements |
|---:|---:|---:|---:|---:|---:|
| 21 | 1 | 0 | 1 | 1 | 62,835 |
| 22 | 11 | 0 | 11 | 11 | 272,442 |
| 23 | 57 | 5 | 62 | 59 | 2,119,448 |
| 24 | 6 | 0 | 6 | 6 | 59,278 |
| **All** | **75** | **5** | **80** | **77** | **2,514,003** |

The [79-point witness](codes/d22-n0079-witt-lift.json) in dimension 22 has maximum cosine in $[0.083333333326233481446387996194,0.083333333326233481446387996195]$. Pair 41,43 attains it. The old construction has cosine exactly $1/12$. The new ceiling drops seven units in the last place, from 0.083333333334 to **0.083333333327**. At 80 points the rational latitude construction fits inside the incumbent's rounding interval but remains slightly worse than its algebraic value.

The largest decrease is at [188 points in dimension 23](codes/d23-n0188-refined.json), starting from Joseph Ryan Crawford's code. The old ceiling 0.161890033775 falls to **0.161886833776**, a decrease of 0.000003199999. The tightest clearance of the next decimal threshold occurs at [100 points in dimension 23](codes/d23-n0100-hs-lift.json). Its cosine lies at least $1.968851671282237\times10^{-15}$ below 0.090909090909. Preserve the integer directions when reviewing small gaps.

## Which comparisons count

Let $T=10^{12}$, let $c$ be the public decimal, and write $U(t)=\lceil Tt\rceil/T$. The [live table](https://spherical-codes.org/) gives rigorous upper bounds rounded upward. The [upload criterion](https://spherical-codes.org/upload-code) requires $U(t)<c$, equivalently $t\le c-1/T$ for these rows. It also accounts for values derived from larger codes. The [MIT archive](https://dspace.mit.edu/handle/1721.1/153543) is Henry Cohn's requested citation.

* All 97 certificates cover 90 distinct dimension and size pairs. Of the 97, 91 have $t<c$. Only 80 lower the ceiling. The other 17 files include controls and secondary constructions. Each was checked with the same arithmetic.
* For a missing size $N$, use the smallest listed $M\ge N$ in that dimension. Deleting $M-N$ points cannot increase the maximum cosine. The pin is strictly increasing in $M$ in each dimension. In particular, sizes 96–100 in dimension 23 inherit the 102-point bound. They are five individual witnesses. The 100-point witness already supplies the new ceilings at 97–99 by deletion, so the review archive omits those three smaller files.
* For all 75 explicit improvements the verifier exhibits a pair of the archived public coordinate strings, interpreted as exact decimals and normalized, with larger cosine than the new maximum. Those old pairs are lower bounds on the corresponding file maxima. They do not assign extra precision to the intended mathematical configurations.
* For $(23,94)$ and $(23,95)$ the pin also gives degree 36 and 18 polynomials. The verifier shifts each polynomial to the left endpoint printed on its [94-point](https://spherical-codes.org/code/23/94) or [95-point](https://spherical-codes.org/code/23/95) information page, checks opposite endpoint signs and bounds the derivative away from zero using the shifted coefficients. The new maxima are strictly below both isolated roots. For $(22,79)$ and $(23,96\ldots102)$ it compares directly with $1/12$ or $1/11$.

## Public sources and prior art

### Live table pins

The times below are UTC HTTP response dates on 2026-12-29. The [source inventory](prior_art/cohn_sources.csv) includes the information pages, submission rules, response dates and digests. Headers accompany each saved response. The hashes refer to the unmodified response bodies.

| Fetch | UTC | File | SHA-256 |
|---|---|---|---|
| [HTML](https://spherical-codes.org/) | 16:56:20 | [original](prior_art/cohn.html) | `67ca501b25bce3a475f02e1409c602072de079b94e10021aa687ed339c7e6e01` |
| [Plain](https://spherical-codes.org/plain) | 16:56:36 | [original](prior_art/cohn.txt) | `b1b67edfdd481693add0f2032bdc5b085f7575ec9eef1a5449731250c3665b10` |
| [HTML](https://spherical-codes.org/) | 17:13:18 | [recheck](prior_art/recheck.html) | `1b8ef0c2e06884dd18c41c3f42be4a3a8a994c0dc91ecce1ee8376db0884ed82` |
| [Plain](https://spherical-codes.org/plain) | 17:13:20 | [recheck](prior_art/recheck.txt) | `bc10f2c60c4a13dc5dcf5415b047911b2d2f7da36285690c22a859f9d93ff995` |

The first HTML and plain versions agree on all 1,138 explicit entries in these dimensions. The [expanded table](prior_art/benchmarks.csv) retains source size, original token, padded twelve-place value and polynomial for all 3,916 sizes with $2d<N\le1024$, plus the two exceptional larger sizes. The later versions changed $(24,150)$ from 0.135116504656 to 0.135116504655. [All 97 comparisons stayed unchanged](receipts/recheck.txt). The [coordinate inventory](prior_art/seeds/sources.tsv) records UTC, SHA-256, filename and exact URL for 395 downloads. It includes unused search seeds. The two additional latitude references have [80-point](prior_art/families/22_80.metadata) and [103-point](prior_art/families/23_103.metadata) pins.

### What the literature establishes

The [targeted review](prior_art/literature/README.md) and [source manifest](prior_art/literature/sources.csv) give the URLs, UTC timestamps, SHA-256 values, paper versions, table numbers and limitations. [Sloane's catalog](https://neilsloane.com/packings/) has empty lists in dimensions 21–23 and a Leech entry of 196,560 points in dimension 24. It supplies no stronger comparison here. [Ballinger, Blekherman, Cohn, Giansiracusa, Kelly and Schürmann](https://arxiv.org/abs/math/0611451) cover the known exceptional configurations. Their energy objective is distinct from the packing objective.

[Cohn, de Laat and Leijenhorst](https://arxiv.org/abs/2403.16874) establish the optimum for 77 points in dimension 21. [Ma et al.](https://arxiv.org/abs/2511.13391) impose inner-product restrictions in their related results. [Borodachov et al.](https://arxiv.org/abs/2512.25037) cover polar configurations. The [archived tables](https://doi.org/10.5281/zenodo.23270586) of [Vahteristo](https://arxiv.org/abs/2610.19988), [Canli's ledger](https://github.com/arhancanli/quantavane-spherical-codes/blob/main/codes/MANIFEST.tsv) and [Kremer's ledger](https://doi.org/10.5281/zenodo.25018945) supplied 3,916, 73 and 202 rows respectively in these dimensions. The [offline screen](receipts/literature-isolated.txt) found zero recorded values a full $10^{-12}$ or more below the pin, including deletion comparisons. This is a screen of 4,191 metadata rows, without exact reevaluation of every historical file.

| Class | Accounting |
|---|---|
| N0 | Golay design and graph embeddings, equiangular lines, pole extensions, cap selections, stereographic parametrization and public-coordinate optimization all have prior art. Ericson and Zinoviev's two standard extensions are explicitly flagged as suboptimal by Cohn. Equal ceilings receive no table credit. |
| N1 | The 80 explicit rational witnesses with lower twelve-place ceilings constitute incremental improvements relative to the two snapshots. Ten use the design lifts and 70 refine public seeds. The hierarchical variants give strict arithmetic improvements over $1/11$ at 100–102 but earn no additional table credit. |
| N2 | None claimed. No new optimality theorem, upper-bound method, priority over unpublished work or independent public acceptance follows from these comparisons. |

## Exact constructions

### From the Witt design to the two lifted families

Use the binary Golay generator $1+x+x^5+x^6+x^7+x^9+x^{11}$. Multiply by all binary messages of degree at most 11, append parity, take the octads through the last two letters and remove those letters. The 77 resulting hexads form $S(3,6,22)$. The centered vectors
$$x_B=(11\chi_B-3\mathbf1)/\sqrt{528}$$
have products $-3/8$ or $1/12$, span dimension 21, and realize the $-6$ eigenspace of the hexad disjointness graph. Permutations of the design preserve the Gram matrix. Write $p=\mathbf1/\sqrt{22}$. The Higman–Sims base consists of
$$p,\qquad v_i=-4p/11-\sqrt{10/11}(e_i-\mathbf1/22),\qquad y_B=p/11+\sqrt{120}\,x_B/11.$$
Its products are $-4/11$ and $1/11$. The negative pairs give the $(100,22,0,6)$ graph, with Gram matrix $(10I-5A+J)/11$ on the $-8$ eigenspace. Its automorphisms preserve the base. The asymmetric lifts and rationalization need not preserve those symmetries.

For the ten improvements the lifting axis $e$ is $p$ for the Witt base and the new 23rd coordinate for the Higman–Sims base. Match negative neighbors across two adjacent roots. Assign equal heights to each matched pair and opposite signs to alternating pairs. The scale falls geometrically after every two pairs. The initially negative products give the paired points room to move. The [saved search settings](design_search/seeds.json) specify omitted vertices, pairs and scales, with zero-based indexing. For a retained base vector $Y_i$ and scale $s_i$, use directions
$$Y_i+s_i^2(I-Y_iY_i^T)u_i+s_i a_i e.$$
The search adjusts the tangent displacements and heights at different scales, then fits two poles $z_\pm\pm e$ independently by linear programming. The [derivation](design_search/README.md) gives the objective and [CPU replay](receipts/design_replay.txt) reproduces all ten integer arrays. The public 22,78 and 23,95 configurations suggested the use of multiple height scales. The search starts from the design incidence vectors.

For the three hierarchical controls keep $p$, $\pm e$, and $y_B-\delta p$. Add $(1-b_i)v_i+b_i p+h_i e$ for $0\le i<N-80$, where
$$h_i=(-1)^i/(12\cdot6^{\lfloor i/2\rfloor}),\quad b_i=(99/100)(11/30)h_i^2,\quad \delta=h_{N-81}^2/10000.$$
[The integer generator](design_search/shells.py) truncates radicals using integer square roots before rounding to a grid of denominator $10^{33}$. [Its replay](receipts/shell_replay.txt) checks the preconversion arrays. At 102 points the certified upper endpoint 0.090909090909090909090877696153 is strictly below $1/11$ with no displayed improvement.

### Additional families and controls

[The analytic notes](family_notes.md) derive the weighted integer coordinates and symmetries. The 276 line representatives use the 253 heptads and 23 letters. With $P$ the centering projection, their rows are $(P\chi_H,1)$ and $(2Pe_i,-3)$ with last weight $3/23$. Every absolute normalized product is $1/5$. Taking both signs recovers the optimal 552-point code. A representative per line gives a poor ordinary 276-point code. The two Leech searches restrict the central laminated shell of 93,150 vectors and the 4,600-point shorter Leech section to caps of 203 and 296 points. The translated caps each have maximum $1/5$. Only the exported caps are certificates here.

For the two- and three-latitude searches use $(cx,-h)$ for each original unit point, and $(aD,b)$ for a new direction $D$ of squared norm $V$, with
$$c=\frac{1-u^2}{1+u^2},\quad h=\frac{2u}{1+u^2},\quad
a=\frac{2v}{1+Vv^2},\quad b=\frac{1-Vv^2}{1+Vv^2}.$$
[The generator](families.py) bisects over dyadic $u,v$ of denominator $2^{64}$. At 80 and 103 points the added directions include a pole and opposite transverse components. At 106 points they form a six-point transverse simplex. The independent verifier checks that all three rationalized maxima are slightly above the respective algebraic roots, using signs of the pinned polynomials on the indicated branches.

### Public-coordinate refinements and exact rationalization

The [CPU search logs and methods](search/README.md) cover 316 distinct dimension and size pairs across seven passes. The objective penalizes positive contact excesses, with a sparse variant evaluated near the original contacts. Optional numerical searches used CPU-only NumPy, SciPy and a C++ objective. Their floating-point results provide search directions only. The [saved decimal strings](search/out/) are the inputs for 70 refinements. The pinned table credits 64 of these seeds to [Joseph Ryan Crawford](https://github.com/jrc-exp/spherical-codes-records), five to Henry Cohn and one to Antoine Jay. Each comparison below identifies its seed.

Every improved file is an exact rational unit code. The [builder](build_codes.py) clears denominators of a saved input direction to obtain $y\in\mathbb Z^d$. Let $k$ be the first index of maximum absolute value, $G=10^{18}$ for the public refinements or $10^{36}$ for the lifted designs, and $L=\lfloor G\sqrt{y\cdot y}\rfloor$. For $j\ne k$ use
$$u_j=\operatorname{round}_{\rm even}\!\left(\frac{G^2y_j}{L+G|y_k|}\right),\qquad S=\sum_{j\ne k}u_j^2.$$
Put $r_j=2Gu_j$ for $j\ne k$ and $r_k=\operatorname{sign}(y_k)(G^2-S)$. Then $r\cdot r=(G^2+S)^2$ identically. Divide $r$ by the gcd of the components. The resulting row divided by the positive integer square root of its stored norm squared is the exact unit vector. All rounding in this conversion uses rational or integer operations. The proof uses the resulting vectors directly, so it needs no estimate of search error.

## Verification and upper bounds

[The independent Python verifier](verify_door33_spherical_codes.py) imports no generator or optimizer. It pins the manifest and both source formats, rejects ambiguous JSON and checks every dimension, positive norm and column weight. A full set of pivots modulo 1,000,000,007 proves that an integer minor is nonzero. Positive row and column scalings preserve rank. For the analytic controls the Cartesian components before normalization are $r_j\sqrt{w_j}$, including cases of unequal norms.

For each unordered pair the verifier computes the signed integer dot product $z=\sum_k w_k r_{ik}r_{jk}$ and $D=\|r_i\|_w^2\|r_j\|_w^2$. It maximizes $z|z|/D$ by cross multiplication, preserving signs even in antipodal families. The maximum is positive in every file. If the reduced maximum is $a/b$, the exact cosine is $\sqrt{a/b}$ and strict comparison to $c=p/q>0$ uses $a q^2<b p^2$. The verifier separately checks the bounding squares of the 30-place interval and the exact twelve-place ceiling. The [CSV](comparisons.csv) gives $a,b$, both endpoints, the lexicographically first maximizing pair and multiplicity. Pairs use one-based indices.

### LP and SDP

For fixed $s$, these witnesses lower-bound the attainable size $A(d,s)$, or upper-bound the minimum possible cosine at fixed size. **No improved Delsarte LP or SDP upper bound on size was established.** For a separate check use $f(x)=(x+a)^2(x-s)$ with $a=(1+s)/(1+ds)$, or $(x+1)(x+s)^2(x-s)$ at $(23,1/5)$. These polynomials are nonpositive on $[-1,s]$. The verifier converts their coefficients to normalized Gegenbauer form by the three-term recurrence and checks $f_0>0$, $f_i\ge0$. The Delsarte inequality then gives $A(d,s)\le f(1)/f_0$.

| $d$ | $s$ | Exact quotient | Integer upper bound | Interpretation |
|---:|---:|---:|---:|---|
| 21 | $1/12$ | $3542/41$ | 86 | The published three-point SDP gives 77. |
| 22 | $1/12$ | $5687/61$ | 93 | The 79-point lift lies below the threshold. |
| 22 | $1/11$ | 100 | 100 | Known Higman–Sims equality. |
| 23 | $1/11$ | $5290/49$ | 107 | The 102-point lift lies below the threshold. |
| 23 | $1/5$ | 552 | 552 | Known signed-line equality. |

### Repository and quantizer comparison

The [Foundation-0 study](https://github.com/Foundation-0/quotient-lp-bounds/tree/0b490a456caf0bb81157b758ef9528699796d906/studies/exact_farkas_delsarte_bench) checks binary Krawtchouk bounds at lengths 8, 12, 16 and 20. Its README on the remote default branch matched local blob `8015e1294e3f6ff55fbe9790344fb238cc877fb8`. No directly matching real spherical codebook was identified in that local main tree. The independent integer certificates here could form a separate study.

The local SphereMap v4 file `../../astra_blitz2_dec27/local41_spheremap_v4_nextgen/deliverable/spheremap.hpp`, SHA-256 `9b2859649da077b8b3345f35d51647a25a773402fdf9cdd18ea0c4850e94cc9b`, decodes blocks of 64 scalars via scalar levels or two-coordinate polar tables. The polar tables have 16, 64 or 256 entries. No supplied 21–24 dimensional code matches those decoder shapes. Minimum separation alone gives no measured quantization error, covering radius or model-quality gain.

### R4 receipt

All three runs used Python 3.14.8, CPU only with `CUDA_VISIBLE_DEVICES=""`. Each exited zero and produced the same 14,492-byte verifier output. The source audit found no bare assertions. The certificate checks evaluated 2,824,408 pairs across 97 files. All 20 corruptions were rejected, including a change by $10^{-6}$ to one unit component, a repeated point, a proportional copy, a lost column, rank loss, a wrong norm, an exact $10^{-12}$ reduction of the claimed maximum, a forged benchmark and duplicate JSON keys. The geometry tests bypass the hash layer. The [transcript](receipts/isolated.txt) records the reason for each rejection.

```bash
export CUDA_VISIBLE_DEVICES=""
python -I -B verify_door33_spherical_codes.py
python -I -O -B verify_door33_spherical_codes.py
python -I -B -W error verify_door33_spherical_codes.py
```

[Run all checks](run_r4.sh) · [Receipt with SHA-256 values](receipts/R4.txt) · [Optimized run](receipts/optimized.txt) · [Warnings as errors](receipts/warnings.txt)

* Verifier stdout in all three modes was `e407b8a99c50a770a7171a8932cfbba27beb125402226a7d9cf524d01f961a2a` by SHA-256.
* The [coordinate manifest](codes/SHA256SUMS) has SHA-256 `8b429f54748476181f5779486fb2a2bc53c17a12be3437cb17e71b46fc1c6414`.
* The [review archive](review_integer_directions.zip) has SHA-256 `b362e91c930d16207fd3a451f024cf0c0d4abb2a488013f4cde56de4f89fccd6`. The verifier checks its integer CSV rows against the certificates. The public site stores double-precision unit vectors. No upload or server-side conversion test was performed. Freshness and attribution should be reviewed before submission.

## Complete comparisons

The source-size link identifies the public row. The certificate link opens the exact coordinates. The gain is the difference of the two upward-rounded cosines in units of $10^{-12}$. All positive rows have a rigorous maximum below the old decimal. The additional examples identify equal ceilings and failures explicitly.

### Dimension 21 improvements

| $N$ | Source size | Cohn | New ceiling | Gain | Certificate |
|---:|---:|---:|---:|---:|---|
| 355 | [355](https://spherical-codes.org/code/21/355) | 0.217241437810 | 0.217241437805 | 5 | [Joseph Ryan Crawford seed](codes/d21-n0355-refined.json) |

### Dimension 22 improvements

| $N$ | Source size | Cohn | New ceiling | Gain | Certificate |
|---:|---:|---:|---:|---:|---|
| 77 | [77](https://spherical-codes.org/code/22/77) | 0.083333333330 | 0.083333333309 | 21 | [Witt lift](codes/d22-n0077-witt-lift.json) |
| 78 | [78](https://spherical-codes.org/code/22/78) | 0.083333333333 | 0.083333333322 | 11 | [Witt lift](codes/d22-n0078-witt-lift.json) |
| 79 | [79](https://spherical-codes.org/code/22/79) | 0.083333333334 | 0.083333333327 | 7 | [Witt lift](codes/d22-n0079-witt-lift.json) |
| 114 | [114](https://spherical-codes.org/code/22/114) | 0.111111111083 | 0.111111110584 | 499 | [Antoine Jay seed](codes/d22-n0114-refined.json) |
| 121 | [121](https://spherical-codes.org/code/22/121) | 0.131782942701 | 0.131782942699 | 2 | [Henry Cohn seed](codes/d22-n0121-refined.json) |
| 283 | [283](https://spherical-codes.org/code/22/283) | 0.195970764449 | 0.195970764315 | 134 | [Joseph Ryan Crawford seed](codes/d22-n0283-refined.json) |
| 287 | [287](https://spherical-codes.org/code/22/287) | 0.198638592803 | 0.198638592802 | 1 | [Joseph Ryan Crawford seed](codes/d22-n0287-refined.json) |
| 288 | [288](https://spherical-codes.org/code/22/288) | 0.199068447756 | 0.199068447755 | 1 | [Joseph Ryan Crawford seed](codes/d22-n0288-refined.json) |
| 291 | [291](https://spherical-codes.org/code/22/291) | 0.199833795832 | 0.199833795831 | 1 | [Joseph Ryan Crawford seed](codes/d22-n0291-refined.json) |
| 292 | [292](https://spherical-codes.org/code/22/292) | 0.199968952084 | 0.199968951147 | 937 | [Joseph Ryan Crawford seed](codes/d22-n0292-refined.json) |
| 293 | [293](https://spherical-codes.org/code/22/293) | 0.199996347243 | 0.199996347066 | 177 | [Joseph Ryan Crawford seed](codes/d22-n0293-refined.json) |

### Dimension 23 improvements

| $N$ | Source size | Cohn | New ceiling | Gain | Certificate |
|---:|---:|---:|---:|---:|---|
| 94 | [94](https://spherical-codes.org/code/23/94) | 0.090909090908 | 0.090909090905 | 3 | [Higman–Sims lift](codes/d23-n0094-hs-lift.json) |
| 95 | [95](https://spherical-codes.org/code/23/95) | 0.090909090909 | 0.090909090907 | 2 | [Higman–Sims lift](codes/d23-n0095-hs-lift.json) |
| 96 | [102](https://spherical-codes.org/code/23/102) | 0.090909090910 | 0.090909090908 | 2 | [Higman–Sims lift](codes/d23-n0096-hs-lift.json) |
| 97 | [102](https://spherical-codes.org/code/23/102) | 0.090909090910 | 0.090909090909 | 1 | [Higman–Sims lift](codes/d23-n0097-hs-lift.json) |
| 98 | [102](https://spherical-codes.org/code/23/102) | 0.090909090910 | 0.090909090909 | 1 | [Higman–Sims lift](codes/d23-n0098-hs-lift.json) |
| 99 | [102](https://spherical-codes.org/code/23/102) | 0.090909090910 | 0.090909090909 | 1 | [Higman–Sims lift](codes/d23-n0099-hs-lift.json) |
| 100 | [102](https://spherical-codes.org/code/23/102) | 0.090909090910 | 0.090909090909 | 1 | [Higman–Sims lift](codes/d23-n0100-hs-lift.json) |
| 132 | [132](https://spherical-codes.org/code/23/132) | 0.131782944059 | 0.131782944058 | 1 | [Henry Cohn seed](codes/d23-n0132-refined.json) |
| 133 | [133](https://spherical-codes.org/code/23/133) | 0.131782944061 | 0.131782944060 | 1 | [Henry Cohn seed](codes/d23-n0133-refined.json) |
| 138 | [138](https://spherical-codes.org/code/23/138) | 0.135133951916 | 0.135133951915 | 1 | [Joseph Ryan Crawford seed](codes/d23-n0138-refined.json) |
| 154 | [154](https://spherical-codes.org/code/23/154) | 0.142856579432 | 0.142856579235 | 197 | [Joseph Ryan Crawford seed](codes/d23-n0154-refined.json) |
| 155 | [155](https://spherical-codes.org/code/23/155) | 0.142856806292 | 0.142856806287 | 5 | [Joseph Ryan Crawford seed](codes/d23-n0155-refined.json) |
| 157 | [157](https://spherical-codes.org/code/23/157) | 0.142856983778 | 0.142856983777 | 1 | [Joseph Ryan Crawford seed](codes/d23-n0157-refined.json) |
| 188 | [188](https://spherical-codes.org/code/23/188) | 0.161890033775 | 0.161886833776 | 3,199,999 | [Joseph Ryan Crawford seed](codes/d23-n0188-refined.json) |
| 189 | [189](https://spherical-codes.org/code/23/189) | 0.161896650248 | 0.161896116665 | 533,583 | [Joseph Ryan Crawford seed](codes/d23-n0189-refined.json) |
| 214 | [214](https://spherical-codes.org/code/23/214) | 0.166234903048 | 0.166234902896 | 152 | [Joseph Ryan Crawford seed](codes/d23-n0214-refined.json) |
| 215 | [215](https://spherical-codes.org/code/23/215) | 0.166429396027 | 0.166429395486 | 541 | [Joseph Ryan Crawford seed](codes/d23-n0215-refined.json) |
| 216 | [216](https://spherical-codes.org/code/23/216) | 0.166593405721 | 0.166593401835 | 3,886 | [Joseph Ryan Crawford seed](codes/d23-n0216-refined.json) |
| 217 | [217](https://spherical-codes.org/code/23/217) | 0.166631055827 | 0.166631055826 | 1 | [Henry Cohn seed](codes/d23-n0217-refined.json) |
| 218 | [218](https://spherical-codes.org/code/23/218) | 0.166651185919 | 0.166651185918 | 1 | [Henry Cohn seed](codes/d23-n0218-refined.json) |
| 219 | [219](https://spherical-codes.org/code/23/219) | 0.166659733884 | 0.166659733883 | 1 | [Joseph Ryan Crawford seed](codes/d23-n0219-refined.json) |
| 220 | [220](https://spherical-codes.org/code/23/220) | 0.166664124629 | 0.166664124623 | 6 | [Joseph Ryan Crawford seed](codes/d23-n0220-refined.json) |
| 221 | [221](https://spherical-codes.org/code/23/221) | 0.166666216258 | 0.166666213759 | 2,499 | [Joseph Ryan Crawford seed](codes/d23-n0221-refined.json) |
| 222 | [222](https://spherical-codes.org/code/23/222) | 0.166666431782 | 0.166666425636 | 6,146 | [Joseph Ryan Crawford seed](codes/d23-n0222-refined.json) |
| 223 | [223](https://spherical-codes.org/code/23/223) | 0.166666584308 | 0.166666580402 | 3,906 | [Joseph Ryan Crawford seed](codes/d23-n0223-refined.json) |
| 224 | [224](https://spherical-codes.org/code/23/224) | 0.166666600329 | 0.166666600324 | 5 | [Joseph Ryan Crawford seed](codes/d23-n0224-refined.json) |
| 225 | [225](https://spherical-codes.org/code/23/225) | 0.166666606557 | 0.166666604786 | 1,771 | [Joseph Ryan Crawford seed](codes/d23-n0225-refined.json) |
| 227 | [227](https://spherical-codes.org/code/23/227) | 0.166666658671 | 0.166666658667 | 4 | [Joseph Ryan Crawford seed](codes/d23-n0227-refined.json) |
| 289 | [289](https://spherical-codes.org/code/23/289) | 0.187403187254 | 0.187403177810 | 9,444 | [Joseph Ryan Crawford seed](codes/d23-n0289-refined.json) |
| 290 | [290](https://spherical-codes.org/code/23/290) | 0.187656153329 | 0.187656153328 | 1 | [Joseph Ryan Crawford seed](codes/d23-n0290-refined.json) |
| 291 | [291](https://spherical-codes.org/code/23/291) | 0.188757906834 | 0.188757906833 | 1 | [Joseph Ryan Crawford seed](codes/d23-n0291-refined.json) |
| 293 | [293](https://spherical-codes.org/code/23/293) | 0.189553368899 | 0.189553368898 | 1 | [Joseph Ryan Crawford seed](codes/d23-n0293-refined.json) |
| 294 | [294](https://spherical-codes.org/code/23/294) | 0.189614460196 | 0.189614456290 | 3,906 | [Joseph Ryan Crawford seed](codes/d23-n0294-refined.json) |
| 295 | [295](https://spherical-codes.org/code/23/295) | 0.189634403816 | 0.189634403795 | 21 | [Joseph Ryan Crawford seed](codes/d23-n0295-refined.json) |
| 296 | [296](https://spherical-codes.org/code/23/296) | 0.189651039010 | 0.189651039008 | 2 | [Joseph Ryan Crawford seed](codes/d23-n0296-refined.json) |
| 297 | [297](https://spherical-codes.org/code/23/297) | 0.189651727596 | 0.189651727592 | 4 | [Joseph Ryan Crawford seed](codes/d23-n0297-refined.json) |
| 298 | [298](https://spherical-codes.org/code/23/298) | 0.189653351412 | 0.189653351411 | 1 | [Joseph Ryan Crawford seed](codes/d23-n0298-refined.json) |
| 300 | [300](https://spherical-codes.org/code/23/300) | 0.189655125316 | 0.189655125315 | 1 | [Joseph Ryan Crawford seed](codes/d23-n0300-refined.json) |
| 301 | [301](https://spherical-codes.org/code/23/301) | 0.190616975136 | 0.190616975060 | 76 | [Joseph Ryan Crawford seed](codes/d23-n0301-refined.json) |
| 303 | [303](https://spherical-codes.org/code/23/303) | 0.192460121786 | 0.192460121712 | 74 | [Joseph Ryan Crawford seed](codes/d23-n0303-refined.json) |
| 305 | [305](https://spherical-codes.org/code/23/305) | 0.193232776162 | 0.193232776161 | 1 | [Joseph Ryan Crawford seed](codes/d23-n0305-refined.json) |
| 307 | [307](https://spherical-codes.org/code/23/307) | 0.194384054022 | 0.194384054021 | 1 | [Joseph Ryan Crawford seed](codes/d23-n0307-refined.json) |
| 314 | [314](https://spherical-codes.org/code/23/314) | 0.197376347101 | 0.197376347041 | 60 | [Joseph Ryan Crawford seed](codes/d23-n0314-refined.json) |
| 315 | [315](https://spherical-codes.org/code/23/315) | 0.197633519693 | 0.197633519691 | 2 | [Joseph Ryan Crawford seed](codes/d23-n0315-refined.json) |
| 316 | [316](https://spherical-codes.org/code/23/316) | 0.198360744976 | 0.198360744975 | 1 | [Joseph Ryan Crawford seed](codes/d23-n0316-refined.json) |
| 318 | [318](https://spherical-codes.org/code/23/318) | 0.198754408977 | 0.198754408976 | 1 | [Joseph Ryan Crawford seed](codes/d23-n0318-refined.json) |
| 320 | [320](https://spherical-codes.org/code/23/320) | 0.199058480463 | 0.199058480462 | 1 | [Joseph Ryan Crawford seed](codes/d23-n0320-refined.json) |
| 322 | [322](https://spherical-codes.org/code/23/322) | 0.199357968829 | 0.199357968828 | 1 | [Joseph Ryan Crawford seed](codes/d23-n0322-refined.json) |
| 323 | [323](https://spherical-codes.org/code/23/323) | 0.199473268888 | 0.199473268887 | 1 | [Joseph Ryan Crawford seed](codes/d23-n0323-refined.json) |
| 324 | [324](https://spherical-codes.org/code/23/324) | 0.199610242784 | 0.199610242783 | 1 | [Joseph Ryan Crawford seed](codes/d23-n0324-refined.json) |
| 325 | [325](https://spherical-codes.org/code/23/325) | 0.199723109357 | 0.199723109356 | 1 | [Joseph Ryan Crawford seed](codes/d23-n0325-refined.json) |
| 326 | [326](https://spherical-codes.org/code/23/326) | 0.199769666197 | 0.199769666016 | 181 | [Joseph Ryan Crawford seed](codes/d23-n0326-refined.json) |
| 327 | [327](https://spherical-codes.org/code/23/327) | 0.199824413001 | 0.199824412965 | 36 | [Joseph Ryan Crawford seed](codes/d23-n0327-refined.json) |
| 328 | [328](https://spherical-codes.org/code/23/328) | 0.199852264077 | 0.199852264048 | 29 | [Joseph Ryan Crawford seed](codes/d23-n0328-refined.json) |
| 329 | [329](https://spherical-codes.org/code/23/329) | 0.199890352301 | 0.199890352276 | 25 | [Joseph Ryan Crawford seed](codes/d23-n0329-refined.json) |
| 330 | [330](https://spherical-codes.org/code/23/330) | 0.199905083302 | 0.199905082599 | 703 | [Joseph Ryan Crawford seed](codes/d23-n0330-refined.json) |
| 331 | [331](https://spherical-codes.org/code/23/331) | 0.199938904138 | 0.199938900980 | 3,158 | [Joseph Ryan Crawford seed](codes/d23-n0331-refined.json) |
| 332 | [332](https://spherical-codes.org/code/23/332) | 0.199971756414 | 0.199971752527 | 3,887 | [Joseph Ryan Crawford seed](codes/d23-n0332-refined.json) |
| 333 | [333](https://spherical-codes.org/code/23/333) | 0.199973594422 | 0.199973590516 | 3,906 | [Joseph Ryan Crawford seed](codes/d23-n0333-refined.json) |
| 334 | [334](https://spherical-codes.org/code/23/334) | 0.199986709900 | 0.199986069901 | 639,999 | [Joseph Ryan Crawford seed](codes/d23-n0334-refined.json) |
| 335 | [335](https://spherical-codes.org/code/23/335) | 0.199995854180 | 0.199995850274 | 3,906 | [Joseph Ryan Crawford seed](codes/d23-n0335-refined.json) |
| 336 | [336](https://spherical-codes.org/code/23/336) | 0.199998373573 | 0.199998369667 | 3,906 | [Joseph Ryan Crawford seed](codes/d23-n0336-refined.json) |

### Dimension 24 improvements

| $N$ | Source size | Cohn | New ceiling | Gain | Certificate |
|---:|---:|---:|---:|---:|---|
| 90 | [90](https://spherical-codes.org/code/24/90) | 0.090247958961 | 0.090247958893 | 68 | [Joseph Ryan Crawford seed](codes/d24-n0090-refined.json) |
| 97 | [97](https://spherical-codes.org/code/24/97) | 0.090888781147 | 0.090888778648 | 2,499 | [Joseph Ryan Crawford seed](codes/d24-n0097-refined.json) |
| 98 | [98](https://spherical-codes.org/code/24/98) | 0.090900081645 | 0.090900081572 | 73 | [Joseph Ryan Crawford seed](codes/d24-n0098-refined.json) |
| 171 | [171](https://spherical-codes.org/code/24/171) | 0.142856697425 | 0.142856697422 | 3 | [Joseph Ryan Crawford seed](codes/d24-n0171-refined.json) |
| 177 | [177](https://spherical-codes.org/code/24/177) | 0.145116182512 | 0.145116182508 | 4 | [Joseph Ryan Crawford seed](codes/d24-n0177-refined.json) |
| 178 | [178](https://spherical-codes.org/code/24/178) | 0.145364588217 | 0.145364588193 | 24 | [Joseph Ryan Crawford seed](codes/d24-n0178-refined.json) |

### Additional constructions and controls

| $d$ | $N$ | Source size | Cohn | Ceiling | Certificate | Finding |
|---:|---:|---:|---:|---:|---|---|
| 21 | 77 | [77](https://spherical-codes.org/code/21/77) | 0.083333333334 | 0.083333333334 | [Witt](codes/d21-n0077-witt.json) | Known exact value |
| 22 | 77 | [77](https://spherical-codes.org/code/22/77) | 0.083333333330 | 0.083333333334 | [Witt subset + pole](codes/d22-n0077-witt-delete-pole.json) | Worse |
| 22 | 78 | [78](https://spherical-codes.org/code/22/78) | 0.083333333333 | 0.083333333334 | [Witt + pole](codes/d22-n0078-witt-pole.json) | Worse |
| 22 | 79 | [79](https://spherical-codes.org/code/22/79) | 0.083333333334 | 0.083333333334 | [Witt + poles](codes/d22-n0079-witt-poles.json) | Known exact value |
| 22 | 80 | [80](https://spherical-codes.org/code/22/80) | 0.086876541301 | 0.086876541301 | [Witt split](codes/d22-n0080-witt-split.json) | Above algebraic root |
| 22 | 100 | [100](https://spherical-codes.org/code/22/100) | 0.090909090910 | 0.090909090910 | [Higman–Sims](codes/d22-n0100-hs.json) | Known exact value |
| 23 | 100 | [102](https://spherical-codes.org/code/23/102) | 0.090909090910 | 0.090909090910 | [HS heights](codes/d23-n0100-hs-height.json) | Below 1/11, same ceiling |
| 23 | 101 | [102](https://spherical-codes.org/code/23/102) | 0.090909090910 | 0.090909090910 | [HS heights](codes/d23-n0101-hs-lift.json) | Below 1/11, same ceiling |
| 23 | 101 | [102](https://spherical-codes.org/code/23/102) | 0.090909090910 | 0.090909090910 | [HS + pole](codes/d23-n0101-hs-pole.json) | Known exact value |
| 23 | 102 | [102](https://spherical-codes.org/code/23/102) | 0.090909090910 | 0.090909090910 | [HS heights](codes/d23-n0102-hs-lift.json) | Below 1/11, same ceiling |
| 23 | 102 | [102](https://spherical-codes.org/code/23/102) | 0.090909090910 | 0.090909090910 | [HS + poles](codes/d23-n0102-hs-poles.json) | Known exact value |
| 23 | 103 | [103](https://spherical-codes.org/code/23/103) | 0.094789393423 | 0.094789393423 | [HS split](codes/d23-n0103-hs-split.json) | Above algebraic root |
| 23 | 106 | [106](https://spherical-codes.org/code/23/106) | 0.109392443214 | 0.109392443214 | [HS simplex](codes/d23-n0106-hs-simplex.json) | Above algebraic root |
| 23 | 203 | [208](https://spherical-codes.org/code/23/208) | 0.161904761231 | 0.200000000000 | [Laminated cap](codes/d23-n0203-laminated-cap.json) | Worse |
| 23 | 276 | [278](https://spherical-codes.org/code/23/278) | 0.166666666667 | 0.200000000000 | [Lines](codes/d23-n0276-lines.json) | Worse |
| 23 | 296 | [296](https://spherical-codes.org/code/23/296) | 0.189651039010 | 0.200000000000 | [Shorter Leech cap](codes/d23-n0296-shorter-cap.json) | Worse |
| 23 | 552 | [552](https://spherical-codes.org/code/23/552) | 0.200000000000 | 0.200000000000 | [Signed lines](codes/d23-n0552-signed-lines.json) | Known exact value |
