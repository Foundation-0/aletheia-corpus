# Exact rectangular matrix multiplication over the rationals

**29 December 2026 · CPU only · finite upper bounds**

The two certificates for ⟨9,13,16⟩ use **1,143 products over ℚ** and **1,164 products over ℤ**. They save 24 and 3 products respectively against the [1,167-product Lille entry](https://fmm.univ-lille.fr/9x13x16.html). Each passed two exact checks of the entire 3,504,384-entry multiplication tensor. The rational formula has coefficients in {0, ±1, ±½}. The integer formula is ternary.

| Certificate | Published bound | Best recursive split | Best nontrivial Kronecker product | Here | Reduction |
|---|---:|---:|---:|---:|---:|
| [Rational factors](schemes/9x13x16_r1143.json.gz) | 1,167 | 1,179 | 1,230 | **1,143** | 24 |
| [Integer factors](schemes/9x13x16_r1164.json.gz) | 1,167 | 1,203 | 1,230 | **1,164** | 3 |

Across **32 formats**, 43 distinct certificates strictly improve the pinned comparisons. There are 17 improvements over ℚ and 27 over ℤ. The same ternary certificate for ⟨7,11,16⟩ improves both. The field implications give 17 improvements over ℂ and 25 over 𝔽₂. Six of the rational improvements use the polynomial construction below. The [scoreboard](results/bounds.csv), [costs](results/statistics.csv) and [six-order checks](results/comparisons.csv) distinguish these claims. A 44th certificate serves as a comparison case only.

These are constructive upper bounds. No matching lower bounds, universal priority or hardware speedups have been established. The closest prior methods are known. The evidence for novelty concerns the specific product counts and explicit formulas.

## Reproducing the results

Run in this directory. The first two commands check the stored files. The last rebuilds everything from the archived observations and seeds, then reruns the checks.

```sh
export CUDA_VISIBLE_DEVICES=""
(cd schemes && sha256sum -c SHA256SUMS)
./run_r4.sh
./replay.sh
```

The verifier needs only Python's standard library. The offline search also needs a C++17 compiler with OpenMP. The replay used Python 3.14.8 and g++. The search defaults to four CPU threads. The [live source instructions](audit/README.md) and [literature replay](literature/README.md) are separate from offline verification.

## Why 1,143 works

Start with [Perminov's 75-product ternary ⟨3,4,8⟩ formula](https://github.com/dronperminov/FastMatrixMultiplication/blob/9ba3be6133e66af6b6525135516a3768f25a1938/schemes/results/serendipitous_base/3x4x8_m75_f414ce116a1ae0b95abc65307547c2e3709b7f81_ZT.json). Write the trilinear form as a sum of products of forms on edges `ij`, `jk`, `ki`. Normalize each first form so its first nonzero is +1 and absorb its sign into the second. Grouping equal first forms gives fifteen pairs and fifteen triples.

Partition the three outer axes into lengths **(3,3,3)**, **(3,3,4,3)** and **(2,2,2,2,2,2,2,2)**. Use the same local origin in every block and pad missing entries with zeros. Over the padded blocks, substituting the outer identity separately at each local triple of indices gives the target trace. For a group of size $s$ the contribution is

$$
\sum_{\ell=1}^{s}\operatorname{tr}(X Y_\ell Z_\ell)
=\operatorname{tr}\left(X [Y_1\ \cdots\ Y_s]
\begin{bmatrix}Z_1\\ \vdots\\ Z_s\end{bmatrix}\right).
$$

Here $X$ is the common weighted sum of first-input blocks. $Y_\ell$ and $Z_\ell$ are the corresponding second-input and transposed-output forms. A local index can be discarded whenever either of its two incident edges vanishes there. In particular, using the fourth inner coordinate requires both the common first form and at least one second form to touch the longer block.

Every triple misses the fourth coordinate in the first form. Twelve pairs use it. Three pairs have zero second form there, with one-based outer product numbers (11,47), (13,49), (32,52). This gives the entire count.

| Groups | Local shape | Products each | Total |
|---:|---|---:|---:|
| 15 | ⟨3,3,6⟩ | 40 | 600 |
| 12 | ⟨3,4,4⟩ | 38 | 456 |
| 3 | ⟨3,3,4⟩ | 29 | 87 |
| **30** | | | **1,143** |

The [rational plan](results/plans/9x13x16_r1143.json) lists every group and slot. For the [integer plan](results/plans/9x13x16_r1164.json), move the long block to the first position, giving (4,3,3,3). The cost becomes $12\cdot29+9\cdot42+6\cdot54+3\cdot38=1164$. Transferring a basis change $H$ to the stacked second forms and $H^{-T}$ to the stacked third forms preserves their contraction. [The constructor](construct.py) derives $H$ from distinct normalized columns of the third forms, then chooses local signed permutations to avoid coefficients of magnitude two on the integer path.

## Polynomial products and denominators

The [ten polynomial triples](results/crt40.json) encode Smirnov's [40-product ⟨3,3,6⟩ scheme](https://fmm.univ-lille.fr/3x3x6.html). In $S=\mathbb Q[x,y]/(x^2-1,y^2-1)$ use the monomials $1,x,y,xy$. Each stored triple `[coordinate, monomial, sign]` places a signed matrix variable on one monomial. For the dual variable $C$ of shape 6 by 3 the identity is

$$
\operatorname{tr}(ABC) = \tfrac12 \sum_{h=1}^{10}
[1]\big(P_h(A)Q_h(B)R_h$C$\big).
$$

The bracket takes the constant coefficient after reduction in $S$. Multiplying two monomials XORs their two-bit labels. [Direct convolution](inspect_results.py) checks all 2,916 coefficients of this identity independently of the evaluation code. The factors $x^2-1$ and $y^2-1$ each split into two coprime linear factors. CRT gives four evaluations at the sign pairs, and the constant coefficient is their average. Thus each packet needs four bilinear products, with the third form used for output weights. The factor 1/8 per evaluation is initially distributed as ½ on each edge.

The constructor obtains the packets by balancing the first and fifth column coordinates of the source, grouping consecutive fours and adjusting the fourth sign on an even number of edges. It then regenerates all forty terms from the polynomials. Fixed matrices $B_3,C_6$ in the constructor act by $U B_3, B_3^{-1} V C_6, C_6^{-1} W$ in trace convention. The adjacent matrices cancel. Combined with the outer changes of basis, this gives the small coefficients above. In the main scheme, **150 quotient-ring multiplications account for 600 of the 1,143 products**. The other 543 products use the two ternary seeds.

| CRT-assisted format | Prior ℚ | Here | 40-product blocks | Saved |
|---|---:|---:|---:|---:|
| 9×10×16 | 916 | 914 | 11 | 2 |
| 9×11×16 | 987 | 981 | 15 | 6 |
| 9×13×15 | 1,099 | 1,098 | 15 | 1 |
| 9×13×16 | 1,167 | 1,143 | 15 | 24 |
| 10×13×16 | 1,309 | 1,296 | 9 | 13 |
| 11×13×16 | 1,441 | 1,415 | 4 | 26 |

The 96-product example is already matched over ℤ and beaten at 95 over ℚ for ⟨4,4,8⟩ in the [combined table](audit/ranks.csv). We used the alternative rectangular target. The polynomial realization explains an established seed. The savings arise when grouping and trimming the larger problems.

### What is minimal

For each nonzero vector take out its positive rational content, leaving a primitive integer vector. The product of three contents is the scalar of that rank-one summand. Its denominator in lowest terms is necessary and sufficient to clear that whole summand, since the gcd of the primitive tensor entries is one. The lcm over all summands is $D$. This differs from the denominator of the final sum, which is always one here.

For the rational target, **$D=4$** and the largest individual entry denominator is 2. Using row-major output weights $W_r$, the scalar $\operatorname{tr}(U_r V_r W_r^T)$ is 5/4 for 288 terms, including zero-based term 94. This is an integral linear functional of a rank-one tensor. It is unchanged by product-preserving rescaling and by the usual simultaneous basis changes on the three matrix index spaces, since the matrix product changes by conjugation. Permutation and transposition preserve the multiset of these traces. Thus every equivalent presentation under those operations needs $4\mid D$, and entry height at least two. Both bounds are attained. This uses the [trace obstruction for integer gauges](https://github.com/sriputumbaka/fmm-integer-gauge/tree/4d8eb4fa005c2f1aff2d3198dad89d542fe15c79).

The 1,164-product formula has $D=1$ and height one, the smallest possible for nonzero integer factors. The trace argument leaves open whether a different 1,143-product integer scheme exists.

## Public comparison and novelty

The first snapshot was fetched at 17:19 UTC on 29 December 2026. The [primary manifest](audit/pins.json) records exact URLs, commits, file sizes and SHA-256 digests. The [literature pins](literature/pins.json), [extra witnesses](audit/extra/pins.json) and [14-repository HEAD recheck](audit/head_check.txt) complete the comparison. The sources overlap, often substantially.

| Source at the pinned revision | Evidence for ⟨9,13,16⟩ |
|---|---|
| [Perminov, ranks](https://github.com/dronperminov/FastMatrixMultiplication/blob/9ba3be6133e66af6b6525135516a3768f25a1938/docs/ranks.md) · `9ba3be6133e66af6b6525135516a3768f25a1938` | 1,167 in ternary, integer and rational columns, also checked against the scheme index |
| [He, oblique records](https://github.com/heht24-cyber/fmm-oblique-records/blob/8822c8e8dcb56e1a53a3cdc243ba14bba4d840bd/results_summary.json) · `8822c8e8dcb56e1a53a3cdc243ba14bba4d840bd` | No entry for the target among ten in-range formats |
| [Sedoglavic, Lille](https://fmm.univ-lille.fr/) · [detail page](https://fmm.univ-lille.fr/9x13x16.html) | 1,167 credited to Perminov. The index reports version `310e308547a55f7a353e3b294162f22e95ea7fa3`, a website identifier. The archived index is dated 18 December. |
| [Sedoglavic digest](https://github.com/sedoglavic/fmm_digest/blob/292ac448da19ffbcaa4df8a9a425dc78834e2d5a/fmm_sota.json) · `292ac448da19ffbcaa4df8a9a425dc78834e2d5a` | 1,167, untagged. Tagged evidence supports the field assignments. |
| [Solven MMC](https://github.com/solven-eu/matmulcatalog/tree/4a2c28a23cfc21edb018258c8e644712aeb53c48/docs/comparison) · `4a2c28a23cfc21edb018258c8e644712aeb53c48` | 1,167 imported on all four domains. Its separate 1,104 commutative count admits mixed inputs outside this bilinear model. |
| [Putumbaka](https://github.com/sriputumbaka/fmm-verified-table/blob/30949b89f4a3ceae27c549c12119aa211441b551/table.csv) · `30949b89f4a3ceae27c549c12119aa211441b551` | 1,167 for ternary, integer and rational |
| [Paprzycki's grouped comparison](https://github.com/compxed/fmm-4x4x6/blob/bb89c263f8e9908cbdce665dfc9e29af4e238a76/catalogue/grouped_reference.csv) · `bb89c263f8e9908cbdce665dfc9e29af4e238a76` | 1,167 including its closure |

The [literature audit](literature/README.md) details Kauers, Moosbauer and collaborators, AlphaTensor, AlphaEvolve, binary-only searches and the 2024–2026 paper checks. [Raw observations](literature/observations.csv) distinguish domains. The [issue and search receipt](literature/search_receipt.json) records coverage and omissions. In particular, a claimed 616 for ⟨7,11,12⟩ without a located witness was included conservatively. The [late supplemental audit](audit/extra/README.md) found a [1,984-product public formula for ⟨13,16,16⟩](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/6c4bb0a15098237cb03c33c539af1177f1c672de/astra-research/branches/astra-E/13x16x16_m1984_Q_E48-gauged-outer-certificate.json). Our [1,999-product file](schemes/13x16x16_r1999.json.gz) is valid but loses by 15. It is flagged as a control and excluded from every improvement count.

| Tag | Assessment | Scope |
|---|---|---|
| N0 | Known ingredients and the losing comparison | [Perminov's serendipitous product](https://arxiv.org/abs/2606.02480), [Paprzycki's unequal blocks](https://github.com/compxed/fmm-4x4x6/blob/bb89c263f8e9908cbdce665dfc9e29af4e238a76/GROUPED.md), Smirnov, sign-pair CRT, trace tests, and the 1,999 result |
| N1 | Reproducible implementation results | Sparse polynomial encoding, the small-height presentation, the two shared schedules and their exact checks. No claim of minimal addition count. |
| N2 candidate | Strictly better explicit upper bounds in the audited comparison | 43 certificates pass both the table and recursive composition tests. The primary rational layout expands the eight-coordinate side that the cited unequal-block implementation kept at one per coordinate. Independent priority review remains open. |

These labels separate known methods from the resulting counts. The search covers the named sources and additional public repositories, without assuming every public attachment, preprint revision or simultaneous discovery was indexed. Earlier witnesses should replace a comparison entry if found. Most published counts enter as source claims. The delivered certificates and explicitly noted external checks were exhaustively replayed here.

### Six orders and recursive compositions

Cyclic rotation of the trace and reversal with transposition give all six shapes. The [680-row table](audit/ranks.csv) normalizes sorted dimensions 2 through 16, with source columns retained. The [4,080 permutation rows](audit/permutations.csv.gz) include repeated orders for equal sides. Each delivered file is tested against all six in [comparisons.csv](results/comparisons.csv).

| Order | ℚ | ℤ | 𝔽₂ | ℂ | New ℚ and ℂ | New ℤ and 𝔽₂ |
|---|---:|---:|---:|---:|---:|---:|
| 9×13×16 | 1167 | 1167 | 1167 | 1167 | 1143 | 1164 |
| 9×16×13 | 1167 | 1167 | 1167 | 1167 | 1143 | 1164 |
| 13×9×16 | 1167 | 1167 | 1167 | 1167 | 1143 | 1164 |
| 13×16×9 | 1167 | 1167 | 1167 | 1167 | 1143 | 1164 |
| 16×9×13 | 1167 | 1167 | 1167 | 1167 | 1143 | 1164 |
| 16×13×9 | 1167 | 1167 | 1167 | 1167 | 1143 | 1164 |

[Search code](search.py) starts from published field-compatible upper bounds and classical costs, including every dimension-one slice. For each triple, it tries every positive split along any one axis and every componentwise divisor triple with two nonunit-volume factors. Each operand is independently canonicalized under permutation. Costs combine by addition or multiplication respectively. Both children have smaller volume, so induction covers every tree of these operations. The candidate files are excluded as inputs. A [second ordered computation](verify_closure.py) checked the minima without symmetry reduction and [repeated the test](results/ordered-check.txt) with the new bounds included. None of the winning counts becomes a trivial split or product of the others. The best rational split for the main format is 144 + 1,035 on the inner axis. Its best Kronecker cost is 2 × 615. The integer split uses lengths 4 and 12 on the last axis.

The [closure ledger](results/closure.csv) records the best nontrivial split, the best product, the overall minimum and a further test allowing downward restriction. The last test alternates restrictions and composition to a fixed point through 16, extended for ℚ and ℂ with the [archived reference through 32](audit/grouped_reference.csv.gz). It covers ordinary slicing and Kronecker trees. Nonuniform substitution, projections that annihilate selected products and arbitrary new identities need separate analysis.

## Neighbor search

The sweep tested every ordered triple in the box 4 through 16, or 2,197 orders and 455 sorted formats. For the first two axes it enumerated every positive composition into three and four parts. For the last axis of length $p$, each of eight parts gets either the quotient or the quotient plus one upon division by eight. Every placement of the remainder is tried, including zero-length parts for $p<8$.

For the partially filled last layer the cost uses the rank of the restricted sum of outer products of second and third forms in a group. This equals the rank of the pairing matrix between bases of their column spans, computed by integer elimination. After changing the group basis the constructor directly discards slots with a zero side. The explicit final tensor check is decisive. For each length the search removes duplicate or componentwise dominated vectors of 30 group dimensions, justified by monotonicity after restriction. [The CPU loop](sweep.cpp) evaluates 357,100,380 surviving layouts in both domains, from 425,264,840 initial layouts. These limits describe one family of decompositions.

[The sweep ledger](results/sweep.csv) contains both domain costs for every order. [Selected layouts](results/winners.json) are costed before removing individual products with an empty factor. Permuting local indices to exploit empty coordinates lowered ⟨13,13,16⟩ from 1,671 to 1,669 and ⟨13,14,16⟩ from 1,792 to 1,791. The final counts below are those of the saved tensors.

In this table a single number is the closed public baseline. An arrow gives a strict improvement. The complex column follows the rational bounds throughout these 32 rows. [The field ledger](results/bounds.csv) also supplies each raw minimum before closure.

| Format | ℚ and ℂ | ℤ | 𝔽₂ |
|---|---:|---:|---:|
| 6×13×13 | 678 → **672** | 682 → **678** | 682 → **678** |
| 7×11×16 | 818 → **816** | 818 → **816** | 818 → **816** |
| 7×16×16 | 1143 | 1158 → **1149** | 1158 → **1149** |
| 8×11×11 | 640 | 646 → **645** | 646 → **645** |
| 9×10×16 | 916 → **914** | 920 | 920 |
| 9×11×16 | 987 → **981** | 996 | 996 |
| 9×13×13 | 977 | 986 → **984** | 986 → **984** |
| 9×13×15 | 1099 → **1098** | 1119 | 1119 |
| 9×13×16 | 1167 → **1143** | 1167 → **1164** | 1167 → **1164** |
| 9×14×16 | 1242 | 1256 → **1251** | 1256 → **1251** |
| 10×13×16 | 1309 → **1296** | 1320 → **1315** | 1320 → **1315** |
| 10×16×16 | 1560 → **1558** | 1563 | 1560 |
| 11×11×16 | 1224 → **1211** | 1230 → **1222** | 1230 → **1222** |
| 11×12×13 | 1058 | 1102 → **1089** | 1102 → **1089** |
| 11×13×13 | 1195 → **1194** | 1200 → **1198** | 1200 → **1198** |
| 11×13×14 | 1268 | 1292 → **1286** | 1292 → **1286** |
| 11×13×15 | 1340 | 1362 → **1351** | 1362 → **1351** |
| 11×13×16 | 1441 → **1415** | 1441 → **1426** | 1441 → **1426** |
| 11×14×16 | 1520 | 1540 → **1531** | 1540 → **1531** |
| 11×15×15 | 1528 | 1547 → **1543** | 1547 → **1543** |
| 11×16×16 | 1714 → **1698** | 1740 → **1721** | 1704 |
| 12×13×13 | 1265 | 1298 → **1278** | 1298 → **1278** |
| 12×13×16 | 1509 → **1500** | 1516 → **1512** | 1516 → **1512** |
| 12×14×16 | 1616 → **1615** | 1641 → **1628** | 1638 → **1628** |
| 12×15×16 | 1725 → **1724** | 1725 | 1725 |
| 13×13×13 | 1379 | 1426 → **1405** | 1426 → **1405** |
| 13×13×14 | 1477 | 1511 → **1507** | 1511 → **1507** |
| 13×13×15 | 1568 | 1591 → **1584** | 1591 → **1584** |
| 13×13×16 | 1693 → **1669** | 1709 → **1674** | 1709 → **1674** |
| 13×14×16 | 1796 → **1791** | 1805 → **1797** | 1805 → **1797** |
| 14×14×16 | 1866 | 1939 → **1931** | 1925 |
| 14×15×16 | 2010 | 2030 → **2027** | 2030 → **2027** |

## Coefficients and evaluation cost

Each file in [schemes](schemes/) is sorted-key, compact JSON compressed with gzip at zero timestamp. `shape` lists m,n,p, `rank` is the product count, and each item in `terms` lists U,V,W. A factor contains sorted pairs of a zero-based row-major offset and a nonzero integer or reduced fractional string. Offsets are in A of shape m×n, B of shape n×p and the **ordinary output** of shape m×p. The constructor transposes the third trace edge before storage. [The seed manifest](seeds/sources.json) gives immutable URLs and hashes for all 27 input files. The [upstream license](seeds/LICENSE) and [source notes](SOURCES.md) accompany them.

| Measure | ℚ at 1,143 | ℤ at 1,164 |
|---|---:|---:|
| Nonzeros U / V / W | 8,058 / 14,476 / 14,290 | 7,168 / 9,990 / 8,170 |
| Entries +1 / −1 | 10,282 / 9,790 | 13,317 / 12,011 |
| Entries +½ / −½ | 8,350 / 8,402 | 0 / 0 |
| Separate sums A / B / output | 6,915 / 13,333 / 14,146 | 6,004 / 8,826 / 8,026 |
| Separate additions | 34,394 | 22,856 |
| Shared sums A / B / output | 1,639 / 2,718 / 3,702 | 1,530 / 1,956 / 2,819 |
| **Shared additions** | **8,059** | **6,305** |
| Nonunit power-of-two weights | 1,212 | 0 |
| Final exact divisions by four | 144 | 0 |
| Absolute intermediate bound for inputs of magnitude ≤128 | 485,818,368 | 73,220,096 |

Separate additive cost is nonzeros in U and V minus twice the rank, plus nonzeros in W minus mp. Each sum or difference costs one. Sign changes, wiring and scalar weights are separate from both additions and the rank. [Full per-file statistics](results/statistics.csv) include zero counts and signed histograms. All 27 integer certificates are ternary. All rational coefficients are in {0, ±1, ±2, ±½}.

[The two schedules](circuits/) compute primitive integer input forms, reuse pairs of terms, compute the products and then reverse a linear circuit for the output map. In each of A, B and C, input wires come first. An instruction `[i,c,j,d]` appends the wire `c*w[i]+d*w[j]`. An output pair `[i,c]` reads `c*w[i]`. Multiply the A and B outputs pointwise in order and feed these to C. Divide C's outputs by `divisor` exactly. [The CPU reference](circuits.py) implements this interface. [Independent replay](verify_circuits.py) expands every wire symbolically, checks equality of every term up to the stated divisor and propagates magnitude bounds by the triangle inequality. Signed 32-bit arithmetic suffices for these two schedules with the stated input bound.

For comparison, direct scalar multiplication uses 1,872 products and 1,728 additions. The extra additions and data movement matter. Neither a kernel benchmark nor an end-to-end acceleration claim is included.

## Verification receipt

[verify_door35_fmm.py](verify_door35_fmm.py) is standalone, with no import from the constructor, search, audit or schedules. It rejects malformed entries, missing files and mismatched SHA-256 digests. It then performs two separate algebraic checks.

1. Clear primitive contents with the common denominator D. For each first-input position (i,j), accumulate a dense slice using arbitrary-precision integers. The expected slice has D only at second-input (j,l) and output (i,l), for every l. Equality includes all structural zeros. Total entries per file are (mnp)².
2. Independently clear all individual coefficients by d and pack the A axis into powers of two. The base exceeds the sum over products of the three scaled maximum absolute coefficients multiplied together, plus d³. Each signed residual digit has magnitude less than the base. If a packed residual is zero, reduction modulo the base forces the lowest digit to vanish. Division and repetition prove all remaining digits vanish. There is no probabilistic test.

Each checker rejects **15 algebraic corruptions per file**. Remove or duplicate a product, then for each of three factors change a sign, perturb by one unit, add a larger offset and exchange two unequal entries. Finally drop a denominator. For a ternary file the last test first verifies an equivalent reciprocally scaled term and then removes one denominator. Mutations run after parsing so the digest check cannot count as an algebraic rejection.

| Invocation | Result | Receipt |
|---|---|---|
| `python -I -B verify_door35_fmm.py` | PASS | [stdout](results/isolated.txt) |
| `python -I -O -B verify_door35_fmm.py` | PASS | [stdout](results/optimized.txt) |
| `python -I -B -W error verify_door35_fmm.py` | PASS | [stdout](results/warnings.txt) |

All three runs produced byte-identical output. [Auxiliary checks](results/aux-isolated.txt) also matched in all three modes. No verifier uses a bare assertion. The entire replay ran with `CUDA_VISIBLE_DEVICES=""`.

```text
PASS sha256=44 schemes=44 exhaustive_entries=228417504 packed_checks=44 corruptions_rejected_by_both=660
```

Of those entries, 217,341,920 belong to the 43 improving certificates. The other 11,075,584 belong to the control. [R4 hashes](results/R4.sha256) and the [scheme manifest](schemes/SHA256SUMS) support independent comparison.

| Object | SHA-256 |
|---|---|
| Each main stdout | `6347430133be2c752766937ab46297bb4eede52285795d146e29e4d3bea8f378` |
| Each auxiliary stdout | `131a5763ed9caf523b36aa13c0074cdde381cbb6d137662cf8d6e2f61522386a` |
| schemes/SHA256SUMS | `0cd8ea7de7711fd15f158c653af95a92494f7cae36434c828541bd6371bfa067` |
| 9×13×16, rank 1,143 | `6cb059ef4557b23f8fd18aa2535d21d14db02f39ac9ec2564e5113f3bf92b9bc` |
| 9×13×16, rank 1,164 | `fc77729d3a0cdec0ec67fd8b84aeb444e116e8c1e7b09275da675cbf95534145` |

The packet is staged locally for review. No external submission was made.
