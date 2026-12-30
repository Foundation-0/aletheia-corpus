# Door 42 · Exact-rational spherical codes, Wave 2

**280 distinct, nonredundant improvements** clear the twelve-place ceilings in three snapshots of [Henry Cohn's table](https://spherical-codes.org/) on December 29, 2026. A separate [18:18 UTC recheck](receipts/freshness.txt) confirmed all 280 source sizes and ceilings again. The independent verifier checked **44,410 rational unit vectors and 3,714,523 unordered pairs** per run. All three interpreter modes passed. Every requested dimension has an improvement. Dimensions 21–24 are excluded.

[Complete comparisons.csv](comparisons.csv) · [Certificates](codes/) · [Verifier](verify_door42_spherical_codes.py) · [R4 receipt](receipts/R4.txt) · [Source pins](prior_art/sources.csv) · [Review ZIP](review_integer_directions.zip) · [SHA256SUMS](SHA256SUMS)

The largest decrease is at **178 points in dimension 32**. The old ceiling of 0.120307105730, inherited from 179 points, drops to **0.118996955225**. The new [178-point code](codes/d32-n0178.json) also clears the published 177-point value. One further deletion and optimization produces a [177-point code](codes/d32-n0177.json) with the still lower ceiling **0.118758823604**.

These are constructive upper bounds on the minimum possible maximum inner product. Their novelty is relative to the archived public comparisons. No submission was made. Worldwide priority, optimality, and table acceptance remain open.

## Results by dimension

The first dimension range contributes 80 improvements and 1,080,169 pairs. The second contributes 200 improvements and 2,634,354 pairs. “Explicit” and “inherited” describe the old benchmark. “Design” and “refined” describe the new starting geometry. “Seeds” counts public files screened, including unsuccessful trials. A tick is $10^{-12}$.

| Dimension | Seeds | Explicit | Inherited | Design | Refined | Wins | Exact pairs | Largest drop in ticks |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 13 | 64 | 11 | 0 | 0 | 11 | 11 | 139,257 | 7 |
| 14 | 73 | 6 | 0 | 0 | 6 | 6 | 81,034 | 1 |
| 15 | 48 | 3 | 0 | 0 | 3 | 3 | 43,892 | 3 |
| 16 | 67 | 15 | 0 | 0 | 15 | 15 | 254,846 | 1 |
| 17 | 88 | 17 | 1 | 0 | 18 | 18 | 220,404 | 52,691 |
| 18 | 62 | 12 | 0 | 0 | 12 | 12 | 167,894 | 2 |
| 19 | 33 | 4 | 4 | 4 | 4 | 8 | 51,091 | 8 |
| 20 | 24 | 2 | 5 | 0 | 7 | 7 | 121,751 | 84 |
| 25 | 82 | 20 | 0 | 0 | 20 | 20 | 219,685 | 90 |
| 26 | 92 | 30 | 1 | 3 | 28 | 31 | 386,333 | 4,247,362 |
| 27 | 107 | 30 | 1 | 1 | 30 | 31 | 410,460 | 6,146,300 |
| 28 | 76 | 16 | 0 | 0 | 16 | 16 | 234,353 | 86 |
| 29 | 93 | 27 | 0 | 0 | 27 | 27 | 377,452 | 96,511 |
| 30 | 90 | 24 | 0 | 0 | 24 | 24 | 271,583 | 5,069,306 |
| 31 | 94 | 18 | 2 | 0 | 20 | 20 | 302,388 | 1,597,851 |
| 32 | 98 | 30 | 1 | 0 | 31 | 31 | 432,100 | 1,310,150,505 |
| **All** | 1,191 | 265 | 15 | 8 | 272 | 280 | 3,714,523 | 1,310,150,505 |

The 265 explicit comparisons account for 3,519,789 pairs. The 15 inherited comparisons account for 194,734. Each improved ceiling is strictly lower than every larger new ceiling in its dimension. Removing points from any larger new code therefore cannot supply the reported smaller ceiling by monotonicity alone. The [release audit](receipts/release.txt) also checked that every improved smaller size implied by these ceilings has a separate entry.

### Twelve gains of at least one million ticks

The size links open certificates. The source-size links point to the live information pages. The printed decimals use the saved versions. Pair indices start at one.

| Dimension | Size | Source size | Old | New | Drop in ticks | Maximizing pair |
|---:|---:|---:|---:|---:|---:|---:|
| 32 | [178](codes/d32-n0178.json) | [179](https://spherical-codes.org/code/32/179) | 0.120307105730 | 0.118996955225 | 1,310,150,505 | 96-136 |
| 32 | [177](codes/d32-n0177.json) | [177](https://spherical-codes.org/code/32/177) | 0.119524059424 | 0.118758823604 | 765,235,820 | 99-175 |
| 32 | [191](codes/d32-n0191.json) | [191](https://spherical-codes.org/code/32/191) | 0.127700806188 | 0.127694275843 | 6,530,345 | 36-42 |
| 27 | [112](codes/d27-n0112.json) | [112](https://spherical-codes.org/code/27/112) | 0.090635278280 | 0.090629131980 | 6,146,300 | 4-66 |
| 30 | [149](codes/d30-n0149.json) | [149](https://spherical-codes.org/code/30/149) | 0.105508659379 | 0.105503590073 | 5,069,306 | 32-39 |
| 30 | [177](codes/d30-n0177.json) | [177](https://spherical-codes.org/code/30/177) | 0.127643553945 | 0.127638933967 | 4,619,978 | 66-88 |
| 32 | [192](codes/d32-n0192.json) | [192](https://spherical-codes.org/code/32/192) | 0.127851886373 | 0.127847330114 | 4,556,259 | 17-158 |
| 27 | [133](codes/d27-n0133.json) | [133](https://spherical-codes.org/code/27/133) | 0.110390121716 | 0.110385681329 | 4,440,387 | 8-60 |
| 26 | [182](codes/d26-n0182.json) | [182](https://spherical-codes.org/code/26/182) | 0.142703323869 | 0.142699076507 | 4,247,362 | 82-177 |
| 32 | [193](codes/d32-n0193.json) | [193](https://spherical-codes.org/code/32/193) | 0.127942324780 | 0.127938429203 | 3,895,577 | 123-158 |
| 31 | [189](codes/d31-n0189.json) | [190](https://spherical-codes.org/code/31/190) | 0.128222883465 | 0.128221285614 | 1,597,851 | 57-94 |
| 27 | [184](codes/d27-n0184.json) | [184](https://spherical-codes.org/code/27/184) | 0.141961576171 | 0.141960441928 | 1,134,243 | 8-125 |

Of the 280 decreases, 189 are one tick, 91 are at least two ticks and 35 are at least 100 ticks. The narrowest clearance below a **new** ceiling is at [$(16,212)$](codes/d16-n0212.json). Its maximum is between 0.249986386270995616171550 and 0.249986386270995616171551. The new ceiling is 0.249986386271. All 280 clear their new ceilings by more than $4.383828\times10^{-15}$.

## Law 4 · Pinning and prior art

Cite Henry Cohn, [Table of spherical codes, DSpace@MIT](https://dspace.mit.edu/handle/1721.1/153543). We saved the [web page](https://spherical-codes.org/), [plain export](https://spherical-codes.org/plain), [upload rule](https://spherical-codes.org/upload-code), [credited coordinates](prior_art/coordinate_credits.csv) and selected geometric references. The [inventory](prior_art/sources.csv) gives UTC save times and HTTP dates separately. These digests cover the complete response bodies.

| Table snapshot | HTTP time, UTC on 2026-12-29 | SHA-256 |
|---|---|---|
| [cohn.html](prior_art/cohn.html) | 17:55:05 | `06360267b994a1282934a77c105726a546ffccb83db3517e40fb0847e9fbfb80` |
| [cohn.txt](prior_art/cohn.txt) | 17:55:04 | `c2c589a186cb14dd49f1cffab89aca11d4246a6bee7415262e6a85fb4e8dbdaa` |
| [latest.html](prior_art/latest.html) | 18:05:18 | `dce203ba05216e818d94c131c09852a8eb20e85ed8acc65bcb686bbfa5e2eeb9` |
| [latest.txt](prior_art/latest.txt) | 18:05:20 | `2743b256e2eefcaa7c471b2d883337729d21c75c36d97cf4cd1b2725714ba197` |
| [closing.html](prior_art/closing.html) | 18:10:19 | `9c8670f35263fb09374b3b5ac75be9720d87eca193c5284de731f8b38e75cd1f` |
| [closing.txt](prior_art/closing.txt) | 18:10:21 | `a029000165debad152b2f7900442006b90c9560c9324f050fca2a6a8d0e72fa7` |

Both formats agreed in scope at each fetch. The numbers of explicit rows were 8,890, 8,893 and 8,894. Relative to the original, the rechecks changed or added 52 and 64 rows respectively. All [listed changes](receipts/snapshot_changes.txt) were above 220 points. The verifier checks the source size, decimal, polynomial and reference at every result across all three snapshots.

For each dimension $d$ and $2d<N\le1024$, let $M$ be the smallest listed size at least $N$. The listed values increase strictly with size, independently checked in each snapshot. Deleting $M-N$ points cannot increase the largest cosine. This gives the [15,664-row expansion](prior_art/benchmarks.csv). The old ceiling is $C/T$ with $T=10^{12}$. For exact maximum $t$, we require

$$
\frac{\lceil Tt\rceil}{T}<\frac CT,\qquad\text{equivalently}\qquad Tt\le C-1.
$$

A strict inequality $t<C/T$ alone would give false credit to some equal-ceiling configurations. The verifier rejects a synthetic half-tick change and accepts the full-tick boundary.

**Scope of the search.** The site-wide table was downloaded in full. The coordinate sweep was selective. It covered 1,191 explicit files without a listed polynomial, prioritizing Joseph Ryan Crawford through size 220 and including other contributors through 100, plus separately pinned design references. The [download ledger](prior_art/seeds/sources.tsv) records UTC and SHA-256 for every sweep input. The [Sloane catalogue](https://neilsloane.com/packings/) with R. H. Hardin, W. D. Smith and others includes the 16-dimensional Nordstrom–Robinson and Barnes–Wall examples. The structural controls generated those geometries directly.

**Historical screen.** Using the original timestamps and hashes retained from Wave 1, the [offline comparison](prior_art/archives/screen.py) read 15,664 rows from [Ilmari Vahteristo](https://doi.org/10.5281/zenodo.23270586), 504 from [Arhan Canli](https://github.com/arhancanli/quantavane-spherical-codes/blob/main/codes/MANIFEST.tsv), and 2,720 from [Chance Kremer](https://doi.org/10.5281/zenodo.25018945). Across these 18,888 metadata rows, including deletion comparisons, [no recorded value](receipts/archives-isolated.txt) cleared the original pin by a full tick. The source precision varies. This screen cannot rule out unpublished results or replace exact checks of historical coordinates. [Attribution and archive details](prior_art/README.md)

**Last live check.** After R4, the [release check](prior_art/release/check.py) fetched [HTML](prior_art/release/index.html) and [plain text](prior_art/release/plain.txt) again at 18:18 UTC. The two formats agreed on 8,895 explicit rows in scope. Minimizing the published value over every equal or larger size in each dimension gave the same source sizes and bounds for all 280 comparisons. The [receipt](receipts/freshness.txt) records both UTC completion times and SHA-256 values. This additional check is separate from the three snapshots used in R4.

## Eight improvements from algebraic starts

The generators use explicit formulas and finite incidence data. Four use high-precision latitude equations. Four also use numerical optimization of a generated design. Public geometry influenced the searches as documented below. These eight witnesses contribute 28,030 pairs.

| Dimension | Size | Source size | Old | New | Drop in ticks | Maximizing pair |
|---:|---:|---:|---:|---:|---:|---:|
| 19 | [95](codes/d19-n0095.json) | [102](https://spherical-codes.org/code/19/102) | 0.142857142858 | 0.142857142850 | 8 | 31-33 |
| 19 | [96](codes/d19-n0096.json) | [102](https://spherical-codes.org/code/19/102) | 0.142857142858 | 0.142857142853 | 5 | 31-33 |
| 19 | [97](codes/d19-n0097.json) | [102](https://spherical-codes.org/code/19/102) | 0.142857142858 | 0.142857142856 | 2 | 33-65 |
| 19 | [98](codes/d19-n0098.json) | [102](https://spherical-codes.org/code/19/102) | 0.142857142858 | 0.142857142857 | 1 | 25-29 |
| 26 | [72](codes/d26-n0072.json) | [72](https://spherical-codes.org/code/26/72) | 0.067311028588 | 0.067311028490 | 98 | 18-45 |
| 26 | [73](codes/d26-n0073.json) | [74](https://spherical-codes.org/code/26/74) | 0.067311028589 | 0.067311028560 | 29 | 31-61 |
| 26 | [74](codes/d26-n0074.json) | [74](https://spherical-codes.org/code/26/74) | 0.067311028589 | 0.067311028570 | 19 | 48-72 |
| 27 | [59](codes/d27-n0059.json) | [59](https://spherical-codes.org/code/27/59) | 0.039966730086 | 0.039966671416 | 58,670 | 37-58 |

### Signed bases and tilted poles in dimension 19

Start with the coordinate basis of $\mathbb R^{16}$ and the two signed Walsh bases $(-1)^{i\cdot j}/4$ and $(-1)^{i\cdot j+j_1j_2+j_3j_4}/4$, indexed by $\mathbb F_2^4$. The latter two signed sets are $\mathrm{RM}(1,4)$ and a quadratic coset. Their absolute transition products are $1/4$. Giving the three bases equilateral latitudes of squared norm $1/7$ recovers the geometry of the [Ericson–Zinoviev 96-point reference](prior_art/18-96.html). The four benchmarks inherit [Cohn's 102-point extension](prior_art/19-102.html).

In the lift, one basis uses a descending sequence of signed heights. One tilted pole at odd sizes leaves more room on the opposite side than the two poles at even sizes. Each size has its own solution. The [55-digit construction](designs/triangle.py) uses 150 bisections per root. The proof checks $7t<1$ directly for all four rational codes. [Latitude equations and parameters](designs/README.md)

### Butson matrix in dimension 26

The [25-dimensional reference](prior_art/25-72.html) is credited to Drew Garman. Enumerate a dephased $12\times12$ matrix $H$ of cube roots of unity with $HH^*=12I$. Form two systems of 12 triangles by multiplying the coordinate basis and the rows of $-H/\sqrt{12}$ by the three cube roots of unity. Split real and imaginary components, scale by $\sqrt{1-t_0}$ and attach opposite latitudes $\pm\sqrt{t_0}$ with $t_0=1/(1+8\sqrt3)$.

The [Cohn 72-point](prior_art/seeds/26-72.csv) and [Jay 74-point](prior_art/seeds/26-74.csv) files suggested a pattern of distinguished triangle vertices. The [implementation](designs/hadamard.py) generates its own matrix, varies heights on a geometric sequence of scales, solves for tangent displacements, then fits up to two poles by linear programming. The verifier also checks $191t^2+2t-1<0$, hence $t<t_0$.

### Affine plane of order five in dimension 27

[Cohn's 55-point reference](prior_art/25-55.html) suggests the 25 points and 30 lines of the affine plane over $\mathbb F_5$. The [Cohn 26-dimensional](prior_art/seeds/26-57.csv) and [Crawford 27-dimensional](prior_art/seeds/27-58.csv) configurations motivated the orbit grouping and poles. Scalar multiplication fixes the origin and six lines through it. Twelve four-element orbits become regular tetrahedra. Varying their centers and radii, moving the seven fixed points and adding four poles reduces the search to 23 rows. A damped active-set minimax step follows L-BFGS-B. The [derivation](higher/README.md) and [code](higher/affine_plane.py) give the full expansion.

The [incumbent credited to Arhan Canli](prior_art/27-59.html) has a degree-75 polynomial $P$. Write the printed root prefix as $a/q$ with $q=10^{31}$. For $Q(y)=q^{75}P((a+y)/q)=\sum b_jy^j$, the verifier checks $Q(0)Q(1)<0$ and $|b_1|>\sum_{j\ge2}j|b_j|$. Thus exactly one root occurs in the displayed interval. The new maximum lies strictly below $a/q$. This comparison makes no assertion about local rigidity of the old code.

### Structural controls

The [46 comparisons](controls/results.csv) include Coxeter–Todd and Barnes–Wall shell projections, the length-16 Nordstrom–Robinson instance of Kerdock and extended Preparata, Reed–Muller cosets and shortenings, Golay octads and the signed lines related to a Leech section. The [construction notes](controls/README.md) give the shell sizes, cap selection and Steiner incidence checks. Eleven tie the old ceiling and 35 are worse. The [additional screen](higher/controls.txt) revisits overlapping families. None of these controls enter the improvement count or pair total.

## Public-coordinate refinements

The 272 refinements contribute 3,686,493 pairs. There are **261 distinct public starting files** with a same-size improvement. Eleven additional witnesses follow a deletion and fresh optimization. The seed credits by resulting size are 264 to [Joseph Ryan Crawford](https://github.com/jrc-exp/spherical-codes-records), seven to Henry Cohn and one to Antoine Jay. The [README](README.md) lists the exceptions individually. The CSV separates `source_N` and `cohn_credit` for the old benchmark from `seed_N`, `seed_credit`, `seed_url` and `seed_sha256` for the numerical start.

The [CPU search](search/README.md) adapts Wave 1's sparse contact objective. For initial unit rows $x_i$ and displacement variables $z_i$, set $y_i=x_i+h z_i$. Minimize the squared positive parts of
$$
\frac{y_i\cdot y_j-a\|y_i\|\|y_j\|}{h}
$$
on a band of near contacts. The [C11 kernel](search/contact.c) uses extended precision for initial offsets and a rationalized norm difference at small steps. SciPy L-BFGS-B tries progressively lower target cosines. A dense NumPy variant uses normalized rows on all pairs. Double precision and compiler optimizations enter only the search. The [saved directions](search/out/) make certificate reconstruction independent of numerical convergence.

At $(32,179)$ the new ceiling after refinement is 0.120306720837. Removing row 7, continuing the sparse search, and then switching to the normalized dense objective lowers the 178-point ceiling by **1,310,150,505 ticks** relative to the public 179-point file. Removing row 128 of that 178-point result and optimizing again beats the explicit $(32,177)$ entry by 765,235,820 ticks. The [next deletion](search/descend.log) failed to improve the published 176-point value. A separate same-size refinement at 176 points succeeds.

## Law 3 · Exact rational proof

### From decimal directions to rational unit vectors

The [builder](build_codes.py) treats each archived decimal as an exact fraction and clears denominators within each row, giving $y\in\mathbb Z^d$. Let $k$ be the first largest-magnitude component, $G=10^{18}$ for coordinate refinements or $10^{30}$ for designs, and $L=\lfloor G\sqrt{y\cdot y}\rfloor$, computed by integer square root. For $j\ne k$ use nearest-integer rounding with ties to even,
$$
u_j=\operatorname{round}\!\left(\frac{G^2 y_j}{L+G|y_k|}\right),\qquad S=\sum_{j\ne k}u_j^2.
$$
Set $x_j=2Gu_j$ away from the pole, $x_k=\operatorname{sign}(y_k)(G^2-S)$ and $q=G^2+S$. The integer identity
$$
\sum_j x_j^2=4G^2 S+(G^2-S)^2=(G^2+S)^2
$$
holds for every choice of parameters. Divide all components and $q$ by their common gcd. The [certificates](codes/) store rows `[q,x1,...,xd]` representing $x/q$ exactly. The largest JSON is 255,995 bytes. Each `maximum` field is the reduced rational maximum cosine.

### Independent verifier and mutations

[verify_door42_spherical_codes.py](verify_door42_spherical_codes.py) imports no study module, uses integer and `Fraction` arithmetic, and never reconstructs the builder's projection. It checks every positive denominator and exact norm, and uses a full set of modular pivots modulo 1,000,000,007 to prove that the integer rows span dimension $d$. Positive row scaling preserves rank. For each pair it forms signed $z=x_i\cdot x_j$ and $b=q_i q_j$ and checks both $Tz<Cb$ and $Tz\le(C-1)b$. It maximizes $z/b$ by cross multiplication, recording the first maximizing pair and its multiplicity.

The verifier checks the archived ray angles, table references, source hashes, rational maxima, 24-place enclosures, integer ceilings, every review CSV, and dominance against all larger new witnesses. The check of proximity to saved directions is separate from the exact unit and pair tests. A public pair in each refinement's old benchmark has normalized cosine strictly above the new maximum, treating the original decimal strings as exact. The [supplemental audit](audit_release.py) exhibits such a pair for the eight designs too. Those comparisons bound the maxima of the downloaded files without assigning extra precision to their intended configurations.

The [18 adversarial tests](receipts/isolated.txt) bypass the manifest when testing geometry. They include adding one to a numerator, rotating a copy of a unit vector by a small rational rotation to create a distinct violating pair, repeating a point, altering the denominator, losing a column or point, changing the dimension, forging a bound or contact, malformed JSON and threshold edge cases. The source audit rejects bare assertions and inexact numeric literals. Every mutation failed for its intended reason in each interpreter mode.

### Export margin and scope

The [review ZIP](review_integer_directions.zip) contains all 280 nonredundant codes as integer directions. The longest integer occupies 61 characters. The [audit](receipts/release.txt) bounds sensitivity to one specific conversion. If each exact unit component changes by at most $2^{-53}$, the row error is at most $\sqrt{32}\,2^{-53}$. Exact renormalization at most doubles that error by the reverse triangle inequality. The product of two unit vectors changes by less than $24\cdot 2^{-53}$. Every verified slack below its new ceiling exceeds this bound. This argument assumes that componentwise error model and exact renormalization. It does not test the site's parser, internal precision, or acceptance process.

## SOP-27 Why-Peel

1. **Why did the 178-point code gain much more than the 179-point code?** The public table used the same ceiling for both. Removing a point with many near contacts opened enough room to lower the target repeatedly. The [sparse trace](search/advance.log) reached a decrease of roughly 0.00028032. The [dense trace](search/dense.log) increased it to roughly 0.00131015.
2. **Why did additional search help at much smaller scales?** In dimension 15 at 159 points the first target missed the one-tick boundary. A longer solve near that boundary found a feasible displacement. A further step ultimately saved three ticks. The [first pass](search/sweep.log) and [longer solve](search/deep1.log) record both outcomes.
3. **Why did some design lifts improve while most controls did not?** Adding orthogonal axes preserves the old contact maximum. Varying heights and moving existing contacts changes it. In dimension 19 a single pole at odd sizes freed a larger first displacement. This produced eight and two ticks at 95 and 97 points, compared with five and one by deleting from the next even size.
4. **Why are the last-place changes credible?** Numerical gains only select directions. The norm identity is exact, all pair comparisons are signed integer inequalities, and a second check shows a larger pair in the old file. A rounded decimal tie receives no credit.
5. **Why count 280 distinct improvements?** The benchmark may itself be inherited. Separately, the new code must survive comparison with every larger candidate in the study. All 280 survive. Eleven come from deletion followed by reoptimization. Each counted size has its own strictly better bound.

### Novelty classification

* **N0.** The lattice shells, code families, stereographic identity, local optimization and point deletion are established techniques. The [Crawford project](prior_art/crawford.md) also documents earlier algebraic and coordinate searches.
* **N1.** The concrete contribution is the set of 280 rational witnesses with strict displayed improvements at the pinned dates. Eight begin from generated geometric designs. The detailed constructions and contacts allow direct inspection.
* **N2.** No new general optimality theorem, universal construction guarantee or LP/SDP upper bound on cardinality is claimed.

## R4 receipts and SHA-256

CPU-only runs used `CUDA_VISIBLE_DEVICES=""`, single-threaded numerical libraries and up to four CPU workers. No GPU or Lean build was used. The [R4 receipt](receipts/R4.txt) records CPython 3.14.8, start and exit times in UTC and SHA-256 digests. Pair counts above count one full verification, with no multiplication by the number of runs.

| Interpreter mode | Exit UTC | Status | Transcript |
|---|---|---|---|
| `python3 -I -B` | 18:11:22 | 0 | [isolated](receipts/isolated.txt) |
| `python3 -I -O -B` | 18:11:39 | 0 | [optimized](receipts/optimized.txt) |
| `python3 -I -B -W error` | 18:11:58 | 0 | [warnings](receipts/warnings.txt) |

The three verifier transcripts are byte-identical. The [offline rebuild](receipts/replay.txt) regenerated all JSONs and the CSV byte-for-byte and compared all integer exports. The [numerical highlight replay](receipts/highlights.txt) reproduced all eight design files and the 179 → 178 → 177 sequence in dimension 32. Replaying the full floating-point search on other hardware may give different directions.

| Item | SHA-256 |
|---|---|
| [Verifier](verify_door42_spherical_codes.py) | `7735976f43ef2f227daad8b9ec24153fc7d67489a3d50807b0fc1323dc86a015` |
| [Verifier stdout](receipts/isolated.txt) | `b82b541403101a6fdbc20b422de8308228ed936f219513f38e0cefd4786aa225` |
| [Input manifest](DATA_SHA256SUMS) | `03d21c99027f5b939e070d653e35aa2f9c2657d098a0eed1b73dd88ff2ce087d` |
| [Certificate manifest](codes/SHA256SUMS) | `eb51346f8871bfa5d935169177d71937548bc0419133962808325a65289c38f6` |
| [Comparisons](comparisons.csv) | `c96aed7f079e2442da3e15981dfb70a1041400c2801ed5b73acdb0015723bb7d` |
| [Review ZIP](review_integer_directions.zip) | `1ac829feb2bdcab787cc96b576584ce85ab24960cdd0eacd39a11c3705f020da` |

The top-level [SHA256SUMS](SHA256SUMS) covers the full study, including this report. It excludes itself and the live launcher log. Run the following from the study directory with Python 3.12 or later. The [README](README.md) provides the file format and optional numerical replay instructions.

```bash
export CUDA_VISIBLE_DEVICES=""
sha256sum --check --quiet SHA256SUMS
python3 -I -B verify_door42_spherical_codes.py
python3 -I -B audit_release.py
python3 -I -B prior_art/release/check.py
bash run_r4.sh
bash replay.sh
```

## Appendix · All 280 comparisons

The [full CSV](comparisons.csv) includes the exact rational maximum, its decimal enclosure, maximizing pair and multiplicity, number of comparisons, old pair, benchmark and seed credits, URLs, hashes, generation path and deletion status. In this table a source size above the certified size indicates an inherited benchmark. The last column identifies the design family or the public contributor and starting size.

| Dimension | Certified size | Source size | Old ceiling | New ceiling | Ticks saved | Starting geometry |
|---:|---:|---:|---:|---:|---:|---|
| 13 | [107](codes/d13-n0107.json) | 107 | 0.257042800957 | 0.257042800956 | 1 | Crawford [107](https://spherical-codes.org/coordinates/13/107) |
| 13 | [114](codes/d13-n0114.json) | 114 | 0.262874490554 | 0.262874490553 | 1 | Crawford [114](https://spherical-codes.org/coordinates/13/114) |
| 13 | [124](codes/d13-n0124.json) | 124 | 0.274769039949 | 0.274769039948 | 1 | Crawford [124](https://spherical-codes.org/coordinates/13/124) |
| 13 | [126](codes/d13-n0126.json) | 126 | 0.275876734053 | 0.275876734046 | 7 | Crawford [126](https://spherical-codes.org/coordinates/13/126) |
| 13 | [130](codes/d13-n0130.json) | 130 | 0.282233511043 | 0.282233511042 | 1 | Crawford [130](https://spherical-codes.org/coordinates/13/130) |
| 13 | [143](codes/d13-n0143.json) | 143 | 0.294223253538 | 0.294223253537 | 1 | Crawford [143](https://spherical-codes.org/coordinates/13/143) |
| 13 | [186](codes/d13-n0186.json) | 186 | 0.316361147451 | 0.316361147450 | 1 | Crawford [186](https://spherical-codes.org/coordinates/13/186) |
| 13 | [190](codes/d13-n0190.json) | 190 | 0.320578201120 | 0.320578201119 | 1 | Crawford [190](https://spherical-codes.org/coordinates/13/190) |
| 13 | [191](codes/d13-n0191.json) | 191 | 0.321359026119 | 0.321359026118 | 1 | Crawford [191](https://spherical-codes.org/coordinates/13/191) |
| 13 | [199](codes/d13-n0199.json) | 199 | 0.328605962761 | 0.328605962760 | 1 | Crawford [199](https://spherical-codes.org/coordinates/13/199) |
| 13 | [201](codes/d13-n0201.json) | 201 | 0.329053446404 | 0.329053446403 | 1 | Crawford [201](https://spherical-codes.org/coordinates/13/201) |
| 14 | [129](codes/d14-n0129.json) | 129 | 0.255280861870 | 0.255280861869 | 1 | Crawford [129](https://spherical-codes.org/coordinates/14/129) |
| 14 | [142](codes/d14-n0142.json) | 142 | 0.269113702551 | 0.269113702550 | 1 | Crawford [142](https://spherical-codes.org/coordinates/14/142) |
| 14 | [157](codes/d14-n0157.json) | 157 | 0.275913526186 | 0.275913526185 | 1 | Crawford [157](https://spherical-codes.org/coordinates/14/157) |
| 14 | [180](codes/d14-n0180.json) | 180 | 0.294059207765 | 0.294059207764 | 1 | Crawford [180](https://spherical-codes.org/coordinates/14/180) |
| 14 | [185](codes/d14-n0185.json) | 185 | 0.294068463938 | 0.294068463937 | 1 | Crawford [185](https://spherical-codes.org/coordinates/14/185) |
| 14 | [187](codes/d14-n0187.json) | 187 | 0.294112766749 | 0.294112766748 | 1 | Crawford [187](https://spherical-codes.org/coordinates/14/187) |
| 15 | [159](codes/d15-n0159.json) | 159 | 0.252537788257 | 0.252537788254 | 3 | Crawford [159](https://spherical-codes.org/coordinates/15/159) |
| 15 | [176](codes/d15-n0176.json) | 176 | 0.256930781260 | 0.256930781259 | 1 | Crawford [176](https://spherical-codes.org/coordinates/15/176) |
| 15 | [179](codes/d15-n0179.json) | 179 | 0.257104460494 | 0.257104460493 | 1 | Crawford [179](https://spherical-codes.org/coordinates/15/179) |
| 16 | [87](codes/d16-n0087.json) | 87 | 0.168557452058 | 0.168557452057 | 1 | Crawford [87](https://spherical-codes.org/coordinates/16/87) |
| 16 | [116](codes/d16-n0116.json) | 116 | 0.192447736184 | 0.192447736183 | 1 | Crawford [116](https://spherical-codes.org/coordinates/16/116) |
| 16 | [125](codes/d16-n0125.json) | 125 | 0.199987402886 | 0.199987402885 | 1 | Crawford [125](https://spherical-codes.org/coordinates/16/125) |
| 16 | [127](codes/d16-n0127.json) | 127 | 0.199994127971 | 0.199994127970 | 1 | Crawford [127](https://spherical-codes.org/coordinates/16/127) |
| 16 | [170](codes/d16-n0170.json) | 170 | 0.237375015057 | 0.237375015056 | 1 | Crawford [170](https://spherical-codes.org/coordinates/16/170) |
| 16 | [201](codes/d16-n0201.json) | 201 | 0.249711506991 | 0.249711506990 | 1 | Crawford [201](https://spherical-codes.org/coordinates/16/201) |
| 16 | [202](codes/d16-n0202.json) | 202 | 0.249792389583 | 0.249792389582 | 1 | Crawford [202](https://spherical-codes.org/coordinates/16/202) |
| 16 | [205](codes/d16-n0205.json) | 205 | 0.249868396851 | 0.249868396850 | 1 | Crawford [205](https://spherical-codes.org/coordinates/16/205) |
| 16 | [206](codes/d16-n0206.json) | 206 | 0.249911680724 | 0.249911680723 | 1 | Crawford [206](https://spherical-codes.org/coordinates/16/206) |
| 16 | [207](codes/d16-n0207.json) | 207 | 0.249933130015 | 0.249933130014 | 1 | Crawford [207](https://spherical-codes.org/coordinates/16/207) |
| 16 | [208](codes/d16-n0208.json) | 208 | 0.249953564492 | 0.249953564491 | 1 | Crawford [208](https://spherical-codes.org/coordinates/16/208) |
| 16 | [210](codes/d16-n0210.json) | 210 | 0.249967717276 | 0.249967717275 | 1 | Crawford [210](https://spherical-codes.org/coordinates/16/210) |
| 16 | [211](codes/d16-n0211.json) | 211 | 0.249983096984 | 0.249983096983 | 1 | Crawford [211](https://spherical-codes.org/coordinates/16/211) |
| 16 | [212](codes/d16-n0212.json) | 212 | 0.249986386272 | 0.249986386271 | 1 | Crawford [212](https://spherical-codes.org/coordinates/16/212) |
| 16 | [213](codes/d16-n0213.json) | 213 | 0.249988770758 | 0.249988770757 | 1 | Crawford [213](https://spherical-codes.org/coordinates/16/213) |
| 17 | [90](codes/d17-n0090.json) | 90 | 0.163881972900 | 0.163881972899 | 1 | Cohn [90](https://spherical-codes.org/coordinates/17/90) |
| 17 | [98](codes/d17-n0098.json) | 98 | 0.168144371433 | 0.168144371432 | 1 | Cohn [98](https://spherical-codes.org/coordinates/17/98) |
| 17 | [105](codes/d17-n0105.json) | 105 | 0.170735590197 | 0.170735590196 | 1 | Crawford [105](https://spherical-codes.org/coordinates/17/105) |
| 17 | [138](codes/d17-n0138.json) | 138 | 0.199947922928 | 0.199947922927 | 1 | Crawford [138](https://spherical-codes.org/coordinates/17/138) |
| 17 | [143](codes/d17-n0143.json) | 143 | 0.201916550715 | 0.201916550714 | 1 | Crawford [143](https://spherical-codes.org/coordinates/17/143) |
| 17 | [146](codes/d17-n0146.json) | 146 | 0.202332298616 | 0.202332298615 | 1 | Crawford [146](https://spherical-codes.org/coordinates/17/146) |
| 17 | [148](codes/d17-n0148.json) | 148 | 0.202583388843 | 0.202583388842 | 1 | Crawford [148](https://spherical-codes.org/coordinates/17/148) |
| 17 | [151](codes/d17-n0151.json) | 151 | 0.202865462736 | 0.202865462735 | 1 | Crawford [151](https://spherical-codes.org/coordinates/17/151) |
| 17 | [152](codes/d17-n0152.json) | 152 | 0.202891147497 | 0.202891147496 | 1 | Crawford [152](https://spherical-codes.org/coordinates/17/152) |
| 17 | [153](codes/d17-n0153.json) | 153 | 0.202896145404 | 0.202896145403 | 1 | Crawford [153](https://spherical-codes.org/coordinates/17/153) |
| 17 | [154](codes/d17-n0154.json) | 154 | 0.202901262081 | 0.202901262080 | 1 | Crawford [154](https://spherical-codes.org/coordinates/17/154) |
| 17 | [158](codes/d17-n0158.json) | 158 | 0.202906523342 | 0.202906523341 | 1 | Crawford [158](https://spherical-codes.org/coordinates/17/158) |
| 17 | [160](codes/d17-n0160.json) | 161 | 0.202913542172 | 0.202913489481 | 52,691 | Crawford [161](https://spherical-codes.org/coordinates/17/161) |
| 17 | [161](codes/d17-n0161.json) | 161 | 0.202913542172 | 0.202913541349 | 823 | Crawford [161](https://spherical-codes.org/coordinates/17/161) |
| 17 | [181](codes/d17-n0181.json) | 181 | 0.225828025932 | 0.225828025931 | 1 | Crawford [181](https://spherical-codes.org/coordinates/17/181) |
| 17 | [183](codes/d17-n0183.json) | 183 | 0.227162617307 | 0.227162617306 | 1 | Crawford [183](https://spherical-codes.org/coordinates/17/183) |
| 17 | [219](codes/d17-n0219.json) | 219 | 0.246859934930 | 0.246859934929 | 1 | Crawford [219](https://spherical-codes.org/coordinates/17/219) |
| 17 | [220](codes/d17-n0220.json) | 220 | 0.247061028111 | 0.247061028110 | 1 | Crawford [220](https://spherical-codes.org/coordinates/17/220) |
| 18 | [103](codes/d18-n0103.json) | 103 | 0.159342025560 | 0.159342025558 | 2 | Crawford [103](https://spherical-codes.org/coordinates/18/103) |
| 18 | [137](codes/d18-n0137.json) | 137 | 0.190045978515 | 0.190045978514 | 1 | Crawford [137](https://spherical-codes.org/coordinates/18/137) |
| 18 | [138](codes/d18-n0138.json) | 138 | 0.190182055296 | 0.190182055295 | 1 | Crawford [138](https://spherical-codes.org/coordinates/18/138) |
| 18 | [169](codes/d18-n0169.json) | 169 | 0.202877227909 | 0.202877227908 | 1 | Crawford [169](https://spherical-codes.org/coordinates/18/169) |
| 18 | [170](codes/d18-n0170.json) | 170 | 0.202899110018 | 0.202899110017 | 1 | Crawford [170](https://spherical-codes.org/coordinates/18/170) |
| 18 | [179](codes/d18-n0179.json) | 179 | 0.214550494296 | 0.214550494295 | 1 | Crawford [179](https://spherical-codes.org/coordinates/18/179) |
| 18 | [180](codes/d18-n0180.json) | 180 | 0.214564967907 | 0.214564967906 | 1 | Crawford [180](https://spherical-codes.org/coordinates/18/180) |
| 18 | [181](codes/d18-n0181.json) | 181 | 0.214575408499 | 0.214575408498 | 1 | Crawford [181](https://spherical-codes.org/coordinates/18/181) |
| 18 | [182](codes/d18-n0182.json) | 182 | 0.214576180415 | 0.214576180414 | 1 | Crawford [182](https://spherical-codes.org/coordinates/18/182) |
| 18 | [183](codes/d18-n0183.json) | 183 | 0.214579023231 | 0.214579023230 | 1 | Crawford [183](https://spherical-codes.org/coordinates/18/183) |
| 18 | [184](codes/d18-n0184.json) | 184 | 0.214579570278 | 0.214579570277 | 1 | Crawford [184](https://spherical-codes.org/coordinates/18/184) |
| 18 | [185](codes/d18-n0185.json) | 185 | 0.214580160220 | 0.214580160219 | 1 | Crawford [185](https://spherical-codes.org/coordinates/18/185) |
| 19 | [95](codes/d19-n0095.json) | 102 | 0.142857142858 | 0.142857142850 | 8 | RM lift |
| 19 | [96](codes/d19-n0096.json) | 102 | 0.142857142858 | 0.142857142853 | 5 | RM lift |
| 19 | [97](codes/d19-n0097.json) | 102 | 0.142857142858 | 0.142857142856 | 2 | RM lift |
| 19 | [98](codes/d19-n0098.json) | 102 | 0.142857142858 | 0.142857142857 | 1 | RM lift |
| 19 | [107](codes/d19-n0107.json) | 107 | 0.152719005910 | 0.152719005909 | 1 | Crawford [107](https://spherical-codes.org/coordinates/19/107) |
| 19 | [111](codes/d19-n0111.json) | 111 | 0.153408787822 | 0.153408787821 | 1 | Crawford [111](https://spherical-codes.org/coordinates/19/111) |
| 19 | [144](codes/d19-n0144.json) | 144 | 0.179561431737 | 0.179561431736 | 1 | Crawford [144](https://spherical-codes.org/coordinates/19/144) |
| 19 | [146](codes/d19-n0146.json) | 146 | 0.180685022964 | 0.180685022963 | 1 | Crawford [146](https://spherical-codes.org/coordinates/19/146) |
| 20 | [184](codes/d20-n0184.json) | 188 | 0.189189175770 | 0.189189175686 | 84 | Crawford [188](https://spherical-codes.org/coordinates/20/188) |
| 20 | [185](codes/d20-n0185.json) | 188 | 0.189189175770 | 0.189189175691 | 79 | Crawford [188](https://spherical-codes.org/coordinates/20/188) |
| 20 | [186](codes/d20-n0186.json) | 188 | 0.189189175770 | 0.189189175696 | 74 | Crawford [188](https://spherical-codes.org/coordinates/20/188) |
| 20 | [187](codes/d20-n0187.json) | 188 | 0.189189175770 | 0.189189175701 | 69 | Crawford [188](https://spherical-codes.org/coordinates/20/188) |
| 20 | [188](codes/d20-n0188.json) | 188 | 0.189189175770 | 0.189189175730 | 40 | Crawford [188](https://spherical-codes.org/coordinates/20/188) |
| 20 | [189](codes/d20-n0189.json) | 190 | 0.189189176133 | 0.189189176095 | 38 | Crawford [190](https://spherical-codes.org/coordinates/20/190) |
| 20 | [190](codes/d20-n0190.json) | 190 | 0.189189176133 | 0.189189176130 | 3 | Crawford [190](https://spherical-codes.org/coordinates/20/190) |
| 25 | [68](codes/d25-n0068.json) | 68 | 0.066215359356 | 0.066215359348 | 8 | Crawford [68](https://spherical-codes.org/coordinates/25/68) |
| 25 | [103](codes/d25-n0103.json) | 103 | 0.090790413003 | 0.090790413002 | 1 | Crawford [103](https://spherical-codes.org/coordinates/25/103) |
| 25 | [104](codes/d25-n0104.json) | 104 | 0.090821932761 | 0.090821932760 | 1 | Crawford [104](https://spherical-codes.org/coordinates/25/104) |
| 25 | [105](codes/d25-n0105.json) | 105 | 0.090839267775 | 0.090839267774 | 1 | Crawford [105](https://spherical-codes.org/coordinates/25/105) |
| 25 | [108](codes/d25-n0108.json) | 108 | 0.090909088925 | 0.090909088924 | 1 | Crawford [108](https://spherical-codes.org/coordinates/25/108) |
| 25 | [110](codes/d25-n0110.json) | 110 | 0.099480967523 | 0.099480967522 | 1 | Crawford [110](https://spherical-codes.org/coordinates/25/110) |
| 25 | [115](codes/d25-n0115.json) | 115 | 0.104983766612 | 0.104983766610 | 2 | Crawford [115](https://spherical-codes.org/coordinates/25/115) |
| 25 | [126](codes/d25-n0126.json) | 126 | 0.111103881112 | 0.111103881111 | 1 | Crawford [126](https://spherical-codes.org/coordinates/25/126) |
| 25 | [136](codes/d25-n0136.json) | 136 | 0.125771556901 | 0.125771556900 | 1 | Crawford [136](https://spherical-codes.org/coordinates/25/136) |
| 25 | [157](codes/d25-n0157.json) | 157 | 0.135091911946 | 0.135091911945 | 1 | Crawford [157](https://spherical-codes.org/coordinates/25/157) |
| 25 | [159](codes/d25-n0159.json) | 159 | 0.135825531832 | 0.135825531831 | 1 | Crawford [159](https://spherical-codes.org/coordinates/25/159) |
| 25 | [167](codes/d25-n0167.json) | 167 | 0.142680935067 | 0.142680935066 | 1 | Crawford [167](https://spherical-codes.org/coordinates/25/167) |
| 25 | [169](codes/d25-n0169.json) | 169 | 0.142731801085 | 0.142731800995 | 90 | Crawford [169](https://spherical-codes.org/coordinates/25/169) |
| 25 | [170](codes/d25-n0170.json) | 170 | 0.142741278224 | 0.142741278214 | 10 | Crawford [170](https://spherical-codes.org/coordinates/25/170) |
| 25 | [171](codes/d25-n0171.json) | 171 | 0.142814554349 | 0.142814554340 | 9 | Crawford [171](https://spherical-codes.org/coordinates/25/171) |
| 25 | [172](codes/d25-n0172.json) | 172 | 0.142817209607 | 0.142817209606 | 1 | Crawford [172](https://spherical-codes.org/coordinates/25/172) |
| 25 | [176](codes/d25-n0176.json) | 176 | 0.142831840101 | 0.142831840100 | 1 | Crawford [176](https://spherical-codes.org/coordinates/25/176) |
| 25 | [177](codes/d25-n0177.json) | 177 | 0.142834968096 | 0.142834968095 | 1 | Crawford [177](https://spherical-codes.org/coordinates/25/177) |
| 25 | [179](codes/d25-n0179.json) | 179 | 0.142854472890 | 0.142854472889 | 1 | Crawford [179](https://spherical-codes.org/coordinates/25/179) |
| 25 | [213](codes/d25-n0213.json) | 213 | 0.156888660114 | 0.156888660113 | 1 | Crawford [213](https://spherical-codes.org/coordinates/25/213) |
| 26 | [66](codes/d26-n0066.json) | 66 | 0.051797462892 | 0.051797462891 | 1 | Jay [66](https://spherical-codes.org/coordinates/26/66) |
| 26 | [72](codes/d26-n0072.json) | 72 | 0.067311028588 | 0.067311028490 | 98 | Butson lift |
| 26 | [73](codes/d26-n0073.json) | 74 | 0.067311028589 | 0.067311028560 | 29 | Butson lift |
| 26 | [74](codes/d26-n0074.json) | 74 | 0.067311028589 | 0.067311028570 | 19 | Butson lift |
| 26 | [102](codes/d26-n0102.json) | 102 | 0.089663459731 | 0.089663459730 | 1 | Crawford [102](https://spherical-codes.org/coordinates/26/102) |
| 26 | [103](codes/d26-n0103.json) | 103 | 0.090044431518 | 0.090044431509 | 9 | Crawford [103](https://spherical-codes.org/coordinates/26/103) |
| 26 | [106](codes/d26-n0106.json) | 106 | 0.090355745655 | 0.090355745654 | 1 | Crawford [106](https://spherical-codes.org/coordinates/26/106) |
| 26 | [109](codes/d26-n0109.json) | 109 | 0.090604604561 | 0.090604604560 | 1 | Crawford [109](https://spherical-codes.org/coordinates/26/109) |
| 26 | [121](codes/d26-n0121.json) | 121 | 0.103326734717 | 0.103326734716 | 1 | Crawford [121](https://spherical-codes.org/coordinates/26/121) |
| 26 | [127](codes/d26-n0127.json) | 127 | 0.108976847988 | 0.108976847987 | 1 | Crawford [127](https://spherical-codes.org/coordinates/26/127) |
| 26 | [131](codes/d26-n0131.json) | 131 | 0.111052234841 | 0.111052234833 | 8 | Crawford [131](https://spherical-codes.org/coordinates/26/131) |
| 26 | [141](codes/d26-n0141.json) | 141 | 0.124909480155 | 0.124908754746 | 725,409 | Crawford [141](https://spherical-codes.org/coordinates/26/141) |
| 26 | [147](codes/d26-n0147.json) | 147 | 0.128234141610 | 0.128234141609 | 1 | Crawford [147](https://spherical-codes.org/coordinates/26/147) |
| 26 | [161](codes/d26-n0161.json) | 161 | 0.135016434965 | 0.135016434964 | 1 | Crawford [161](https://spherical-codes.org/coordinates/26/161) |
| 26 | [167](codes/d26-n0167.json) | 167 | 0.136691097731 | 0.136691097730 | 1 | Crawford [167](https://spherical-codes.org/coordinates/26/167) |
| 26 | [175](codes/d26-n0175.json) | 175 | 0.142276926680 | 0.142276926679 | 1 | Crawford [175](https://spherical-codes.org/coordinates/26/175) |
| 26 | [176](codes/d26-n0176.json) | 176 | 0.142305865392 | 0.142305865386 | 6 | Crawford [176](https://spherical-codes.org/coordinates/26/176) |
| 26 | [179](codes/d26-n0179.json) | 179 | 0.142412577154 | 0.142412577144 | 10 | Crawford [179](https://spherical-codes.org/coordinates/26/179) |
| 26 | [181](codes/d26-n0181.json) | 181 | 0.142604497659 | 0.142603547220 | 950,439 | Crawford [181](https://spherical-codes.org/coordinates/26/181) |
| 26 | [182](codes/d26-n0182.json) | 182 | 0.142703323869 | 0.142699076507 | 4,247,362 | Crawford [182](https://spherical-codes.org/coordinates/26/182) |
| 26 | [184](codes/d26-n0184.json) | 184 | 0.142788062920 | 0.142788062919 | 1 | Crawford [184](https://spherical-codes.org/coordinates/26/184) |
| 26 | [185](codes/d26-n0185.json) | 185 | 0.142856160676 | 0.142856160675 | 1 | Crawford [185](https://spherical-codes.org/coordinates/26/185) |
| 26 | [187](codes/d26-n0187.json) | 187 | 0.142856486253 | 0.142856486252 | 1 | Crawford [187](https://spherical-codes.org/coordinates/26/187) |
| 26 | [190](codes/d26-n0190.json) | 190 | 0.143823332002 | 0.143823332001 | 1 | Crawford [190](https://spherical-codes.org/coordinates/26/190) |
| 26 | [191](codes/d26-n0191.json) | 191 | 0.145099460312 | 0.145099460311 | 1 | Crawford [191](https://spherical-codes.org/coordinates/26/191) |
| 26 | [192](codes/d26-n0192.json) | 192 | 0.145365834851 | 0.145365834850 | 1 | Crawford [192](https://spherical-codes.org/coordinates/26/192) |
| 26 | [195](codes/d26-n0195.json) | 195 | 0.146113759348 | 0.146113759347 | 1 | Crawford [195](https://spherical-codes.org/coordinates/26/195) |
| 26 | [197](codes/d26-n0197.json) | 197 | 0.146369319763 | 0.146369319762 | 1 | Crawford [197](https://spherical-codes.org/coordinates/26/197) |
| 26 | [198](codes/d26-n0198.json) | 198 | 0.146579161217 | 0.146579161216 | 1 | Crawford [198](https://spherical-codes.org/coordinates/26/198) |
| 26 | [200](codes/d26-n0200.json) | 200 | 0.147091945084 | 0.147091945083 | 1 | Crawford [200](https://spherical-codes.org/coordinates/26/200) |
| 26 | [204](codes/d26-n0204.json) | 204 | 0.147182831636 | 0.147182831635 | 1 | Crawford [204](https://spherical-codes.org/coordinates/26/204) |
| 27 | [59](codes/d27-n0059.json) | 59 | 0.039966730086 | 0.039966671416 | 58,670 | Affine plane |
| 27 | [74](codes/d27-n0074.json) | 74 | 0.065988777782 | 0.065988777781 | 1 | Cohn [74](https://spherical-codes.org/coordinates/27/74) |
| 27 | [107](codes/d27-n0107.json) | 107 | 0.089593746568 | 0.089593746567 | 1 | Crawford [107](https://spherical-codes.org/coordinates/27/107) |
| 27 | [108](codes/d27-n0108.json) | 108 | 0.089639652912 | 0.089639652904 | 8 | Crawford [108](https://spherical-codes.org/coordinates/27/108) |
| 27 | [109](codes/d27-n0109.json) | 109 | 0.089907438965 | 0.089907438964 | 1 | Crawford [109](https://spherical-codes.org/coordinates/27/109) |
| 27 | [111](codes/d27-n0111.json) | 111 | 0.090148239892 | 0.090148239891 | 1 | Crawford [111](https://spherical-codes.org/coordinates/27/111) |
| 27 | [112](codes/d27-n0112.json) | 112 | 0.090635278280 | 0.090629131980 | 6,146,300 | Crawford [112](https://spherical-codes.org/coordinates/27/112) |
| 27 | [127](codes/d27-n0127.json) | 127 | 0.104506140387 | 0.104506140386 | 1 | Crawford [127](https://spherical-codes.org/coordinates/27/127) |
| 27 | [132](codes/d27-n0132.json) | 132 | 0.109148025234 | 0.109148025233 | 1 | Crawford [132](https://spherical-codes.org/coordinates/27/132) |
| 27 | [133](codes/d27-n0133.json) | 133 | 0.110390121716 | 0.110385681329 | 4,440,387 | Crawford [133](https://spherical-codes.org/coordinates/27/133) |
| 27 | [134](codes/d27-n0134.json) | 134 | 0.110931217852 | 0.110931217851 | 1 | Crawford [134](https://spherical-codes.org/coordinates/27/134) |
| 27 | [135](codes/d27-n0135.json) | 135 | 0.110974012242 | 0.110974012241 | 1 | Crawford [135](https://spherical-codes.org/coordinates/27/135) |
| 27 | [151](codes/d27-n0151.json) | 151 | 0.126642382573 | 0.126642382572 | 1 | Crawford [151](https://spherical-codes.org/coordinates/27/151) |
| 27 | [152](codes/d27-n0152.json) | 152 | 0.126862935284 | 0.126862935283 | 1 | Crawford [152](https://spherical-codes.org/coordinates/27/152) |
| 27 | [156](codes/d27-n0156.json) | 156 | 0.128234483594 | 0.128234483593 | 1 | Crawford [156](https://spherical-codes.org/coordinates/27/156) |
| 27 | [166](codes/d27-n0166.json) | 166 | 0.129703625022 | 0.129703625021 | 1 | Crawford [166](https://spherical-codes.org/coordinates/27/166) |
| 27 | [170](codes/d27-n0170.json) | 170 | 0.133426029557 | 0.133426029556 | 1 | Crawford [170](https://spherical-codes.org/coordinates/27/170) |
| 27 | [173](codes/d27-n0173.json) | 173 | 0.134789111063 | 0.134789111062 | 1 | Crawford [173](https://spherical-codes.org/coordinates/27/173) |
| 27 | [184](codes/d27-n0184.json) | 184 | 0.141961576171 | 0.141960441928 | 1,134,243 | Crawford [184](https://spherical-codes.org/coordinates/27/184) |
| 27 | [185](codes/d27-n0185.json) | 185 | 0.141991439364 | 0.141990667269 | 772,095 | Crawford [185](https://spherical-codes.org/coordinates/27/185) |
| 27 | [186](codes/d27-n0186.json) | 186 | 0.142101088829 | 0.142101088822 | 7 | Crawford [186](https://spherical-codes.org/coordinates/27/186) |
| 27 | [187](codes/d27-n0187.json) | 187 | 0.142261463316 | 0.142261463315 | 1 | Crawford [187](https://spherical-codes.org/coordinates/27/187) |
| 27 | [189](codes/d27-n0189.json) | 189 | 0.142510276833 | 0.142509504750 | 772,083 | Crawford [189](https://spherical-codes.org/coordinates/27/189) |
| 27 | [190](codes/d27-n0190.json) | 190 | 0.142682399717 | 0.142682399716 | 1 | Crawford [190](https://spherical-codes.org/coordinates/27/190) |
| 27 | [201](codes/d27-n0201.json) | 201 | 0.145842953867 | 0.145842953866 | 1 | Crawford [201](https://spherical-codes.org/coordinates/27/201) |
| 27 | [205](codes/d27-n0205.json) | 205 | 0.146512518335 | 0.146512518334 | 1 | Crawford [205](https://spherical-codes.org/coordinates/27/205) |
| 27 | [206](codes/d27-n0206.json) | 207 | 0.146789310974 | 0.146789310385 | 589 | Crawford [207](https://spherical-codes.org/coordinates/27/207) |
| 27 | [207](codes/d27-n0207.json) | 207 | 0.146789310974 | 0.146789310768 | 206 | Crawford [207](https://spherical-codes.org/coordinates/27/207) |
| 27 | [208](codes/d27-n0208.json) | 208 | 0.146859248464 | 0.146859248458 | 6 | Crawford [208](https://spherical-codes.org/coordinates/27/208) |
| 27 | [210](codes/d27-n0210.json) | 210 | 0.147035151422 | 0.147035151411 | 11 | Crawford [210](https://spherical-codes.org/coordinates/27/210) |
| 27 | [220](codes/d27-n0220.json) | 220 | 0.149248980138 | 0.149248980137 | 1 | Crawford [220](https://spherical-codes.org/coordinates/27/220) |
| 28 | [95](codes/d28-n0095.json) | 95 | 0.079410319070 | 0.079410319069 | 1 | Crawford [95](https://spherical-codes.org/coordinates/28/95) |
| 28 | [101](codes/d28-n0101.json) | 101 | 0.080684603156 | 0.080684603148 | 8 | Crawford [101](https://spherical-codes.org/coordinates/28/101) |
| 28 | [108](codes/d28-n0108.json) | 108 | 0.087809251227 | 0.087809251226 | 1 | Crawford [108](https://spherical-codes.org/coordinates/28/108) |
| 28 | [111](codes/d28-n0111.json) | 111 | 0.088913979089 | 0.088913979081 | 8 | Crawford [111](https://spherical-codes.org/coordinates/28/111) |
| 28 | [114](codes/d28-n0114.json) | 114 | 0.089676194374 | 0.089676194373 | 1 | Crawford [114](https://spherical-codes.org/coordinates/28/114) |
| 28 | [154](codes/d28-n0154.json) | 154 | 0.120180878350 | 0.120180878349 | 1 | Crawford [154](https://spherical-codes.org/coordinates/28/154) |
| 28 | [158](codes/d28-n0158.json) | 158 | 0.127291845426 | 0.127291845425 | 1 | Crawford [158](https://spherical-codes.org/coordinates/28/158) |
| 28 | [164](codes/d28-n0164.json) | 164 | 0.128088631999 | 0.128088631914 | 85 | Crawford [164](https://spherical-codes.org/coordinates/28/164) |
| 28 | [190](codes/d28-n0190.json) | 190 | 0.135372301554 | 0.135372301553 | 1 | Crawford [190](https://spherical-codes.org/coordinates/28/190) |
| 28 | [198](codes/d28-n0198.json) | 198 | 0.138143052027 | 0.138143052026 | 1 | Crawford [198](https://spherical-codes.org/coordinates/28/198) |
| 28 | [204](codes/d28-n0204.json) | 204 | 0.142862361752 | 0.142862361751 | 1 | Crawford [204](https://spherical-codes.org/coordinates/28/204) |
| 28 | [205](codes/d28-n0205.json) | 205 | 0.142881229533 | 0.142881229532 | 1 | Crawford [205](https://spherical-codes.org/coordinates/28/205) |
| 28 | [211](codes/d28-n0211.json) | 211 | 0.145627237680 | 0.145627237677 | 3 | Crawford [211](https://spherical-codes.org/coordinates/28/211) |
| 28 | [212](codes/d28-n0212.json) | 212 | 0.145775473629 | 0.145775473543 | 86 | Crawford [212](https://spherical-codes.org/coordinates/28/212) |
| 28 | [213](codes/d28-n0213.json) | 213 | 0.145953572078 | 0.145953572077 | 1 | Crawford [213](https://spherical-codes.org/coordinates/28/213) |
| 28 | [214](codes/d28-n0214.json) | 214 | 0.146118210746 | 0.146118210745 | 1 | Crawford [214](https://spherical-codes.org/coordinates/28/214) |
| 29 | [90](codes/d29-n0090.json) | 90 | 0.075185552497 | 0.075185547778 | 4,719 | Cohn [90](https://spherical-codes.org/coordinates/29/90) |
| 29 | [94](codes/d29-n0094.json) | 94 | 0.077312416233 | 0.077312416228 | 5 | Cohn [94](https://spherical-codes.org/coordinates/29/94) |
| 29 | [105](codes/d29-n0105.json) | 105 | 0.080684710877 | 0.080684710876 | 1 | Crawford [105](https://spherical-codes.org/coordinates/29/105) |
| 29 | [117](codes/d29-n0117.json) | 117 | 0.089001711073 | 0.089001711072 | 1 | Crawford [117](https://spherical-codes.org/coordinates/29/117) |
| 29 | [131](codes/d29-n0131.json) | 131 | 0.097102988665 | 0.097102988664 | 1 | Crawford [131](https://spherical-codes.org/coordinates/29/131) |
| 29 | [140](codes/d29-n0140.json) | 140 | 0.105795450001 | 0.105795450000 | 1 | Crawford [140](https://spherical-codes.org/coordinates/29/140) |
| 29 | [141](codes/d29-n0141.json) | 141 | 0.106158470526 | 0.106158470522 | 4 | Crawford [141](https://spherical-codes.org/coordinates/29/141) |
| 29 | [144](codes/d29-n0144.json) | 144 | 0.106586178774 | 0.106586178773 | 1 | Crawford [144](https://spherical-codes.org/coordinates/29/144) |
| 29 | [145](codes/d29-n0145.json) | 145 | 0.106839185551 | 0.106839185550 | 1 | Crawford [145](https://spherical-codes.org/coordinates/29/145) |
| 29 | [146](codes/d29-n0146.json) | 146 | 0.106933476819 | 0.106933476808 | 11 | Crawford [146](https://spherical-codes.org/coordinates/29/146) |
| 29 | [148](codes/d29-n0148.json) | 148 | 0.111104419508 | 0.111104419507 | 1 | Crawford [148](https://spherical-codes.org/coordinates/29/148) |
| 29 | [150](codes/d29-n0150.json) | 150 | 0.111106527038 | 0.111106527037 | 1 | Crawford [150](https://spherical-codes.org/coordinates/29/150) |
| 29 | [153](codes/d29-n0153.json) | 153 | 0.111111019541 | 0.111111019540 | 1 | Crawford [153](https://spherical-codes.org/coordinates/29/153) |
| 29 | [167](codes/d29-n0167.json) | 167 | 0.127090921908 | 0.127090921907 | 1 | Crawford [167](https://spherical-codes.org/coordinates/29/167) |
| 29 | [168](codes/d29-n0168.json) | 168 | 0.127093034774 | 0.127093034773 | 1 | Crawford [168](https://spherical-codes.org/coordinates/29/168) |
| 29 | [170](codes/d29-n0170.json) | 170 | 0.127441048555 | 0.127440952629 | 95,926 | Crawford [170](https://spherical-codes.org/coordinates/29/170) |
| 29 | [171](codes/d29-n0171.json) | 171 | 0.127650089661 | 0.127649993150 | 96,511 | Crawford [171](https://spherical-codes.org/coordinates/29/171) |
| 29 | [172](codes/d29-n0172.json) | 172 | 0.127802510963 | 0.127802510891 | 72 | Crawford [172](https://spherical-codes.org/coordinates/29/172) |
| 29 | [173](codes/d29-n0173.json) | 173 | 0.127995909813 | 0.127995909812 | 1 | Crawford [173](https://spherical-codes.org/coordinates/29/173) |
| 29 | [203](codes/d29-n0203.json) | 203 | 0.137762019940 | 0.137762019899 | 41 | Crawford [203](https://spherical-codes.org/coordinates/29/203) |
| 29 | [206](codes/d29-n0206.json) | 206 | 0.142526783553 | 0.142526783552 | 1 | Crawford [206](https://spherical-codes.org/coordinates/29/206) |
| 29 | [208](codes/d29-n0208.json) | 208 | 0.142802470521 | 0.142802470520 | 1 | Crawford [208](https://spherical-codes.org/coordinates/29/208) |
| 29 | [211](codes/d29-n0211.json) | 211 | 0.142853334113 | 0.142853334107 | 6 | Crawford [211](https://spherical-codes.org/coordinates/29/211) |
| 29 | [212](codes/d29-n0212.json) | 212 | 0.142853808698 | 0.142853808694 | 4 | Crawford [212](https://spherical-codes.org/coordinates/29/212) |
| 29 | [213](codes/d29-n0213.json) | 213 | 0.142854166419 | 0.142854166414 | 5 | Crawford [213](https://spherical-codes.org/coordinates/29/213) |
| 29 | [215](codes/d29-n0215.json) | 215 | 0.142856791773 | 0.142856791772 | 1 | Crawford [215](https://spherical-codes.org/coordinates/29/215) |
| 29 | [220](codes/d29-n0220.json) | 220 | 0.145613527572 | 0.145613527562 | 10 | Crawford [220](https://spherical-codes.org/coordinates/29/220) |
| 30 | [89](codes/d30-n0089.json) | 89 | 0.070916383089 | 0.070916348642 | 34,447 | Cohn [89](https://spherical-codes.org/coordinates/30/89) |
| 30 | [90](codes/d30-n0090.json) | 90 | 0.071353471408 | 0.071353471407 | 1 | Crawford [90](https://spherical-codes.org/coordinates/30/90) |
| 30 | [113](codes/d30-n0113.json) | 113 | 0.085011343750 | 0.085011343749 | 1 | Crawford [113](https://spherical-codes.org/coordinates/30/113) |
| 30 | [115](codes/d30-n0115.json) | 115 | 0.086211515405 | 0.086211515356 | 49 | Crawford [115](https://spherical-codes.org/coordinates/30/115) |
| 30 | [116](codes/d30-n0116.json) | 116 | 0.086227248269 | 0.086227248261 | 8 | Crawford [116](https://spherical-codes.org/coordinates/30/116) |
| 30 | [117](codes/d30-n0117.json) | 117 | 0.086258924361 | 0.086258924360 | 1 | Crawford [117](https://spherical-codes.org/coordinates/30/117) |
| 30 | [120](codes/d30-n0120.json) | 120 | 0.088436216089 | 0.088436216088 | 1 | Crawford [120](https://spherical-codes.org/coordinates/30/120) |
| 30 | [121](codes/d30-n0121.json) | 121 | 0.088692662556 | 0.088692662489 | 67 | Crawford [121](https://spherical-codes.org/coordinates/30/121) |
| 30 | [130](codes/d30-n0130.json) | 130 | 0.092615776994 | 0.092615776993 | 1 | Crawford [130](https://spherical-codes.org/coordinates/30/130) |
| 30 | [131](codes/d30-n0131.json) | 131 | 0.092940149607 | 0.092940149606 | 1 | Crawford [131](https://spherical-codes.org/coordinates/30/131) |
| 30 | [133](codes/d30-n0133.json) | 133 | 0.094599405424 | 0.094599405423 | 1 | Crawford [133](https://spherical-codes.org/coordinates/30/133) |
| 30 | [137](codes/d30-n0137.json) | 137 | 0.096551234826 | 0.096551234825 | 1 | Crawford [137](https://spherical-codes.org/coordinates/30/137) |
| 30 | [147](codes/d30-n0147.json) | 147 | 0.105125752095 | 0.105125752094 | 1 | Crawford [147](https://spherical-codes.org/coordinates/30/147) |
| 30 | [148](codes/d30-n0148.json) | 148 | 0.105323293036 | 0.105323293035 | 1 | Crawford [148](https://spherical-codes.org/coordinates/30/148) |
| 30 | [149](codes/d30-n0149.json) | 149 | 0.105508659379 | 0.105503590073 | 5,069,306 | Crawford [149](https://spherical-codes.org/coordinates/30/149) |
| 30 | [150](codes/d30-n0150.json) | 150 | 0.105696811350 | 0.105696811349 | 1 | Crawford [150](https://spherical-codes.org/coordinates/30/150) |
| 30 | [156](codes/d30-n0156.json) | 156 | 0.111086811369 | 0.111086811368 | 1 | Crawford [156](https://spherical-codes.org/coordinates/30/156) |
| 30 | [167](codes/d30-n0167.json) | 167 | 0.121912676310 | 0.121912676309 | 1 | Crawford [167](https://spherical-codes.org/coordinates/30/167) |
| 30 | [175](codes/d30-n0175.json) | 175 | 0.127326596268 | 0.127326596267 | 1 | Crawford [175](https://spherical-codes.org/coordinates/30/175) |
| 30 | [177](codes/d30-n0177.json) | 177 | 0.127643553945 | 0.127638933967 | 4,619,978 | Crawford [177](https://spherical-codes.org/coordinates/30/177) |
| 30 | [178](codes/d30-n0178.json) | 178 | 0.128221097128 | 0.128221082855 | 14,273 | Crawford [178](https://spherical-codes.org/coordinates/30/178) |
| 30 | [218](codes/d30-n0218.json) | 218 | 0.142827967701 | 0.142827967700 | 1 | Crawford [218](https://spherical-codes.org/coordinates/30/218) |
| 30 | [219](codes/d30-n0219.json) | 219 | 0.142828275856 | 0.142828275855 | 1 | Crawford [219](https://spherical-codes.org/coordinates/30/219) |
| 30 | [220](codes/d30-n0220.json) | 220 | 0.142829719395 | 0.142829719394 | 1 | Crawford [220](https://spherical-codes.org/coordinates/30/220) |
| 31 | [100](codes/d31-n0100.json) | 100 | 0.073126226753 | 0.073126226752 | 1 | Crawford [100](https://spherical-codes.org/coordinates/31/100) |
| 31 | [107](codes/d31-n0107.json) | 107 | 0.078317366913 | 0.078317366907 | 6 | Crawford [107](https://spherical-codes.org/coordinates/31/107) |
| 31 | [110](codes/d31-n0110.json) | 110 | 0.078473608814 | 0.078473608801 | 13 | Crawford [110](https://spherical-codes.org/coordinates/31/110) |
| 31 | [138](codes/d31-n0138.json) | 138 | 0.093224603668 | 0.093224603667 | 1 | Crawford [138](https://spherical-codes.org/coordinates/31/138) |
| 31 | [162](codes/d31-n0162.json) | 162 | 0.111109464372 | 0.111109464371 | 1 | Crawford [162](https://spherical-codes.org/coordinates/31/162) |
| 31 | [168](codes/d31-n0168.json) | 168 | 0.116168419157 | 0.116167647062 | 772,095 | Crawford [168](https://spherical-codes.org/coordinates/31/168) |
| 31 | [169](codes/d31-n0169.json) | 169 | 0.117243620431 | 0.117243419549 | 200,882 | Crawford [169](https://spherical-codes.org/coordinates/31/169) |
| 31 | [171](codes/d31-n0171.json) | 171 | 0.119857643413 | 0.119857643412 | 1 | Crawford [171](https://spherical-codes.org/coordinates/31/171) |
| 31 | [181](codes/d31-n0181.json) | 181 | 0.126254029741 | 0.126253640895 | 388,846 | Crawford [181](https://spherical-codes.org/coordinates/31/181) |
| 31 | [184](codes/d31-n0184.json) | 184 | 0.127844609438 | 0.127844609437 | 1 | Crawford [184](https://spherical-codes.org/coordinates/31/184) |
| 31 | [185](codes/d31-n0185.json) | 185 | 0.128013492928 | 0.128013492927 | 1 | Crawford [185](https://spherical-codes.org/coordinates/31/185) |
| 31 | [188](codes/d31-n0188.json) | 188 | 0.128169197736 | 0.128169101225 | 96,511 | Crawford [188](https://spherical-codes.org/coordinates/31/188) |
| 31 | [189](codes/d31-n0189.json) | 190 | 0.128222883465 | 0.128221285614 | 1,597,851 | Crawford [190](https://spherical-codes.org/coordinates/31/190) |
| 31 | [190](codes/d31-n0190.json) | 190 | 0.128222883465 | 0.128222879705 | 3,760 | Crawford [190](https://spherical-codes.org/coordinates/31/190) |
| 31 | [192](codes/d31-n0192.json) | 192 | 0.128227599846 | 0.128227599845 | 1 | Crawford [192](https://spherical-codes.org/coordinates/31/192) |
| 31 | [193](codes/d31-n0193.json) | 193 | 0.128228700571 | 0.128228700570 | 1 | Crawford [193](https://spherical-codes.org/coordinates/31/193) |
| 31 | [197](codes/d31-n0197.json) | 197 | 0.128235807943 | 0.128235807942 | 1 | Crawford [197](https://spherical-codes.org/coordinates/31/197) |
| 31 | [201](codes/d31-n0201.json) | 202 | 0.128237974317 | 0.128237916159 | 58,158 | Crawford [202](https://spherical-codes.org/coordinates/31/202) |
| 31 | [202](codes/d31-n0202.json) | 202 | 0.128237974317 | 0.128237974314 | 3 | Crawford [202](https://spherical-codes.org/coordinates/31/202) |
| 31 | [203](codes/d31-n0203.json) | 203 | 0.128238130042 | 0.128238130041 | 1 | Crawford [203](https://spherical-codes.org/coordinates/31/203) |
| 32 | [82](codes/d32-n0082.json) | 82 | 0.050065704896 | 0.050065704885 | 11 | Cohn [82](https://spherical-codes.org/coordinates/32/82) |
| 32 | [105](codes/d32-n0105.json) | 105 | 0.075870095484 | 0.075870095476 | 8 | Crawford [105](https://spherical-codes.org/coordinates/32/105) |
| 32 | [107](codes/d32-n0107.json) | 107 | 0.076928311780 | 0.076928311772 | 8 | Crawford [107](https://spherical-codes.org/coordinates/32/107) |
| 32 | [109](codes/d32-n0109.json) | 109 | 0.077461473303 | 0.077461473302 | 1 | Crawford [109](https://spherical-codes.org/coordinates/32/109) |
| 32 | [112](codes/d32-n0112.json) | 112 | 0.078058775642 | 0.078058775641 | 1 | Crawford [112](https://spherical-codes.org/coordinates/32/112) |
| 32 | [113](codes/d32-n0113.json) | 113 | 0.078059800929 | 0.078059800928 | 1 | Crawford [113](https://spherical-codes.org/coordinates/32/113) |
| 32 | [116](codes/d32-n0116.json) | 116 | 0.079658503430 | 0.079658503429 | 1 | Crawford [116](https://spherical-codes.org/coordinates/32/116) |
| 32 | [118](codes/d32-n0118.json) | 118 | 0.080924719219 | 0.080924719218 | 1 | Crawford [118](https://spherical-codes.org/coordinates/32/118) |
| 32 | [119](codes/d32-n0119.json) | 119 | 0.081434459347 | 0.081434459344 | 3 | Crawford [119](https://spherical-codes.org/coordinates/32/119) |
| 32 | [129](codes/d32-n0129.json) | 129 | 0.085894905691 | 0.085894905690 | 1 | Crawford [129](https://spherical-codes.org/coordinates/32/129) |
| 32 | [139](codes/d32-n0139.json) | 139 | 0.090691021764 | 0.090691021763 | 1 | Crawford [139](https://spherical-codes.org/coordinates/32/139) |
| 32 | [170](codes/d32-n0170.json) | 170 | 0.112394507020 | 0.112394507019 | 1 | Crawford [170](https://spherical-codes.org/coordinates/32/170) |
| 32 | [176](codes/d32-n0176.json) | 176 | 0.118264593779 | 0.118263821692 | 772,087 | Crawford [176](https://spherical-codes.org/coordinates/32/176) |
| 32 | [177](codes/d32-n0177.json) | 177 | 0.119524059424 | 0.118758823604 | 765,235,820 | Crawford [179](https://spherical-codes.org/coordinates/32/179) |
| 32 | [178](codes/d32-n0178.json) | 179 | 0.120307105730 | 0.118996955225 | 1,310,150,505 | Crawford [179](https://spherical-codes.org/coordinates/32/179) |
| 32 | [179](codes/d32-n0179.json) | 179 | 0.120307105730 | 0.120306720837 | 384,893 | Crawford [179](https://spherical-codes.org/coordinates/32/179) |
| 32 | [180](codes/d32-n0180.json) | 180 | 0.120419457723 | 0.120419457722 | 1 | Crawford [180](https://spherical-codes.org/coordinates/32/180) |
| 32 | [184](codes/d32-n0184.json) | 184 | 0.123241292098 | 0.123241292097 | 1 | Crawford [184](https://spherical-codes.org/coordinates/32/184) |
| 32 | [189](codes/d32-n0189.json) | 189 | 0.126958896882 | 0.126958124787 | 772,095 | Crawford [189](https://spherical-codes.org/coordinates/32/189) |
| 32 | [190](codes/d32-n0190.json) | 190 | 0.127593226435 | 0.127593226373 | 62 | Crawford [190](https://spherical-codes.org/coordinates/32/190) |
| 32 | [191](codes/d32-n0191.json) | 191 | 0.127700806188 | 0.127694275843 | 6,530,345 | Crawford [191](https://spherical-codes.org/coordinates/32/191) |
| 32 | [192](codes/d32-n0192.json) | 192 | 0.127851886373 | 0.127847330114 | 4,556,259 | Crawford [192](https://spherical-codes.org/coordinates/32/192) |
| 32 | [193](codes/d32-n0193.json) | 193 | 0.127942324780 | 0.127938429203 | 3,895,577 | Crawford [193](https://spherical-codes.org/coordinates/32/193) |
| 32 | [196](codes/d32-n0196.json) | 196 | 0.128078799919 | 0.128078799915 | 4 | Crawford [196](https://spherical-codes.org/coordinates/32/196) |
| 32 | [197](codes/d32-n0197.json) | 197 | 0.128099816623 | 0.128099816622 | 1 | Crawford [197](https://spherical-codes.org/coordinates/32/197) |
| 32 | [198](codes/d32-n0198.json) | 198 | 0.128120119730 | 0.128120119729 | 1 | Crawford [198](https://spherical-codes.org/coordinates/32/198) |
| 32 | [199](codes/d32-n0199.json) | 199 | 0.128141798440 | 0.128141798431 | 9 | Crawford [199](https://spherical-codes.org/coordinates/32/199) |
| 32 | [200](codes/d32-n0200.json) | 200 | 0.128161265449 | 0.128161265448 | 1 | Crawford [200](https://spherical-codes.org/coordinates/32/200) |
| 32 | [201](codes/d32-n0201.json) | 201 | 0.128177238054 | 0.128177238053 | 1 | Crawford [201](https://spherical-codes.org/coordinates/32/201) |
| 32 | [202](codes/d32-n0202.json) | 202 | 0.128190861708 | 0.128190861707 | 1 | Crawford [202](https://spherical-codes.org/coordinates/32/202) |
| 32 | [211](codes/d32-n0211.json) | 211 | 0.128238535770 | 0.128238535769 | 1 | Crawford [211](https://spherical-codes.org/coordinates/32/211) |
