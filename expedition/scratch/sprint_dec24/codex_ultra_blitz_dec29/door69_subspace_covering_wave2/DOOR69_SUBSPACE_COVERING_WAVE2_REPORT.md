# Door 69 · Subspace and covering bounds, Wave 2

**29 December 2026 · CPU only · exact audit passed · Lean 4.37.1 uncompiled_source**

The finite audit gives **48 direct subspace improvements, 156 Johnson consequences and 3 covering improvements** against the strongest comparisons located, including the four Door 60 records. All four improve again. Two polynomial arguments apply to infinitely many fields or dimensions. The finite count includes each parameter once up to orthogonal duality. It excludes the unenumerated members of the infinite families.

| Door 60 endpoint | Published or public threshold | Door 60 | Wave 2 | Gain over Door 60 |
|---|---:|---:|---:|---:|
| \(A_3(10,6;4)\) | 558,739 | 558,731 | **≤ 558,370** | 361 |
| \(A_4(10,6;4)\) | 17,110,273 | 17,110,259 | **≤ 17,108,359** | 1,900 |
| \(A_5(10,6;4)\) | 246,503,751 | 246,503,728 | **≤ 246,497,039** | 6,689 |
| \(K_2(27,2)\) | 380,496 | 380,673 | **≥ 380,750** | 77 |

The first two prior ceilings are in [Heinlein–Kiermaier–Kurz–Wassermann, Appendices B and C](https://arxiv.org/pdf/1601.02864v3), the third follows from [Kiermaier–Kurz, Theorems 1 and 5](https://arxiv.org/pdf/1707.00650v4), and the covering comparison is [Kéri, binary table p. 1](https://old.sztaki.hu/~keri/codes/2_tables.pdf).

**Scope of N1.** An N1 result strictly improves the located endpoint and any earlier Door 60 result or corresponding recursion. N0 records a known endpoint. WEAKER and UNRATED receive no novelty credit. OBSTRUCTION means a specified relaxation provably accepts scalar witnesses at the reported size. No optimality of the codes or worldwide priority is claimed. The Bayreuth server and API timed out over HTTP and HTTPS. The comparisons use published tables, public releases and evaluations of the best located general bounds. [The subspace ledger](prior_art/subspace.md) and [covering ledger](prior_art/cover/README.md) document dates, discrepancies, reference keys and limitations.

## Infinite families

Write \([j]=(q^j-1)/(q-1)\). For **every prime power \(q\ge3\)** set \(U=q^{12}+q^9+q^8+q^6+q^5+q^4+1\), the improved point-section Johnson expression. Then
\[
\boxed{A_q(10,6;4)\le U-2q^4(q-1)+1.}
\]
This beats that expression by \(2q^4(q-1)-1\). For **every prime power \(q\ge2\) and \(k\ge4\)** put \(n=3k-2,\ A=[n-1]/[k-1],\ z=q^{k-4}\). A second theorem gives
\[
\boxed{A_q(n,2k-2;k)\le
 \left\lfloor\frac{A[n]-1-\operatorname{isqrt}((q^5-4)^2 z^3 [k]^2)}{[k]}\right\rfloor.}
\]
It strictly improves the Kiermaier–Kurz point-section expression throughout this family. The requested \(2k+2\) agrees with \(3k-2\) at \(k=4\). For larger \(k\), the regular uncovered-line argument requires \((k-1)\mid(n-1)\), which fails at \(2k+2\). The more general section argument still improves eight \((14,10;6)\) cells. No strict \((12,8;5)\) cut was found.

**Proof in brief.** Trim to the first excluded size \(M\). The point deficits from the partial-spread cap \(A\) have sum \(D=A[n]-M[k]\) and square sum \(Q\). Exactly \(P=[n]A(A-1)-(2A-1)D+Q\) ordered pairs of distinct words meet. Let \(B_S\) count words inside a codimension-two section. The integral inequality \(\sum_S(B_S-b)(B_S-b-1)\ge0\) is affine increasing in \(Q\), because meeting and disjoint pairs span dimensions \(2k-1\) and \(2k\). In the regular case a point of largest deficit \(m\) has \(([k]-1)m\) distinct neighbors on uncovered lines, all of positive deficit. This gives
\[
 Q\le D+m(D-1-([k]-1)m)\le D+\frac{(D-1)^2}{4([k]-1)}.
\]
For the first theorem use \(b=q^4+q\). The negative of the cleared upper estimate has positive coefficients in \(q-3\), starting with 4,581,252. The second theorem uses a bivariate certificate in \(q-2,z-1\). See [search/codim.md:9–78](search/codim.md), [codim.py:116–252](codim.py) and [the 616 coefficients](certificates/subspace/codim_family.json).

The independent conditional method also gives \(U-q^2+\lceil q/2\rceil-1\) for all prime powers \(q\ge3\), a higher-dimensional variance bound, and a hyperplane exclusion for \(k=3,\ n\equiv5\pmod6,\ n\ge11\). Its finite tests include 1,857 maximum-variance exclusions, 1,593 cubic exclusions and 1,030 pair or higher-moment exclusions. The shared-line pair count further sharpens the finite section estimates. [search/moments.md:7–85](search/moments.md), [symbolic.py:54](symbolic.py), [verify_subspace.py:30](verify_subspace.py) and [pair_bound.py:16](pair_bound.py) give the proofs and replay.

## All direct N1 subspace ceilings

Each column specifies \((n,d;k)\). A dash denotes no strict improvement. The [full endpoint table](results/subspace_all_table.csv) includes the 172 N0 bases, the conditional-only column and all strict descendants. The [N1 table](results/subspace_n1_table.csv) gives all 204 exact comparisons and gains.

| q | (10,6;4) | (11,4;3) | (13,8;5) | (14,10;6) | (16,10;6) |
|---:|---:|---:|---:|---:|---:|
| 2 | 4,945 | 99,714 | 72,038 | — | 1,099,260 |
| 3 | 558,370 | 50,289,002 | 43,762,879 | — | 3,505,991,566 |
| 4 | 17,108,359 | 4,654,011,857 | 4,316,009,594 | 4,298,110,546 | 1,100,855,058,893 |
| 5 | 246,497,039 | 160,227,519,869 | 152,881,269,052 | 152,622,243,027 | 95,404,064,006,759 |
| 7 | 13,887,498,824 | 34,024,479,886,324 | 33,248,755,083,982 | 33,234,204,256,243 | 79,797,692,395,856,761 |
| 8 | 68,870,679,280 | 286,502,408,199,298 | 281,552,303,196,132 | 281,480,361,237,312 | 1,152,961,088,203,490,826 |
| 9 | 282,860,425,468 | 1,878,760,114,982,093 | 1,853,334,043,088,387 | 1,853,039,385,415,647 | 12,157,894,230,771,219,257 |
| 11 | 3,141,002,100,017 | 46,367,480,851,794,524 | 45,953,153,819,918,252 | 45,949,898,553,852,243 | 672,754,551,958,367,767,674 |
| 13 | 23,309,509,246,794 | 669,682,239,004,678,996 | 665,441,700,249,639,385 | 665,417,644,310,035,775 | 19,005,018,898,296,554,436,790 |
| 16 | 281,548,004,864,181 | 18,523,606,611,425,087,510 | 18,447,043,145,185,132,425 | 18,446,753,977,743,252,650 | 1,208,927,044,594,883,233,505,635 |

All ten fields were used across the entire 220-cell base grid. In particular, the other \(k=3\) lengths 8–14 and the other \(k=4\) lengths 10–16 retain their comparison ceilings. The [430 printed comparisons](prior_art/subspace_facts.csv) include [Kurz Table 7.1](https://arxiv.org/abs/2112.11766), [Divisible Codes Table 9.1](https://arxiv.org/abs/2112.11763), HKKW and the [KΛRMA binary release, Table 1](https://github.com/karma012382/binary-subspace-codes-lean4-v1). [1912.06254](https://arxiv.org/abs/1912.06254) and [2204.06041](https://arxiv.org/abs/2204.06041) concern other subjects. The relevant 2019 work on projective divisible codes is [1912.10147](https://arxiv.org/abs/1912.10147). See [prior_art/subspace.md:3–18](prior_art/subspace.md) for theorem evaluations and superseded values.

### Johnson cascades

For each indicated integer \(j\), the strict child has parameters \((n+j,d;k+j)\). We propagated both orientations and continued until no child beat its prior threshold. Each old and new branch uses the divisible-length rounding. For example, over \(q=3\) the \((10,6;4)\) ceiling gives 408,731,452 at \((11,6;5)\) and 298,373,959,960 at \((12,6;6)\). Even after propagating Door 60 the earlier ceilings were 408,995,705 and 298,566,864,650.

| Seed | Fields | j | Strict descendants |
|---|---:|---:|---:|
| (10,6;4) | 10 | 1–2 | 20 |
| (11,4;3) | 10 | 1–5 | 50 |
| (13,8;5) | 10 | 1–3 | 30 |
| (14,10;6) | 8 | 1–2 | 16 |
| (16,10;6) | 10 | 1–4 | 40 |

[The full recursion trace](certificates/subspace/recurrence.json) includes 580 base and edge records, including the stopped edges. See [verify_subspace.py:129–218](verify_subspace.py). **OBSTRUCTION** applies to the scalar section and pair tests at each submitted base ceiling. [Witnesses](certificates/subspace/obstructions.json) also pass the [440 primal and dual plane checks](certificates/subspace/planes.json). This leaves realizability open. See [search/moments.md:66–93](search/moments.md) and [verify_subspace.py:219](verify_subspace.py).

## Unrestricted covering codes

| N1 | Best located including Wave 1 | Exact ceiling on \(q^n/M\) | Certified lower | Gain |
|---|---:|---:|---:|---:|
| \(K_2(27,2)\) | 380,673 | 105754368200/300004389 | **380,750** | 77 |
| \(K_4(8,1)\) | 2,731 | 6443/269 | **2,737** | 6 |
| \(K_4(10,1)\) | 34,953 | 254920957/8516227 | **35,031** | 78 |

For binary length 27 extend to even parity. A noncenter root with exactly two disjoint two-sets and 48 four-sets must use every four-set incidence on its 24 free positions. Flipping one occupied bit gives an odd root with exactly one center at distance one and one at distance three. Such an odd root can serve at most three tight even roots. Counting these incidences gives at most \(21M\) tight even roots. The resulting extra row combines with 19 Krawtchouk rows and five products of local slacks. For larger alphabets a free coordinate needs every alternative symbol, giving the separate quaternary disjoint-support and intersection cuts. [search/cover_lower.md:15–112](search/cover_lower.md) derives the rows, including the van Wee rounding and shell convolution. [verify_cover.py:53–345](verify_cover.py) reconstructs them independently and checks exact cancellation after clearing denominators.

The [153 lower duals](certificates/covering/dual.json) cover all binary lengths 14–38 for radii 2–4 and ternary and quaternary lengths 6–18 for radii 1–3. The [complete comparison](results/covering_all_table.csv) has three N1, seven N0, 118 weaker and 25 unrated results. The latter beat formula benchmarks outside the principal published tables. No ternary improvement received N1 credit. \(K_3(13,1)=59,049\) is reproduced. [Kéri's ternary](https://old.sztaki.hu/~keri/codes/3_tables.pdf) and [quaternary tables](https://old.sztaki.hu/~keri/codes/4-5_tables.pdf), [Gijswijt–Polak Tables 1–3, 5, 7 and 8](https://arxiv.org/abs/2504.01932), [Hashimoto](https://doi.org/10.5281/zenodo.24867073) and the [source ledger](prior_art/cover/README.md) provide comparisons, including the Östergård, Schrijver, Gijswijt and van Wee references.

The [construction sweep](results/covering_upper.csv) verified covers for 114 binary or ternary cells, with 59 ties and no strict improvement. It used syndrome orbits, local search, products and coordinate overlap. A 72-word trial at \(K_3(6,1)\) missed two vectors. A 73-word cover verified successfully. The failed search does not exclude 72. See [search/upper.md:3–14](search/upper.md) and [verify_upper.py:148](verify_upper.py).

## Reproduction and proof boundary

Run from the artifact root with a current CPython and the standard library.

```sh
export CUDA_VISIBLE_DEVICES=""
python3 -I -B verify_door69_exact.py
python3 -I -B run_r4.py
sha256sum -c SHA256SUMS
```

[R4.txt:3–54](R4.txt) records identical stdout, empty stderr and zero exits under all three requested modes, with zero bare assertions. Each run rejects 51,518 mutations, including every individual rational weight change and each recomputed conditional gap. The checks use integers and exact fractions. SciPy HiGHS only selected candidate duals. A separate CPU replay reproduced the lower CSV and dual JSON byte for byte. The manifest covers the deliverables, source snapshots and proof artifacts, excluding itself and the pre-existing live session log.

[SubspaceCoveringBounds.lean](SubspaceCoveringBounds.lean) is **uncompiled_source**, with only `import Init`. No Lean toolchain command was run. Lines 63–194 cover incidence counting, variance, cubic algebra and section moments. Lines 197–365 give the universal dimension-four polynomial and strict comparison. Lines 366–566 handle the stronger finite cuts. Lines 569–893 cover disjoint supports, noncenter aggregation, the integer dual verifier and three floors including the Wave 1 corollary. The Lean statements take explicit geometric incidence, covariance or distance-row hypotheses. The finite-field geometry and Fourier derivations remain in the mathematical notes and exact Python replay. The bivariate all-\(k\) identity is verified in Python. Kernel acceptance remains for the dedicated worker.
