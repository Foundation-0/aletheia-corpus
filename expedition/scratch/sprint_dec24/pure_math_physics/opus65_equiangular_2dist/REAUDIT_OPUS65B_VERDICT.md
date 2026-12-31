# Independent adversarial re-audit

## 1. OVERALL VERDICT — `FAIL`

**The repaired mathematical results pass my independent checks. The completeness guard still has reproducible failures.**

All six checksums matched. The supplied verifier passed all 29 checks, the mutation suite killed all 143 mutants with zero survivors and zero misattributions, and both read-only parity runs passed.

However, my supplementary adversarial suite produced **10 surviving mutations out of 23**. These include omission of spectra after certification, substitution of one spectrum for another, skipping an entire registered check, and disabling the \(\kappa_1\) branch in the generic obstruction engine.

I also found an overstatement concerning the relationship between Theorem 5.2 and Greaves's Corollary 4.6.

Neither issue invalidates the numerical bounds in the unmodified manuscript. Both require correction before the package satisfies the requested strict audit standard.

**The workspace remained read-only throughout.** No files were created, modified, or deleted.

---

## 2. ITEM-BY-ITEM VERDICT TABLE

The request groups several W-items without defining their individual numbering. I have assigned descriptive labels to make their interpretation explicit.

| Item | Verdict | Finding |
|---|---|---|
| **B1 — Completeness guard** | **FAIL** | Certified inputs are checked, but actual consumption of spectra in generic table loops is insufficiently guarded. The main dispatcher can also omit registered checks. |
| **B2 — Algebraic integrality** | **PASS** | Correct algebraic-integer statement, irrational example, and shifted characteristic-polynomial check. |
| **B2 — Tiny diagonals** | **PASS** | The qualifications involving \(1,2,3,5\) are accurate. |
| **B3 — Lemma 7.3** | **PASS** | Valid for every integer \(d\ge1\). Compression, multiplicity, trace, and constants all check out. |
| **B3 — Proposition 7.4** | **PASS** | Independently reconstructed all 11,011 projective lines. Dimension, inner products, ratio and contradiction are correct. |
| **B3 — Corollary 7.1 and Remark 7.2** | **PASS** | Correct lift and positive-eigenvalue argument. All eight numerical bounds survive either sign. |
| **B4 — Novelty accounting** | **PASS_WITH_FIXES** | Requested novelty restrictions are respected. The general comparison with Greaves requires narrowing. |
| **W1 — Earlier-result reductions** | **PASS_WITH_FIXES** | All C and D rows and \((11,84)\) have valid reductions. The claimed general equivalence of cubic inequalities is too broad. |
| **W2 — Literature and historical status** | **PASS** | Principal attributions and historical bounds checked against primary sources. |
| **W3 — Strict CLI** | **PASS_WITH_FIXES** | Ordinary unknown, abbreviated and surplus arguments exit 2. Mixed help and unknown arguments escape rejection. |
| **W4 — Exact Sturm endpoints** | **PASS** | Exact removal of endpoint factors and evaluation at 0 and 1. Passed 2,574 additional tests. |
| **W5 — Uniform hygiene** | **PASS** | Identical six-category dictionaries, all zero, for all three scripts. |
| **W6 — Full coefficient boxes** | **PASS** | Both enumerations exhaust their coefficient ranges without unjustified early termination. |
| **W7 — Read-only mutation runner** | **PASS** | 143/143 killed in memory, zero survivors and zero misattributions. |
| **W8 — Interpreter parity and branch coverage** | **PASS_WITH_FIXES** | Three-mode parity passes. Direct \(\kappa_1\) coverage passes, but the generic wrapper can silently disable it. |
| **W9 — Bibliographic and novelty discipline** | **PASS_WITH_FIXES** | Provisional tags are correctly restricted. One attribution needs narrower wording. |
| **[S]** | **PASS** | Author, title, proceedings, year, volume and pages are substantively correct. Optional series detail below. |
| **[GoS]** | **PASS** | Bibliographic data and relevance to the Paley construction are correct. |

---

## 3. REMAINING BLOCKERS

### B1.1 — Spectral coverage is checked before the generic proof loop

**Locations**

- `verify_equiangular.py:369–376`
- `verify_equiangular.py:507–515`
- `verify_equiangular.py:524–532`
- `verify_equiangular.py:1166–1174`
- `REPORT.md:62`

The function `exact_cover` correctly rejects duplicated spectra and differences from `certified_spectra`.

The problem is the subsequent consumption of its return value.

At line 508, the generic even-order engine uses:

```python
for s in exact_cover(spectra(n, d, a), n, d, a):
```

I independently substituted:

```python
for s in exact_cover(spectra(n, d, a), n, d, a)[:2]:
```

**Observed result — exit 0, `PASS`, no failed checks, empty stderr.**

This is a genuine completeness failure. For \((a,d,n)=(9,60,228)\), the modified engine processes only two of the required 44 spectra.

The following mutations also survived.

| Mutation | Actual result |
|---|---|
| Process only the first two even-order spectra | PASS |
| Process every second even-order spectrum | PASS |
| Process only the first two odd-order spectra | PASS |
| Omit the first spectrum when \(n=228\) | PASS |
| Process the entire certified list twice when \(n=228\) | PASS |
| Replace every processed spectrum by the first when \(n=228\) | PASS |
| Return `"U"` immediately after the first successful test when \(n=228\) | PASS |
| Return only the first spectrum from `exact_cover` when \(n=228\) | PASS |

The ledger in `other_angles` records the resulting bound and reason, which can remain unchanged despite missing proof cases.

The dedicated dimension-36 and dimension-38 proofs have stronger protection because they independently accumulate `visited` and validate it after processing.

**Required repair:** Accumulate the spectra actually tested in each generic obstruction loop. Require exact post-loop coverage before accepting an exclusion. Record the corresponding per-spectrum decisions in the ledger or an independently checked coverage record.

An early exit upon finding a surviving spectrum is logically sound because it declines to establish an exclusion. An early exit while claiming that every spectrum was eliminated requires protection.

### B1.2 — A registered check can be silently omitted

**Locations**

- `verify_equiangular.py:1461–1469`
- `verify_equiangular.py:1491–1518`
- `verify_equiangular.py:1530`

The registration manifest is validated before dispatch. Successful execution of the entire manifest is never checked afterward.

I changed line 1499 from:

```python
for name, fn in CHECKS.items():
```

to:

```python
for name, fn in list(CHECKS.items())[:-1]:
```

The result was:

- Exit code 0.
- JSON verdict `PASS`.
- **28 executed checks despite 29 registered checks.**
- Empty failure list.

The text-mode summary would still use `len(CHECKS)` and report 29 checks.

**Required repair:** Maintain an execution ledger separate from registration. Before accepting `PASS`, require the executed names, order, distinctness, and count to equal the expected manifest. Report the number actually executed.

### B1.3 — Generic \(\kappa_1\) branch can be disabled

**Locations**

- `verify_equiangular.py:465–481`
- `verify_equiangular.py:525–531`
- `verify_equiangular.py:947–976`

The direct branch test is effective. Disabling branch 1 inside `kappa_branches` fails at `kappa_one_dimension_30`, as intended.

However, replacing line 481 with:

```python
return kappa_branches(n, m, k0, k1, spectrum) == (0,)
```

silently disables branch 1 in the generic engine.

**Observed result — exit 0, complete verifier `PASS`.**

This happens because dimension 30 remains unresolved whether the engine excludes 18 spectra or excludes none. The dedicated test calls `kappa_branches` directly.

**Required repair:** In the dimension-30 check, verify the wrapper's Boolean result against the independently established decision for every spectrum.

### Reproducible in-memory counterexamples

I executed this compact reproduction using the package's own in-memory loader.

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -I -B -c 'import runpy
m=runpy.run_path("mutate_equiangular.py")
s=open(m["VERIFIER"]).read().splitlines(True)
for i,x,y in [(508,"d, a):","d, a)[:2]:"),(1499,"CHECKS.items()","list(CHECKS.items())[:-1]"),(481,"!= ()","== (0,)")]:
 t=s.copy()
 t[i-1]=t[i-1].replace(x,y)
 assert t!=s
 print(i,m["run"]("".join(t)),flush=True)'
```

Actual output:

```text
508 (0, [], '')
1499 (0, [], '')
481 (0, [], '')
```

These counterexamples require no modification of the pinned manifests or case digests.

The external checksum manifest and stored R4 receipt would detect corresponding changes to the files on disk. The standalone verifier's internal completeness guarantees remain insufficient.

---

## 4. INDEPENDENT MATHEMATICAL RE-DERIVATION

### 4.1 Lemma 7.3 — `PASS`

**Source:** `MANUSCRIPT.md:303–311`

The claimed inequality is

\[
\boxed{N_{1/7}(d)\le 28d-26\qquad(d\ge1).}
\]

I find no mathematical gap.

#### Step 1. Boundary cases and projection

For \(d=1\), there is only one line, and the claimed upper bound is 2.

For any \(d\ge1\), the case \(n\le1\) is immediate.

Otherwise, select a representative unit vector \(u\) and orient the remaining \(N=n-1\) representatives \(v_i\) so that

\[
\langle u,v_i\rangle=\frac17.
\]

The normalized projections are

\[
w_i=\frac{v_i-u/7}{\sqrt{48/49}}.
\]

Their norms are exactly one. They lie in \(u^\perp\), so their Gram matrix has rank at most \(d-1\).

Their distinct inner products are

\[
\frac{1/7-1/49}{48/49}=\frac18,
\qquad
\frac{-1/7-1/49}{48/49}=-\frac16.
\]

Both signs are correct.

#### Step 2. Gram matrix and Schur square

Let \(A\) denote adjacency for the negative inner product. Then

\[
H=\frac18J+\frac78I-\frac7{24}A.
\]

The entrywise square is

\[
H\circ H=\frac1{64}J+\frac{63}{64}I+\frac7{576}A,
\]

because

\[
\frac1{36}-\frac1{64}=\frac7{576}.
\]

Both matrices are positive semidefinite. The second assertion follows from the Schur product theorem, or directly by taking Gram vectors \(w_i\otimes w_i\).

#### Step 3. Compression

Let \(Q\) have orthonormal columns spanning \(\mathbf1^\perp\), and set

\[
A'=Q^\top A Q.
\]

Since \(Q^\top JQ=0\), positivity gives

\[
\frac78I-\frac7{24}A'\succeq0,
\]

and

\[
\frac{63}{64}I+\frac7{576}A'\succeq0.
\]

Consequently,

\[
-81\le\lambda(A')\le3.
\]

The constants follow exactly from

\[
\frac{7/8}{7/24}=3,\qquad
\frac{63/64}{7/576}=81.
\]

No regularity assumption on the graph is needed. Compression suffices even when \(A\) does not preserve \(\mathbf1^\perp\).

#### Step 4. Multiplicity

The compressed Gram matrix has order \(N-1\) and rank at most \(d-1\). Its nullity is therefore at least

\[
(N-1)-(d-1)=N-d.
\]

Since

\[
Q^\top HQ=\frac7{24}(3I-A'),
\]

the multiplicity of 3 in \(A'\) is at least \(N-d\).

#### Step 5. Trace

Using \(QQ^\top=I-J/N\),

\[
\operatorname{tr}A'
=\operatorname{tr}A-\frac{\mathbf1^\top A\mathbf1}{N}
=-\frac{2|E|}{N}\le0.
\]

If \(N>d\), at least \(N-d\) eigenvalues equal 3. At most \(d-1\) remaining eigenvalues can contribute negatively, each by at most 81.

Hence

\[
0\ge\operatorname{tr}A'
\ge3(N-d)-81(d-1).
\]

Rearranging gives

\[
N\le d+27(d-1).
\]

When \(N\le d\), this inequality holds automatically.

Finally,

\[
n=N+1\le1+d+27(d-1)=28d-26.
\]

**Conclusion:** The proof is valid throughout its stated domain. The low-dimensional and zero-dimensional compression cases introduce no exception.

### 4.2 Proposition 7.4 — `PASS`

**Source:** `MANUSCRIPT.md:313–315`

I independently enumerated projective lines using reduced row echelon representatives of two-dimensional subspaces of \(\mathbb F_3^6\). This differs from the supplied program's pair-of-points construction.

#### Exact parameters

The point count is

\[
{6\brack1}_3=\frac{3^6-1}{3-1}=364.
\]

The line count is

\[
{6\brack2}_3
=\frac{(3^6-1)(3^5-1)}{(3^2-1)(3-1)}
=\frac{728\cdot242}{8\cdot2}
=11011.
\]

Each line contains four points. Each point belongs to 121 lines.

My independent enumeration returned:

| Quantity | Observed |
|---|---:|
| Projective points | 364 |
| Distinct lines | 11,011 |
| Distinct point pairs | 66,066 |
| Multiplicity of every point pair | 1 |
| Lines through each point | 121 |
| Other lines meeting one fixed line | 480 |
| Lines disjoint from one fixed line | 10,530 |
| Unordered intersecting line pairs | 2,642,640 |
| Unordered disjoint line pairs | 57,972,915 |

#### Exact real dimension

Let \(B\) be the \(364\times11011\) point-line incidence matrix.

The diagonal of \(BB^\top\) equals 121, and every off-diagonal entry equals one. Thus

\[
BB^\top=120I_{364}+J_{364}.
\]

Its eigenvalues are

\[
484^{(1)},\qquad120^{(363)}.
\]

Therefore

\[
\boxed{\operatorname{rank}_{\mathbb R}B=364.}
\]

The manuscript's ambient dimension is exact. The incidence vectors span all of \(\mathbb R^{364}\).

#### Unit vectors and distances

For a line \(L\), define

\[
x_L=\frac12\mathbf1_L.
\]

Then

\[
\|x_L\|^2=\frac44=1.
\]

Two distinct projective lines meet in zero or one point, so

\[
\langle x_L,x_M\rangle
=\frac{|L\cap M|}{4}
\in\left\{0,\frac14\right\}.
\]

Both possibilities occur.

#### Ratio convention

Corollary 7.1 explicitly uses

\[
R=\frac{2-s-t}{s-t}.
\]

This convention follows directly from the lift, whose resulting absolute inner product is

\[
\alpha=\frac{s-t}{2-s-t}.
\]

For \(s=1/4,\ t=0\),

\[
R=\frac{2-1/4}{1/4}=7.
\]

For clarity, the other familiar ratios are:

| Expression | Value |
|---|---:|
| \((2-s-t)/(s-t)\) | **7** |
| \((1-t)/(s-t)\) | 4 |
| \((1-s)/(s-t)\) | 3 |
| \((1-t)/(1-s)\) | \(4/3\) |

These are compatible conventions. In particular,

\[
7=2\left(\frac{1-t}{s-t}\right)-1.
\]

There is no ratio mismatch.

#### Contradiction

Lemma 7.3 gives

\[
N_{1/7}(365)\le28(365)-26=10194.
\]

The independently enumerated set has

\[
\boxed{11011>10194\ge N_{1/7}(365).}
\]

The excess is exactly 817 vectors.

This disproves the unrestricted first assertion of Corollary 7.1 after removal of its sign hypothesis.

**Qualification:** Strict negativity is sufficient but can be relaxed to \(s+t\le0\), since equality gives the equiangular set directly. The proposition correctly establishes that the sign condition cannot simply be discarded.

### 4.3 Remark 7.2 — `PASS`

**Source:** `MANUSCRIPT.md:293–301`

Suppose \(s+t\ge0\). Define

\[
B=\frac{2G-(s+t)J}{s-t}.
\]

The ratio condition gives diagonal 7 and off-diagonal entries \(\pm1\). Since \(s-t>0\),

\[
B\preceq\frac{2G}{s-t}.
\]

Thus \(B\) has at most \(D\) positive eigenvalues. Their sum is at least \(7n\), even if negative eigenvalues are present.

By Cauchy–Schwarz,

\[
49n^2
\le D\operatorname{tr}(B^2)
=Dn(n+48).
\]

For \(D<49\),

\[
n\le\left\lfloor\frac{48D}{49-D}\right\rfloor.
\]

I independently recomputed every entry.

| \(D\) | Nonnegative-sum bound | Corollary 7.1 bound | Valid |
|---:|---:|---:|:---:|
| 13 | 17 | 18 | ✓ |
| 18 | 27 | 29 | ✓ |
| 22 | 39 | 41 | ✓ |
| 28 | 64 | 68 | ✓ |
| 30 | 75 | 81 | ✓ |
| 31 | 82 | 89 | ✓ |
| 35 | 120 | 131 | ✓ |
| 37 | 148 | 164 | ✓ |

All eight numerical statements remain correct independently of the sign.

### 4.4 Infinite family — `PASS`

**Source:** `MANUSCRIPT.md:252–267`

Writing \(a=18t+7\) gives

\[
\begin{aligned}
d&=216t^2+166t+32,\\
n&=648t^2+486t+90,\\
m&=27t+9,\\
\delta&=27t^2+9t.
\end{aligned}
\]

These prove integrality, even order, and nonnegative integral defect.

I independently verified the identities

\[
\beta=1,
\qquad
\delta=\frac{(a-1)(a-7)}{12},
\]

\[
d(a^2-1)-n(a^2-d)=\frac{a^2+a-2}{9},
\]

and

\[
na^2-(d-1)(n+a^2-1)
=\frac{(a-1)(26a+16)}9>0.
\]

The relative-bound floor and exclusion of every smaller dimension follow.

The square-root estimate is valid because

\[
\frac{5\delta}{4}
\le\frac{5(a-4)^2}{48}
\le\frac{(a-4)^2}{9}.
\]

The final sufficient inequality reduces to

\[
259a^2+142a-2525
=83916t^2+67824t+11160>0.
\]

The endpoint \(a=7\) is legitimate, with \(\delta=0\) and a strictly positive left-hand side in inequality (8).

I also checked these polynomial identities computationally at seven distinct integer values of \(t\), exceeding the degree required for polynomial identity verification.

**The infinite-family proof passes.**

---

## 5. ALGEBRAIC INTEGRALITY AND INDEPENDENT SPECTRAL CHECKS

### B2 — Correctly repaired

Relevant locations:

- `MANUSCRIPT.md:75–85`
- `REPORT.md:46–48`
- `verify_equiangular.py:717–734`

The even-order conclusion is correctly stated as algebraic integrality of the eigenvalues of \((S+aI)/2\).

For \(2K_4\sqcup4K_1\), the Seidel characteristic polynomial is

\[
(x+7)(x-1)^6(x+1)^3(x^2-4x-29).
\]

The quadratic factor has roots

\[
2\pm\sqrt{33}.
\]

The smaller irrational root exceeds \(-7\), and the shifted irrational eigenvalues are

\[
\frac{9\pm\sqrt{33}}2,
\]

which solve the monic integral polynomial \(x^2-9x+12\).

The example establishes exactly the distinction required by B2.

I also recomputed the exceptional D-row diagonals. The value 5 occurs at precisely the four listed parameter pairs

\[
(9,43),\ (9,47),\ (11,52),\ (11,58).
\]

The report's small-diagonal description is accurate.

### Independent third enumeration

I wrote and executed an additional in-memory exact enumeration using reflected polynomials, coefficient bounds, and positive-semidefinite Bézout matrices for real-rootedness. I compared its results with both packaged enumerations.

| Leading coefficient | Defect | Independent count | Agreement |
|---:|---:|---:|:---:|
| 1 | 0 | 1 | ✓ |
| 1 | 2 | 3 | ✓ |
| 1 | 4 | 12 | ✓ |
| 1 | 6 | 44 | ✓ |
| 2 | \(-1/4\) | 1 | ✓ |
| 2 | \(3/4\) | 2 | ✓ |
| 2 | \(7/4\) | 5 | ✓ |
| 2 | \(11/4\) | 12 | ✓ |
| 2 | \(15/4\) | 32 | ✓ |
| | **Total** | **112** | **All match** |

I independently recomputed the spectral multiplicities, first two moments, obstruction inequalities and smaller-rank exclusions for the improved rows.

Selected results:

| \((a,d,n)\) | Spectra | Independent result |
|---|---:|---|
| \((7,29,69)\) | 2 | Cubic traces 57 and 45 |
| \((7,31,82)\) | 3 | All excluded, minimum relaxed capacity margin 8 |
| \((7,36,132)\) | 44 | All excluded, minimum Frobenius margin 504 |
| \((7,38,165)\) | 32 | All excluded |
| \((7,30,75)\) | 32 | Exactly 18 excluded |
| \((9,60,228)\) | 44 | All excluded, minimum Frobenius margin 7,704 |
| \((11,84,272)\) | 1 | Excluded independently |

I instrumented the original generic engine in memory and confirmed that it actually processes all 44 distinct spectra for \((9,60,228)\).

The B1 failures concern the reliability of future verification against changes. The current spectral conclusions survived independent examination.

---

## 6. NOVELTY AND CITATION AUDIT

### Principal attributions

| Reference | Finding |
|---|---|
| **Greaves 2018** | Corollary 2.8 supports the three-eigenvalue congruence. Lemma 5.9 and Corollary 5.13 support the diagonal-1 and diagonal-3 exclusions. Theorem 6.2 supports the multiplicity refinement. [Primary paper](https://arxiv.org/pdf/1612.03644) |
| **GSY 2021** | Lemmas 2.7–2.8 establish the type-2 divisibility properties, and Section 3 uses the divisibility and AM–GM reduction. [Primary paper](https://arxiv.org/pdf/2002.08085) |
| **GKMS 2016** | Proposition 5.11, Lemma 5.12, Theorem 5.21, Example 5.23 and Theorem 5.25 match their cited uses. The manuscript properly explains its extension of the tensor calculation. [Primary paper](https://arxiv.org/pdf/1403.2155) |
| **DLY 2026** | Version 2, Lemma 2.4 supports the odd-center refinement and dimension-14 upper bound. The preprint states the three unrestricted maxima 57, 72, 90. [Version 2](https://arxiv.org/pdf/2611.34855v2) |
| **DLY version 1** | Proposition 5.3 does state the fixed-angle values 12 and 13 in dimensions 10 and 11. The explicit version qualification is important and correct. [Version 1](https://arxiv.org/pdf/2611.34855v1) |
| **Greaves–Syatriadi 2024** | The upper bound 59 in dimension 18 and JCTA volume 201, article 105812, are correct. [Publication record](https://arxiv.org/abs/2206.04267) |
| **GSY 2023** | Table 1 records 57–60 in dimension 18, and the paper proves 48 in dimension 17. [Primary paper](https://arxiv.org/pdf/2104.04330) |
| **GPZ 2026** | The independent dimension-19 result is correctly attributed. [Primary paper](https://arxiv.org/pdf/2612.07140) |
| **Lin–Yu 2018** | Table 3 and its accompanying text support the stated historical relative bounds for dimensions 39–42. [Primary paper](https://arxiv.org/pdf/1801.04502) |

For the specific \((11,84)\) application of GKMS Theorem 5.25,

\[
\lambda+\mu=14\equiv270=n-2\pmod4,
\]

\[
|n-1+\lambda\mu|=|271-275|=4,
\]

but the required inequality becomes

\[
23\le272/16-1=16.
\]

The contradiction and `N0` classification are correct.

### Attribution warning — the cubic comparison is too broad

**Locations:** `MANUSCRIPT.md:55,219`, `REPORT.md:22`.

The manuscript claims that its cubic inequality coincides with Greaves's inequality for four-integral-eigenvalue spectra having a simple even eigenvalue.

That statement needs additional hypotheses.

[Greaves, Corollary 4.6](https://arxiv.org/pdf/1612.03644#page=9) uses the cubic formed from the three remaining distinct eigenvalues, with a sign determined by its value at the simple even eigenvalue.

Theorem 5.2 instead fixes the cubic roots to \(-a,c,c+2\).

I constructed and checked an explicit counterexample to the claimed general equivalence. The graph \(2K_6\sqcup K_1\) gives a Seidel matrix of order 13 with spectrum

\[
-11,\ -3,\ 1^{10},\ 4.
\]

Its characteristic polynomial was verified exactly.

Greaves's cubic gives trace

\[
(4+11)(4+3)(4-1)=315.
\]

The manuscript's natural center \(m=5\), giving \(c=-1\), produces

\[
Q=(S+11I)(S+I)(S-I),
\]

with trace

\[
8(-2)(-4)+15(5)(3)=289.
\]

Thus the inequalities do not coincide in this generality.

**Recommended correction:** State that the two inequalities agree for the type C spectra considered here, where the three odd eigenvalues are precisely \(-a,c,c+2\) and the cubic has positive sign at the simple even eigenvalue.

Every numerical C-row attribution survives this correction.

### Novelty tags

The requested restrictions are correctly implemented in `REPORT.md:20–42` and `MANUSCRIPT.md:47–63,269–279`.

| Result | Correct classification |
|---|---|
| \(N_{1/7}(29)\le68\) | `N0`-derivable |
| All C rows | `N0`-derivable |
| All D rows | `N0`-derivable |
| \((11,84)\) | `N0` |
| \(N_{1/7}(14)=18\) | Derivable from existing tools |
| Theorem 1.1 | `N2_provisional`, with \(a=7\) explicitly `N0`-derivable |
| \(N_{1/7}(31)\le81\) | `N2_provisional` |
| \(N_{1/7}(36)\le131\) | `N2_provisional` |
| \(N_{1/7}(38)\le164\) | `N2_provisional` |
| U rows \((9,48),(9,60),(11,47),(11,82)\) | `N2_provisional` |
| Z rows \((9,49),(11,71)\) | `N2_provisional` |

My targeted literature search did not establish an earlier derivation of the remaining provisional results. That finding supports retaining the provisional qualification. It does not establish publication priority.

### Bibliography [S] and [GoS]

**[S] — PASS**

`MANUSCRIPT.md:353`

The Eindhoven institutional record confirms J. J. Seidel, *A survey of two-graphs*, Rome conference of 1973, Tomo I, Accademia Nazionale dei Lincei, published 1976, pages 481–511. [Institutional record](https://research.tue.nl/en/publications/a-survey-of-two-graphs/)

An optional bibliographic improvement is to add the series **Atti dei Convegni Lincei, no. 17**. The manuscript's conference-title variant is also attested in the literature. [Supporting bibliography](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SWAT.2018.21)

**[GoS] — PASS**

`MANUSCRIPT.md:342`

The authors, title, journal, volume, year and pages are correct. The DOI is [10.4153/CJM-1967-091-8](https://doi.org/10.4153/CJM-1967-091-8).

The paper's Section 2 and Theorem 2.1 support the cited Paley construction, including the symmetric conference matrix of order 50 obtained from \(q=49\). [Original paper](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/28A22B5B4DBB2C7DA9DF99DD89013A7A/S0008414X00054997a.pdf/orthogonal-matrices-with-zero-diagonal.pdf)

I found no substantive typo in either memory-added reference.

---

## 7. CODE HARDENING AND WARNINGS

### Exact Sturm endpoints — PASS

`verify_equiangular.py:136–159`

The implementation removes all factors corresponding to roots at 0 and 1, then performs exact Sturm variation counts at the endpoints themselves.

I independently generated 2,574 polynomial tests, including:

- Repeated endpoint roots.
- Roots within \(10^{-50}\) of either endpoint.
- Roots immediately outside the interval.
- Products containing nonreal conjugate roots.
- Constant polynomials.

All 2,574 tests passed.

The rational grid used in `kappa_one_dimension_30` serves as a separate exact inequality witness. It does not introduce approximate Sturm endpoints.

### Full coefficient enumeration — PASS

`verify_equiangular.py:193–246,289–320`

The coefficient bound follows from Cauchy–Schwarz and Maclaurin's inequality applied to the squared roots:

\[
|e_j(x)|^2
\le {g\choose j}e_j(x_1^2,\ldots,x_g^2)
\le {g\choose j}^2
\left(\frac{\sum x_i^2}{g}\right)^j.
\]

The integer boxes correctly implement this bound. Both searches traverse every candidate coefficient in each retained box. Derivative real-rootedness is a necessary pruning criterion.

### Uniform hygiene — PASS

`verify_equiangular.py:645–701`

| Category | Verifier | Mutator | R4 |
|---|---:|---:|---:|
| `bare_assert` | 0 | 0 | 0 |
| `true_division` | 0 | 0 | 0 |
| `inexact_literal` | 0 | 0 | 0 |
| `unsafe_power` | 0 | 0 | 0 |
| `forbidden_name` | 0 | 0 | 0 |
| `forbidden_import` | 0 | 0 | 0 |

The source-lint limitations are honestly documented.

### CLI warning — mixed help arguments

**Locations**

- `verify_equiangular.py:1483–1488`
- `mutate_equiangular.py:196–198`
- `run_r4.py:44–49`

All ordinary malformed arguments tested were rejected correctly.

However, each script returned exit 0 for both:

```text
--bogus --help
-h --bad
```

This is standard automatic `argparse` help behavior. It conflicts with the unconditional documentation that unknown arguments always produce exit 2.

If strict rejection of every malformed combination is intended, validate the argument list before handling help, or explicitly document the help exception.

---

## 8. INDEPENDENT CHECK RECEIPT

**Working directory**

```text
[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/equiangular_1_7_reaudit
```

**Interpreter:** Python 3.14.8.

### Required executions

| Exact command | Exit | Observed result |
|---|---:|---|
| `sha256sum -c SHA256SUMS.txt` | 0 | 6/6 OK |
| `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_equiangular.py` | 0 | PASS, 29 checks |
| `PYTHONDONTWRITEBYTECODE=1 python3 -I -B mutate_equiangular.py` | 0 | 143 killed, 0 survivors, 0 misattributed |
| `PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py` | 0 | PASS, 3 modes, receipt current |
| `PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check` | 0 | PASS, receipt matched |
| `sha256sum -c SHA256SUMS.txt` after supplementary checks | 0 | 6/6 OK |

The verifier's 29 checks contain **11,758 pinned case records** in total.

Actual mutation summary:

```text
mutants=143 killed=143 survivors=0 misattributed=0
```

Actual R4 summary:

```text
R4 PASS modes=3 stdout=b869a4dc7a623b40 json=cb0c5137409ecd5a receipt=current
```

The full receipt digests matched:

```text
stdout
b869a4dc7a623b4089529734496c1538332773ff5dcdaf2b129198aeaf974cdf

JSON
cb0c5137409ecd5a791548bc461d76c465c3ad213b349a71406a96ba8e9358c7
```

### CLI rejection receipt

I launched each script using `python3 -I -B` through isolated subprocesses, with each listed argument tested separately.

| Script | Arguments | Exit |
|---|---|---:|
| `verify_equiangular.py` | `--bogus`, `--js`, `--fail`, `--json=1`, `extra` | 2 each |
| `mutate_equiangular.py` | `--bogus`, `--json`, `extra` | 2 each |
| `run_r4.py` | `--bogus`, `--ch`, `--check=1`, `extra` | 2 each |
| All three | `-- bogus` equivalent surplus positional test, `--bogus=1`, `--help=1` | 2 each |
| All three | `--bogus --help`, `-h --bad` | **0 each** |

The surplus positional test used the two arguments `--` and `bad`.

All rejection cases returning exit 2 produced empty stdout.

### Supplementary adversarial checks

| Independent check | Result |
|---|---|
| Additional source mutations | 23 |
| Additional mutations rejected | 13 |
| Additional mutations surviving | **10** |
| Independent exceptional-factor classification | 112/112 matched |
| Additional exact root tests | 2,574/2,574 passed |
| Independent projective lines | 11,011 |
| Projective point-pair incidences | 66,066/66,066 unique |
| Projective incidence rank | 364 |
| Dimension-38 exclusions | 32/32 |
| Dimension-30 exclusions | 18/32 |
| Infinite-family polynomial identities | Passed |
| Final checksum verification | Passed |
| New workspace files | 0 |
| Modified workspace files | 0 |
| `__pycache__` present | No |

---

## Final determination

| Component | Verdict |
|---|---|
| Main mathematical bounds | **PASS** |
| Infinite non-attainment family | **PASS** |
| Lemma 7.3 | **PASS** |
| Proposition 7.4 | **PASS** |
| Two-distance sign argument | **PASS** |
| Supplied mutation suite | **PASS** |
| Read-only reproducibility | **PASS** |
| Literature and novelty wording | **PASS_WITH_FIXES** |
| Adversarial completeness guarantee | **FAIL** |

**Final package verdict: `FAIL`.**

The substantive mathematical findings withstand this re-audit. The remaining release blocker is the verifier's ability to certify incomplete execution. Repairing the three demonstrated coverage weaknesses, adding their surviving mutations to the regression suite, and narrowing the cubic attribution would address the principal outstanding findings.
