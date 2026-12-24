# Independent referee report

**Recommendation: PASS, with minor editorial polish.**

The manuscript's principal mathematical claims are supported by the supplied exact rational certificates and written arguments. I found no blocking mathematical error, material verification discrepancy, or substantive cross-file inconsistency.

The audit was confined to the six specified files. No files were modified or created.

## 1. Mathematical soundness and proof completeness

| Result | Assessment |
|---|---|
| Theorem 1 — odd girth at least 7 | PASS |
| Theorem 2 — odd girth at least 9 | PASS |
| Sharpness on balanced cycle blow-ups | PASS |
| Theorem 3 — mean-square degree stability | PASS |
| Corollary 1 — equality classification | PASS |
| Corollary 2 — polynomial edit-distance stability | PASS |
| Theorem 4 — pentagon threshold and trade-off | PASS |
| Three-point colour barrier | PASS |

### Theorems 1 and 2

The closed-walk colouring is valid with independent sampling **with replacement**, including coincident vertices and isolated vertices. The forbidden triples follow from shortest-walk minimality and the exclusion of short closed odd walks.

The cut-row normalization is correct. In particular,

\[
\mathbb E[\mathbf1_{xy\in E}A_j(x,y)\mid R]
\ge 8D_2(G)/N^2.
\]

The factor eight correctly accounts for ordered edge sampling and the denominator four in the random-cut probability.

Both the three-root and one-root positive semidefinite contributions have the required conditional independence. Exchangeability justifies averaging over all 120 orderings. The argument does not incorrectly assume that individual ordering scores are nonpositive.

The contradiction

\[
0\ge\mathbb E[\phi]\ge Q+8Z(G)(n^2F-1)
\]

is valid. The repeated root triple \((v,v,v)\), for a nonisolated vertex, establishes the necessary strict positivity of \(Z(G)\).

The empty-graph convention and restriction of normalized statements to \(N\ge1\) are explicit.

### Sharpness

The \(m^2\) cycles indexed by \((a,b)\in\mathbb Z_m^2\) are edge-disjoint. Every consecutive label pair determines the original parameters, including the two pairs involving \(a+b\).

The construction requires no field structure or division, so composite \(m\) causes no difficulty. Deleting one complete consecutive join gives the matching upper bound.

### Theorem 3

The degree functional satisfies

\[
u^{\mathsf T}d_v=2n\left(\frac{d(v)}N-\frac2n\right).
\]

The verifier solves \(Rw=u\), checks the solution against every row, and solves \(Pz=w\) exactly.

The resulting normalization is correct:

\[
\mathbb E_v\left[\left(\frac{d(v)}N-\frac2n\right)^2\right]
\le \frac{2LK_0}{n^2}\varepsilon.
\]

The certified constants round upward to the stated values.

| \(n\) | Reported unrounded interval | Certified constant |
|---|---:|---:|
| 7 | \([649.674310,649.674311]\) | 650 |
| 9 | \([2941.048854,2941.048855]\) | 2942 |

The manuscript correctly distinguishes mean-square deviation about a fixed target from variance about the actual mean.

### Corollary 1

All six steps of the rigidity argument are sound.

- A shortest odd cycle is induced.
- Every vertex has at most two neighbours on that cycle, necessarily at cyclic distance two when there are two.
- Incidence counting forces the shortest odd cycle to have length exactly \(n\), with every vertex having exactly two neighbours on it.
- The resulting classes are independent and nonempty.
- The length-three walk argument restricts edges to consecutive classes.
- Degree saturation forces complete consecutive joins and equal class sizes.

The final recurrence \(a_i=a_{i+4}\), together with \(\gcd(4,n)=1\), establishes equal sizes and divisibility.

The positive equality condition excludes bipartite graphs and handles \(N\ge1\) correctly.

### Corollary 2

The quantitative argument closes without a missing asymptotic assumption.

For \(\varepsilon=0\), Corollary 1 immediately supplies zero edit distance. For positive \(\varepsilon\), integrality gives

\[
\varepsilon\ge N^{-2},\qquad
tN=\varepsilon^{1/3}N\ge1.
\]

This correctly absorbs the integer rounding costs during reconstruction.

I checked the exceptional sets and successive bounds.

| Set | Definition | Verified bound |
|---|---|---|
| \(B\) | Relative degree deviation greater than \(t\) | \(CtN\) |
| \(E\) | Vertices of \(H=G-B\) with fewer than two cycle neighbours | \(naN\) |
| \(T\) | \(B\cup E\) | \((C+n(1+C))tN\) |

Here \(a=(1+C)t\).

The two restrictions on \(t_0\) suffice for the non-bipartiteness and shortest-cycle arguments. The incidence deficit estimate correctly yields the bound on \(E\).

The subsequent estimates with

\[
a'=(n+1)a,\qquad \beta=(n-1)a'
\]

correctly control consecutive class-size sums. Subtraction and the step-four recurrence give the claimed uniform class-size control.

The moved-vertex accounting covers every changed pair. The final estimate

\[
mN+N((\beta+a')N+m)=O_n(tN^2)
\]

is valid, including the harmless overcounting of pairs.

The proof establishes the claimed exponent \(1/3\) without claiming optimality.

### Theorem 4

The triangle-free hypothesis ensures every closed five-walk visits five distinct vertices. Thus

\[
W_5=\frac{10\#C_5}{N^5}.
\]

The threshold conversion from \(1/5050\) to \(1/50500\) is correct.

The embedded pentagon multiplier is exactly

\[
\nu=3672335/1>0.
\]

The verifier explicitly rejects negative values and additionally requires strict positivity. This enforcement survives optimized Python execution because it does not rely on a bare assertion.

The maximum symmetrized score is \(-2,736,240\), giving the stated strict conclusion for \(N\ge1\).

The trade-off uses a distinct certificate. I confirmed its 96 cut rows, nine blocks, eight root types, and minimum normalized multiplier \(3,400,719\).

The identity \(\mathbb E[n_{122}]=30S\), correction sign, and factor \(960=120\cdot8\) are correct. The argument handles the sign of \(49F-1\) before substituting the lower bound for \(Z(G)\).

Both numerical consequences check:

\[
\frac{1/25-1/49}{2/5}=\frac{12}{245},
\qquad
\frac{1/25-1/49}{2/25}=\frac{12}{49}.
\]

The manuscript correctly distinguishes the unrestricted affine inequality from its application when \(S\le12/245\).

### Colour barrier and obstruction

The barrier is correct within the stated shortest-positive-walk colour semantics.

| \(k\) | Obstructing cycle | Minimum positive colours | Witness | Detected with \(k-2\) positive colours |
|---|---|---:|---|---|
| 3 | \(C_5\) | 2 | \((1,2,2)\) | No |
| 4 | \(C_7\) | 3 | \((2,2,3)\), \((1,3,3)\) | No |
| 5 | \(C_9\) | 3 | \((3,3,3)\) | Yes |
| 6 | \(C_{11}\) | 4 | \((3,4,4)\) | Yes |

In particular, \(k=4\) requires four total colours including zero. The corresponding obstruction disappears at \(k=5,6\). The manuscript appropriately limits the conclusion to this three-point mechanism.

For the order-six obstruction, the arithmetic is correct:

\[
2000(3728561333)-93(80150983996)
=3,081,154,372>0.
\]

The description distinguishes the 38 positive graph weights in `samples` from the conditional tables constructed by `audit()` and supplied to `checkcuts`.

The underlying PR 309 verifier is outside the supplied package, so I could verify the description's internal consistency and arithmetic, but could not independently reproduce that obstruction.

The screening of 19 graphs passes the supplied verifier. The closest non-cycle example is correctly identified as \(C_{13}(1,5)\), with ratio \(150/169\).

## 2. Exact certificate and verifier consistency

I executed the authorized command successfully.

```text
python3 -I -B probe_erdos23_neighbors.py --check-only
```

The verifier concluded:

```text
receipt on disk matches (read-only)
receipt sha256 f9c071eb5f8baacfbff3a9734a401fd57ef956f83948a254e85d8a53372cc947
ALL CHECKS PASSED
```

### Numerical reconciliation

| Parameter | \(k=3\) | \(k=4\) |
|---|---:|---:|
| Labelled patterns | 7,159 | 59,417 |
| Orbits | 127 | 777 |
| Tight orbits | 32 | 73 |
| Cut rows | 28 | 79 |
| Positive definite blocks | 8 | 14 |
| Raw multiplier sum | 5,597,318,920 | 51,413,414,640 |
| Largest nonzero symmetrized score | −4,270,657,376 | −10,123,179,192 |
| Degree constant | 650 | 2942 |

The reported block ranks agree with the decoded payload dimensions. The threshold certificate has the stated 14 cuts and nine blocks of ranks \(20,16,22,17,24,14,18,27,15\).

The triangle-free calculations cover 19,091 labelled patterns in 279 orbits.

### Digest reconciliation

All four payload digests match across Table 7, Markdown, the embedded verifier declarations, and the manifest. The verifier also checks the SHA-256 digest of each decompressed payload before parsing.

| Payload | SHA-256 prefix | Result |
|---|---|---|
| K3 | `4ef3c8989d23ac8c` | Match |
| K4 | `11e5779d38f82521` | Match |
| B25 | `58ea1e9d85678491` | Match |
| TR | `4cebfd551b1f3ee2` | Match |

I independently recomputed the file hashes recorded in `METADATA.json`.

| File | Result |
|---|---|
| `paper.tex` | Match |
| `paper.md` | Match |
| `references.bib` | Match |
| `probe_erdos23_neighbors.py` | Match |
| `ERDOS23_NEIGHBORS_CERT.json` | Match |

The PDF digest cannot be checked because the PDF is outside the authorized file set.

The verifier uses exact integer and rational arithmetic for certificate acceptance. Its validation includes strict JSON parsing, matrix dimensions, basis rank, positive definiteness, cut multipliers, allowed cut states, and certificate-specific headers.

The negative-\(\nu\) tamper case is present. I inspected the tamper machinery but did not execute `--self-test` or a writing mode under the requested audit restrictions. Accordingly, the reported 57-case rejection history is not an independently rerun result of this audit.

## 3. Provenance and verification categories

**PASS for internal provenance consistency.**

| Artifact | PR 309 | PR 310 |
|---|---|---|
| Commit prefix | `1b0c483` | `92341fd1` |
| Lean \(k=3\) theorem | Yes | — |
| Lean \(C_7\) sharpness | Yes | — |
| Lean \(1/60000\) theorem | Yes | — |
| Order-six verifier | `verify_erdos23.py` | — |
| Four rational payloads | — | `probe_erdos23_neighbors.py` |
| Summary and digest manifest | — | `ERDOS23_NEIGHBORS_CERT.json` |

The full commit identifiers and abbreviated forms are consistent across the manuscript, bibliography, and applicable metadata.

Table 1 appropriately separates kernel checking, exact rational verification, written mathematical deductions, computational screening, and open problems.

The manuscript correctly states that the stability vectors and normalized trade-off weights are derived by exact computation. The JSON artifact is accurately described as a summary and digest manifest.

The Lean files, upstream repository state, historical execution claims, and PR 309 verifier were unavailable within the permitted six files. This audit therefore establishes internal provenance consistency without independently authenticating those external artifacts.

## 4. Scope and prior-art honesty

The following questions are explicitly preserved as open:

- Erdős Problem 23 for \(k=2\).
- The general conjecture for \(k\ge5\).
- Whether four or five colours suffice at \(k=5\).
- Linear edit-distance stability \(O(\varepsilon N^2)\).
- The optimal edit-distance exponent.
- Whether the trade-off slope \(12/49\) is attainable.

The numerical search discussion distinguishes unsuccessful searches from impossibility proofs. The order-six obstruction is restricted to its implemented row family.

The manuscript qualifies its priority claim as provisional. Independent literature verification is outside the requested closed-file audit.

## 5. Markdown parity and cleanliness

**PASS.**

I found agreement between the manuscript formats on theorem statements, mathematical constants, certificate parameters, open questions, PR identifiers, and artifact hashes.

The inline mathematical expressions agree across the two formats, accounting for TeX preamble definitions and Markdown bibliography material.

The Markdown inspection found:

- Zero unresolved `\ref` or `\eqref` commands.
- Zero unresolved `\cite` commands.
- Zero residual `\label` commands.
- Zero raw `\begin{equation}` environments.
- Correct explicit numbering and referencing of the trade-off inequality.

The fenced display mathematics is consistent with the intended Markdown rendering convention.

## 6. Findings by severity

### P0 — Blockers

None.

### P1 — Major issues

None.

### P2 — Minor issues

**P2-1. Clarify the distinction between the two uses of “balanced blow-up.”**

The sharpness and equality arguments use equal-size classes. The edit-distance section permits sizes differing by at most one. The latter convention is explicitly defined, so the proofs are unambiguous.

For additional clarity, use “equal-class blow-up” in the exact equality discussion and “balanced blow-up with rounded class sizes” in the edit-distance definition.

**P2-2. Improve the presentation of the stability intervals.**

In `paper.tex`, the sentence introducing the two rational stability intervals contains manual line breaks:

```latex
Exact rational solves give\\
```

and another break before the second interval. A two-row aligned display would improve readability and avoid layout-dependent spacing. The numerical content is correct.

## Final assessment

The supplied rational verifier passes its read-only check, all four embedded certificate digests reconcile, and the written arguments support the claimed results. The manuscript maintains the required distinction between its exact rational results, attributed Lean results, and unresolved questions.

The two minor recommendations are editorial and do not affect mathematical validity or certification.

P0 COUNT: 0
P1 COUNT: 0
P2 COUNT: 2
VERDICT: PASS
