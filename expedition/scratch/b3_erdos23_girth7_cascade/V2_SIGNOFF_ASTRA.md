# Independent pre-publication referee report

**Recommendation: FAIL — revision required before sign-off.**

The principal extremal results and the written stability arguments survive the mathematical audit, conditional on the reported exact certificate computations. I found one mathematical error in the ancillary colour-obstruction argument and two material proof-verification issues.

The audit was confined to the five specified files. No external repositories, publications, Lean developments or verifier scripts were accessed.

## 1. Findings by severity

### P0-1 — The colour-barrier argument is false for \(k=5,6\)

**Location:** `paper.tex`, §8.2, Table 4 and surrounding text, lines 521–542. Corresponding Markdown and JSON `falsified` entry.

The manuscript asserts that \(C_{2k-1}\) satisfies every rule using colours up to \(k-2\). This is false under the stated shortest-walk semantics and closed-odd-walk exclusion rule.

There are explicit counterexamples.

| \(k\) | Cycle | Selected vertices | Pair distances | Forbidden sum |
|---|---|---|---|---|
| 5 | \(C_9\) | \(0,3,6\) | \(3,3,3\) | \(9\) |
| 6 | \(C_{11}\) | \(0,3,7\) | \(3,4,4\) | \(11\) |

For \(k=5\), the four-colour alphabet \(\{0,1,2,3\}\) already expresses the forbidden triple \((3,3,3)\).

For \(k=6\), the five-colour alphabet \(\{0,1,2,3,4\}\) already expresses \((3,4,4)\).

Both triples appear in the manuscript's own Table 4 and in the JSON `colour_obstruction` field.

Consequently, these cycles fail the corresponding three-point rules even without introducing the proposed additional colour. The claimed obstruction does not follow.

The \(k=4\) argument survives. With positive colours at most \(2\), a three-point concatenation has length at most \(6\), so the analogous length-seven obstruction is unavailable.

**Required correction:** Retain the \(k=4\) obstruction. Remove or reformulate the \(k=5,6\) conclusions, including the corresponding JSON assertion. If the intended comparison concerns an unchanged previous-order rule family, define that restriction explicitly and avoid claiming impossibility for every rule expressible with the smaller alphabet.

This error does not invalidate Theorems 1–4 or either corollary.

### P1-1 — The standalone certificate file is insufficient to reproduce the central finite checks

**Location:** `paper.tex`, §§4–7 and §10, particularly lines 136, 267–279, 335–337, 351–361 and 485–499. `ERDOS23_NEIGHBORS_CERT.json`.

The supplied JSON is a certificate **summary and digest manifest**. It does not contain the underlying rational certificate payloads.

In particular, the five-file package lacks the following data:

- Cut-rule assignments and individual multipliers.
- The matrices \(R,P\) and their entries.
- The one-root vectors \(w\) and exact \(K_0\) values.
- The pentagon correction multiplier.
- The individual trade-off root-type multipliers.
- The 38 weighted obstruction graphs.
- The Lean source and both Python verifiers.

The reported hashes identify externally stored material, but digest equality alone cannot establish positive definiteness, the orbit inequalities, the linear solves or kernel acceptance.

The manuscript identifies external repositories precisely, which is useful and internally consistent. Nevertheless, the standalone package does not support independent reproduction of its central computational proofs.

**Required correction:** Distinguish the summary JSON from the actual certificate payloads throughout the artifact description. For standalone mathematical sign-off, provide the immutable payloads and verification machinery, or explicitly identify the package as dependent on those external proof artifacts.

I found no evidence that the external computations are incorrect. Their correctness remains unverified within the authorized audit boundary.

### P1-2 — The pentagon proof leaves a necessary multiplier sign unstated

**Location:** `paper.tex`, §7.2, lines 473–479, and corresponding Markdown.

The proof introduces

\[
\nu(1-5050I_5)
\]

and concludes that under \(W_5\le1/5050\), every term on the right of

\[
0>\mathbb E[\phi]\ge
Q+8Z(G)(25F-1)+\nu(1-5050W_5)
\]

is nonnegative.

This requires \(\nu\ge0\). The manuscript does not state that condition, give the multiplier's value or supply it in the local JSON.

The positivity of the cut multipliers established in §4.4 does not automatically establish the positivity of this separate correction multiplier.

**Required correction:** State that the pentagon certificate supplies a nonnegative multiplier \(\nu\), preferably giving its exact value and identifying the verifier check enforcing its sign.

### P2-1 — Residual Markdown equation-label markup

**Location:** `paper.md`, lines 492–502.

The trade-off equation retains

```latex
\begin{equation}
\label{eq:tr}
...
\end{equation}
```

inside a fenced math block, followed by a hard-coded reference to `(1)`.

The reference itself is resolved. However, the residual label and nested equation environment are renderer-dependent and may leave the displayed equation without a visible number.

Use a renderer-compatible explicit equation tag or remove the redundant label and environment.

### P2-2 — Inconsistent abbreviation of the PR 310 commit

**Location:** `paper.tex`, line 136 versus §10 and Table 7. Also `paper.md`.

The introduction uses `3d77f61`, while the artifact section uses `3d77f612`.

Both are correct prefixes of the same full commit. Standardize on `3d77f612` for clarity.

---

## 2. Mathematical soundness and proof completeness

### Theorems 1 and 2 — Sharp bipartization bounds

**Assessment: Written deduction passes, conditional on certificate validity.**

The reduction to arbitrary \(N\) is sound. The twin construction preserves the odd-girth condition through projection of odd closed walks, and random selection of one twin per class proves

\[
D_2(G[n])=n^2D_2(G).
\]

The positive-length walk convention correctly handles repeated samples, isolated vertices and disconnected components.

All listed forbidden triples follow from the specified colour semantics. I independently enumerated the labelled five-point patterns and their permutation orbits.

| Setting | Labelled patterns | Orbits | Cycle-support orbits |
|---|---:|---:|---:|
| Triangle-free lift | 19,091 | 279 | — |
| \(k=3\) | 7,159 | 127 | 32 |
| \(k=4\) | 59,417 | 777 | 73 |

These reproduce the manuscript's counts.

The random-cut normalization is correct. Each unordered edge contributes twice under ordered sampling, and the monochromatic probability is \(A_j/4\). Consequently the factor \(8\) in the expected cut score is correct.

The conditional-independence arguments for the three-root and one-root positive semidefinite blocks are valid, including sampling with replacement.

Exchangeability correctly gives

\[
\mathbb E[\Phi_\Sigma]=120\mathbb E[\phi].
\]

The contradiction argument using

\[
0\ge \mathbb E[\phi]\ge Q+8Z(G)(n^2F-1)
\]

is sound provided the reported certificate includes a positive multiplier for type \((2,2,2)\). The repeated root triple of a non-isolated vertex establishes positive probability for that type.

The manuscript correctly distinguishes symmetrized nonpositivity from the sign of individual orderings.

### Sharpness

**Assessment: Pass.**

The \(m^2\) cycles indexed by \((a,b)\in\mathbb Z_m^2\) are edge-disjoint.

The ordinary consecutive label pairs determine \(a,b\) directly. The two exceptional pairs involving \(a+b\) determine the missing label by subtraction. No invertibility assumption on \(m\) is required.

Deleting one complete consecutive join gives the matching upper bound.

Thus

\[
D_2(C_n[m])=m^2=\frac{N^2}{n^2}.
\]

The argument applies to both \(n=7\) and \(n=9\).

### Theorem 3 — Mean-square degree stability

**Assessment: Algebra passes, exact linear solves remain externally dependent.**

The flag functional satisfies

\[
u^{\mathsf T}d_v
=2n\left(\frac{d(v)}N-\frac2n\right).
\]

Given \(Rw=u\) and \(P\succ0\), the weighted Cauchy–Schwarz inequality yields

\[
(u^{\mathsf T}d_v)^2
\le
(w^{\mathsf T}P^{-1}w)d_v^{\mathsf T}Hd_v.
\]

Averaging and using \(Q\le8L\varepsilon\) gives precisely

\[
\frac1N\sum_v
\left(\frac{d(v)}N-\frac2n\right)^2
\le\frac{2LK_0}{n^2}\varepsilon.
\]

There is no missing factor of two or factor of 120.

The stated rational enclosures round upwards correctly.

| \(n\) | Reported enclosure | Claimed constant | Result |
|---|---|---:|---|
| 7 | \([649.674310,649.674311]\) | 650 | Correct rounding |
| 9 | \([2941.048854,2941.048855]\) | 2942 | Correct rounding |

The JSON confirms the final constants. It does not contain the rational solves or their enclosures.

The distinction between mean-square deviation from a fixed target and variance about the actual mean is accurately stated.

### Corollary 1 — Equality classification

**Assessment: Pass, conditional on Theorem 3.**

I checked all six steps of the rigidity lemma.

1. A shortest odd cycle is induced.
2. Two neighbours of an external vertex on that cycle must be at cyclic distance two. Three neighbours are impossible.
3. Incidence counting forces the shortest cycle to have length \(n\), with every vertex having exactly two cycle neighbours.
4. The resulting classes form a nonempty independent partition.
5. The even-arc argument restricts interclass edges to consecutive classes. Explicit residue checking for both \(7\) and \(9\) leaves only differences \(\pm1\).
6. Equality in the degree sums forces complete consecutive joins. The recurrence \(a_i=a_{i+4}\), together with \(\gcd(4,n)=1\), forces equal class sizes.

The non-bipartiteness hypothesis is correctly recovered from positive equality when \(N\ge1\).

The manuscript correctly excludes the vacuous equality at \(N=0\).

### Corollary 2 — Polynomial edit-distance stability

**Assessment: Pass, conditional on Theorem 3.**

I found no hidden gap in the exceptional-set construction or rebuilding argument.

The proof first handles \(\varepsilon=0\) separately. For positive \(\varepsilon\), integrality gives

\[
\varepsilon\ge N^{-2},
\qquad
t=\varepsilon^{1/3},
\qquad tN\ge1.
\]

This correctly absorbs integer rounding errors.

The choice of \(t_0\) is feasible because both required expressions tend to zero with \(t_0\).

#### Exceptional sets

Writing \(C=C_n\) and \(a=(1+C)t\), the proof establishes the following bounds.

| Set | Definition | Verified bound |
|---|---|---|
| \(B\) | Relative degree deviation exceeding \(t\) | \(CtN\) |
| \(E\) | Vertices of \(H=G-B\) with fewer than two neighbours on the selected shortest odd cycle | \(naN\) |
| \(T\) | \(B\cup E\) | \((C+n(1+C))tN\) |

The argument that \(H\) is non-bipartite is valid. If it were bipartite, then

\[
D_2(G)\le |B|N\le CtN^2,
\]

contradicting the chosen smallness condition.

The shortest-cycle incidence count gives

\[
\ell(2/n-a)\le2.
\]

If \(\ell\ge n+2\), this requires \(a\ge4/(n(n+2))\), which is excluded.

The subsequent deficiency bound

\[
\sum_{x\in H}(2-|N(x)\cap C_0|)\le naN
\]

is correct, and no cycle vertex is removed when constructing \(H'\).

#### Class sizes and rebuilding

With \(a'=(n+1)a\) and \(\beta=(n-1)a'\), the class-sum estimates imply

\[
|a_{i-1}+a_{i+1}-2N/n|\le\beta N.
\]

The resulting difference estimate and the coprimality argument validly bound every class size within \(O_n(tN)\) of \(N/n\).

An explicit admissible value for the manuscript's implicit constant is

\[
\gamma=
2(n-1)^2(n+1)(1+C)
+\frac{C+n(1+C)}n.
\]

The number of moved vertices therefore satisfies

\[
m\le
\bigl[C+n(1+C)+n(\gamma+1)\bigr]tN.
\]

The edit count correctly accounts for pairs with a moved endpoint and missing consecutive joins among retained vertices. Double counting only enlarges the upper bound.

An explicit admissible final constant is

\[
K_n=
\max\left\{
\frac1{2t_0},
\,2[C+n(1+C)+n(\gamma+1)]
+n(n+1)(1+C)
\right\}.
\]

Thus the proof establishes the claimed polynomial rate uniformly over all \(N\ge1\).

The manuscript appropriately leaves the linear rate and optimal exponent open.

### Theorem 4 — Pentagon threshold and trade-off

**Assessment: Numerical deductions pass. The threshold proof requires P1-2.**

The normalized pentagon identity is correct:

\[
W_5=\frac{10\#C_5}{N^5}.
\]

Triangle-freeness excludes noninjective length-five closed walks.

The threshold conversions are exact:

\[
\frac1{60000}\longleftrightarrow\frac1{6000},
\qquad
\frac1{50500}\longleftrightarrow\frac1{5050}.
\]

The improvement factor \(120/101\) and the fraction \(25/404\) of the balanced pentagon blow-up density are correct.

Subject to the nonnegative correction multiplier, strict negativity of every symmetrized score yields the claimed strict inequality for positive \(N\).

For the trade-off, the identity

\[
\mathbb E[n_{122}]=30S
\]

correctly incorporates ten position triples and three choices of the distinguished edge.

The expectation argument, division into the cases \(49F\le1\) and \(49F>1\), and use of \(Z(G)\ge\ell_0\) are algebraically sound.

The threshold satisfies

\[
\frac1{49}+\frac25\frac{12}{245}=\frac1{25}.
\]

For the balanced \(C_5\) blow-up,

\[
S=\frac2{25},
\qquad
\frac{1/25-1/49}{2/25}=\frac{12}{49}.
\]

The slope floor and the factor \(49/30\) are correct.

The global trade-off is stronger than its application restricted to \(S\le12/245\). Both manuscript formats and the JSON consistently express that distinction.

### Order-6 obstruction and screening

**Assessment: Internal descriptions and arithmetic pass, subject to unavailable external verification.**

The manuscript correctly distinguishes the following objects:

- The 38 positive graph weights in `samples`.
- The operations performed by `audit()`.
- The derived conditional integer tables supplied to `checkcuts(k, C)`.
- The implemented family of recolouring rows.

The arithmetic comparison is exact:

\[
2000(3728561333)-93(80150983996)
=3081154372>0.
\]

The obstruction is expressly confined to the implemented family. The manuscript does not claim that every order-six relaxation fails.

All 19 screening rows agree with the JSON. I checked the arithmetic of both normalized columns for every row.

I also independently enumerated the \(2^{12}\) cuts of \(C_{13}(1,5)\) after fixing one vertex's colour, obtaining \(D_2=6\). Hence

\[
\frac{D_2}{N^2}=\frac6{169},
\qquad
\frac{D_2}{N^2}g^2=\frac{150}{169}.
\]

This is the largest reported non-cycle ratio.

The supplied files do not contain the obstruction witness or the screening implementation needed to rerun all reported computations.

---

## 3. Exact certificate consistency

### Principal certificate parameters

Every parameter below agrees with the corresponding JSON field where present.

| Quantity | \(k=3\) | \(k=4\) | Assessment |
|---|---:|---:|---|
| Bound | \(1/49\) | \(1/81\) | Match |
| Labelled patterns | 7,159 | 59,417 | Independently reproduced |
| Orbits | 127 | 777 | Match and reproduced |
| Tight orbits | 32 | 73 | Match |
| Tight orbits with positive ordering | 31 | 72 | Match |
| Cut rows | 28 | 79 | Match |
| Blocks | 8 | 14 | Match |
| Raw multiplier sum | 5,597,318,920 | 51,413,414,640 | Match |
| Largest individual score | 416,377,175,897 | 2,110,568,113,784 | Match |
| Largest nonzero symmetrized score | −4,270,657,376 | −10,123,179,192 | Match |
| Degree constant | 650 | 2942 | Match |

The complete block-rank lists agree.

- \(k=3\): \(20,12,17,11,14,7,11,12\).
- \(k=4\): \(39,21,30,36,20,23,26,34,11,17,18,27,28,25\).

The forbidden-triple lists also agree exactly.

Independent cycle enumeration reproduces the cardinalities of the reported tight supports. Equality of those supports with the actual zero-score sets requires the missing score payloads.

### Additional parameters

| Quantity | Manuscript | Assessment |
|---|---:|---|
| Earlier pentagon threshold | \(1/60000\) | Match |
| Improved pentagon threshold | \(1/50500\) | Match |
| Maximum pentagon symmetrized score | −2,736,240 | Match |
| Trade-off slope | \(2/5\) | Match |
| Trade-off threshold | \(12/245\) | Match |
| Slope floor | \(12/49\) | Match |
| \(k=5\) five-point orbits | 3,632 | Match and independently reproduced |
| \(k=5\) blocks | 22 | Match |
| Largest \(k=5\) block | 66 | Match |
| Screening rows | 19 | Match |

The spectral approximations, neighbourhood-cut values, screening ratios and numerical search values represented in both sources agree.

Several manuscript quantities have no corresponding local JSON field, including the pentagon block ranks and cut count, trade-off cut count and minimum multiplier, and stability rational enclosures. They cannot be independently cross-checked against that file.

There is no numerical contradiction between the principal theorem parameters and the supplied JSON. The colour-obstruction error is shared by both sources.

---

## 4. Provenance and verification categories

### Table 1

The attribution structure is internally consistent.

| Result | Attributed verification | Source |
|---|---|---|
| Theorem 1 | Lean 4 kernel-checked | PR 309 |
| \(C_7\) sharpness | Lean 4 kernel-checked | PR 309 |
| Pentagons at \(1/60000\) | Lean 4 kernel-checked | PR 309 |
| Separate \(k=3\) certificate | Exact rational | PR 310 |
| Theorem 2 | Exact rational | PR 310 |
| Theorem 3 | Exact rational solves and written deduction | PR 310 |
| Corollaries 1–2 | Written deductions | Manuscript |
| Pentagons at \(1/50500\) | Exact rational | PR 310 |
| Trade-off | Exact rational | PR 310 |
| Order-6 obstruction | Exact computation | PR 309 |
| Screening | Exact computation | PR 310 |

I found no internal attribution that promotes the \(k=4\) result, stability, improved pentagon threshold, trade-off, obstruction or screening to Lean kernel-checked status.

### Table 7 and bibliography

Both full commit identifiers agree across the manuscript and bibliography.

- PR 309 — `1b0c483d36901ba8de97d1b3a0913701347383f0`
- PR 310 — `3d77f612e5812e7621a3790a53234f0ef7e55f75`

The verifier hashes agree between Table 7, Markdown and the corresponding bibliography notes.

All four certificate payload digest strings agree with their JSON `sha256` fields.

The independently computed SHA-256 of the supplied JSON is

```text
d7747cd7af2bbb2198a492fc02cbab7af8b53675c21b28e880f3c62658b27ed1
```

This matches Table 7, the Markdown artifact table and `references.bib`.

The Lean file and verifier hashes cannot be independently recomputed from the supplied package. Likewise, the stated Lean versions, printed axioms, `leanchecker --fresh` result and tampering-test outcomes cannot be externally authenticated under the stipulated audit restriction.

### Metadata integrity

| File | SHA-256 against `METADATA.json` |
|---|---|
| `paper.tex` | Exact match |
| `paper.md` | Exact match |
| `references.bib` | Exact match |
| `paper.pdf` | Outside supplied audit files |

The title, author and draft status are consistent with the manuscript. The PDF hash and reported page count remain unverified.

---

## 5. Scope and prior-art honesty

The manuscript explicitly preserves all requested open problems.

| Question | Stated status |
|---|---|
| Erdős Problem 23, unrestricted \(k=2\) | Open |
| Odd girth at least 11, \(k=5\) | Open |
| General \(k\ge5\) | Open |
| Linear edit-distance stability | Open |
| Optimal edit-distance exponent | Open |
| Optimal trade-off slope | Open |

The manuscript distinguishes numerical discovery experiments from certified inequalities. Negative solver margins are expressly described as inconclusive.

The prior-art discussion appropriately qualifies priority as provisional. The two PRs have distinct bibliography entries and manuscript roles.

Because external literature was excluded, this finding confirms the honesty and consistency of the stated scope. It does not independently establish historical priority or the current external status of the cited conjectures.

---

## 6. Markdown parity and cleanliness

The Markdown reproduces the theorem statements, corollaries, substantive proofs, numerical tables, artifact hashes and verification categories.

I found no unresolved instances of the requested forms:

- `??`
- `[sec:...]`
- `[thm:...]`
- `[tab:...]`
- `\ref{...}`
- `\eqref{...}`

The resolved section, theorem, lemma, corollary and table references agree with the manuscript numbering.

The numerical-content comparison produced no substantive omitted LaTeX quantities. The remaining differences were attributable to formatting dimensions, expanded citations, resolved numbering and table presentation.

The residual equation-label markup is recorded as P2-1.

The Markdown faithfully reproduces the mathematical colour-obstruction error, so correcting the LaTeX alone will be insufficient.

---

## 7. Sign-off disposition

The equality classification and quantitative edit-distance stability arguments are mathematically convincing. The principal certificate-dependent deductions have the correct normalization, and the supplied numerical summaries agree with the manuscript.

Publication sign-off should be withheld until the following three matters are resolved:

1. Correct the false \(k=5,6\) colour-barrier claim.
2. Resolve the standalone computational-proof reproducibility gap.
3. State and substantiate the sign of the pentagon correction multiplier.

The two minor editorial corrections can be addressed in the same revision.

P0 COUNT: 1
P1 COUNT: 2
P2 COUNT: 2
VERDICT: FAIL
