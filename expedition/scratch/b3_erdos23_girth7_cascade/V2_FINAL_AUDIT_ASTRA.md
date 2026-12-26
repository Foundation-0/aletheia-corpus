VERDICT: FAIL  
P0_COUNT: 1  
P1_COUNT: 2  
P2_COUNT: 3  
1. P0 | `paper.tex:332,348,448,466,613-635` Missing certificate payloads and incorrect public verifier attribution.  
2. P1 | `paper.tex:139,417-432,600` Polynomial edit-distance stability follows from the supplied argument.  
3. P1 | `paper.tex:486-492` Incorrect identification of the obstruction witness input.  
4. P2 | `paper.tex:119-126` Verification categories insufficiently separated.  
5. P2 | `paper.tex:417-427` Zero-gap case and exceptional-set wording require clarification.  
6. P2 | `paper.md:444-451,459,586` Unresolved equation and table references.

# Independent V2 referee report

**Recommendation: Withhold publication sign-off pending correction of the certificate provenance and mathematical scope statements.**

I found no substantive algebraic error in the main mathematical deductions conditional on the stated certificates. I independently reproduced the pattern counts, checked the relevant normalisations, examined both structural proofs, inspected the cited repository at the specified commit, and compared the supplied certificate summary with the manuscripts.

The decisive problem is that the cited public verifier does not contain several of the computations attributed to it. This prevents unconditional independent verification of the principal new certificate-dependent results.

No files were modified.

## 1. Findings requiring correction

### P0.1. The cited verifier does not establish the advertised new certificates

**Locations:** `paper.tex:120-123,268-274,332,348,358,448,460-474,613-635`; `paper.md:85-88,438-459,575-588`.

I retrieved the actual [public verifier at commit 1b0c483](https://github.com/Foundation-0/math0/blob/1b0c483d36901ba8de97d1b3a0913701347383f0/studies/erdos23-odd-girth-7-sharp/verify_erdos23.py).

Its SHA-256 digest is exactly

```text
0d0424f53ad7326e1adb3969262c1f77a599c69a2c670944fdde1793841a708b
```

This agrees with `paper.tex:628`. Consequently, the discrepancy cannot be explained by accidentally inspecting a different version of that file.

The actual verifier contains the following relevant functions and definitions.

| Component | Actual cited verifier |
|---|---|
| `theorem_a()` | Present |
| `theorem_b()` | Present |
| `audit()` | Present |
| `checkcuts(k, C)` | Present |
| `round_one()` | Present |
| `tradeoff()` | Absent |
| Four-colour odd-girth-9 certificate | Absent |
| Improved pentagon threshold \(1/5050\) | Absent |
| Degree-stability rational solves | Absent |

In particular, verifier line 57 defines

```python
THRESH25 = Q(1, 6000)
```

The manuscript's improved result requires \(1/5050\).

The changed-file list of the cited pull request contains two Lean files, a README, a report and this Python verifier. The supplied five-file snapshot contains a certificate **summary**, without the full cut rules, matrices, rational witnesses or executable verifier for the new results.

The claim at `paper.tex:466` that the signed inequality is checked by the public verifier's `tradeoff` function is demonstrably incorrect.

The following remain independently unverified from the supplied evidence.

- Theorem 2's complete rational certificate.
- The new \(k=3\) rational certificate, distinct from its Lean counterpart.
- Theorem 3's exact linear solves and bounding intervals.
- Theorem 4's improved threshold.
- Theorem 4's signed trade-off certificate.
- Equality between the computed zero-score sets and cycle-support sets.

**Required correction:** Publish or identify the actual verifier and complete payloads, pin their locations and digests, and correct the artifact table and references in both manuscripts.

A digest of an unavailable payload does not establish its mathematical contents.

### P1.1. The polynomial edit-distance rate is already implied

**Locations:** `paper.tex:139,417-432,600`; `paper.md:101,390-406`.

The introduction says an explicit linear or polynomial rate remains open.

The proof of Corollary 2 already yields the following quantitative consequence of Theorem 3:

\[
\boxed{\mathrm{ed}(G)=O_n(\varepsilon^{1/3}N^2).}
\]

This requires neither compactness nor a graph-limit argument.

Set

\[
t=\varepsilon^{1/3},\qquad
b=C_nt,\qquad
a=(1+C_n)t.
\]

For positive \(\varepsilon\), the proof gives

\[
|B|\le bN,\qquad
\delta(H)\ge(2/n-a)N.
\]

For sufficiently small \(t\), the shortest odd cycle of \(H\) has length \(n\). Consequently,

\[
\begin{aligned}
\sum_{x\in H}(2-|N_H(x)\cap C|)
&=2|H|-\sum_{c\in C}d_H(c)\\
&\le naN.
\end{aligned}
\]

Thus at most \(naN\) additional vertices need to be discarded.

Writing \(T\) for the total discarded set gives

\[
|T|\le (b+na)N=O_n(tN).
\]

Every retained vertex has degree within the retained graph at least

\[
2N/n-O_n(tN).
\]

The consecutive-class inequalities then imply

\[
a_{i-1}+a_{i+1}=2N/n+O_n(tN),
\]

and hence

\[
a_i=N/n+O_n(tN).
\]

Completing the joins, restoring discarded vertices and balancing the classes costs \(O_n(tN^2)\) edits.

Integer rounding causes no hidden obstruction. If a real-valued class-size discrepancy is sufficiently small, the integer class sizes already differ by at most one. Otherwise the bounded rounding cost can be absorbed into the discrepancy estimate.

The introduction's unqualified assertion about polynomial rates is therefore incorrect.

The later qualification at `paper.tex:432`, referring to a polynomial rate **with a sharp exponent**, is more defensible.

**Required correction:** State the polynomial consequence explicitly, or restrict the open question throughout to a linear rate and the optimal exponent.

### P1.2. The order-6 witness is incorrectly identified

**Locations:** `paper.tex:486-492`; `paper.md:471-479`.

The manuscript identifies the 38 weights with the integer table `C` supplied to `checkcuts`.

The cited verifier actually defines the 38 weighted graph masks in `samples`, at verifier line 71. Its `audit()` function enumerates permutations and constructs conditional tables, including `trees`. It subsequently calls `checkcuts(k, C)` on those derived tables.

Thus the 38-element witness and the input `C` are distinct mathematical objects.

The distinction matters for reproduction of the obstruction, because the permutation averaging and conditional counting are part of the verification.

**Required replacement wording:**

> The witness consists of the 38 positive graph weights in `samples`. The verifier's `audit()` function enumerates vertex permutations, checks the required positivity conditions and constructs the conditional integer tables passed to `checkcuts(k, C)`.

The narrow scope of the obstruction itself is appropriately stated.

### P2.1. Table 1 should separate written and computational evidence

**Locations:** `paper.tex:119-126`; `paper.md:84-91`.

The table correctly distinguishes Lean certification from the intended exact rational certification. However, its combined row for Theorem 3 and both corollaries obscures their different proof obligations.

The summary JSON explicitly describes equality classification as a written proof whose finite steps are checked. It supplies no corresponding complete computational proof of Corollary 2.

A clearer table would use separate rows.

| Result | Appropriate evidence category |
|---|---|
| Theorem 1 and \(C_7\) sharpness | Lean 4 kernel-checked |
| Theorem 2 | Exact rational certificate, pending accessible verifier |
| Theorem 3 | Exact rational linear solves and written deduction |
| Corollary 1 | Written structural proof |
| Corollary 2 | Written structural proof |
| Theorem 4 at \(1/60000\) | Lean 4 kernel-checked |
| Improved threshold and trade-off | Exact rational certificates, pending accessible verifier |
| Order-6 obstruction | Exact rational computation, restricted family |
| Remaining conjectures | Open |

The screening row's phrase “Exact minimum cuts” is also potentially misleading. The computation minimises monochromatic edges, equivalently computing a maximum cut. Ordinary minimum cut is a different problem.

### P2.2. Corollary 2 needs two local clarifications

**Locations:** `paper.tex:417-427`; `paper.md:390-400`.

First, when \(\varepsilon=0\), the chosen threshold \(\delta=\varepsilon^{1/3}\) equals zero. The displayed Chebyshev argument cannot literally divide by \(\delta^2\).

Corollary 1 resolves this immediately.

Second, after saying that all but \(o(N)\) vertices have exactly two neighbours on the cycle, the next sentence says “Discard them”. Its intended antecedent is the exceptional vertices, but the nearest grammatical antecedent suggests the opposite.

Suggested replacement:

> If \(\varepsilon=0\), Corollary 1 gives the conclusion. Assume henceforth that \(\varepsilon>0\). Discard the exceptional vertices having fewer than two neighbours on \(C\).

Neither issue undermines the qualitative stability result.

### P2.3. Markdown cross-reference rendering

**Locations:** `paper.md:444-451,459,471,586`.

The Markdown twin contains a literal `[eq:tr]` reference and Pandoc-style table identifiers such as `{#tab:hash}`.

These are not reliably resolved in ordinary GitHub Markdown. Several generated section links also rely on anchor identifiers that the rendered headings may not supply.

The mathematical content agrees with the LaTeX source. The Markdown publication requires a rendering pass or explicit anchors.

## 2. Theorems 1 and 2

**Assessment: Mathematical deductions pass, conditional on certificate validity.**

### Empty graph and normalisation

`paper.tex:157-179,203,316`.

The manuscript correctly separates \(N=0\) from normalised arguments.

For the empty graph,

\[
D_2(G)=0.
\]

All sampling probabilities, relative degrees and divisions by \(N^2\) require \(N\ge1\), as explicitly stipulated in the preliminaries.

Theorem 4's normalised second conclusion could repeat this condition locally for clarity. The global convention is adequate.

### Blow-up reduction

The identity

\[
D_2(G[n])=n^2D_2(G)
\]

is correct.

The lifted cut provides one direction. Independent uniform selection of one twin from every class gives the reverse direction by expectation. Projection of odd cycles to odd closed walks preserves the odd-girth lower bound.

### Sharpness

`paper.tex:183-197`.

The construction with alternating labels \(a,b\) and final label \(a+b\) is valid for every positive integer \(m\).

Every consecutive edge determines \((a,b)\) uniquely, including the last two joins. The construction requires subtraction in \(\mathbb Z_m\) and no multiplicative inverses.

Therefore it gives \(m^2\) edge-disjoint odd cycles. Removing one complete consecutive join gives the matching upper bound.

### Walk colours and forbidden triples

`paper.tex:207-238`.

The positive-length-walk convention is essential and correctly implemented in the exposition.

- A non-isolated vertex has self-colour 2.
- An isolated vertex has self-colour 0.
- Edges have colour 1.
- Concatenation remains valid for repeated samples.

All seven listed forbidden triples have the stated justification. The three applicable at \(k=3\) and seven applicable at \(k=4\) agree with the summary.

I independently enumerated all assignments of pair colours on five labelled positions and computed permutation orbits.

| Setting | Labelled patterns | Orbits | Result |
|---|---:|---:|---|
| Triangle-free lift | 19,091 | 279 | Match |
| \(k=3\) | 7,159 | 127 | Match |
| \(k=4\) | 59,417 | 777 | Match |

This enumeration independently confirms the pattern counts, including the labelled counts absent from the summary JSON.

### Cut normalisation

`paper.tex:242-260`.

For distinct adjacent vertices,

\[
\Pr(\text{monochromatic}\mid r_0,r_1,r_2)
=\frac{A_j(x,y)}4.
\]

Ordered sampling counts each undirected edge twice, giving exactly

\[
\mathbb E[\mathbf1_{xy\in E}A_j(x,y)\mid R]
=\frac8{N^2}\mathbb E[M_j\mid R]\ge8F.
\]

The factor 8 is correct.

The multiplier normalisation

\[
Z(G)=\sum_j\lambda_j\Pr(t_j)
\]

is also correct. The effective mixture coefficients are

\[
w_j(G)=\frac{\lambda_j\Pr(t_j)}{Z(G)}.
\]

Their sum is one whenever \(Z(G)>0\). Zero-probability types can be omitted.

The raw multiplier sums need not equal one. The manuscript correctly uses \(Z(G)\le L\).

### PSD contributions

`paper.tex:264-268`.

The factorisation \(H=RPR^{\mathsf T}\), with symmetric positive-definite \(P\), gives the claimed positive-semidefinite quadratic form.

Conditional independence of the free samples establishes nonnegative expectation for the three-root blocks and the single-root block.

The fact that some resulting \(H\) matrices are singular is compatible with positive definiteness of \(P\).

### The 120 orderings

`paper.tex:270-276`.

Exchangeability gives

\[
\mathbb E[\Phi_\Sigma]=120\mathbb E[\phi].
\]

The manuscript correctly distinguishes a symmetrised pointwise sign from the sign of an individual ordering. No extra orbit-size factor is necessary because the sum runs over every permutation, including stabiliser repetitions.

### Final contradiction

`paper.tex:310-316`.

Assuming the certificate inequalities,

\[
0\ge \mathbb E[\phi]\ge Q+8Z(G)(n^2F-1).
\]

If \(n^2F>1\), the graph contains an edge. Sampling a non-isolated vertex three times produces ordered type \((2,2,2)\) with positive probability.

Provided that the stated certificate indeed gives that type a positive multiplier, \(Z(G)>0\), yielding the contradiction.

The proof is finite and logically sound.

## 3. Theorem 3

**Assessment: Algebra passes. Exact witness verification is blocked by P0.1.**

`paper.tex:340-362`.

The relative gap is correctly defined by

\[
\varepsilon=1-n^2F.
\]

Consequently,

\[
0\le\varepsilon\le1,\qquad
Q\le8\varepsilon Z(G)\le8\varepsilon L.
\]

For the specified linear functional,

\[
u^{\mathsf T}d_v=2n\,d(v)/N-4.
\]

With \(Rw=u\) and \(K_0=w^{\mathsf T}P^{-1}w\), the matrix Cauchy-Schwarz inequality gives

\[
(u^{\mathsf T}d_v)^2\le K_0d_v^{\mathsf T}Hd_v.
\]

Dividing by \(4n^2\) and averaging yields precisely

\[
\frac1N\sum_v\left(\frac{d(v)}N-\frac2n\right)^2
\le\frac{2LK_0}{n^2}\varepsilon.
\]

The rounding is correct.

| \(n\) | Stated rational enclosure | Rounded constant |
|---|---|---:|
| 7 | \([649.674310,649.674311]\) | 650 |
| 9 | \([2941.048854,2941.048855]\) | 2942 |

The summary confirms the rounded constants. It does not contain the vectors or rational values required to reproduce those enclosures.

The target-centred mean square is correctly distinguished from variance:

\[
\mathbb E[(X-a)^2]
=\operatorname{Var}(X)+(\mathbb EX-a)^2.
\]

The conversion to unnormalised degree variance introduces exactly \(N^2\).

## 4. Corollary 1: Equality classification

**Assessment: PASS, conditional only on Theorem 3.**

`paper.tex:366-406`.

I checked each structural step.

1. Equality forces every relative degree to equal \(2/n\). Every vertex has positive sampling probability.
2. Positive \(D_2\) excludes bipartite graphs.
3. A shortest odd cycle is induced because a chord creates a shorter odd cycle.
4. Two neighbours of an outside vertex on that cycle must be separated by an even arc of length exactly two.
5. Three cycle neighbours are impossible because the two positions \(2\) and \(-2\) relative to a third are separated by four modulo the odd cycle length.
6. The incidence double count gives
   \[
   \ell(2N/n)\le2N,
   \]
   so \(\ell=n\). Equality in the count forces every vertex to have exactly two neighbours on the cycle.
7. The classes \(A_i\) are nonempty, partition the graph and are independent.
8. The length-three walk combined with an even cycle arc correctly restricts the allowed differences.

I checked the residue condition directly.

| \(n\) | Allowed residues before intersection | Surviving \(j-i\) |
|---|---|---|
| 7 | \(1,3,4,6\) | \(1,6\) |
| 9 | \(1,3,6,8\) | \(1,8\) |

Thus all edges join consecutive classes.

Finally,

\[
a_{i-1}+a_{i+1}\ge2N/n
\]

for every \(i\). The sum of these left sides equals \(2N\), forcing equality throughout and complete consecutive joins.

The recurrence

\[
a_i=a_{i+4}
\]

and \(\gcd(4,n)=1\) establish balance and divisibility.

There is no hidden connectedness assumption. The incidence equality itself rules out an additional component.

The converse follows from sharpness. The empty graph is correctly excluded.

## 5. Corollary 2: Qualitative edit-distance stability

**Assessment: PASS after the minor clarification in P2.2. No compactness gap.**

`paper.tex:410-428`.

The proof can be interpreted uniformly over all finite \(N\), with \(\varepsilon\to0\) and fixed \(n\).

The explicit estimates in P1.1 establish this directly.

In particular:

- The exceptional-set estimate is uniform in \(N\).
- Removing \(B\) costs at most \(|B|N\) edges.
- The remaining graph must be non-bipartite for sufficiently small positive \(\varepsilon\).
- The cycle-length inequality excludes every \(\ell\ge n+2\) once
  \[
  (n+2)(2/n-a)>2.
  \]
- The incidence deficit bounds the additional exceptional set uniformly.
- Every cycle vertex survives, ensuring that every retained class is nonempty.
- Removing the second exceptional set loses only \(O_n(\varepsilon^{1/3}N)\) neighbours per retained vertex.
- The recurrence for class sizes is iterated a bounded number of times because \(n\in\{7,9\}\).
- Restoring and rebalancing vertices costs at most the number of moved or restored vertices times \(N\).

No subsequence extraction, compactness theorem, finiteness of graph families, lower bound on \(N\), or graphon argument is needed.

The only zero-gap issue is the Chebyshev threshold already identified.

## 6. Theorem 4 and Section 7

### Pentagon normalisation

**Assessment: PASS.**

`paper.tex:440-454`.

In a triangle-free simple graph every closed walk of length five visits five distinct vertices. Otherwise a repeated vertex splits off an odd closed walk of length one or three.

Each ordinary pentagon has ten ordered representations. Therefore

\[
W_5=\frac{\operatorname{hom}(C_5,G)}{N^5}
=\frac{10\#C_5}{N^5}.
\]

The manuscript uses \(\#C_5\) for ordinary unoriented cycle copies and \(W_5\) for ordered homomorphism density. The distinction is correct.

I inspected the [cited Lean source](https://github.com/Foundation-0/math0/blob/1b0c483d36901ba8de97d1b3a0913701347383f0/studies/erdos23-odd-girth-7-sharp/Erdos23EndToEnd.lean). It contains both the ordered hypothesis with coefficient 6000 and the ordinary-cycle hypothesis with coefficient 60000.

The conversions are correct:

\[
\frac1{60000}\longleftrightarrow\frac1{6000},
\qquad
\frac1{50500}\longleftrightarrow\frac1{5050}.
\]

The improvement factor is

\[
\frac{60000}{50500}=\frac{120}{101}.
\]

The balanced pentagon blow-up has \(N^5/3125\) ordinary pentagons. The relative certified threshold is

\[
\frac{3125}{50500}=\frac{25}{404}\approx6.188\%.
\]

The argument yielding strict inequality for \(N\ge1\) is correct provided the claimed strictly negative scores and nonnegative additional multiplier are verified.

### Signed trade-off inequality

**Assessment: PASS algebraically. Computational verification blocked by P0.1.**

`paper.tex:458-478`.

There are ten unordered triples of five sampled positions. Each has three mutually exclusive placements of the distinguished edge.

Hence

\[
\boxed{\mathbb E[n_{122}]=10\cdot3S=30S.}
\]

The certified statement as written has the correct sign:

\[
\boxed{
\Phi_\Sigma(g)-
960\cdot49\cdot\alpha\ell_0
\frac{n_{122}(g)}{30}\le0.
}
\]

Taking expectations gives

\[
\mathbb E[\Phi_\Sigma]\le960\cdot49\alpha\ell_0 S.
\]

The cut and square contributions supply

\[
\mathbb E[\Phi_\Sigma]
\ge120Q+960Z(G)(49F-1).
\]

Here \(960=120\cdot8\), exactly as required.

For an unordered root type \(t\), exchangeability makes each ordered variant have probability \(\Pr([t])/a_t\). Consequently,

\[
Z(G)=\sum_t\frac{L_t}{a_t}\Pr([t])
\ge\ell_0.
\]

There are eight admissible unordered root types, obtained from the ten multisets of three colours after removing \(011\) and \(111\).

The case split on \(49F-1\) is necessary and correctly present. For \(49F>1\), replacing \(Z(G)\) by its lower bound preserves the inequality in the required direction.

This gives

\[
F\le\frac1{49}+\alpha S.
\]

With \(\alpha=2/5\),

\[
S\le
\frac{1/25-1/49}{2/5}
=\frac{12}{245}.
\]

The balanced pentagon blow-up has \(S=2/25\). Its necessary slope is

\[
\frac{1/25-1/49}{2/25}=\frac{12}{49}.
\]

The certified-to-necessary slope ratio is

\[
\frac{2/5}{12/49}=\frac{49}{30}.
\]

All displayed signs, constants and normalisations in this deduction are correct.

The summary JSON does not include the eight multiplier ratios, \(\ell_0=3,400,719\), the 96 cut rows, or the signed score inequalities.

## 7. Order-6 obstruction

**Assessment: Scope passes. Witness description requires P1.2.**

`paper.tex:484-494`.

I independently recomputed

\[
2000(3728561333)-93(80150983996)
=3,081,154,372>0.
\]

Thus

\[
\frac{3728561333}{80150983996}
>\frac{93}{2000}
>\frac1{25}.
\]

The actual verifier contains the exact rational equality check for the stated ratio and a lower-bound check for the other relevant root cases.

Its `samples` list contains 38 entries. The verifier constructs the conditional tables and checks positive definiteness of the relevant moment matrices by rational elimination.

The manuscript appropriately confines its negative result to the implemented row family. It makes no universal impossibility claim about order-six flag algebras or every alternative encoding.

The obstruction fraction is absent from `ERDOS23_NEIGHBORS_CERT.json`. Its provenance is instead the cited original verifier.

## 8. Numerical reconciliation

| Quantity | Manuscript | Summary JSON | Audit |
|---|---:|---:|---|
| \(k=3\) bound | \(1/49\) | \(1/49\) | Match |
| \(k=4\) bound | \(1/81\) | \(1/81\) | Match |
| \(C_7\) | 650 | 650 | Match |
| \(C_9\) | 2942 | 2942 | Match |
| Old pentagon threshold | \(1/60000\) | \(1/60000\) | Match |
| Improved threshold | \(1/50500\) | \(1/50500\) | Match |
| Certified slope | \(2/5\) | \(2/5\) | Match |
| \(S\) threshold | \(12/245\) | \(12/245\) | Match |
| Necessary slope | \(12/49\) | \(12/49\) | Match |
| \(k=3\) labelled patterns | 7,159 | Absent | Independently confirmed |
| \(k=4\) labelled patterns | 59,417 | Absent | Independently confirmed |
| \(k=3\) orbits | 127 | 127 | Match |
| \(k=4\) orbits | 777 | 777 | Match |
| Tight orbits | 32, 73 | 32, 73 | Match |
| Cut rows | 28, 79 | 28, 79 | Match |
| PSD blocks | 8, 14 | 8, 14 ranks | Match |
| Positive orderings among tight orbits | 31, 72 | 31, 72 | Match |
| \(k=3\) multiplier sum | 5,597,318,920 | 5,597,318,920 | Match |
| \(k=4\) multiplier sum | 51,413,414,640 | 51,413,414,640 | Match |
| \(k=3\) maximum individual score | 416,377,175,897 | 416,377,175,897 | Match |
| \(k=4\) maximum individual score | 2,110,568,113,784 | 2,110,568,113,784 | Match |
| \(k=3\) maximum nonzero symmetrised score | \(-4,270,657,376\) | Same | Match |
| \(k=4\) maximum nonzero symmetrised score | \(-10,123,179,192\) | Same | Match |
| Pentagon maximum symmetrised score | \(-2,736,240\) | Same | Match |
| Obstruction fraction | \(3728561333/80150983996\) | Absent | Present in cited verifier |

The block-rank sequences agree entry by entry.

All four certificate SHA-256 strings in the artifact table agree with the summary JSON.

The three colour-obstruction rows agree. The spectral values and all 19 screening rows agree numerically with the summary. The screening ratios are arithmetically consistent with \(D_2g^2/N^2\).

The following numerical claims are absent from the summary and therefore cannot be certified by comparison with that file alone.

- The exact degree-constant enclosures.
- The pentagon certificate's 14 cuts and nine ranks.
- The trade-off certificate's 96 cuts and nine matrices.
- The minimum multiplier ratio \(3,400,719\).
- The 38-weight obstruction and its rational optimum.
- Several auxiliary solver and tampering-test details.

No contradictory value was found among the directly comparable fields.

## 9. Citation and scope audit

### Bibliography coverage

All 11 BibTeX keys are cited. There are no unused entries or undefined citation keys.

| Key | Assessment |
|---|---|
| `FS13` | Survey and Conjecture 14.12 confirmed |
| `EFPS88` | Original article and \(N^2/18\) attribution supported |
| `EGS92` | Dense-range and canonical deletion descriptions supported |
| `BCL21` | Title, authors, year and \(N^2/23.5\) supported |
| `BCL22` | Title, authors and year confirmed |
| `FHM21` | Title, authors and distinct parameter confirmed |
| `AES74` | Classical degree-threshold attribution supported |
| `Erd86` | Bibliographic details and survey attribution confirmed |
| `Bloom23` | Registry access blocked during independent inspection |
| `Feru26` | Version 2 withdrawal confirmed |
| `Math0PR` | Repository and cited files confirmed, verifier coverage incorrect |

The [Füredi and Simonovits survey](https://arxiv.org/pdf/1306.5167) explicitly contains Conjecture 14.12, in the divisible formulation used in the manuscript, and attributes it to reference 75, Erdős's 1986 article.

The [1988 original article](https://www.renyi.hu/~p_erdos/1988-12.pdf) and [Balogh, Clemen and Lidický's improvement](https://arxiv.org/abs/2103.14179) support the historical bounds.

The [2022 problem collection](https://arxiv.org/abs/2203.15764) and [Fox, Himwich and Mani paper](https://arxiv.org/abs/2102.10220) are correctly identified.

### EGS 1992

The [original Erdős, Győri and Simonovits paper](https://korandi.org/docs/misc/erdos_gyori_simonovits.pdf) supports the dense-range discussion and the canonical edge-deletion interpretation of Theorem 7.

The manuscript does not attribute the new odd-girth-7 or odd-girth-9 bounds to EGS.

Its categorical sentence that EGS contains “no result on odd girth above 5” could be narrowed to a statement that EGS does not establish the sharp conjectured bounds at odd girth 7 or 9. That would communicate the relevant distinction more precisely.

### Ferudun 2606.28041 v2

The [version 2 arXiv record](https://arxiv.org/abs/2606.28041v2) confirms withdrawal of the claimed finite-range proof following an invalid certificate.

The manuscript correctly avoids relying upon that result. It could state explicitly that the preprint itself was withdrawn.

### Open problems

| Claim | Manuscript status | Assessment |
|---|---|---|
| Erdős Problem 23, \(k=2\) | Open | Clearly stated |
| \(k\ge5\) | Open | Clearly stated |
| Linear edit-distance stability | Open | Clearly stated |
| Any polynomial edit-distance rate | Open in introduction | Incorrect, see P1.1 |
| Optimal stability exponent | Open | Appropriately distinguished later |
| Optimal trade-off slope | Open | Clearly stated |

The registry website rejected direct access during this audit. I therefore cannot independently certify the registry-specific assertion that it lists no proof claims, or its exact status on the stated access date.

The preliminary priority language is appropriately cautious.

## 10. Publication hygiene and parity

### Source hygiene

I scanned the four requested publication files.

| Check | `paper.tex` | `paper.md` | `references.bib` | `METADATA.json` |
|---|---:|---:|---:|---:|
| U+2014 | 0 | 0 | 0 | 0 |
| U+2013 | 0 | 0 | 0 | 0 |
| `/home/` paths | 0 | 0 | 0 | 0 |
| Internal workflow or ticket identifiers found | 0 | 0 | 0 | 0 |
| Premature referee wording found | 0 | 0 | 0 | 0 |

The public repository pull request number and commit digest are legitimate bibliographic provenance identifiers.

### Metadata integrity

I recomputed all three locally available manuscript-source hashes.

| File | SHA-256 against metadata |
|---|---|
| `paper.tex` | Exact match |
| `paper.md` | Exact match |
| `references.bib` | Exact match |
| `paper.pdf` | Unavailable for inspection |

The title and author agree across the metadata and manuscripts.

The stated 13-page PDF length and PDF digest cannot be independently checked because the PDF is absent from the snapshot.

### LaTeX and Markdown parity

| Component | Assessment |
|---|---|
| Title | Match |
| Author | Match |
| Abstract | Match |
| Theorems 1 through 4 | Match |
| Corollaries 1 and 2 | Match |
| Signed inequality | Match |
| Verification-status table | Match |
| Forbidden-triple table | Match |
| Certificate table | Match |
| Colour-obstruction table | Match |
| Spectral table | Match |
| Screening table | Match |
| Artifact hashes | Match |
| Citation identities | Match |
| Rendered cross-references | Minor defect |

I compared the numerical content of all 63 table header and data rows across the two sources. The only numerical extraction difference was the resolved section number in the Markdown verification-status table, corresponding to a LaTeX reference.

The Markdown bibliography omits some BibTeX notes and pagination. The substantive mathematical statements remain aligned.

## 11. Final sign-off conditions

The manuscript can be reconsidered for sign-off once the following are addressed.

1. Supply the actual reproducible verifier and payloads for the new certificates, including the degree witnesses and signed trade-off computation.
2. Correct the claim that polynomial edit-distance stability remains open.
3. Correct the description of the 38-weight order-6 witness and its derived conditional tables.
4. Separate computational and written-proof verification statuses.
5. Resolve the zero-gap and discarded-set wording in Corollary 2.
6. Repair the Markdown cross-references and regenerate the affected metadata hashes.

**Final assessment:** The structural mathematics is sound, the signed trade-off derivation has the correct normalisation and sign, and Corollary 2 has no hidden compactness gap. The supplied evidence nevertheless falls short of final sign-off because the pinned public verifier does not contain the principal new certificate computations attributed to it.
