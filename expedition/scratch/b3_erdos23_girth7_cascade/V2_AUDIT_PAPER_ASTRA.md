VERDICT: FAIL  
P0_COUNT: 0  
P1_COUNT: 3  
P2_COUNT: 3  
1. P1. Edit-distance stability follows qualitatively from the stated results. `paper.tex:126,139,408,558`
2. P1. The trade-off proof omits the decisive signed certificate inequality. `paper.tex:434-438`
3. P1. The order-6 obstruction lacks an auditable witness or derivation. `paper.tex:124,446-452`, `probe_erdos23_neighbors.py:4-6`
4. P2. Premature referee language and internal workflow residue. `paper.tex:53,120-125,330,592`, `METADATA.json:5`, `probe_erdos23_neighbors.py:26-28`, `ERDOS23_NEIGHBORS_CERT.json:249-264`
5. P2. Markdown omits title and abstract, and later prose conflates patterns with orbits. `paper.md:1`, `paper.tex:36-54,565`
6. P2. Unused bibliography entry and imprecise citation metadata. `references.bib:72-79,89-101`, `paper.tex:147-151`

## 1. Overall assessment

**The principal mathematical results survive this restricted audit.** I found no counterexample to Theorems 1 to 4, no defect in the revised equality classification, and no discrepancy between the principal certificate constants and the JSON receipt.

I recommend withholding publication until the three P1 findings are resolved. In particular, the manuscript appears to establish a stronger qualitative stability result than it acknowledges.

This was a read-only audit within the requested file and line restrictions. I independently enumerated the relevant pattern spaces and cycle supports. I did not execute the complete verifier, inspect the embedded certificate payloads, rebuild Lean, inspect the PDF, or consult external publications. Consequently, the following distinguishes independent mathematical checks from agreement with reported computational results.

## 2. P1 findings

### P1.1. Qualitative edit-distance stability is already a consequence

**References:** `paper.tex:83-88,126,139,375-399,408,558`

The manuscript repeatedly declares edit-distance stability open. Theorem 3 and the argument of Lemma 2 appear sufficient to prove the natural qualitative version.

Here is a direct derivation.

Fix \(n\in\{7,9\}\), and consider a sequence with \(\varepsilon\to0\). Put \(\delta=\varepsilon^{1/3}\). By Theorem 3, the exceptional set

\[
B=\{v:|d(v)/N-2/n|>\delta\}
\]

satisfies

\[
|B|\le C_n\varepsilon^{1/3}N=o(N).
\]

Let \(H=G-B\). Then

\[
\delta(H)\ge 2N/n-o(N).
\]

Moreover, \(H\) is non-bipartite for sufficiently small \(\varepsilon\). Otherwise deleting all edges incident to \(B\) would give

\[
D_2(G)\le |B|N=o(N^2),
\]

contradicting near equality.

Choose a shortest odd cycle \(C\) in \(H\), of length \(\ell\). Steps 1 and 2 of Lemma 2 remain valid. Consequently,

\[
\ell(2N/n-o(N))\le 2|H|\le 2N.
\]

Since \(\ell\ge n\) is odd, eventually \(\ell=n\).

The total deficit in cycle incidences is now

\[
\sum_{x\in H}(2-|N_H(x)\cap C|)
=2|H|-\sum_{c\in C}d_H(c)=o(N).
\]

Thus all but \(o(N)\) vertices have exactly two neighbours on \(C\). Discard the exceptional vertices and form the classes \(A_i\) of Lemma 2.

Steps 4 and 5 apply unchanged. Edges occur only between consecutive classes. Writing \(a_i=|A_i|\), the minimum-degree estimate gives

\[
a_{i-1}+a_{i+1}\ge 2N/n-o(N).
\]

Their sum is at most \(2N\), so every one of these inequalities is an equality up to \(o(N)\). Hence

\[
a_i=a_{i+4}+o(N).
\]

Since \(\gcd(4,n)=1\), every class has size \(N/n+o(N)\). Each retained vertex misses only \(o(N)\) possible neighbours in the consecutive classes. Completing the joins, reassigning exceptional vertices, and balancing the classes costs \(o(N^2)\) edits.

This proves qualitative edit-distance stability, allowing class sizes differing by one when necessary.

**Required correction:** Replace the qualitative open claim with a stability corollary and proof, or precisely identify a stronger quantitative statement that remains open.

The proposed falsifier at `paper.tex:558` is independently incorrect. A family with bounded \(\varepsilon\) does not disprove asymptotic stability. One requires \(\varepsilon\to0\) while normalized edit distance stays bounded away from zero.

### P1.2. Trade-off proof requires an explicit signed inequality

**References:** `paper.tex:434-438`, `ERDOS23_NEIGHBORS_CERT.json:134-149`

The arithmetic and probabilistic ingredients are correct. However, the manuscript gives a correction term without specifying its sign in the score or stating the actual verified inequality.

In the normalization suggested by the displayed coefficient, the missing implication should have the form

\[
0\ge \mathbb E[\Phi_\Sigma]
\ge 120Q+
960Z(G)(49F-1)
-960\cdot49\alpha\ell_0S,
\]

with \(\alpha=2/5\), subject to confirmation against the actual certificate normalization.

For \(49F\ge1\), using \(Z(G)\ge\ell_0>0\) then gives

\[
49F-1\le49\alpha S,
\]

as required.

The text currently moves directly from the correction coefficient and the root-type lower bound to the conclusion. The JSON confirms the resulting slope but supplies neither this inequality nor the root-type totals.

**Required correction:** State the exact score, signed correction, verified symmetrized inequality, and expectation calculation. Include the eight root-type multiplier totals or a precise reference to their verification.

This is a proof-exposition gap. I found no arithmetic contradiction in the claimed result.

### P1.3. The order-6 obstruction is insufficiently documented

**References:** `paper.tex:124,446-452`, `probe_erdos23_neighbors.py:4-6`

The final rational comparison is correct:

\[
2000(3728561333)-93(80150983996)
=3,081,154,372>0.
\]

Also, \(93/2000>1/25\).

However, the inspected JSON contains no order-6 pseudo-distribution, and the verifier's introductory inventory identifies only K3, K4, B25 and TR as embedded certificates.

The manuscript does not identify the 38 positive weights, define the implemented row family sufficiently for reconstruction, or derive the claimed rational obstruction from its feasibility conditions.

Table 1 honestly acknowledges that only the rational comparison was independently re-derived. That disclosure does not establish the underlying obstruction.

**Required correction:** Publish the witness and exact feasibility verification, provide a stable reference to them, or downgrade the obstruction to a reported computational observation outside the proved results.

## 3. Certificate and arithmetic audit

### Principal certificates

| Quantity | \(k=3\) | \(k=4\) | Result |
|---|---:|---:|---|
| Bound | \(1/49\) | \(1/81\) | Match |
| Labelled patterns | 7,159 | 59,417 | Independently reproduced |
| Orbits | 127 | 777 | Independently reproduced |
| Cycle-support orbits | 32 | 73 | Independently reproduced |
| Reported tight orbits | 32 | 73 | JSON match |
| Cut rows | 28 | 79 | JSON match |
| Blocks | 8 | 14 | JSON match |
| Raw multiplier sum | 5,597,318,920 | 51,413,414,640 | JSON match |
| Stability constant | 650 | 2942 | JSON match |
| Maximum individual score | 416,377,175,897 | 2,110,568,113,784 | JSON match |
| Largest nonzero symmetrized score | -4,270,657,376 | -10,123,179,192 | JSON match |
| Tight orbits with positive ordering | 31/32 | 72/73 | JSON match |

References: `paper.tex:234-236,252,266-274,288-304`, `ERDOS23_NEIGHBORS_CERT.json:16-133`.

All block ranks agree entry by entry.

- K3: \(20,12,17,11,14,7,11,12\).
- K4: \(39,21,30,36,20,23,26,34,11,17,18,27,28,25\).

I independently enumerated the admissible labelled colourings and their permutation orbits using the forbidden triples. The triangle-free system also produces exactly **19,091 labelled patterns and 279 orbits**. Extending the rules to \(k=5\) produces **326,391 labelled patterns and 3,632 orbits**.

The independent cycle enumeration establishes the support cardinalities. Equality of the support sets with the zero-score sets still depends on the reported certificate computation.

### Five-cycle theorem and trade-off

| Claim | Audit |
|---|---|
| \(W_5=10\#C_5/N^5\) | Correct |
| \(1/60000\) becomes \(1/6000\) | Correct |
| \(1/50500\) becomes \(1/5050\) | Correct |
| Threshold improvement \(120/101\) | Correct |
| Fraction of balanced pentagon density \(25/404\) | Correct |
| Maximum B25 symmetrized score \(-2736240\) | JSON match |
| \(F\le1/49+(2/5)S\) | JSON match, proof gap P1.2 |
| \(S\le12/245\) suffices | Correct |
| Balanced pentagon \(S=2/25\) | Correct |
| Slope floor \(12/49\) | Correct |
| Certified slope divided by floor \(49/30\) | Correct |

References: `paper.tex:98-105,412-440`, `ERDOS23_NEIGHBORS_CERT.json:2-15,134-149`.

The B25 strict inequality for positive \(N\) follows from the stated strictly negative symmetrized maximum, assuming the certificate's additional multiplier is nonnegative.

The reported B25 block ranks, its 14 cuts, the TR certificate's 96 cuts, and \(\ell_0=3,400,719\) are absent from the JSON receipt. Their values cannot be independently authenticated under the imposed inspection boundary.

### Other numerical claims

- The three spectral values round down correctly to \(0.019098\), \(0.007073\), and \(0.003350\).
- All 19 screening rows agree numerically with the JSON. The displayed density and ratio fractions are arithmetically consistent.
- The circulant \(C_{13}(1,5)\) has the largest reported non-cycle ratio, \(150/169\).
- The colour-obstruction triples agree with the JSON.
- All four certificate digest strings in Table 7 agree with their JSON counterparts.

References: `paper.tex:464-504,518-536,581-585`, `ERDOS23_NEIGHBORS_CERT.json:150-214,266-580`.

These comparisons do not independently establish the underlying maximum cuts or recompute the payload digests.

## 4. Equality classification

**PASS.** `paper.tex:362-404`, `ERDOS23_NEIGHBORS_CERT.json:215-241`.

I checked each logical step.

| Step | Assessment |
|---|---|
| Empty graph | Correctly excluded from normalized equality |
| Equality implies regularity | Follows from zero mean square on a finite uniform sample |
| Equality implies non-bipartiteness | \(N^2/n^2>0\) for \(N\ge1\) |
| Regular bipartite counterexample | Valid connected, simple, 4-regular example on \(2n\) vertices |
| Shortest odd cycle induced | Chord argument correct |
| At most two cycle neighbours | Odd-arc argument and residue exclusion correct |
| Incidence double count | Forces \(\ell=n\) and exactly two neighbours for every vertex |
| Disconnected graphs | Excluded automatically by incidence equality |
| Cycle-neighbour classes | Partition correctly defined, each class independent |
| Consecutive-class restriction | Residue argument correct for both 7 and 9 |
| Complete joins | Forced by equality in the class-size inequalities |
| Equal class sizes | Period four and coprimality suffice |
| Divisibility | \(n\mid N\) follows from equal integral class sizes |
| Converse | Supplied by Proposition 1 |

The key residue test in Step 5 is sound. For either modulus, the only residues \(d\) satisfying

\[
d,\ d+2,\ d-2\in\{\pm1,\pm3\}
\]

are \(d=\pm1\).

The proof handles vertices lying on the original cycle because its argument uses closed walks, permitting repeated vertices.

The balanced blow-up sharpness construction at `paper.tex:181-195` also works for composite \(m\). Every consecutive label pair recovers the original parameters without modular division.

## 5. Normalization, symmetrization and stability

**PASS, conditional on the reported exact certificate computations.**

### Cut normalization

`paper.tex:240-258,308-314`

The factor eight is correct. Ordered sampling counts an edge twice, and its monochromatic probability is \(A_j/4\).

The effective weights are correctly given by

\[
w_j(G)=\frac{\lambda_j\Pr(t_j)}{Z(G)}.
\]

The distinction between the raw multiplier sum \(L\) and the graph-dependent \(Z(G)\) is maintained.

The repeated-root argument establishing \(Z(G)>0\) is valid whenever the graph has an edge and the reported positive multiplier for type \(222\) exists.

### Squares and symmetrization

`paper.tex:262-274`, `probe_erdos23_neighbors.py:112-126`

Conditional independence of the free samples gives the required nonnegative quadratic expectations. The inspected fraction-free elimination routine checks symmetry and strictly positive successive pivots.

Exchangeability gives

\[
\mathbb E[\Phi_\Sigma]=120\mathbb E[\phi].
\]

The manuscript explicitly recognizes that many individual orderings have positive score. I found no surviving reliance on pointwise negativity of the unsymmetrized score.

### Degree stability

`paper.tex:338-360`

The derivation is correct:

\[
Q\le8L\varepsilon,\qquad
u^\mathsf Td_v=2n(d(v)/N-2/n),
\]

and consequently

\[
\mathbb E_v[(d(v)/N-2/n)^2]
\le\frac{2LK_0}{n^2}\varepsilon.
\]

The stated intervals round upward correctly to 650 and 2942. Their exact rational derivation is outside the visible receipt.

The manuscript correctly distinguishes mean square deviation about a prescribed target from variance about the actual mean.

## 6. Citation precision and scope

### Scope

**PASS.** The manuscript explicitly leaves Erdős Problem 23 and all \(k\ge5\) open in the abstract, introduction, verification table and concluding questions.

References: `paper.tex:53,64-70,95-105,126,135-139,551-567`.

The conditional triangle-free result never becomes an unconditional claim. The finite-colour and order-6 barriers are appropriately limited to their implemented methods.

### Bibliography

| Key | In-text location | Internal audit |
|---|---|---|
| FS13 | 66 | Conjecture number and attribution consistent |
| EFPS88 | 143 | Cited for \(1/18\) |
| EGS92 | 145,147 | Dense-range scope explicitly distinguished |
| BCL21 | 143 | Cited for \(1/23.5\) and density results |
| BCL22 | 143 | Appropriately described as problem collection |
| FHM21 | 149 | Different parameter explicitly identified |
| AES74 | 149 | Minimum-degree statement consistent with manuscript |
| Erd86 | 66 | Secondary attribution through FS13 |
| Erd92 | None | Unused entry |
| Bloom23 | 64,147 | Registry status and access date supplied |
| Feru26 | 151 | Version-2 withdrawal note internally consistent |
| Math0PR | 133 | PR and commit agree |

**P2.3.** Remove or cite `Erd92`. Replace the placeholder Ferudun title with the actual preprint title and give complete author metadata. Add a stable permalink to the Lean source.

The assertions about exact EGS wording, the Ferudun withdrawal, primary-source theorem statements and current registry status require examination of the external sources. Internal agreement alone cannot authenticate them.

## 7. Verification status and publication hygiene

### Table 1

The separation between Lean, rational computation, written mathematics and open questions is largely accurate.

The following distinctions should be retained:

- Theorem 1 and its sharpness are reported as kernel-checked.
- Theorem 2 is supported by an exact computational certificate.
- Theorem 3 uses exact linear algebra and written mathematics.
- Corollary 1 has a written structural proof.
- Only the older pentagon threshold is reported as kernel-checked.
- The stronger threshold and trade-off are computational claims.
- The order-6 comparison has substantially weaker independent verification.

The table should identify the exact Python verification explicitly and remove premature refereeing language. Edit-distance stability requires the substantive correction in P1.1.

### P2.1. Editorial and workflow residue

| Location | Finding |
|---|---|
| `paper.tex:53` | Independent referee claim in abstract |
| `paper.tex:120-125` | “Refereed”, “0 blocking defects”, pending engineering status |
| `paper.tex:147` | Search-process narration |
| `paper.tex:330-332` | Referee and tampering-test narrative |
| `paper.tex:592` | “The referee found...” and “Its corrections...” |
| `METADATA.json:5` | Internal `pre_pi_signoff_hold` status |
| `probe_erdos23_neighbors.py:26-28` | U-1 through U-5 internal lens identifiers |
| `ERDOS23_NEIGHBORS_CERT.json:249-264` | `law5` and internal classification vocabulary |

The PR number and source commit are legitimate reproducibility information. They should remain traceable.

I found **zero U+2013 characters, zero U+2014 characters, zero host-specific home-directory paths, and no apparent AI model or AI vendor names** in the inspected material.

### P2.2. Markdown and metadata parity

`METADATA.json:2-4` agrees with the LaTeX title, author and subject area.

`paper.md:1` starts directly with Introduction. The LaTeX title and abstract are absent from the Markdown version. The inspected seven tables otherwise preserve their numerical content.

At `paper.tex:565`, replace “777 patterns” and “3632 patterns” with “777 pattern orbits” and “3,632 pattern orbits”. This distinction matters because the labelled counts are substantially larger.

The reported 12-page count and metadata file digests were not authenticated under the read restrictions.

## 8. Final recommendation

**Return for targeted revision.**

The strongest part of V2 is the equality classification. The revised normalization and symmetrization arguments are also mathematically coherent.

The principal publication blockers are the overlooked qualitative stability consequence, the missing explicit trade-off inequality, and the unsupported order-6 witness.

None of these findings demonstrates that the sharp \(N^2/49\) or \(N^2/81\) bounds are false. The first finding potentially strengthens the manuscript's contribution considerably.

No files were modified.
