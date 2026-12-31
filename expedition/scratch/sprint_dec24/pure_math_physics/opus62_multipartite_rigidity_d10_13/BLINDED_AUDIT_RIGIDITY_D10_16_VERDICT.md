# Independent adversarial audit

**The central classification survives independent testing.** I found no counterexample to Theorems 1–3 within their stated mathematical domains, including the complete classification through \(d=16\). I did find errors in ancillary mathematical statements, weaknesses in the verifier, and a discrepancy in the recorded provenance.

My strongest independent result is that **all 1,110 listed rigid bases attain full primal rigidity-matrix rank**, using an implementation independent of both supplied computational oracles. This bypasses the need to trust the individual merge and contraction certificates.

All work was read-only. No files were created in the snapshot or left in `/tmp`.

## 1. Mathematical audit

### Theorem 1 — PASS

The rank formula is correct with the report's truncated definition of \(D\).

I checked the underlying Gale identity as well as the five steps. For a generic configuration, complete-graph stresses have the form \(KSK^\top\), with \(S\in\operatorname{Sym}_m\). Imposing zero stress on nonedges gives exactly the linear system whose dependencies define `Dep`. Rank-nullity then gives the stated rigidity rank.

The replacement of an affine Gale matrix by an arbitrary generic matrix is legitimate. A generic matrix admits a left-kernel vector with every coordinate nonzero. Scaling its rows accordingly produces a Gale matrix annihilated by the all-ones vector, preserving the relevant independence questions.

**Steps 1–3.** The normalization of the first part is valid on a nonempty open chart. Conditional on that chart, \(X,Y\) remain generic. The inequality \(m\ge q\) is exactly \(n_1\ge d+1\), so the transpose of \([X\ Y]\) is injective. Equality causes no problem.

**Step 4.** The report compresses a genuine justification into the words “generic points,” but the claim is sound.

Put \(g=n_j-p>0\). The kernel of a generic \(Y_j^\top\) is a generic \(g\)-plane. Changing its basis \(A_j\) preserves the rank of the quadratic evaluation map. To establish the required maximal rank, use evaluation points

\[
e_1,\ldots,e_g,\qquad e_i+e_j\quad(i<j).
\]

The first \(g\) evaluations determine diagonal coefficients, and the remaining evaluations determine the off-diagonal coefficients. Taking an appropriate initial segment or adding further points establishes rank \(\min(n_j,D(g))\).

This argument covers \(p=0\), \(g=1\), \(n_j=p\), and \(n_j<p\).

**Step 5.** Let \(W\) be the resulting space of block-diagonal forms, conditional on \(Y\). Whenever \(W\ne0\), some form in \(W\) is a nonzero polynomial. Evaluation at a fresh generic column of \(X\) therefore gives a nonzero functional on \(W\), cutting its dimension by exactly one. Induction proves the count, including when the residual dimension reaches zero.

I found no hidden block dependence.

**Small \(q\).** There is a useful strengthening omitted from the report. For \(q\le d\), the generic rank is exactly \(|E|\). At each vertex of the first part, the \(q\) incident edge directions are independent, forcing their stress coefficients to vanish. The remaining graph has at most \(d\) vertices and independent edges.

One notation fix is necessary. Write \(D(n_j-p)\) explicitly in the headline formula or define the binomial coefficient to vanish for upper arguments below 2. Generalized polynomial binomial coefficients with negative upper arguments give incorrect answers.

### Theorem 2 — PASS within its stated domain

The STAR proof works without Step 3 of Theorem 1. Restricting to solutions satisfying \(\Omega_B Y=0\) produces the claimed lower bound on dependency dimension.

The TRI argument is particularly robust. Let \(U_i=\operatorname{Sym}^2L_i\). In characteristic zero,

\[
U_i\cap U_j=\operatorname{Sym}^2(L_i\cap L_j).
\]

The map from the three pairwise intersections into \(U_a\oplus U_b\oplus U_c\), sending

\[
(X,Y,Z)\longmapsto(X+Y,-X+Z,-Y-Z),
\]

has kernel isomorphic to the triple intersection. Its image lies in the kernel of the summation map.

This establishes precisely the upper bound on span dimension needed for TRI. Any additional relations only strengthen necessity.

Generic subspaces give the expected triple-intersection dimension \(\max(0,n_a+n_b+n_c-2m)\). No exceptional case of Carlini–Catalisano–Geramita is needed for this argument.

I checked [Carlini–Catalisano–Geramita, Theorem 4.2](https://arxiv.org/pdf/0909.3802). Their theorem has several separate regimes. The report's direct linear-algebra argument avoids dependence on those case distinctions.

**Scope caveat.** The hypothesis \(n_i\le m\) matters. Unqualified universal STAR necessity is false before singleton reduction. For example, \(K_{3,1,1}\) in dimension 2 is rigid, with rank \(7/7\), but its raw STAR excess is 1. The stated theorem and the implemented cone reduction avoid this problem.

### Reduction lemmas — PASS

Deletion, coning and merging are valid in the relevant domains.

The contraction specialization also works. Fix \(e\ne0\), select generic vectors in the quotient by \(\langle e\rangle\), and lift them with generic independent \(e\)-coordinates.

Projection eliminates the terms involving removed vertices and forces all remaining same-part pair coefficients to vanish by the smaller rigidity hypothesis.

The residual relation is

\[
e\odot\left(\sum_v c_vk_v\right)=0.
\]

Multiplication by a fixed nonzero vector in the symmetric algebra is injective. The lifted \(k_v\) are generically independent whenever their number is at most \(m\), including equality.

The crucial distinction is that the vectors need to be independent in the original \(m\)-dimensional space. Their projections need not remain independent when there are exactly \(m\) of them.

Independence at this specialization supplies a nonvanishing minor and hence generic independence.

### Lemma E — PASS, with additional proof details recommended

The \(4d+4\) bound is safe and rather loose.

Write \(c=\sum_i\binom{n_i}{2}\). If deletion of a largest-part vertex fails Maxwell, then

\[
c-(n_1-1)>\binom m2.
\]

But \(c\le N(d-1)/2\) when all parts are at most \(d\). These inequalities are incompatible for \(N>4d+4\).

The violator loop's stopping argument also works. Every positive \(z_{ij}\) requires the sum of excluded parts to be at most \(d\). Consequently, every part larger than \(d\) must belong to every contributing pair. A violation therefore forces each such large part to be strictly smaller than the total pair mass \(M\). Increasing either largest part leaves that mass unchanged or decreases it.

I also derived a separate enumeration bound. If \(n_1\ge d+1\) and a Maxwell-passing tuple violates the criterion, Theorem 1 gives

\[
n_1<\sum_{j\in J}\bigl(D(n_j-p)-n_j\bigr),
\]

where \(J\) contains the positive contributors. Superadditivity of \(D\) then gives \(N<D(d+1)\). For parts at most \(d\), violations require \(N\le3d\), and sufficiently large tuples have an immediate deletion predecessor.

These independent bounds reproduced the supplied enumeration.

### Theorem 4 — REQUIRES CORRECTION

The equilibrium identity itself is valid at every placement. The determinant makes \(\Omega\) symmetric, removes same-part entries, and gives \(\Omega\widehat P=0\). The homogeneous coordinate ensures zero row sums.

**The stated dimension claim over \(\mathbb Q\) is false for arbitrary real placements.**

Choose \(w_i=(1,t_i)\) with rational \(t_i\), and choose first coordinates of the placement that are linearly independent over \(\mathbb Q\). The defining equations imply

\[
\sum_v\lambda_v p_{v,1}=0.
\]

For rational \(\lambda_v\), this forces \(\lambda=0\), even when \(N-2d-2>0\).

The correction is straightforward. Define \(\Lambda\) over the placement field, using \(\mathbb R\) for arbitrary real placements and \(\mathbb Q\) for rational placements.

Two additional statements at `REPORT.md:86` need qualification.

- Two directions produce elements of the split stress tensor space. An arbitrary wedge can be a difference of two pure tensors.
- Three directions can produce nonsplit stresses, but do not guarantee them. In \(K_{10,6,4}\) in dimension 8, the entire one-dimensional generic stress space is already accounted for by a split stress.

The two headline wedge-span claims independently check out.

## 2. Independent computational verification

### Supplied verifier

I ran the **full verifier through \(d=16\)**. The default Python multiprocessing startup required a temporary socket unavailable in the sandbox. The escalation request failed, so I invoked the unmodified verifier with the in-memory `fork` multiprocessing method.

```text
checks: 10131 failures: 0
RESULT: PASS
```

All 177 exact rational exception-rank jobs passed.

### Independent primal rigidity matrices

I constructed dense primal rigidity matrices directly from vertex coordinates and cross-part edges. I used separate modular Gaussian elimination, coordinate generation, and the independently trial-division-verified primes \(1,000,003\) and \(1,000,033\).

No producer or verifier rank code was reused.

| Dimension | Parts | Edges | Rank, prime 1 | Rank, prime 2 | Target |
|---:|---|---:|---:|---:|---:|
| 10 | 11,7,6 | 185 | 184 | 184 | 185 |
| 15 | 17,7,4,4,2 | 391 | 389 | 389 | 390 |
| 16 | 17,8,6,5 | 441 | 439 | 439 | 440 |
| 16 | 20,9,5,5 | 495 | 487 | 487 | 488 |
| 13 | 11,10,9 | 299 | 298 | 298 | 299 |
| 13 | 13,10,8 | 314 | 311 | 311 | 312 |
| 17 | 15,7,4,2,2,2,2 | 425 | 424 | 424 | 425 |

All four headline graphs have exactly deficit 1.

### Rigid bases

I went beyond the requested five samples and independently computed the primal modular rank of **every listed base through dimension 16**.

| Supplied certificate type | Independently tested | Rank failures |
|---|---:|---:|
| Merge | 99 | 0 |
| Contraction | 834 | 0 |
| Direct witness | 177 | 0 |
| **Total** | **1,110** | **0** |

Selected two-prime results follow.

| Dimension | Parts | Rank / target |
|---:|---|---:|
| 5 | 5,5,2 | 45/45 |
| 8 | 6,6,6 | 108/108 |
| 11 | 7,7,7,2 | 187/187 |
| 12 | 7,7,7,3 | 210/210 |
| 13 | 6,6,4,4,3 | 208/208 |
| 14 | 8,7,2,2,2,2,2 | 245/245 |
| 15 | 4,4,4,4,4,4 | 240/240 |
| 16 | 6,6,6,6,4 | 312/312 |

Of the 1,015 exceptions through dimension 16, 974 have a part of size at least \(d+1\). Theorem 1 reproduced every recorded deficit in those 974 cases. I independently computed modular primal ranks for all remaining 41 exceptions. Every deficit matched.

### Theorem 1 boundary cases

Both independent primes agreed throughout.

| \(d\) | Parts | Boundary | Rank / target |
|---:|---|---|---:|
| 3 | 4,1,1 | \(q<d\) | 9/12 |
| 3 | 4,3 | \(q=d\) | 12/15 |
| 3 | 4,2,1 | \(q=d\) | 14/15 |
| 3 | 4,1,1,1 | \(q=d\), singleton remainder | 15/15 |
| 3 | 4,4 | \(n_1=q=d+1\) | 16/18 |
| 3 | 4,4,1 | \(p=1\) | 21/21 |
| 4 | 5,5 | Equal parts | 25/30 |
| 4 | 5,4,1 | \(p=0\) | 29/30 |
| 5 | 6,6,6 | Multiple equal large parts | 75/75 |
| 5 | 6,6,1,1,1,1 | Small and singleton blocks | 65/65 |
| 3 | 4,4,4,4 | Negative binomial arguments | 42/42 |

### Independent enumeration

I wrote a separate partition traversal and evaluated STAR, every triple, Maxwell, and deletion predecessors directly. I compared the resulting tuple sets against both scripts.

| \(d\) | Exhaustively scanned Maxwell-passing window | Violators | Exceptions | Minimal bases | Set discrepancies |
|---:|---:|---:|---:|---:|---:|
| 10 | 2,009,875 | 715 | 11 | 38 | 0 |
| 11 | 10,615,530 | 1,268 | 22 | 58 | 0 |
| 12 | 56,627,218 | 2,183 | 45 | 84 | 0 |
| 13 | 304,790,690 | 3,628 | 87 | 119 | 0 |
| 14 | 1,653,652,276 | 5,835 | 157 | 172 | 0 |

For dimensions 15 and 16, I used the independent mathematical pruning bounds above.

| \(d\) | Violators | Exceptions | Minimal bases | Set discrepancies |
|---:|---:|---:|---:|---:|
| 15 | 9,170 | 256 | 244 | 0 |
| 16 | 14,166 | 432 | 331 | 0 |

I found no omitted minimal base or violator.

### Independent exact wedge calculations

I constructed integer placements, calculated kernel vectors using fraction-free determinants, and checked every equilibrium equation with integer arithmetic.

| Graph | \(\dim\Lambda\) per assignment | Wedge span | Total stress dimension |
|---|---:|---:|---:|
| \(K_{11,7,6}\), \(d=10\) | 2 | 1 | 1 |
| \(K_{17,8,6,5}\), \(d=16\) | 2 | 2 | 2 |

For the second graph I used two different direction assignments. A two-edge minor of the resulting stresses was nonzero, with residue \(523979\bmod 1000003\).

The distinction matters. Each fixed two-dimensional \(\Lambda\) supplies at most one independent wedge. The claimed two-dimensional span requires varying the directions, as the supplied verifier does.

## 3. Additional mathematical findings

### Incorrect Split-Q gap identity

`REPORT.md:92` needs correction or an explicit change of convention.

Consider the report's own exception \(K_{18,11,8,2}\) in dimension 16.

Here \(p=4\), \(s=16\), \(F=4\). With the report's definition of \(D\), the untruncated outer STAR expression is

\[
17+2-2-18=-1.
\]

Therefore its difference from \(F-s=-12\) is **11**, whereas the claimed formula gives

\[
(k-2)\binom p2=12.
\]

The discrepancy comes from replacing the truncated \(D(n_j-p)\) by its polynomial extension.

For \(n_1\ge d+1\), the corrected difference under the report's convention is

\[
(k-2)\binom p2-\sum_{j\ge2}D(p-n_j-1).
\]

Alternatively, explicitly define the comparison using the polynomial extension throughout. The classification code itself uses the correct truncated function.

### First failure dimensions

I independently enumerated whole splits and subfamily splits by assigning each part to the left side, right side, or omitted family.

| \(d\) | Pass O | Pass O + whole Split-Q | Pass O + hereditary Split-Q |
|---:|---:|---:|---:|
| 13 | 3 | 0 | 0 |
| 14 | 8 | 0 | 0 |
| 15 | 14 | 1 | 0 |
| 16 | 32 | 6 | 2 |

The reported first failures are correct **for tuples with parts at least 2, after singleton reduction**.

There is an important literal-scope counterexample. Without coning off singletons, \(K_{15,6,5,4,1}\) in dimension 14 passes Maxwell, O and every whole Split-Q test, yet has rank \(328/329\). Its cone reduction is the known dimension-13 exception.

The first-failure statement must retain its reduction convention.

### Arbitrarily many parts

The two-part extension is valid. Its concluding claim about arbitrarily many parts additionally needs starting exceptions with unbounded surplus.

Such a family exists. For \(t\ge6\), take

\[
d=2t-2,\qquad (n_1,n_2,n_3)=(t(t-3)-1,t,t).
\]

These satisfy Maxwell and P, have STAR deficit 1, and surplus \(t^2-5t-1\). This supplies the missing justification.

## 4. Code audit

### Producer and verifier arithmetic

I found no arithmetic error in the producer's Gale elimination, the verifier's primal elimination, or its integer cross-multiplication rational elimination.

The producer's tight-tuple pruning is justified by maximizing the sum of nonedge counts subject to a part-size cap. Its STAR enumeration bounds follow from a positive contributor satisfying \(D(x)>p+x\). Its TRI enumeration covers remaining violations because a triple with a missing pair intersection is already controlled by STAR.

The verifier's triangle shortcut is legitimate for the combined criterion, although its `triangle()` function does not always return the literal maximum triangle excess.

I independently confirmed both supplied Mersenne primes using the Lucas–Lehmer test.

A modular full-rank witness is an exact characteristic-zero certificate. A nonzero modular minor proves the corresponding integer determinant is nonzero. Prime selection cannot create a false positive here, assuming correct arithmetic.

For flexible graphs, matching a modular lower bound with the symbolic upper bound from Theorem 2 also establishes exact generic rank. The partial rational coverage in dimensions 14–16 is therefore mathematically sufficient.

### Demonstrated verifier weaknesses

**1. Invalid negative reduction indices are accepted.**

At `verify_mprig.py:619–627`, certificate indices are used without validating their range.

I replaced the dimension-5 direct witness for \((5,5,2)\) in memory with each of the following invalid certificates.

```text
merge     [-1, 0]
contract  [-1, 0]
```

Both passed S1–S4 through dimension 5, with 43 checks and zero failures. Negative Python indexing identifies a part during lookup while the enumeration-based removal logic fails to remove that part.

Require every index to be an integer in \([0,k)\), and verify the resulting vertex and part counts.

No supplied certificate contains an invalid index. My independent full-rank checks eliminate reliance on these certificates for the present classification.

**2. S7 accepts an incomplete wedge span.**

At `verify_mprig.py:719`, full span is required only for three-part graphs.

I reduced the four-part direction list to one assignment. The verifier printed

```text
d=16 (17, 8, 6, 5) ... span=1 of 2 stresses
checks: 28 failures: 0
RESULT: PASS
```

The claimed four-part span should be an explicit equality assertion.

**3. Some regression checks are tautological or incomplete.**

- Line 672 compares `esc_o` with itself for unlisted dimensions above 13.
- S9 checks the recorded digest only when `dmax == 16`.
- S3 establishes coverage but does not require each supplied base to be minimal.
- S6 runs 1,298 rank tests covering 1,247 distinct dimension/tuple combinations.

My independent checks reproduced the affected numerical claims.

### Mutation suite and provenance

I ran the mutation suite with an in-memory replacement for its temporary-file harness. All 91 supplied mutants were rejected, and the resulting stdout hash matched the recorded mutation stdout hash.

The two additional adversarial mutations above survived.

More seriously, the source hashes in `R4_PARITY.json` do not match this snapshot.

| File | Recorded SHA-256 prefix | Actual SHA-256 prefix |
|---|---|---|
| `verify_mprig.py` | `cf0bd2fc92d3` | `f1712d55ba9e` |
| `mutate_mprig.py` | `dd2c5498da85` | `152956577974` |

The existing parity record cannot certify these exact source files. The referenced `SHA256SUMS.txt` is also absent. I did not regenerate the three-mode parity record because the snapshot is read-only.

## 5. Novelty and scope

The report's provisional novelty labels are appropriate.

- [Bolker–Roth](https://msp.org/pjm/1980/90-1/pjm-v90-n1-p04-s.pdf) establishes the classical split stress tensor-space machinery.
- [Sun–Ye, Proposition 5.3](https://arxiv.org/pdf/1011.3208) supplies the joined-graph quadric rigidity framework.
- [Carlini–Catalisano–Geramita](https://arxiv.org/pdf/0909.3802) provides the relevant general theory of quadrics through generic subspace configurations.
- [Haslegrave–Michaeli–Nixon, Theorem 1.4](https://arxiv.org/pdf/2609.05058) covers the parts-of-size-at-most-two special case.
- [Stiffness matrices of graph blow-ups, §7](https://arxiv.org/pdf/2504.01181) explicitly describes the general multipartite rigidity question as open in the literature it surveys.

I found no published source establishing the same full multipartite criterion in the searches performed. Priority remains unestablished.

The distinction between the verified \(d\le16\) result and the producer-only \(d=17,\ldots,20\) extension is appropriate. I confirmed the latter data contain the reported 3,056 bases and 358 direct witnesses, but did not independently certify that entire extension. General sufficiency beyond dimension 16 remains outside this audit's established classification.

---

# Structured verdict

**VERDICT: PASS_WITH_FIXES**

**BLOCKERS:**

1. Theorem 4's rational kernel dimension bound is false for arbitrary real placements. Use the placement field.
2. The two-direction and three-direction wedge characterizations are overstated.
3. The Split-Q gap identity fails under the stated truncated \(D\) convention.
4. Universal STAR necessity and the first whole-split failure dimension require their explicit singleton-reduction and size hypotheses.
5. The verifier accepts malformed negative-index reduction certificates.
6. The verifier accepts incomplete four-part wedge spans.
7. The recorded R4 source hashes do not certify the supplied snapshot.

**WARNINGS:**

- Clarify truncated binomial coefficients in Theorem 1.
- Expand Lemma E's stopping and pruning justifications.
- Correct the tautological and incomplete regression checks.
- Supply the unbounded-surplus argument for arbitrarily many parts.
- Preserve provisional novelty attribution and the \(d\ge17\) conjectural scope.

**INDEPENDENT_CHECKS:**

- Full verifier — 10,131 checks, zero failures.
- Independent rigid bases — 1,110/1,110 full rank.
- Headline ranks — \(184/185,\ 389/390,\ 439/440,\ 487/488\).
- Independent exact wedge spans — \(1/1,\ 2/2\).
- Exhaustive windows through \(d=14\) — zero enumeration discrepancies.
- Independently bounded enumeration at \(d=15,16\) — zero discrepancies.
- All 1,015 exception deficits corroborated.
- Supplied mutation suite — 91/91 killed. Additional adversarial mutations exposed two verifier weaknesses.

**SUMMARY:**

Theorems 1–3 and the singleton-reduced classification through dimension 16 withstand this audit. Theorem 4's equilibrium construction and both headline wedge-span claims survive, subject to correcting its field quantifier and ancillary descriptions. The first failure dimensions 15 and 16 are correct in the stated reduced domain. The mathematical classification is substantially stronger than the accompanying verification and provenance infrastructure.
