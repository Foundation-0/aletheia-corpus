VERDICT: PASS_WITH_FIXES

# BLINDED_AUDIT_R2.md

**Package:** Taletskii \(k=4\), revised R2 snapshot  
**Audit mode:** Independent, strictly read-only  
**Result:** 0 critical, 0 major, 2 minor findings.

Both R1 major defects are closed. The principal counterexample, infinite family, revised proofs, exact numerical bounds, and exhaustive results survive independent verification. Two small wording corrections remain, including a residual qualification under D6.

## 1. R1 defect closure

References use **P** for `PROOF_FULL_K4_TALETSKII.md`, **F** for `FINDINGS.md`, and **V** for `verify_taletskii_k4_full.py`.

| ID | Severity | Status | R2 assessment |
|---|---|---|---|
| D1 | Major | CLOSED | Lemma A is correct. Dominating sets, admissible complements and surplus changes are distinguished correctly. |
| D2 | Major | CLOSED | P:289 restricts the extremal claims to the enumerated orders and expressly disclaims a general theorem. |
| D3 | Minor | CLOSED | The outside graph and conditioning convention are precise. Both successive \(G_{61}\) factors are correct. |
| D4 | Minor | CLOSED | Exact \(K_8\) fraction confirmed. All 48 decimal expansions across P and F are genuine truncations. |
| D5 | Minor | CLOSED | All three files agree on the necessary window \([425/157,\beta]\). |
| D6 | Minor | **OPEN** | Regular equality and the 108-vertex example are correct. F:12–13 still needs to qualify “Best” because larger tested chains give strictly better ratios. |
| D7 | Minor | CLOSED | Independent instrumentation reproduces every reported assertion category and site count. |
| D8 | Minor | CLOSED | The manuscript adjacency table is parsed directly. Independent mutations fail as required. The duplicate named control is removed. |
| D9 | Minor | CLOSED | Public attribution is supported, priority is disclaimed, and the companion proof and search limitations are clearly separated. |

**Closure total:** 8 of 9 fully closed, including both major defects.

## 2. Integrity and R4 reproducibility

### 2.1 SHA-256 manifest

`sha256sum -c SHA256SUMS` passed before and after the audit.

| File | Result |
|---|---|
| `PROOF_FULL_K4_TALETSKII.md` | OK |
| `verify_taletskii_k4_full.py` | OK |
| `FINDINGS.md` | OK |

### 2.2 Three execution modes

Python 3.14.8, with `PYTHONDONTWRITEBYTECODE=1` throughout.

| Flags | Exit | stderr bytes | stdout bytes | Hash matches F |
|---|---:|---:|---:|---|
| `-I -B` | 0 | 0 | 4,166 | Yes |
| `-I -O -B` | 0 | 0 | 4,166 | Yes |
| `-I -B -W error` | 0 | 0 | 4,166 | Yes |

All three stdout streams were byte-identical. Their common SHA-256 is

```text
14a9d9c3850c67bbea2de5eff8186a934a064a3e9ec7efa9dcef6331c16792d7
```

Independent AST inspection found **zero bare `assert` statements**.

**R4 verdict: PASS.**

### 2.3 Assertion accounting

I independently instrumented the verifier in memory, replacing its accounting function with a separate counter.

| Category | Evaluations | Distinct executed sites |
|---|---:|---:|
| Mathematical | 29,607 | 82 |
| Document | 296 | 24 |
| Source hygiene | 3 | 3 |
| Fault controls | 17 | 1 |

The injected faults separately produced 254 successful and 15 deliberately unsuccessful calls to `need`. Two additional faults raise exceptions directly through graph construction.

All 17 control labels are distinct. The accounting agrees with F:27–29 and V:1031–1045.

## 3. Lemma A — independent proof and exhaustive test

**Location:** P:186–200  
**Verdict:** PASS.

Let \(G\) be obtained from \(G'\) by adjoining a leaf \(x\) at \(u\), and write \(d=d_{G'}(u)\).

### 3.1 Surplus and independent sets

One additional vertex and one additional edge give

\[
S(G)-S(G')=2-4=-2.
\]

Partitioning independent sets according to whether they contain \(x\) gives

\[
i(G)=i(G')+i(G'-u).
\]

Both identities are exact.

### 3.2 Dominating sets and admissible complements

Every 4-dominating set contains \(x\). Consequently every admissible complement excludes \(x\).

The only old vertex whose cap changes is \(u\), whose cap increases from \(d-4\) to \(d-3\).

Writing \(\mathcal A(H)\) for the admissible subsets of \(H\), the stronger exact identity is

\[
\mathcal A(G)\setminus\mathcal A(G')
=
\{A\in\mathcal A(G):u\in A,\ d_A(u)=d-3\}.
\]

This immediately establishes all three cases of Lemma A.

- For \(d\le2\), the difference is empty.
- For \(d=3\), every admissible set containing \(u\) is new, including \(\{u\}\).
- For \(d\ge4\), old admissible sets remain admissible, so \(D_4\) cannot decrease.

The later leaf-product argument correctly holds the final core caps fixed. It does not depend on an invariance of \(D_4\) under leaf attachment.

### 3.3 Independent exhaustive receipt

I enumerated every **labeled** simple graph of orders 1 through 6, then attached a leaf at every possible vertex. Both dominating sets and admissible complements were enumerated directly from their respective definitions.

| Original degree of \(u\) | Cases tested | Strict \(D_4\) increases |
|---:|---:|---:|
| 0 | 6,505 | 0 |
| 1 | 32,110 | 0 |
| 2 | 63,462 | 0 |
| 3 | 62,752 | 62,752 |
| 4 | 31,040 | 6,450 |
| 5 | 6,144 | 0 |
| **Total** | **202,013** | **69,202** |

- Original labeled graphs enumerated: **33,867**
- Complement-bijection failures: **0**
- Surplus identity failures: **0**
- Independent-set identity failures: **0**
- Admissible-set difference failures: **0**

The manuscript examples also reproduce:

\[
K_{1,3}\longrightarrow K_{1,4}:
\quad (D_4,i)=(1,9)\longrightarrow(2,17),
\]

\[
D_4(G_{61}-2)=11\,087\,714\,176.
\]

Hence the exact gain from restoring leaf 2 is \(5\,182\,455\,168\).

**D1 is fully closed.**

## 4. Independent graph-count receipts

I implemented a separate variable-elimination counter using Boolean membership variables, local domination constraints and independent-set constraints. This counter directly counts dominating sets without using the verifier's complement-cap frontier algorithm.

### 4.1 The connected \(G_{61}\) counterexample

The independently parsed adjacency table agrees exactly with the graph reconstructed from the manuscript gadgets.

| Quantity | Independent result |
|---|---:|
| Vertices | 61 |
| Edges | 119 |
| Degree-1 vertices | 2 |
| Degree-4 vertices | 59 |
| Connected | Yes |
| \(S\) | \(-6\) |
| \(D_4\) | 16,270,169,344 |
| \(i\) | 46,017,455,680 |

The exact potential is

\[
\Phi(G_{61})
=
\frac{517028145473510528}{516993707827335025}
>1.
\]

The integer comparison has positive margin

\[
64D_4^4-i^4
=
597424560718372622928125164425622585344.
\]

Theorem 2 is correct. The graph still satisfies \(D_4<i\), as the manuscript states.

### 4.2 Outside weights and leaf factors

P:217–231 now defines the outside weight using the independent-set distribution on the outside graph alone, after removing the current cluster.

Independent evaluation gives

| Step | Outside weight \(v\) | \(P(u\text{ absent})\) | \(1+P\) | Below \(2^{3/4}\)? |
|---|---|---|---|---|
| First | \(2192/2857\) | \(7874797/11555518\) | \(19430315/11555518\) | Yes |
| Second | \(16082/21205\) | \(58311163/85493386\) | \(143804549/85493386\) | No |

The two factors multiply to

\[
\frac{i(G_{61})}{D_4(G_{61})}
=
\frac{719022745}{254221396}
<2^{3/2}.
\]

The direct connection and \(K\)-spacer rows also agree with the stated threshold classifications.

**D3 is fully closed.**

### 4.3 Adjacency mutation controls

V:474–492 extracts and parses the fenced manuscript table. V:534–535 compares the parsed edge set with the independently constructed graph.

I ran the complete verifier against two additional in-memory manuscript mutations.

| Mutation | Observed rejection |
|---|---|
| Change one neighbor of vertex 60 without changing its reciprocal entry | `adjacency list is symmetric` |
| Exchange the two leaf incidences consistently, preserving symmetry and every degree | `manuscript adjacency table equals construction` |

Both mutations failed before the main witness could be certified. No staged file was changed.

**D8 is fully closed.**

## 5. Infinite connected family \(H_r\)

**Location:** P:104–161  
**Verdict:** PASS.

The structural counts remain correct:

\[
n=74r+70,\quad |E|=145r+137,\quad S=-6(r+1).
\]

I independently constructed and counted \(H_0,\dots,H_4\).

| \(r\) | \(n\) | \(S\) | \(\Phi\), truncated | Exact counts agree |
|---:|---:|---:|---:|---|
| 0 | 70 | −6 | 1.00137678 | Yes |
| 1 | 144 | −12 | 1.00275001 | Yes |
| 2 | 218 | −18 | 1.00412742 | Yes |
| 3 | 292 | −24 | 1.00550683 | Yes |
| 4 | 366 | −30 | 1.00688815 | Yes |

The arm vectors, transfer matrix, trace and determinant agree with the manuscript.

The normalized recurrence has the stated form

\[
R_{r+1}=tC^2-\frac{C^4}{R_r}.
\]

The recurrence map is increasing for positive ratios, so both inductive comparisons have the correct direction.

The exact polynomial residuals are

\[
\ell^2-t_D\ell+1
=-\frac{146346121269}{44579000000000000}<0,
\]

\[
m^2-t_i m+1
=\frac{17979894673}{1873562500000000}>0.
\]

The resulting lower growth factor is

\[
8\left(\frac{\ell C_D^2}{m C_i^2}\right)^2
=1.0013722870678452\ldots
>\frac{100137}{100000}.
\]

Both initial cases hold strictly. The limiting eigenvalue calculation independently gives

\[
\alpha=1.001373755153832914\ldots.
\]

Therefore the claimed bound

\[
\boxed{\Phi(H_r)>
\left(\frac{100137}{100000}\right)^{r+1}}
\]

holds for every \(r\ge0\). The induced-subgraph corollary also survives review.

## 6. Proposition 7 and the necessary window

**Location:** P:252–285  
**Verdict:** PASS.

The port table of \(K\) is \((13,4,4,1)\), giving

\[
M=\begin{pmatrix}17&13\\5&4\end{pmatrix},
\qquad
N=\begin{pmatrix}1&1\\1&0\end{pmatrix}.
\]

The characteristic polynomial is

\[
X^2-21X+3.
\]

Its Perron eigenvalue and a corresponding left eigenvector are

\[
\lambda=\frac{21+\sqrt{429}}2,\qquad
l=\left(5,\frac{\sqrt{429}-13}{2}\right).
\]

The relation \(M^{\mathsf T}N=NM\) implies that \(NM^m\) is symmetric for every \(m\). Since \(M\) is strictly positive, its leading spectral projection yields the rank-one asymptotic used in the manuscript, with a positive coefficient common to both counts.

Consequently,

\[
\lim_{m\to\infty}\frac{i(C_m)}{D_4(C_m)}
=
\left(\frac{lx_i}{lx_D}\right)^2
=
\left(
\frac{22799+2187\sqrt{429}}
{10306+1458\sqrt{429}}
\right)^2.
\]

Independent evaluation gives

\[
\beta=2.8264811342795219713705\ldots.
\]

I also verified the following with exact rational and quadratic-surd comparisons.

- The 14-vertex lower-bound graph has 31 edges, \(S=6\), \(D_4=425\), \(i=157\).
- \(C_3\) gives precisely \(147972374723/52352153564\).
- The ratios of \(C_0,\ldots,C_{40}\) strictly decrease and remain above \(\beta\).
- \(425/157<14/5<\beta<\sqrt8\).

The sign reversal for negative surplus is correct. All three package files consistently report the sharpest necessary window established in the package:

\[
\boxed{\frac{425}{157}\le q\le\beta.}
\]

The proposed base \(14/5\) remains conjectural.

**D5 is fully closed.**

## 7. Connected nonregular \(S=0\) examples

### 7.1 Regular equality

Every 4-regular graph has cap zero everywhere. Its admissible sets are exactly its independent sets.

Thus \(D_4=i\), including \(K_5\) with \(6/6\). The revised regular-graph qualification is correct.

### 7.2 Independent 108-vertex construction

I constructed two clusters, three \(K\) spacers on each side, and a central \(K_6-e\), then counted both quantities directly.

| Quantity | Independent result |
|---|---:|
| Vertices | 108 |
| Edges | 216 |
| Degree-1 vertices | 2 |
| Degree-4 vertices | 100 |
| Degree-5 vertices | 6 |
| Connected | Yes |
| \(S\) | 0 |
| \(D_4\) | 1,857,809,546,942,904,576 |
| \(i\) | 1,941,160,848,521,610,816 |

The exact ratio is

\[
\frac{3225363796775876}{3370070917572241}
=0.957061105141190830356\ldots.
\]

All four manuscript construction rows for \(m=0,1,2,3\) agree with independent direct enumeration.

### 7.3 Limit at P:316–320

For \(Mx=\lambda x\), the right eigenvector can be normalized to

\[
x=(1,\rho)^{\mathsf T},\qquad
\rho=\frac{\sqrt{429}-13}{26}.
\]

The two central-block quadratic forms are

\[
B_D(o,p)=22o^2+32op+11p^2,
\]

\[
B_i(o,p)=8o^2+12op+5p^2.
\]

The ratio of the squared leading arm coefficients contributes \(1/\beta\). Therefore

\[
\lim_{m\to\infty}\frac{D_4}{i}
=
\frac{22+32\rho+11\rho^2}
{\beta(8+12\rho+5\rho^2)}
=
0.957061108682376607572\ldots<1.
\]

Exact quadratic-surd comparisons independently confirm that every ratio for \(0\le m\le40\) lies below this limit. The ratios increase strictly over that range.

**The limit proof is correct.** The remaining D6 issue concerns the presentation of the finite test results.

## 8. Exhaustive regression scan through nine vertices

I independently generated unlabeled graphs using minimum-degree augmentation and a separate canonical-labeling procedure. Counts were computed directly using Boolean truth tables for dominating and independent sets.

| \(n\) | Graphs | Connected | Connected with \(\Delta\ge7\) |
|---:|---:|---:|---:|
| 1 | 1 | 1 | 0 |
| 2 | 2 | 1 | 0 |
| 3 | 4 | 2 | 0 |
| 4 | 11 | 6 | 0 |
| 5 | 34 | 21 | 0 |
| 6 | 156 | 112 | 0 |
| 7 | 1,044 | 853 | 0 |
| 8 | 12,346 | 11,117 | 1,044 |
| 9 | 274,668 | 261,080 | 75,757 |

Independent conclusions:

| Claim | Result |
|---|---|
| Connected \(\Phi>1\), \(n\le9\) | Only \(K_6\) |
| Connected violation of \(R_{14/5}\), \(n\le9\) | Only \(K_6\) |
| \(S\le0,\ D_4>i\), \(n\le9\) | Only \(K_6\cup K_2\) |
| Largest connected \(D_4/i\) at \(S=6,\ n\le8\) | \(22/7\), uniquely \(K_6\) |
| Second-largest value in that range | \(13/6\) |
| Largest connected \(D_4/i\) at \(S=6,\ n=9\) | \(58/25\) |
| Largest connected nonregular \(S=0\) ratio through order 8 | \(22/25\) |
| Largest connected nonregular \(S=0\) ratio at order 9 | \(33/37\) |

The independent enumeration confirms the separate nine-vertex results reported by the manuscript.

No global extremality claim concerning \(K_6\) remains in P:289.

**D2 is fully closed.**

## 9. Remaining mathematical regression checks

### 9.1 Cliques and decimal expansions

The complete-graph formulas and the \(n\ge9\) tail argument are correct.

For \(K_8\),

\[
D_4=163,\quad i=9,\quad S=24,
\]

so

\[
\boxed{\Phi(K_8)^2
=\frac{163^4}{2^{24}9^4}
=\frac{705911761}{110075314176}.}
\]

I independently matched every ellipsis decimal to its intended mathematical expression, including the individual entries of the conditioning table.

| Document | Decimal expansions | Incorrect truncations |
|---|---:|---:|
| P | 41 | 0 |
| F | 7 | 0 |

The corrected block-base expansion \(1.09129\ldots\) is valid.

### 9.2 Maximum-degree and leaf bounds

For Theorem 6(a), the exact differences

\[
(1+2^{-d})^2-(5/4)^{4-d}
\]

for \(d=0,1,2,3\) are respectively

\[
\frac{399}{256},\quad\frac{19}{64},\quad0,\quad\frac1{64}.
\]

The multiplication argument has the correct surplus exponent.

For Theorem 6(b), the neighbor-exposure argument correctly gives the conditional occupancy lower bound \(1/9\). The four required inequalities hold exactly, with equality in the numerical comparison at \(k=1\). The \(K_2\) exception also passes.

Both conclusions remain intact:

\[
\boxed{D_4\le(5/4)^{S/2}i\quad(\Delta\le4)}
\]

and

\[
\boxed{D_4\le(1241/1970)^{n_1}i
\quad(\text{degrees in }\{1,4\}).}
\]

The independent enumeration through order 9 found no violations of either bound.

### 9.3 General \(k\) and block arguments

The general-\(k\) formulas, strict inequalities, and \(k=5\) equality observation are correct. Direct enumeration of the 10-vertex witness gives 25 edges and \(D_5=37>35=i\).

Theorem 8's blocked-end counts, block ceiling \(11/4\), and final surplus calculation are correct. In particular,

\[
(1970/1241)^{11}>(11/4)^5.
\]

No regression was found in these proofs.

## 10. Prior art and scope

**Verdict:** PASS.

- [Taletskii's original paper](https://www.mathnet.ru/php/archive.phtml?jrnid=sm&option_lang=eng&paperid=9870&wshow=paper) supports the stated conjecture, the absence of a connectivity restriction, and the proved cases \(k=1,2\).
- [M. A. Jalil's public repository](https://github.com/MuhammadAhmadJalil/taletskii-k-dominating-counterexamples) contains the disconnected \(K_{k+2}\cup K_2\) family and a connected \(k=6\) example.
- [Foundation-0/math0 PR 354](https://github.com/Foundation-0/math0/pull/354) reports the connected \(k\ge6\) construction, a 19-vertex \(k=5\) example, and the unresolved connected \(k=4\) boundary.

The manuscript accurately distinguishes these public results from its own constructions.

I could not independently retrieve the referenced Zenodo record. Its contents remain unassessed. The manuscript acknowledges this limitation.

The companion proof, historical local-search coverage and historical priority remain outside the certified scope. The revised package accurately discloses these boundaries.

**D9 is fully closed.**

## 11. Outstanding and newly discovered defects

### D6 — MINOR, residual

**Location:** F:12–13, P:314–320, V:828–843.

The 108-vertex example is correctly counted. However, the description of it as the best connected nonregular \(S=0\) test is insufficiently qualified.

The verifier itself establishes strict improvement through \(m=40\). I additionally constructed and directly counted the \(m=4\) graph:

\[
\begin{aligned}
n&=124,\qquad |E|=248,\qquad S=0,\\
D_4&=808108716877478523648,\\
i&=844364805514514508096.
\end{aligned}
\]

Its ratio is

\[
0.957061108657953475582\ldots
>
0.957061105141190830356\ldots.
\]

The exact improvement is approximately \(3.51676\times10^{-9}\).

**Suggested replacement for F:12–13**

> Connected 4-regular graphs have \(S=0\) and \(D_4/i=1\) exactly. The largest nonregular ratio in the displayed table occurs at \(n=108\), with \(D_4/i=0.957061105\ldots\). Longer chains give strictly larger ratios through \(m=40\) and converge to \(0.957061108682\ldots<1\).

### R2-N1 — MINOR, new

**Location:** P:322.

The explanation of the \(2.8284\ldots\) threshold should explicitly identify the negative-surplus construction to which it applies.

For the immediately preceding construction, \(S=0\), so

\[
\Phi=(D_4/i)^2.
\]

Consequently, \(\Phi>1\) and \(D_4>i\) are equivalent there. The threshold \(\sqrt8\) describes the two-leaf chains with \(S=-6\).

The surrounding mathematics supports the intended comparison, but the current wording permits an incorrect reading.

**Suggested replacement**

> For the chains \(C_m\) with \(S=-6\), the condition \(\Phi>1\) requires \(i/D_4<\sqrt8\). After inserting the near-clique block to obtain \(S=0\), a violation requires the block gain to exceed the leaf cost. In the limit the gain is at most \(11/4<\beta\).

Neither defect affects a theorem, numerical certificate, or verifier result.

## 12. Final disposition

| Category | Count |
|---|---:|
| Critical defects | **0** |
| Major defects | **0** |
| Residual R1 minor defects | **1** |
| Newly identified minor defects | **1** |
| Fully closed R1 defects | **8/9** |

The central mathematical conclusions are independently confirmed:

- \(G_{61}\) is a connected \(\{1,4\}\) counterexample to \(\Phi\le1\).
- The infinite family \(H_r\) establishes unbounded potential.
- The revised Lemma A and both new limiting arguments are valid.
- The necessary window for \(q\) is correct.
- The exhaustive results through nine vertices reproduce independently.
- The connected Taletskii inequality at \(k=4\) remains unresolved.

**Final recommendation:** Accept the mathematical and computational package subject to the two minor wording corrections above and regeneration of the affected checksums.

No files were created or modified during this audit.