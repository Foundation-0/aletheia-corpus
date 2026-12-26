# Independent adversarial referee report

**REFEREE VERDICT — `FIXABLE_GAPS_FOUND`**

The claimed theorem survives my mathematical audit. I found **no counterexample and no fatal algebraic or combinatorial flaw**. However, the submitted snapshot does not constitute a complete computer-assisted proof. Step 6 remains the principal publication blocker.

I independently reproduced the numerical search using a separate implementation with symmetric matrix inertia calculations.

| Search result | Submitted | Independent |
|---|---:|---:|
| Total retained graphs | 887,428 | 887,428 |
| Last nonempty level | 42 | 42 |
| Empty frontier | 43 | 43 |
| Minimum non-split gap | 0.6100541 | 0.610054131486… |

## 1. Blocking gaps and bugs found

1. **Step 6 — Uncertified spectral pruning.** `bfs.cpp:11–16,35`. Forty Jacobi sweeps, an absolute stopping tolerance and a \(10^{-7}\) buffer supply no proved error bound. Underestimating \(S_2\) can permanently eliminate a required branch.

2. **Step 6 — The minimum mathematical pruning margin is exactly ZERO.** Take \(H=C_8\). Its two largest eigenvalues are \(4,2+\sqrt2\), so \(8-S_2(H)=2-\sqrt2\). The reported final-gap margin of \(0.0243\) offers no protection against pruning errors. My independent numerical search found a rejected candidate at \(m=19\) only approximately \(1.89730\times10^{-5}\) above the mathematical cutoff.

3. **Missing computational receipts.** `test_nonsplit_gap.py:213–235`, `REPORT…md:55–60,79–83`. The supplied checker exits with `FileNotFoundError` for `work/bfs.cpp`. Both claimed search logs are absent. The supplied root-level C++ source does match its declared SHA-256.

4. **Step 3 — Omitted spectral justification.** `REPORT…md:27–34`. The sketch asserts the relevant root ordering and trace identities without proving them generally. The finite examples in `test_nonsplit_gap.py:147–177` cannot establish these identities for unbounded parameters. The assertions are correct.

5. **Step 5 — Omitted derivations.** `REPORT…md:41–49`. The Perron comparison, resolvent estimate and tree classification require explicit proofs. In particular, \(V\ge3\) alone cannot handle unbounded \(b\), since the stated error grows with \(b\).

6. **C++ reproducibility hygiene.** `bfs.cpp:19–26,28–33`. Several fixed-size arrays have uninitialized unused tails and undergo whole-object copies. Value-initialize all `W` and `C` objects. I found no demonstrated incorrect graph resulting from this issue.

## 2. Verification of each step

**Step 0 — SOUND.** Extend \(H\) by zero rows and columns. For \(F=G-E(H)\), Ky Fan gives \(S_2(G)\le S_2(H)+m(F)+3\), proving heredity. Disconnected graphs and isolates cause no exception. [HMT, 2010](https://doi.org/10.1016/j.laa.2009.03.038)

**Step 1 — SOUND.** Eigenvalues from distinct components give \(S_2\le m+2\). Two from one component give the same bound by HMT and an unused edge. With one nontrivial component, deleting isolates preserves both split status and gap.

**Step 2 — SOUND.** Each hub loses at most two internal incident edges. The seven nonempty neighbourhood types completely encode the selected subgraph. For triple-overlap counts \(0,\ldots,4\), the pattern counts are \(42,23,11,4,1\). I independently obtained the rigorous minimum lower bound \(49782117/67108864>0.74181\).

**Step 3 — NEEDS_TIGHTENING.** All cases and inequalities survive. The missing general spectral argument is supplied below. The special case \(a=c=0\) must be treated directly as \(K_{2,t}\).

**Step 4 — SOUND.** Li–Pan genuinely holds for every connected simple graph of order at least three, without the suspected exceptions. [Theorem 4.2](https://arxiv.org/pdf/1111.2897#page=20) gives precisely this statement. The projection argument and constants are correct.

**Step 5 — NEEDS_TIGHTENING.** All claimed numerical bounds survive independent derivation, including the narrow star-case margin. The manuscript needs to include those derivations.

**Step 6 — NEEDS_TIGHTENING.** The enumeration logic survives inspection and independent numerical reproduction. Exact spectral certification and reproducible receipts remain outstanding.

## 3. Detailed mathematical findings

### Step 3 — Root ordering and sharpness

Write \(s=1-y\). Eliminating the private and common neighbour blocks gives the following characteristic polynomials.

- For \(a>0,c=0,t\ge2\), the polynomial is \(s(s-1)^{a-1}(s-2)^{t-1}g(s)\), where \(g=s(2-s)(a+1-s)-t(1-s)(a+t+2-2s)\).
- For \(a,c,t\ge1\), it is \(-s(s-1)^{a+c-2}(s-2)^{t-1}h(1-s)\), with exactly the stated \(h\).

Interlacing on the two nonadjacent hubs gives \(\mu_2\ge\min(a+t,c+t)\ge2\). Neither residual polynomial vanishes at \(2\). Consequently both leading eigenvalues belong to the residual factor. Signs at \(0,1,2\) locate the remaining roots as claimed, and traces give the asserted gap identities.

The cubic inequality is correct. For the quartic, only \(y>K\) needs analysis. The ratio \((a-w)/(a+y)\) increases with \(a\), reducing the worst case to \((1,2)\). The exact 200-cell interval calculation passes.

For \(a=c=1\), the smaller quadratic roots sum to \(4-\sqrt5\) at \(t=1\). For \(t\ge2\), the first is at least \(2-\sqrt2\) and the second exceeds \(1\).

Adjacent hubs give a split graph. The remaining disconnected and split cases are correct after exchanging hubs when necessary. For \(Q_{p,0}\), dividing the cubic by \(p\) yields the limiting bounded-root equation \(s^2-4s+2=0\). The root in \((0,1)\) therefore converges to \(2-\sqrt2\). The family and polynomial agree with [Zheng–Chang–Li, Lemma 3.3](https://doi.org/10.1186/s13660-015-0794-1).

### Step 4 — Projection estimate

Bessel's inequality gives \(\sum_{k=1}^2x_{k,i}^2\le\|\mathbf1_{N(i)}\|^2/(d_2-d_3)^2=d_i/(d_2-d_3)^2\). Every \(i\in W\) satisfies \(d_i\le5<12\le d_2\).

Thus each internal edge contributes at most \(20/49<\sqrt2-1\). Ky Fan's variational principle gives
\[
\operatorname{gap}_2(G)\ge\operatorname{gap}_2(G_0)+29r/49.
\]
Since \(29/49>2-\sqrt2\), HMT suffices even when \(G_0\) is split. **No circularity.**

### Step 5 — Large-hub lemma

Put \(A=L(B)+D,\ d=d_1,\ z=\mathbf1_{N(v)}\). The correct entrywise absolute matrix is \(D_B+D+A_B\). With weights \(d_i=d_G(i)>0\), its weighted row sum is \(d_i+\sum_{j\sim_B i}d_j/d_i\). At \(u\) this is at most \(11+5\), elsewhere at most \(5+11\). Hence \(\theta\le16\).

For \(\mu=\mu_1\ge d+1\), the exact Schur complement and \(A\succeq0\) yield
\[
\mu-d=z^T(\mu I-A)^{-1}z
\le d/\mu+\frac{z^TAz}{\mu(\mu-\theta)}
<1+\frac{d+b}{d(d-\theta)}.
\]
Here \(z^TAz=d+e_B(N(v),B\setminus N(v))\le d+b\). **No missing factor.**

- Multiple nontrivial components or a cycle give \(V\ge1\) using \(\lambda_1(L(C))\le|C|\).
- For non-star trees, degree \(k\ge2\) gives \(k+(q-1)/k\le q-1+1/(q-2)\). Leaves give at most \(q-1\). This proves \(V\ge3/4\) for \(q\ge6\).
- Both five-vertex trees, all 15 proper \(P_4\) markings and the exceptional \(P_3\) markings pass the exact checks.
- A star with \(s\ge3\) leaves and unmarked centre gives \(V\ge(s+2-\sqrt{s^2+4})/2\), minimized at \(s=3\). The remaining stars are split or covered by Step 3.
- The error bounds are \(0.042907\) and \(0.109524\). For \(b\ge17\), use \(V-\mathrm{error}\ge b-14-(30+b)/420\), increasing in \(b\).

## 4. C++ and formal-verification audit

- **Generation and twins, lines 7–10,31–34.** A spanning-tree-first chain is sufficient by Step 0. `norm()` preserves adjacency under relocation. For same-class insertion, multiplicity two leaves the original singleton as the second endpoint, while larger multiplicities require another split. Both branches are correct.
- **Canonicalization, lines 18–27.** Refinement collisions can reduce efficiency. Full weighted adjacency keys distinguish nonisomorphic graphs. Partial-byte decoding is correct, including the harmless extra zero byte when divisible by eight. Hash collisions are resolved by key equality.
- **Spectrum and split detection, lines 11–17.** The symmetric quotient and \(d_i\) eigenvalues of multiplicity \(m_i-1\) are correct. Two copies suffice for \(S_2\). The degree-sequence split test is correct.
- **Parallel search, lines 28–39.** No missed work or data race found. The capacity guard precedes expansion, and the degree filter retains sufficient multiplicities. Require explicit empty-frontier success.
- **Lean.** Lean 4.37.1 compiled successfully. No vacuity found. `MulMono` is legitimate over the reals. The file proves conditional algebraic statements, with no general spectral or enumeration theorem.
- **Python.** Exact checks passed through Step 5, including 23,512 labelled non-split graphs and 150 two-hub instances. Real-rooted Descartes counting, characteristic polynomial generation and rational interval orientations are correct.

## 5. Exact fixes required for a publishable zero-gap proof

1. Incorporate the missing general derivations above and precise published theorem references.
2. Replace spectral pruning with certified bounds. Use the integer equitable quotient \(R_{ii}=d_i,\ R_{ij}=-m_j\) on adjacent classes, together with the repeated degree eigenvalues.
3. Compute exact characteristic polynomials and rational root enclosures, or certified symmetric inertia bounds. For an upper enclosure \(U\ge S_2\), prune only when \(m-U>2-\sqrt2\). Retain every unresolved case, including equality.
4. Certify every retained non-split graph using \(m+3-U>2-\sqrt2\). Refine inconclusive enclosures or perform exact algebraic comparison. Abort on unresolved conclusions, overflow or a nonempty terminal frontier.
5. Publish source, build instructions, per-level counts, canonical frontier digests, certified minimum witnesses and independent replay instructions. Repair the checker paths and archive the missing logs.
6. Keep N2 priority provisional pending broader literature verification. Mathematical correctness and novelty require separate determinations.

**Final recommendation — Major revision.** The analytic argument is repairable and the numerical evidence is unusually strong. My independent in-memory search reproduced the submitted totals after approval for compiling a temporary C++ copy failed. That reproduction remains numerical. The exact Step 6 certificate is the outstanding requirement for acceptance.
