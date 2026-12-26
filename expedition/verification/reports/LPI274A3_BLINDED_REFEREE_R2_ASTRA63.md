# LPI-274A3 Blinded Round 2 Referee (`codex/gpt-6.3-astra`)

VERDICT: FIXABLE_GAPS_FOUND

**The theorem survives my independent mathematical and computational audit.** I found no counterexample to the theorem, no failure of the analytic reductions, and no unsound mathematical pruning decision.

I independently reproduced the full search using a separate implementation with arbitrary-precision integer inertia calculations. Every retained frontier digest matched, including the empty frontier at \(m=43\).

However, I found two concrete implementation defects in the submitted snapshot, including a C++ undefined-behavior issue and a false-positive Python exact-tie test. Both are repairable. Neither changed the independently verified result.

## 1. Round 1 gap closure

| Gap | Status | Round 2 finding |
|---|---|---|
| 1. Exact Step 6 certification | **PARTIAL** | Mathematical certification is sound. Full independent replay succeeds. C++ self-assignment violates a standard-library precondition. |
| 2. Degree cutoffs and Appendix A | **CLOSED** | All three cutoffs are justified. Appendix A reproduces `81 1127`. The run cap is legitimate. |
| 3. Step 5 pruning | **CLOSED** | Valid for every supergraph, including disconnected residual graphs and arbitrary edge additions. |
| 4. Steps 0, 1, 2, 4 | **CLOSED** | Spectral identities, exceptional cases, root ordering, sharpness, and twin decomposition check out. |
| 5. Independent Python verification | **PARTIAL** | Portable, exact arithmetic, and successful replay. The `exact_tie` helper admits false positives. All 421 actual ties survive a strengthened test. |
| 6. Prior art and scope | **CLOSED** | Appropriate separation of known results, proposed novelty, and computational dependence. Several reporting qualifications remain advisable. |

## 2. Independent computational reproduction

I performed the following checks against the read-only snapshot.

| Check | Result |
|---|---|
| All three manuscript SHA-256 values | Match |
| Lean 4.37.1 compilation | PASS |
| Supplied Python verifier | ALL PASS |
| Appendix A, executed directly from manuscript | `81 1127` |
| Independent induced-obstruction comparison, orders 1–6 | 33,867 graphs, zero discrepancies |
| Strengthened exact-tie verification | 421/421 |
| Independently enclosed nearest-pruned witnesses | 28/28 |
| Full independent search | PASS through empty frontier |

### Full search results

My independent implementation used separate child generation, direct verification of the proposed split partition, and arbitrary-precision integer determinant signs for spectral bounds. Floating-point estimates proposed rational comparison points. Exact integer calculations governed exclusions.

| Quantity | Submitted | Independent |
|---|---:|---:|
| Degree-admissible children | 30,188,988 | 30,188,988 |
| Pruned children | 21,558,288 | 21,558,288 |
| Retained before merging | 8,630,700 | 8,630,700 |
| Distinct retained graphs | 887,428 | 887,428 |
| Retained non-split graphs | 845,569 | 845,569 |
| Undecided boundary graphs | 421 | 421 |
| Last nonempty level | 42 | 42 |
| Empty frontier | 43 | 43 |
| Final-level prunings | 214,158 | 214,158 |

All retained frontier SHA-256 digests agreed.

**Reproduction limitation.** The environment rejected approval for compiling and executing the supplied C++ binary in a temporary directory, reporting that the approval request failed. I successfully compiled the source to assembly and performed the independent full replay in memory. I therefore do not claim a direct byte-for-byte rerun of the submitted executable.

No snapshot files were modified.

## 3. Remaining defects

### 3.1 C++ undefined behavior in diagonal initialization

**Severity: publication blocker for the submitted source.**

`work/bfs_exact.cpp:55–58` defines assignment by

```cpp
Big& operator=(const Big& o) {
    s = o.s; n = o.n;
    std::copy(o.v, o.v + o.n, v);
    return *this;
}
```

At line 360, the program executes

```cpp
M[i][j] = M[j][i] = Big(x);
```

When \(i=j\), the outer assignment is self-assignment. For nonzero \(x\), this invokes `std::copy` with its destination equal to the beginning of its nonempty source range.

C++17 explicitly excludes that situation. Violation of the precondition constitutes undefined behavior under the standard. See [C++17 draft, alg.copy](https://timsong-cpp.github.io/cppwp/n4659/alg.copy) and [res.on.required](https://timsong-cpp.github.io/cppwp/n4659/res.on.required).

The local libstdc++ implementation uses `memmove` or individual assignment for these limb copies, which helps explain why the archived result is correct. The portable source-level defect remains.

**Required fix**

```cpp
Big& operator=(const Big& o) {
    if (this == &o) return *this;
    s = o.s;
    n = o.n;
    std::copy(o.v, o.v + o.n, v);
    return *this;
}
```

Alternatively, initialize the diagonal only once and condition the symmetric copy on `i != j`.

Regenerate the source hash and rerun the certificate after this correction.

### 3.2 Python `exact_tie` gives a false positive

**Severity: genuine verifier bug with a concrete connected counterexample.**

`test_nonsplit_gap.py:343–360` removes every occurrence of the quadratic

\[
(X-j)^2-2
\]

before verifying that the remaining eigenvalues do not exceed the proposed second eigenvalue.

This can remove multiple copies of the largest eigenvalue when those copies should occupy both leading positions.

Consider the connected theta graph consisting of three internally disjoint paths of lengths \(2,3,3\) between two endpoints.

Its canonical key is

```text
0701010101010101302a16
```

It has seven vertices, eight edges, and characteristic polynomial

\[
X(X-1)(X-3)(X^2-6X+7)^2.
\]

I verified that the supplied function returns `True`.

But its two largest eigenvalues are both \(3+\sqrt2\). Consequently,

\[
8-S_2=8-2(3+\sqrt2)
      =2-2\sqrt2
      \ne 2-\sqrt2.
\]

This graph is also non-split.

The same defect appears on \(P_4\sqcup P_4\).

**Required fix.** Account for the multiplicity of the removed quadratic and the ordering of its conjugate roots. If \(N=m-2-j\) is the proposed integer eigenvalue and the quadratic occurs more than once, require \(N\ge j+\sqrt2\). Also ensure that the removed lower conjugate cannot displace \(N\).

I implemented these additional checks independently. All 421 archived undecided graphs passed, and the connected counterexample above was rejected.

This defect therefore does not overturn the archived tie classification or the theorem. The C++ proof independently retains all unresolved graphs anyway.

## 4. Detailed C++ audit

### 4.1 Integer arithmetic and overflow

| Source lines | Finding |
|---|---|
| 43–64 | Sign-magnitude representation and trimming are sound, subject to the self-assignment defect. |
| 65–83 | Schoolbook multiplication fits unsigned 128-bit intermediates. |
| 84–122 | Magnitude comparison, addition, and unsigned borrow extraction are correct. |
| 123–151 | Extraction of powers of two and preparation of the odd divisor are correct. |
| 152–181 | Exact division checks discarded bits, final borrow, and the complete remainder. |
| 352–390 | Matrix construction and fraction-free elimination use sufficient capacity, with checked failure paths. |
| 393–434 | The rational spectral bounds and irrational comparison are correctly oriented. |

For multiplication, writing \(B=2^{64}\), the largest inner-loop expression satisfies

\[
(B-1)^2+(B-1)+(B-1)=B^2-1.
\]

It fits exactly into `unsigned __int128`.

Unsigned subtraction modulo \(2^{128}\) correctly exposes the borrow in the selected high bit because the intended negative difference is bounded below by \(-2^{64}\).

The 40-limb capacity is checked before extending products and sums. An insufficient capacity terminates the computation.

For the certified run, degrees, class multiplicities, rational denominators, and matrix dimensions are far below the signed 128-bit construction limits. The ordinary signed 64-bit bound numerators also have ample room.

I recommend explicitly checking finite values and range before the floating-to-integer conversions at lines 404 and 417. I found no evidence of an out-of-range proposal in this search.

### 4.2 Sylvester inertia and singular matrices

The quotient satisfies

\[
K=D_mR
 =\operatorname{diag}(m_id_i)-D_mA_QD_m.
\]

Thus

\[
pD_m-QK
=D_m^{1/2}(pI-Q\widetilde R)D_m^{1/2}.
\]

The negative inertia counts quotient eigenvalues strictly greater than \(p/Q\), and nullity counts equality.

The elimination handles all relevant pivot cases correctly.

- A nonzero remaining diagonal supplies a one-dimensional pivot.
- Symmetric permutations preserve inertia.
- An all-zero diagonal with a nonzero off-diagonal entry \(b\) admits the implemented row-and-column addition, producing \(2b\).
- A wholly zero remaining block contributes precisely its dimension to nullity.

The sign calculation at line 380 is correct. If \(\Delta_k\) denotes the current signed leading minor, the corresponding ordinary elimination pivot has sign

\[
\operatorname{sgn}(\Delta_k\Delta_{k-1}).
\]

The previous minor must retain its sign, as the implementation does.

The Bareiss recurrence at lines 383–388 correctly updates the scaled Schur complement. Negative preceding pivots and exact divisibility are handled properly.

I additionally checked singular integer comparison points on \(C_8\), the theta graph above, and \(Q_{27,0}\) against characteristic-polynomial root counts.

### 4.3 Floating-point scope

The description **“zero-float C++ search” is literally inaccurate**.

The program contains double-precision Jacobi iterations, floating-point margin calculations, denominator selection, and floating-to-integer proposals.

Nevertheless, every successful spectral exclusion requires an integer-certified upper bound. A poor finite hint can retain an extra graph or prevent certification.

The correct description is **exact integer-certified pruning with untrusted floating-point proposals**.

The manuscript largely makes this distinction correctly.

### 4.4 Irrational comparison and negative sign trap

For an upper numerator \(U\), the required test is

\[
m-\frac UQ>2-\sqrt2.
\]

Put \(x=(2-m)Q+U\). The equivalent integer predicate is

\[
x\le0\quad\lor\quad x^2<2Q^2.
\]

Lines 425–427 implement exactly this condition.

The nonpositive branch is essential. Squaring a large negative value alone could incorrectly reject a valid inequality. I found no sign error.

### 4.5 Twin classes, canonicalization, and generation

**`norm`, lines 192–213.** Equal open-neighborhood masks imply independent twins. Removing the redundant column and relocating the last class preserves adjacency and multiplicity.

**`canon`, lines 225–295.** Refinement collisions can cause additional branching. The complete weighted adjacency key prevents accidental identification of nonisomorphic graphs. The skipped individualization branches correspond to genuine transposition automorphisms.

**`dec`, lines 296–306.** Partial final bytes and the extra zero byte for byte-aligned adjacency lengths are handled correctly.

**`children`, lines 511–539.** The two same-class cases are correct.

- Multiplicity two leaves the original singleton available as the second endpoint.
- Larger multiplicities require peeling a second singleton.

Distinct-class peeling and pendant attachment are also complete.

**`degreesOK`, lines 540–548.** Three copies of a repeated degree suffice to recover the largest three degrees.

**Initialization.** `W` objects are value-initialized or copied from initialized objects. Color arrays and counters are initialized. Unused `Big` limbs need not be initialized because the custom copy operations access only live limbs, subject to the separate self-assignment correction.

**Parallelism.** I found no missing work, unsafe shared frontier mutation, or data race in the thread pools, bucket locks, local statistics, and final merging.

### 4.6 Split detection

The C++ code uses the Hammer–Simeone degree criterion. It does not explicitly enumerate induced \(2K_2,C_4,C_5\).

The zero-based condition `d[i] >= i` correctly implements the definition of \(w\).

I independently compared this criterion against actual induced-obstruction detection on every labelled graph of orders one through six. All 33,867 classifications agreed.

### 4.7 Incorrect maximum-class wording

Manuscript line 336 states that the number of classes never exceeds 12 during the search.

My independent replay found **14 classes among generated, degree-admissible children**. The recorded maximum of 12 concerns retained graphs.

A concrete \(m=14\) child has key

```text
0e0101010101010101010101010101000000104080804010060707
```

Its parent has 12 classes and 13 edges. The child is correctly pruned. Both dimensions are comfortably within `MAXC = 32`.

This is a reporting correction with no effect on completeness.

## 5. Audit of the mathematical proof

### Step 0 — PASS

The split-graph characterizations are correctly stated.

The three minimal obstruction gaps are

\[
1,\qquad 1,\qquad 3-\sqrt5.
\]

Each exceeds \(2-\sqrt2\).

The manuscript correctly recognizes that these values alone do not establish the theorem under extensions.

### Step 1 — PASS

Removing isolated vertices preserves the relevant spectrum and split status.

For disconnected graphs with two edge-containing components, the argument gives \(S_2\le m+2\), hence gap at least one.

The universal-vertex calculation gives

\[
\mathrm{gap}_2(K_1\vee H)=m(H)+1-\mu_1(H).
\]

The residual non-split graph has order at least four, so the cone identity is used within its valid range.

The non-split tree estimate in Lemma 3 is sound. Its neighbor-degree sum bound follows from acyclicity, and the convex endpoint estimate works from \(n=5\) onward.

**Small cases:** Connected graphs with \(m=1,2,3\) are split. At \(m=4\), the search has five retained connected graphs, two non-split. The disconnected obstruction \(2K_2\) is covered separately. A graph with \(d_3=0\) has at most two nonisolated vertices and is split.

### Step 2 — PASS

The two-hub classification is exhaustive.

The cubic and quartic are correct. Their residual root counts, trace identities, and leading-eigenvalue identifications hold for unbounded parameters.

In particular:

- \(a=c=0\) gives \(K_{2,t}\), with gap one.
- \(c=0,t=1\) gives a split tree.
- For \(a>0,c=0,t\ge2\), exactly two cubic roots exceed 2 and the remaining root belongs to \((0,1)\).
- For \(a,c,t\ge1\), the quartic has two roots corresponding to eigenvalues above 2, one in each remaining stated interval.

I checked all five printed interval bounds in Section 5.2 with rational outward rounding. They are valid, including the narrow final interval.

The special symmetric case \(a=c=1\) correctly separates into the two quadratic factors.

For \(Q_{p,0}\), the cubic becomes

\[
x^3-(n+3)x^2+(4n-2)x-2n.
\]

The bounded smallest root converges to \(2-\sqrt2\). The stated first correction \(1/(\sqrt2\,p)\) is also correct.

The induced \(C_4\) persists throughout the family, establishing the required sharpness sequence.

### Step 3 — PASS

#### Third degree cutoff

Choosing four external neighbors at each of three degree-six hubs is always possible. The seven neighborhood types encode every resulting subgraph.

The counts grouped by triple overlap are

\[
42,\ 23,\ 11,\ 4,\ 1.
\]

The Schur complement in (3.1) has the correct denominators and signs. Descartes counting applies exactly because its characteristic polynomial is real-rooted.

Appendix A executed successfully and returned

```text
81 1127
```

The independent characteristic-polynomial calculation also establishes the stronger bound \(m(H)-S_2(H)>0.74181\).

#### Second degree cutoff

The supplied proof of \(\mu_2\ge d_2\) is valid, including adjacent hubs.

The projection estimate gives

\[
P_{ii}\le\frac5{49},
\qquad
\operatorname{tr}(PL_e)\le\frac{20}{49}.
\]

Consequently,

\[
\mathrm{gap}_2(G)\ge\frac{29r}{49}
\ge\frac{29}{49}>2-\sqrt2
\]

when there is at least one residual edge.

There is no circular dependence on the desired non-split theorem.

#### First degree cutoff

The weighted row-sum estimate proves \(\theta\le16\). The resolvent estimate correctly uses

\[
q^TMq=d+e_B(N(v),B\setminus N(v))\le d+b.
\]

No factor of two is missing.

The large-\(b\) case explicitly controls the growing error term. The resulting lower bound increases with \(b\).

For small \(b\), the component and tree classification is complete. I checked the five-vertex estimate, both tridiagonal pivot sequences for \(P_4\), the one-marked-leaf \(P_3\), and the narrow star inequality.

The closest displayed generic star estimate remains valid:

\[
0.6972-0.1096=0.5876>2-\sqrt2.
\]

All three cutoffs are established.

#### Run cap

The distinction in Section 6.4 is correct. Degree bounds alone permit paths of arbitrary length.

The program requires an empty frontier and returns failure upon reaching a nonempty terminal level. The independently reproduced empty frontier at 43 establishes the effective edge bound.

### Step 4 — PASS

The within-class zero-sum eigenspaces have total dimension

\[
\sum_i(m_i-1)=n-c.
\]

Their orthogonal complement consists of class-constant vectors, on which \(L\) acts as the equitable quotient \(R\).

Together these account for the entire spectrum, including coincident eigenvalues and repeated degrees.

Keeping at most two copies of each repeated eigenvalue suffices for \(S_2\). The distinction between the nonsymmetric quotient and its symmetric similar representative is correct.

### Step 5 — PASS, including adversarial supergraph testing

This is the central pruning implication. It is sound without any assumption on split status.

For an arbitrary subgraph \(H\subseteq G\), extend \(H\) by isolates and let \(F\) contain exactly the remaining edges. Then

\[
L(G)=L(H)+L(F).
\]

Ky Fan subadditivity and the established \(k=2\) Brouwer theorem give

\[
\begin{aligned}
S_2(G)&\le S_2(H)+S_2(F)\\
      &\le S_2(H)+m(F)+3.
\end{aligned}
\]

Therefore

\[
\boxed{\mathrm{gap}_2(G)\ge m(H)-S_2(H).}
\]

The constant three is spent exactly once.

The argument allows:

- Additional vertices and arbitrary pendant extensions.
- Additional internal edges.
- Disconnected residual graphs.
- Edges sharing endpoints with \(H\).
- Changes in the two leading eigenspaces.
- Split intermediates and non-split descendants.

The only external spectral bound needed here is the established [Haemers–Mohammadian–Tayfeh-Rezaie \(k=2\) theorem](https://doi.org/10.1016/j.laa.2009.03.038).

A spanning-tree-first ordering provides the connected chain required for completeness. Ordered degree bounds are inherited by subgraphs.

I found no way to break Proposition 8 or Proposition 9.

### Step 6 — Mathematical PASS, source correction required

The independent enumeration confirms that every relevant branch terminates or satisfies the strict target inequality.

The remaining source-level defect is Section 3.1 of this report.

## 6. Boundary and minimum verification

### \(C_8\)

The spectrum gives

\[
S_2(C_8)=6+\sqrt2,
\qquad
8-S_2(C_8)=2-\sqrt2.
\]

The archived key is correct, the graph is retained, and its descendants are explored.

### All 421 ties

The strengthened independent algebraic checks establish equality for all 421 archived graphs. All 421 are non-split.

Their own Brouwer gaps are exactly

\[
5-\sqrt2,
\]

so they pose no direct threat to the theorem.

### Closest positive pruning margin

The \(m=19\) key is

```text
08010a01010101010100a67209
```

My high-precision rational enclosure gives

\[
0.000018973006170080
<
19-S_2-(2-\sqrt2)
<
0.000018973006170081.
\]

The independent full search confirms this is the closest positive pruning margin.

### Minimum retained non-split gap

The witness `041b0102010d` is \(Q_{27,0}\), at \(m=31\).

Its gap satisfies

\[
0.610054131486
<
\mathrm{gap}_2(Q_{27,0})
<
0.610054131487.
\]

The full replay independently isolated this witness as the retained minimum.

The manuscript correctly limits its finite-search minimum to retained graphs. The global infimum remains \(2-\sqrt2\).

## 7. Python and Lean scope

### Python

The checker uses snapshot-relative paths, integer arithmetic, and `Fraction`. I found no floating-point literals or unintended floating-point arithmetic.

The independent replay through \(m=9\), certificate hashes, witness checks, and boundary records are operational.

Two additional minor corrections are advisable:

- `enclose`, line 310, understates its maximum interval width. Padding by one grid point at both ends permits width \(6\cdot2^{-\mathrm{bits}}\) for the sum.
- `check_certificate` should compare both enclosure endpoints when claiming a two-sided margin interval. I independently checked the relevant bounds using both endpoints.

The exact-tie false positive identified earlier remains the substantive Python issue.

### Lean

Lean 4.37.1 accepted the file, including its axiom guards.

The conditional ordered-ring inequalities are meaningful, and the explicit multiplication-monotonicity assumption is valid over the reals.

The file establishes the described algebraic statements. It leaves the graph-theoretic reductions, general spectral theory, and exhaustive computation outside Lean. The manuscript accurately discloses that boundary.

## 8. Novelty assessment

| Contribution | Assessment |
|---|---|
| Ordinary Brouwer inequality | **N0** |
| Cone spectrum and join-gap arithmetic | **N0** |
| Strict positivity for individual non-split graphs | **N0** |
| \(Q_{p,0}\) family and characteristic polynomial | **N0** |
| Explicit limiting constant derived from that polynomial | **N1** |
| Quantitative degree reductions and proof organization | **N1** |
| Sharp uniform ordinary-Laplacian non-split lower bound at \(k=2\) | **N2 candidate** |

I checked the principal literature claims against the available primary texts.

- [Kothari–Tudose, Theorem 3.1](https://arxiv.org/html/2606.12197v1) states the ordinary inequality for every graph and admissible \(k\).
- [Cooper, Section 1](https://arxiv.org/html/2003.03447v1) gives the cone spectrum and partial-sum identity.
- [Zheng–Chang–Li, Lemma 3.3](https://link.springer.com/article/10.1186/s13660-015-0794-1) treats the extremal family and provides the polynomial from which the cubic follows.
- [Cui–Chen, Theorem 1.3](https://arxiv.org/html/2607.17293v1) characterizes ordinary equality through threshold graphs.
- [Yuan–Zhang, Remark 4.9](https://arxiv.org/html/2609.31355v1) establishes a uniform positive gap in the signless setting.

I located no earlier explicit proof of the claimed sharp ordinary-Laplacian constant. The N2 assessment remains provisional because the literature search cannot establish priority conclusively.

## 9. Final recommendation

**Minor, mandatory corrective revision before acceptance of the computational package.**

1. Remove the C++ self-copy undefined behavior.
2. Repair `exact_tie` and include the connected theta graph as a regression test.
3. Correct the maximum-class and interval-width descriptions.
4. Update the source hashes and regenerate the archived certificate.

The mathematical theorem has survived a substantially stronger check than the original numerical reproduction. In particular, the independent exact search confirms the strict lower bound, the empty frontier, the zero-margin cases, and the extremal retained witness.

**I found no fatal flaw. The remaining defects concern the submitted verification package and are locally repairable.**
