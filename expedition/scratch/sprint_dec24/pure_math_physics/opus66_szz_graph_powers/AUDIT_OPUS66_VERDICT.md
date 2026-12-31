# Independent mathematical and verification audit

## 1. OVERALL VERDICT — `PASS_WITH_FIXES`

**The central slow-factorial result survives adversarial examination.** The random 1-subdivision construction gives the claimed little-\(o\) labelled speed and matching neighbourhood-complexity lower bound for every fixed \(0<\varepsilon<1\).

I found a repairable mathematical error in Lemma 6, a minor domain omission in Lemma 4, and reproducibility defects in the verification infrastructure. I also obtained a counting obstruction that refutes the stronger fixed-\(r\) universality claim in the audit brief.

No files were created, modified, or deleted during this audit.

## 2. THEOREM-BY-THEOREM VERDICT

The manuscript numbers the requested Theorems 2 and 3 as Theorem 5 and Proposition 9, respectively.

| Result | Verdict | Novelty tag | Finding |
|---|---|---|---|
| Theorem 1(a) — lower bound | **PASS** | `N2_provisional` | First-moment argument works across all host scales and induced-subgraph sizes. Minor domain clarification needed. |
| Theorem 1(b) — upper bound | **PASS** | `N1` | Correct parameter optimization and constants. |
| Theorem 2 — Problem 8 | **DEFECT** | `N0` | Lemma 6 contains a false encoding assertion. A one-line repair restores the proof. |
| Theorem 3 — sharpness | **PASS** | `N1` | Proposition 9 is correct with its actual quantifiers. The stronger fixed-\(r\) interpretation is **REFUTED**. |
| Code and mutation suite | **DEFECT** | N/A | Reported counts reproduced independently, but two unmodified commands fail under read-only execution. Several mathematical checks have weak coverage. |

The novelty classifications are reasonable. `N2_provisional` remains provisional.

---

## 3. BLOCKERS

### B1 — Lemma 6 loses the distinction between distances zero and one

**Location:** `MANUSCRIPT.md:155–163`

The auxiliary graph uses levels \(1,\ldots,r\). The manuscript asserts that the trace of \((w,0)\) on \(A\times[r]\) determines the complete capped-distance function on \(A\).

This assertion is false.

**Minimal counterexample.** Take \(G=K_2\), with vertices \(x,y\), and \(A=\{x\}\). For every \(r\ge1\),

\[
d_r(x,x)=0,\qquad d_r(y,x)=1.
\]

Nevertheless, both auxiliary vertices have precisely the same trace,

\[
\{(x,1),\ldots,(x,r)\}.
\]

My independent enumeration found this encoding failure in **99,648 of 131,068** tested graph/set/radius instances.

**Required fix.** Restrict the encoding assertion to \(w\notin A\). For those vertices, every distance to \(A\) is positive, so the first occupied level recovers the distance, with an empty column representing \(r+1\).

The remaining vertices contribute at most \(|A|\) additional functions. Consequently,

\[
\left|\{d_r(w,\cdot)|_A:w\in V(G)\}\right|
\le (K_0r+1)|A|.
\]

This proves Lemma 6 with the corrected constant. Lemma 7 already selects representatives outside \(A\), so the rest of the induction works unchanged.

**Disposition:** Repair before release. The theorem itself remains valid conditional on the SZZ main theorem.

### B2 — Mutation and R4 commands cannot run in the stipulated read-only environment

**Locations:** `mutate_szz_powers.py:68–71,91–93` and `run_r4.py:69–79`

The mutation script explicitly creates a temporary directory inside the repository and writes mutant source files there.

The actual command failed with exit code 1 and `OSError: [Errno 30] Read-only file system`.

R4 subsequently attempted to parse the absent mutation JSON output and failed with `JSONDecodeError`, also exiting 1.

**Required fix.** Execute mutant source through standard input using an isolated interpreter, or another entirely in-memory implementation. R4 should validate subprocess completion and output before attempting JSON parsing.

I independently replayed the complete suite in memory and reproduced the stored receipt exactly. The underlying reported results are credible.

### B3 — The stronger fixed-\(r\) universality formulation is false

**Location:** `MANUSCRIPT.md:183–193`, compared with the audit brief.

The manuscript proves

\[
\forall\delta>0\;\exists r\ge2\;\exists\mathcal C.
\]

The brief asks about

\[
\forall\delta>0\;\forall r\ge2\;\exists\mathcal C.
\]

These statements differ materially.

In fact, I obtain the following necessary condition for universality at fixed \(r\):

\[
\boxed{\delta\ge \frac1{r-1}}.
\]

**Independent proof.** Suppose \(\mathcal C^{(r)}\) contains every graph. Consider all labelled graphs \(J\) on \(m\) vertices having \(b=\lceil m\log m\rceil\) edges.

For each \(J\), take a realization on \(m\) distinguished terminals in a member of \(\mathcal C\). Retain one shortest path per edge, then delete unnecessary nonterminals until the realization is inclusion-minimal. Heredity preserves membership in \(\mathcal C\).

The number \(s\) of retained nonterminals satisfies

\[
s\le(r-1)b.
\]

Every nonterminal is essential to some terminal pair, so it lies on every path of length at most \(r\) between that pair. An automorphism fixing all terminals must fix that nonterminal, since its position on a shortest path is determined by its distance from the first terminal.

Thus the \(s!\) labellings of the nonterminals are distinct. Different target graphs give disjoint families. Therefore,

\[
\binom{\binom m2}{b}
\le
\sum_{s=0}^{(r-1)b}
\frac{C^{m+s}((m+s)!)^{1+\delta}}{s!}.
\]

Taking logarithms, the left side is \((1-o(1))b\log b\). The right side has logarithm at most

\[
(\delta(r-1)+o(1))b\log b.
\]

The claimed condition follows.

For example, \(r=2,\delta=1/2\) is impossible.

Proposition 9 attains this threshold. Its actual statement passes. Any release claiming the stronger quantifiers must be corrected.

---

## 4. INDEPENDENT MATHEMATICAL RECONSTRUCTION

### 4.1 Source-definition audit

Let `TeX` denote `sources/arxiv_2611.15299/tex/main.tex`.

| Definition or attribution | Source lines | Result |
|---|---|---|
| Hereditary classes and labelled speed | `TeX:91–94,420–422` | Matches |
| Smallness | `TeX:112–114` | Matches |
| Neighbourhood traces | `TeX:125–139` | Matches exactly |
| Main linearity theorem | `TeX:146–161` | Matches |
| Slow-factorial propositions and open gap | `TeX:168–184` | Matches |
| Closed distance neighbourhoods | `TeX:289–299` | Matches |
| Powers and hereditary closure | `TeX:307–318` | Matches |
| Original lower-bound construction | `TeX:991–1027` | Correctly distinguished |
| Original upper-bound argument | `TeX:1030–1061` | Correctly identified |

In particular, SZZ uses **exactly** \(|A|=k\) and counts **all** \(v\in V(G)\), including vertices inside \(A\).

The extracted `main.tex` and the copy inside `src.bin` have identical SHA-256 digests.

### 4.2 Theorem 1(a) — all-scale hereditary speed

**Locations:** `MANUSCRIPT.md:52–120`

Write \(k\) for the induced graph's total order and \(n\) for the original random host's order.

For a fixed labelled ordered partition,

\[
k=a+b+b_1+b_0,
\]

the four parts represent original vertices and subdivision vertices of retained degrees two, one and zero.

The exact number of candidate encodings is bounded by

\[
\left(\binom a2\right)_b a^{b_1},
\]

where the falling factorial is zero when \(b>\binom a2\).

This correctly handles every induced subset.

- Degree-two vertices specify distinct endpoint pairs.
- Degree-one vertices specify only their retained endpoint.
- Isolated subdivision vertices require no adjacency data.
- Both sides of the bipartition are independent.

The potentially enormous number of choices of deleted endpoints does not increase the number of distinct labelled output graphs.

For each fixed encoding, realizability requires an embedding of its endpoint graph into some \(H_n\). Consequently, a sharper version of equation (1) is

\[
\begin{aligned}
\mathbb E|\mathcal C_k|
\le
\sum_{a+b+b_1+b_0=k}
&\binom{k}{a,b,b_1,b_0}
\left(\binom a2\right)_b a^{b_1}\\
&\cdot\min\left\{1,\sum_{\substack{n\in I\\n\ge a}}
(n)_a p_n^b\right\}.
\end{aligned}
\]

This upper bound covers small, comparable and arbitrarily large hosts simultaneously. The manuscript safely relaxes the falling factorials.

#### Case 1

With

\[
\theta=(1-\varepsilon)b-a,\qquad
\tau=\frac{\varepsilon(1-\varepsilon)}4,
\]

the identity \(2b-\theta=(1+\varepsilon)b+a\) is exact.

When \(\theta\le\tau b\),

\[
a\ge\tfrac34(1-\varepsilon)b,\qquad
\tau b\le\varepsilon a/3.
\]

Therefore,

\[
(1+\varepsilon)k-(2b+b_1)
\ge
\frac{2\varepsilon}{3}a+\varepsilon b_1+(1+\varepsilon)b_0
\ge c_0k,
\]

where the manuscript's constant

\[
c_0=\frac{2\varepsilon(1-\varepsilon)}{7-3\varepsilon}
\]

is correct. The resulting \(k^{-c_0k}\) saving absorbs \(e^{-6k}\) eventually.

#### Case 2

For feasible encodings, \(a\ge2\). Writing \(n=ay\) gives

\[
\log n\le\log a(1+\log_2 y).
\]

The manuscript's \(C_1\) is finite by exponential domination of polynomial growth. The remaining dyadic series is bounded by

\[
C_2=\frac1{1-2^{-\tau/2}}.
\]

This rigorously controls the entire \(n\gg k\) tail.

After normalization by \(k^{(1+\varepsilon)k}\), setting \(u=k-b\) and \(z=u\log k/k\) gives

\[
\log R\le
\log C_2+b\log(\gamma C_1/2)
+(1+\varepsilon)b\log z-\varepsilon zk.
\]

The relevant continuous maximum is exactly

\[
M=\max\left\{0,
(1+\varepsilon)
\left[\log\frac{1+\varepsilon}{\varepsilon}-1\right]\right\}.
\]

Choosing

\[
\gamma\le
\min\{1,2C_1^{-1}e^{-2(M+6)}\}
\]

works in both subcases.

The critical regime \(a\asymp k/\log k\) is covered by this optimization. There is no residual logarithmic loss.

Finally,

\[
4^k e^{-6k}k^{(1+\varepsilon)k}
\le
(4e^{-4})^k(k!)^{1+\varepsilon}
\le4^{-k}(k!)^{1+\varepsilon}.
\]

All constants and inequality directions check out.

#### Simultaneous existence

The Markov failure probabilities sum to

\[
\sum_{k\ge1}\frac{2^{-k}}4=\frac14.
\]

The edge-count failure probabilities satisfy

\[
\sum_{i\ge i_0}\frac{16}{\gamma2^i}
=\frac{32}{\gamma2^{i_0}}\le\frac14.
\]

Thus a **single infinite deterministic outcome** satisfying both families of requirements exists with probability at least \(1/2\).

The resulting hereditary class satisfies

\[
|\mathcal C_k|
\le4C\,2^{-k}(k!)^{1+\varepsilon}
=o((k!)^{1+\varepsilon}).
\]

No alteration, local lemma, or additional independence assumption is required.

### 4.3 Theorem 1(a) — neighbourhood lower bound

**Locations:** `MANUSCRIPT.md:116–126`

For \(H_m\sim G(m,p_m)\),

\[
\mathbb E e(H_m)
=\frac{\gamma}{2}(1-1/m)(m\log m)^{1+\varepsilon}.
\]

Every edge produces a unique subdivision vertex with a distinct two-element neighbourhood on the original branch set.

The full subdivision has exactly \(m+e(H_m)\) vertices. The speed proof already counts induced graphs by their total vertex count, so this larger ambient order causes no inconsistency.

For \(m\le k<2m\), pad the branch set to exactly \(k\) vertices. Previously distinct traces remain distinct by restriction.

Since \(m>k/2\) and \(\log m\ge\frac12\log k\),

\[
\nu_{\mathcal C}(k)
\ge\frac{\gamma}{8}(m\log m)^{1+\varepsilon}
\ge\frac{\gamma}{128}(k\log k)^{1+\varepsilon}.
\]

The constant \(1/128\) is valid.

### 4.4 Theorem 1(b) — matching upper bound

**Locations:** `MANUSCRIPT.md:132–138`

The ordered-tuple argument is injective because the fixed labels of \(A\) identify each representative through its trace.

For \(t=\lceil n\log n\rceil\) and \(N=n+t\),

\[
(|B|/2)^t\le K(N!)^{1+\varepsilon}.
\]

Taking roots yields

\[
|B|
\le 2K^{1/t}N^{1+\varepsilon}
N^{(1+\varepsilon)n/t}.
\]

The manuscript correctly uses \(K^{1/t}\le K\), \(N\le3n\log n\), and

\[
\frac{\log N}{\log n}\le2+\frac1e,
\qquad e^{2+1/e}<11.
\]

Consequently,

\[
|B|\le2K(33n\log n)^{1+\varepsilon}.
\]

The small-\(|B|\) case and the additional at most \(n\) internal traces are absorbed. The proof works for every fixed \(\varepsilon\ge0\).

**Verdict:** No hidden logarithmic factor.

### 4.5 Problem 8 — induction after B1

**Locations:** `MANUSCRIPT.md:144–179`

The capped-distance structures retain distances measured in the original host, correctly allowing paths through unselected vertices.

The fibre-partition bound follows from

\[
m!S(n,m)\le n!\binom{n-1}{m-1}.
\]

Hence the auxiliary hereditary class has speed at most

\[
n\,n!\,[2(r+1)c]^n,
\]

which is small.

The SZZ main theorem is invoked precisely here. I also reviewed its supporting argument in `TeX:427–982`, including its automorphism bounds, packing reduction, minimality conditions and extension count. I found no additional blocking error in that dependency.

After B1, the representative count is linear. The distance-\((r+1)\) decoder is correct, and distinct representative functions guarantee all \(s!\) labellings are distinct.

Therefore,

\[
|\mathcal D_{r+1,n}|
\le n!(Kn+1)(2c)^{(K+1)n}.
\]

The polynomial factor is absorbed into the exponential constant. The induction and Corollary 8 follow.

### 4.6 Proposition 9 — subdivision sharpness

**Locations:** `MANUSCRIPT.md:183–195`

An \(\ell\)-subdivision of a graph with \(v\) vertices and \(e\) edges has precisely \(v+\ell e\) vertices.

Distances between original vertices multiply by \(\ell+1\). Thus the \((\ell+1)\)-st power induced on those vertices recovers the original graph exactly.

For a retained \(N\)-vertex graph, deleting one terminal edge from every complete subdivided path leaves a forest. Partial path segments cannot connect two retained branch vertices.

The forest count follows by adding a new root adjacent to a canonically chosen vertex in each component and applying Cayley's formula.

Consequently,

\[
|\mathcal S_{\ell,N}|
\le2^N(N+1)^{N-1}N^{N/\ell}
\le C^N(N!)^{1+1/\ell}.
\]

Taking \(\ell=\lceil1/\delta\rceil\) and \(r=\ell+1\) proves the manuscript's claim.

---

## 5. WARNINGS

### W1 — Explicitly discard impossible partitions

**Location:** `MANUSCRIPT.md:68–70,92–98`

The implication \(b\ge1\Rightarrow a\ge2\) requires a feasible injection.

For example, \(\varepsilon=1/2,a=1,b=3\) enters Case 2. The numerical expression \(X\) in (1) is positive, whereas (4) contains \(\log1=0\).

The actual partition contributes zero graphs. Explicitly discard \(b>\binom a2\) before defining \(X\). This removes the formal exception without changing the theorem.

### W2 — Clarify the meaning of the extremal claim

**Locations:** `MANUSCRIPT.md:40–44`, `REPORT.md:9–14`

The lower bound permits an unspecified finite multiplicative speed constant. It does not establish attainability for every prescribed \(K\), particularly \(K=1\).

For sufficiently small \(\varepsilon\), \(6^{1+\varepsilon}<7\). The constructed class already contains seven labelled graphs on three vertices, so it cannot satisfy the exact \(K=1\) hypothesis in that regime.

State the optimal order for the asymptotic speed family \(O((n!)^{1+\varepsilon})\).

### W3 — Several finite tests are weak or vacuous

**Locations:** `verify_szz_powers.py:125–146,214–239,282–325,395–418`

- `auxiliary` checks functional dependence of a generated graph on its key. It never exercises the false trace-decoding assertion in B1.
- `forest_bound` uses sizes so small that even the class of **all graphs** satisfies its tested numerical inequality.
- The aggregate `closure` encoding inequality also exceeds the total number of graphs throughout its grid.
- `case_two` checks a surrogate exponential-factor inequality, without directly validating the complete \(\gamma,C_1,C_2\) argument.
- `dyadic_sum` samples integer logarithmic offsets, although \(n/a\) need not be a power of two.
- `exp_bounds` uses a valid tail estimate at its default 40 terms. Its stated general-purpose contract needs a lower bound on the number of terms.

I introduced six additional in-memory mutations. All six produced the original passing verifier JSON, including an identically empty auxiliary graph, a strict threshold replacing the inclusive threshold, removal of the degree-one counting factor, and an invalid exponential upper-bound routine.

The supplied 48-mutant result remains accurate. Its coverage is limited.

### W4 — Mutation child flags and failure handling

**Locations:** `mutate_szz_powers.py:69–81`, `run_r4.py:15,49–82`

The mutant child interpreters always receive `-I -B`. The outer optimized and warnings modes do not propagate automatically.

My additional replay propagated those flags and still passed.

The harness should also validate consistency between exit status and JSON status, handle malformed JSON explicitly, and pin the expected mutation inventory.

### W5 — Provenance and novelty

**Locations:** `MANUSCRIPT.md:7–24,142`, `REPORT.md:23–27,45–48`

I independently retrieved [GitHub issue #3658](https://github.com/1337isnot1337/solved-conjectures/issues/3658). Its December 27 sketch contains the essential representative, auxiliary-graph and factorial-division ideas. The `N0` attribution is honest.

The [SZZ paper](https://arxiv.org/abs/2611.15299) matches the local source and identifies the slow-factorial gap. Its `TeX:1071` also explicitly acknowledges an earlier random-subdivision idea. The potentially novel contribution is the sharp first-moment analysis and resulting bound.

I found no independently verified earlier matching result in the searches performed. Priority remains unconfirmed.

The claimed Zenodo tombstone is absent from `sources/`, and I could not independently retrieve its removal notice. Correct the file inventory and qualify that provenance claim.

---

## 6. INDEPENDENT CHECK RECEIPT

### Unmodified commands

Python version observed was 3.14.8. The workspace mount was confirmed read-only.

| Exact command | Exit | Observed result |
|---|---:|---|
| `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_szz_powers.py` | 0 | 17 checks, 234,755 cases |
| `PYTHONDONTWRITEBYTECODE=1 python3 -I -B mutate_szz_powers.py` | 1 | Read-only temporary-directory failure |
| `PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check` | 1 | JSON decoding failure following mutation failure |
| `sha256sum -c SHA256SUMS.txt` | 0 | All six files OK |

### Independently recomputed verifier counts

| Check | Cases | Check | Cases |
|---|---:|---|---:|
| decode | 167,008 | case_one | 32,608 |
| relabel | 2,048 | case_two | 6,777 |
| partitions | 1,830 | dyadic_sum | 2,002 |
| auxiliary | 4,032 | edge_moments | 518 |
| binomial_sum | 3,075 | traces | 6,420 |
| subdivision_power | 216 | upper_distinct | 2,368 |
| closure | 48 | falling | 2,400 |
| forest_bound | 58 | constants | 3,051 |
| first_moment | 296 | **Total** | **234,755** |

All 17 counts agree with `R4_RECEIPT.json:60–85`.

### In-memory mutation and R4 replay

I executed additional isolated `python3 -I -B -c` audit programs, substituting in-memory mutant transport for temporary files. Three complete parity replays succeeded, including propagated child interpreter flags and an alternative in-memory transport.

| Metric | Observed |
|---|---:|
| Semantic mutants killed | 30/30 |
| Pinned-count mutants killed | 17/17 |
| Manifest mutants killed | 1/1 |
| Total killed | **48/48** |
| Survived | 0 |
| Misattributed | 0 |
| Crashed | 0 |
| Bad anchors | 0 |
| Plain / optimized / warnings parity | PASS |
| Stored receipt comparison | Exact match |
| Stored checksum comparison | Exact match |
| Unknown-flag exits | 2 |

No floating-point arithmetic, complex arithmetic, assertion-dependent verifier checks, or unintended true division was found in the supplied programs.

### Additional independent mathematical checks

All successful checks below used integers, fractions or outward rational bounds for logarithms.

| Independent check | Result |
|---|---:|
| Partition-size tuples through \(k=64\) | 814,384 |
| Case 1 exponent checks | 3,561,198 passed |
| Case 2 logarithmic inequality checks | 443,803 passed |
| Large Case 2 checks through \(2^{180224}\) | 572 passed |
| Explicit constant thresholds across 99 rational \(\varepsilon\) values | 99 passed |
| Individual host-scale summand bounds | 11,840 passed |
| Direct induced-subset encodings | 11,610 passed |
| Corrected representative decoding, all choices tested | 374,328 pairs passed |
| Subdivision branch-distance checks | 4,396 passed |
| Forest deletion checks | 2,844,625 passed |
| Minimal realizations supporting B3 | 4,719 passed |

Independent unrestricted 1-subdivision closure counts for orders one through six were

\[
1,\quad2,\quad7,\quad38,\quad291,\quad2902.
\]

The first four sum to the verifier's pinned count of 48.

The final checksum rerun passed. No mutation directories or bytecode caches remained.

---

## 7. RELEASE RECOMMENDATION

**Retain the `N2_provisional` candidate.** Its principal proof is mathematically sound, including the difficult all-scale hereditary-speed estimate.

Before release, repair Lemma 6, explicitly exclude infeasible partitions, correct the reproducibility infrastructure, and preserve Proposition 9's actual quantifiers. The fixed-\(r\) obstruction above is an additional mathematical result worth separately reviewing.

**Final verdict: `PASS_WITH_FIXES`.**
