```text
VERDICT_K4: PASS_WITH_SCOPE_TIGHTENING | Exact certificate valid. Clarify normalization and symmetrization.
VERDICT_U2_STABILITY: PASS_WITH_SCOPE_TIGHTENING | Both constants valid. Equality classification follows.
VERDICT_U3_B25: PASS | Exact threshold, cycle normalization and trade-off verified.
P0 COUNT: 0 | No blocking mathematical defect in the supplied certificates.
P1.1 | Raw cut multipliers do not sum to one. Normalize with the correct root probabilities.
P1.2 | Pointwise negativity is false. Only the sum over 120 orderings has the certified sign.
P1.3 | Regularity alone admits bipartite counterexamples. Positive equality excludes them.
P1.4 | Separate N=0 from all probability, density and normalized stability statements.
P1.5 | JSON decoding permits floats and other malformed replacement certificate data.
P1.6 | Strengthen schema, dimensions, header, rank and exact-division validation.
P1.7 | The uniqueness kill gate is logically insufficient and uniqueness is now provable.
P1.8 | Restrict colour, spectral and numerical impossibility claims to the evidence supplied.
P2.1 | Distinguish target-centered mean square, variance, and the corrected degree functional.
P2.2 | Correct misleading docstrings, lens numbering and Ising energy normalization.
P2.3 | Separate independently verified results, historical scope and unverified discovery receipts.
```

# Independent mathematical referee report

**Overall recommendation:** Accept the three principal mathematical results, subject to the scope and verifier corrections below. The supplied certificates withstand independent exact checking. Moreover, the equality classification marked OPEN in the manuscript follows from an elementary shortest-odd-cycle argument combined with the certified regularity conclusion.

I found no P0 defect.

## 0. Audit methodology and independence

I inspected all three snapshot files without modifying them. I did not invoke the script's `main()`, which writes the JSON receipt.

Instead, I independently implemented the following checks in memory.

- Strict decoding of the four embedded payloads, including rejection of decimal numbers, nonfinite constants and duplicate JSON keys.
- Enumeration of labelled colourings by assigning the ten edges of \(K_5\) successively and testing completed triangles.
- Orbit reduction using independently constructed permutations of those ten coordinates.
- Positive definiteness by exact rational Schur complements, independently of the supplied fraction-free elimination.
- Exact rational rank calculations, reconstruction of the quadratic forms, and independent evaluation of the cut and square scores.
- Independent cycle-support enumeration and rational stability solves.
- Independent verification of all 19 screening results using variable elimination for the cut minimum and walk-reachability calculations for odd girth.

The main independent arithmetic check took approximately 2.1 seconds. The additional kernel and graph-screening check took approximately 0.8 seconds. These checks remained comfortably within the requested compute budget.

I also consulted the actual Lean source associated with `math0#309` for the five-cycle normalization.

### Snapshot integrity

Both file hashes agree with the manuscript.

| File | SHA-256 |
|---|---|
| `probe_erdos23_neighbors.py` | `37f1795130848899037a7d41cbb537c644174c5368c034fc628e4fb7f5539fb5` |
| `ERDOS23_NEIGHBORS_CERT.json` | `3811c260df8d098479afebe0d557dbb8ee3fa10fce732bee2671cbdca4826f04` |

All four embedded certificate hashes also matched their reported values.

The small JSON file is a **verification receipt**. The actual certificate data are embedded in the Python file. The independent audit operated on those embedded data.

---

# 1. Audit of \(k=4\)

## 1.1 Graph-to-colour reduction

**Verdict: Sound for every finite simple graph, with the empty graph handled separately.**

Let \(G=(V,E)\), \(N=|V|>0\), and suppose \(G\) has no odd cycle of length less than nine.

Define \(c(u,v)\) to be the shortest positive walk length joining \(u,v\) when that length belongs to \(\{1,2,3\}\), and zero otherwise.

This definition has the following essential properties.

1. \(c(u,v)=1\) if and only if \(uv\in E\).
2. A nonisolated vertex satisfies \(c(u,u)=2\).
3. An isolated vertex satisfies \(c(u,u)=0\).
4. Vertices in distinct components receive colour zero.
5. Concatenation of walks is valid even when sampled vertices coincide.

The forbidden unordered triples are exactly the seven used by the verifier.

| Triple | Reason for exclusion |
|---|---|
| \(011\) | A two-step walk contradicts colour zero. |
| \(012\) | A three-step walk contradicts colour zero. |
| \(111\) | Closed odd walk of length three. |
| \(113\) | Closed odd walk of length five, also a shorter alternative walk. |
| \(122\) | Closed odd walk of length five. |
| \(133\) | Closed odd walk of length seven. |
| \(223\) | Closed odd walk of length seven. |

Every closed odd walk contains an odd cycle of at most its length. This follows by splitting at a repeated vertex and retaining an odd closed subwalk until a simple odd cycle remains.

Consequently, the forbidden-triple reduction is valid with repeated sampled vertices. It does not require injective embeddings, connectedness, positive minimum degree or asymptotic limiting arguments.

The colour matrices used by the verifier have zero matrix diagonals because those entries represent a position paired with itself. Distinct sampled positions containing the same graph vertex still receive their actual positive-walk colour. This distinction is correct.

### Empty graph

When \(N=0\), the unnormalized inequality reads \(0\leq0\) and is immediate. Sampling uniformly from \(V\), dividing by \(N^2\), and taking degree averages are undefined.

This is **P1.4**, a domain correction affecting the formulation of the proof and normalized corollaries.

## 1.2 Completeness of the finite pattern universe

**Verdict: Independently verified.**

There are \(4^{10}=1,048,576\) unrestricted labelled four-colour assignments to the ten pairs of five positions.

I generated the admissible assignments directly, without using the script's one-point extension or canonicalization routines.

| Quantity | Independent result |
|---|---:|
| Admissible labelled assignments | 59,417 |
| Orbits under \(S_5\) | 777 |
| Strictly negative orbits | 704 |
| Zero-score orbits | 73 |
| Distinct cycle-support orbits for \(C_9\) | 73 |
| Zero-score orbits outside cycle support | 0 |
| Cycle-support orbits outside zero-score set | 0 |

The last two results are set comparisons, stronger than matching cardinalities.

The manuscript's own `structures()` routine is also mathematically complete. The forbidden conditions are hereditary under deletion of positions. Each admissible colouring on \(m+1\) positions restricts to an admissible colouring on \(m\) positions. Relabel that restriction to a retained representative and extend by the actual incident colours of the remaining position. The exhaustive extension therefore reaches its orbit.

It is immaterial that some abstract admissible colourings might have no realization in an actual graph. Proving the inequality on this larger finite universe is sufficient.

### Cycle support

For \(C_9\), the colour as a function of cyclic displacement is

\[
(2,1,2,3,0,0,3,2,1).
\]

Translation symmetry allows the first sampled vertex to be fixed at zero. Enumerating the remaining four independently chosen vertices therefore covers the entire cycle support, including repetitions.

The independently obtained support is exactly the set of 73 zero orbits.

The corresponding independent \(k=3\) results were 7,159 labelled assignments, 127 orbits and 32 tight cycle orbits.

## 1.3 Cut validity and normalization

**Verdict: The cut argument is valid. The raw weights require an explicit normalization explanation.**

Fix an ordered root triple \(R=(r_0,r_1,r_2)\) and a cut rule \(j\) applicable to its colour type \(t_j\).

For each actual graph vertex \(v\), independently choose its side with probability

\[
p_v=\frac{s_j(v)}2,\qquad s_j(v)\in\{0,1,2\}.
\]

The independent choices are made once per graph vertex. This qualification matters when sampled positions coincide.

For an edge \(uv\), the conditional probability of being monochromatic is

\[
p_up_v+(1-p_u)(1-p_v)
=
\frac{s_us_v+(2-s_u)(2-s_v)}4.
\]

Since every realization of this random cut leaves at least \(D_2(G)\) monochromatic edges, its conditional expected cost is also at least \(D_2(G)\).

Write

\[
A_j(x,y)=s_xs_y+(2-s_x)(2-s_y),
\qquad F=\frac{D_2(G)}{N^2}.
\]

For independent uniform \(x,y\),

\[
\mathbb E[\mathbf1_{xy\in E}A_j(x,y)\mid R]
=
\frac8{N^2}\mathbb E[\text{monochromatic edges}\mid R]
\geq8F.
\]

The factor eight consists of the factor four in the probability formula and the factor two from ordered edge sampling.

Thus the implemented row satisfies

\[
\mathbb E\left[
\mathbf1_{t_j}
\left(81\mathbf1_{xy\in E}A_j(x,y)-8\right)
\right]
\geq
8\Pr(t_j)(81F-1).
\]

This remains valid if a free vertex equals a root. If \(x=y\), the edge indicator vanishes.

### Actual multiplier audit

| Quantity | Independently verified |
|---|---:|
| Cut rows | 79 |
| Nonpositive multipliers | 0 |
| Invalid cut-state vectors | 0 |
| Raw multiplier sum \(L\) | 51,413,414,640 |
| Total multiplier on type \(222\) | 308,277,656 |
| Distinct three-root types | 13 |

**P1.1.** The raw multipliers do not sum to one.

This is harmless for a homogeneous certificate. Divide the entire certificate by \(L\) to obtain positive normalized cut coefficients \(\lambda_j/L\).

For the stronger interpretation as an actual weighted average of applicable random cuts, the relevant normalizer is

\[
Z(G)=\sum_j\lambda_j\Pr(t_j).
\]

Whenever \(Z(G)>0\), the cut mixture has weights

\[
w_j(G)=\frac{\lambda_j\Pr(t_j)}{Z(G)},
\qquad
\sum_jw_j(G)=1.
\]

Within each rule, the roots are sampled conditionally on its type. Every such expected normalized cost is at least \(F\).

The manuscript's informal weighted-average explanation should specify this conditioning.

There is no missing normalization factor in the implemented inequality.

## 1.4 Exact positive semidefiniteness

**Verdict: All 14 blocks independently pass.**

For each retained block, the quadratic form is

\[
H_b=R_bP_bR_b^{\mathsf T}.
\]

I independently checked symmetry and performed exact rational successive Schur complementation on every \(P_b\), verifying strictly positive pivots throughout. I also checked full column rank of each \(R_b\).

| Block | Flag dimension | Exact rank | \(P_b\) positive definite |
|---:|---:|---:|---|
| 0 | 39 | 39 | Yes |
| 1 | 22 | 21 | Yes |
| 2 | 31 | 30 | Yes |
| 3 | 36 | 36 | Yes |
| 4 | 21 | 20 | Yes |
| 5 | 24 | 23 | Yes |
| 6 | 27 | 26 | Yes |
| 7 | 34 | 34 | Yes |
| 8 | 13 | 11 | Yes |
| 9 | 18 | 17 | Yes |
| 10 | 22 | 18 | Yes |
| 11 | 28 | 27 | Yes |
| 12 | 29 | 28 | Yes |
| 13 | 26 | 25 | Yes |

In particular, the manuscript's list of ranks is correct.

The distinction between \(P_b\) and \(H_b\) matters. All 14 coefficient matrices \(P_b\) are positive definite. Several of the resulting matrices \(H_b\) are singular positive semidefinite matrices.

### Why the square expectations are nonnegative

For a three-root type \(t\), let \(d_R\) be the conditional probability vector of the flag of a uniformly sampled free vertex.

Then

\[
\mathbb E[H_b(f(x),f(y))\mid R]
=d_R^{\mathsf T}H_bd_R\geq0.
\]

For the one-root block, condition only on \(r_0\). The pairs \((r_1,r_2)\) and \((x,y)\) are independent and identically distributed. The same quadratic-form argument applies, including the sorting of the two root-to-free colours.

No finite-population correction is needed. Sampling with replacement is fundamental to this exact factorization.

## 1.5 Slack and the 120-ordering issue

**Verdict: The symmetrized inequalities pass exactly. The distinction from an individual ordering is essential.**

Let \(\phi(g)\) denote the score of a single ordering and define

\[
\Phi_\Sigma(g)=\sum_{\pi\in S_5}\phi(\pi g).
\]

My independent evaluation gave

\[
\max_{\Phi_\Sigma(g)\ne0}\Phi_\Sigma(g)
=
-10,123,179,192.
\]

Every one of the 777 symmetrized scores is nonpositive.

However, the independent evaluation also found

\[
\max_g\phi(g)=2,110,568,113,784>0.
\]

Even more decisively, **72 of the 73 tight cycle orbits have a positive individual ordering**.

For \(k=3\), the corresponding figures are 31 of 32 tight orbits and a maximum individual score of \(416,377,175,897\).

This establishes **P1.2** directly. Any assertion that the unsymmetrized score is pointwise nonpositive is false.

The actual proof survives because the five samples are exchangeable:

\[
\mathbb E[\Phi_\Sigma]
=
120\mathbb E[\phi].
\]

Consequently,

\[
\mathbb E[\phi]\leq0.
\]

The manuscript's equality-support argument must likewise invoke the nonpositive symmetrized score.

## 1.6 Final deduction and sharpness

Let \(Q\) be the total expected square contribution. The preceding calculations give

\[
0\geq\mathbb E[\phi]
\geq Q+8Z(G)(81F-1),
\qquad Q\geq0.
\]

Suppose \(F>1/81\). Then \(G\) has an edge. In particular, some vertex \(v\) is nonisolated.

The root event

\[
(r_0,r_1,r_2)=(v,v,v)
\]

has probability \(N^{-3}>0\) and type \(222\). That type carries positive multiplier. Hence \(Z(G)>0\), giving a contradiction.

This proves

\[
\boxed{D_2(G)\leq N^2/81.}
\]

The sharpness construction in the manuscript is correct. In a balanced blow-up with nine parts of size \(m\), the cycles indexed by \((a,b)\in\mathbb Z_m^2\) use part indices

\[
a,b,a,b,a,b,a,b,a+b.
\]

Every consecutive pair of indices determines \((a,b)\), including the two joins involving \(a+b\). Thus the \(m^2\) odd cycles are edge-disjoint. At least \(m^2\) edges must be deleted, and deleting one complete join suffices.

This proof uses no division in \(\mathbb Z_m\), so composite \(m\) causes no difficulty.

## 1.7 Verifier hardening

### P1.5. JSON parsing and payload replacement

The supplied payloads passed independent strict decoding.

- No decimal or exponent-form JSON numbers.
- No nonfinite JSON constants.
- No duplicate object keys.
- No Boolean substitutions for integer data.
- All numerical certificate entries are integers.

The current `load()` function nevertheless uses unrestricted `json.loads(raw)`.

If someone replaces both a payload and its associated digest, the verifier can accept JSON floating-point values into arithmetic that was intended to be exact. A syntactic scan for floating-point literals in the Python source does not exclude that possibility.

The embedded hash protects integrity relative to the embedded digest. It does not establish authenticity against a replacement of both.

Recommended hardening includes explicit rejection through `parse_float`, `parse_constant`, duplicate-key detection and recursive exact-type validation using `type(x) is int` where integer data are required.

This is a verifier-hardening finding. It does not compromise the supplied integer certificates.

### P1.6. Structural and arithmetic validation

The current verifier should additionally enforce the following conditions explicitly.

1. Exact square dimensions of every \(P\), including row lengths.
2. Consistency of `info`, `types`, `flags`, `keep`, `P` and `R`.
3. Unique and in-range retained block indices.
4. Unique, valid flag codes with the intended dimensions.
5. Exactly one one-root block for the cycle certificates.
6. Valid cut references and accounting for every declared multiplier.
7. Exact expected headers, including `ncol`, `inv`, `kap` and the claimed trade-off coefficient.
8. Full column rank of every \(R\) whenever reporting its column count as the rank.
9. Divisibility checks before the fraction-free elimination's `//` operations.

The Bareiss-style fraction-free elimination is mathematically valid on the supplied symmetric integer matrices with positive leading pivots. Explicit remainder checks would improve robustness against malformed replacements and future implementation mistakes.

The script's reported acceptance of a small diagonal perturbation is mathematically plausible. A certificate verifier should accept alternative valid certificates. I did not independently replay the particular historical perturbation experiments.

---

# 2. Audit of U-2 and equality classification

## 2.1 Exact degree stability

**Verdict: Both stated constants are valid, including for finite graphs sampled with replacement.**

Set \(n\in\{7,9\}\), and write

\[
F=\frac{D_2(G)}{N^2}=\frac{1-\varepsilon}{n^2}.
\]

By the corresponding theorem, \(0\leq\varepsilon\leq1\).

For a fixed root vertex \(v\), let \(d_v\) be the conditional one-root flag probability vector obtained from two independently uniform vertices.

If the flag code corresponds to \((p,q,h)\), define

\[
u_{pqh}=n(\mathbf1_{p=1}+\mathbf1_{q=1})-4.
\]

The sorting of \(p,q\) preserves their sum of indicators. Therefore,

\[
u^{\mathsf T}d_v
=
2n\frac{\deg(v)}N-4.
\]

This identity is exact. In particular, sampling a free point equal to the root contributes no adjacency indicator, exactly as required in a simple graph.

Write the one-root form as

\[
H=RPR^{\mathsf T}.
\]

The certificate establishes that \(Rw=u\). Put

\[
K_0=w^{\mathsf T}P^{-1}w.
\]

The positive-definite Cauchy-Schwarz inequality yields

\[
\begin{aligned}
(u^{\mathsf T}d_v)^2
&=(w^{\mathsf T}R^{\mathsf T}d_v)^2\\
&\leq
(w^{\mathsf T}P^{-1}w)
(d_v^{\mathsf T}RPR^{\mathsf T}d_v)\\
&=K_0d_v^{\mathsf T}Hd_v.
\end{aligned}
\]

Meanwhile, the certificate inequality implies

\[
0\geq\mathbb E[\phi]
\geq Q-8\varepsilon Z(G).
\]

All square contributions are nonnegative. Since \(Z(G)\leq L=\sum_j\lambda_j\),

\[
\mathbb E_v[d_v^{\mathsf T}Hd_v]
\leq8L\varepsilon.
\]

Combining the two estimates and dividing by \(4n^2\) gives

\[
\boxed{
\mathbb E_v\left[
\left(\frac{\deg(v)}N-\frac2n\right)^2
\right]
\leq
\frac{2LK_0}{n^2}\varepsilon.
}
\]

### Independent exact arithmetic

I solved both linear systems independently using rational elimination, checked every equation \(Rw=u\), and obtained the following exact enclosing intervals by integer flooring at resolution \(10^{-6}\).

| Quantity | \(n=7\) | \(n=9\) |
|---|---:|---:|
| One-root flag dimension | 13 | 26 |
| One-root rank | 12 | 25 |
| Raw multiplier sum \(L\) | 5,597,318,920 | 51,413,414,640 |
| Lower bound on \(2LK_0/n^2\) | 649.674310 | 2941.048854 |
| Strict upper bound | 649.674311 | 2941.048855 |
| Certified integer ceiling | **650** | **2942** |

I also independently checked that the respective cycle density vectors lie in the kernels of \(R^{\mathsf T}\).

The two advertised inequalities follow exactly.

### P2.1. Terminology and scaling

The proved quantity is the mean-square deviation from the prescribed target \(2/n\). Ordinary variance around the actual mean is bounded above by that quantity:

\[
\operatorname{Var}\left(\frac{\deg(v)}N\right)
\leq
\mathbb E\left[
\left(\frac{\deg(v)}N-\frac2n\right)^2
\right].
\]

For unnormalized degree variance the right side must be multiplied by \(N^2\).

The code comment describing the degree functional also needs its scale made explicit. The implemented integer vector evaluates to \(2n\deg(v)/N-4\).

The implemented calculation uses the correct scale.

## 2.2 What equality already establishes

Suppose \(N>0\) and

\[
D_2(G)=\frac{N^2}{n^2}.
\]

Then \(\varepsilon=0\), so the degree mean square vanishes. Every vertex has positive sampling probability, yielding

\[
\deg(v)=\frac{2N}{n}
\quad\text{for every }v.
\]

Moreover,

\[
0\geq\mathbb E[\phi]\geq Q\geq0.
\]

Thus \(\mathbb E[\Phi_\Sigma]=0\). Since every symmetrized score is nonpositive and every ordered graph five-tuple has positive probability, every five-tuple belongs to the certified cycle support.

Both conclusions are valid.

The first conclusion, together with nonbipartiteness, already suffices to classify equality.

## 2.3 Does regularity alone force a balanced cycle blow-up?

**No. This is P1.3.**

Under the usual convention that bipartite graphs have infinite odd girth, there are immediate counterexamples for both values of \(n\).

For instance, take \(N=2n\) and construct a bipartite graph with parts

\[
A=B=\mathbb Z_n,
\]

using separate copies of \(\mathbb Z_n\). Join \(a_i\) to \(b_i,b_{i+1},b_{i+2},b_{i+3}\), with subscripts modulo \(n\).

This graph is simple, connected, bipartite and 4-regular. It satisfies

\[
4=\frac{2N}{n}.
\]

It has no odd cycle, and it cannot be a balanced blow-up of the odd cycle \(C_n\).

Thus even adding connectedness does not rescue the regularity-only implication.

For equality in the bipartization bound, this obstruction disappears because

\[
D_2(G)=N^2/n^2>0
\]

forces \(G\) to be nonbipartite.

## 2.4 Independent rigidity theorem

**Theorem.** Let \(n\geq5\) be odd. Let \(G\) be a finite, nonbipartite simple graph on \(N>0\) vertices with odd girth at least \(n\). If every vertex has degree \(2N/n\), then \(G\) is a balanced blow-up of \(C_n\).

In fact, the proof only needs minimum degree at least \(2N/n\).

### Step 1. Choose a shortest odd cycle

Let

\[
C=c_0c_1\cdots c_{\ell-1}c_0
\]

be a shortest odd cycle. Then \(\ell\geq n\).

The cycle is induced. Any chord splits it into two cycles, exactly one of which is odd, and both are shorter than \(\ell\).

Each vertex of \(C\) consequently has exactly two neighbours on \(C\).

### Step 2. Every vertex has at most two neighbours on \(C\)

Take \(x\notin C\) adjacent to two distinct cycle vertices.

The two arcs between these neighbours have opposite parity because \(\ell\) is odd. Let the odd arc have length \(s\).

Adding the two edges through \(x\) creates an odd cycle of length \(s+2\). Minimality gives

\[
s+2\geq\ell.
\]

The complementary even arc has length at most two. Its endpoints are distinct, so its length is exactly two.

Therefore **any two neighbours of \(x\) on \(C\) must be separated by cyclic distance two**.

There cannot be three such neighbours. Relative to one of them, the other two would have indices \(+2\) and \(-2\). Those two are separated by four modulo \(\ell\), which cannot be congruent to \(2\) or \(-2\) for odd \(\ell\geq5\).

Thus, for every \(x\in V(G)\),

\[
|N_G(x)\cap V(C)|\leq2.
\]

This includes cycle vertices by the induced-cycle observation.

### Step 3. Double-count incidences with the cycle

Count ordered incidences \((c,x)\) where \(c\in V(C)\) and \(cx\in E(G)\). We obtain

\[
\ell\frac{2N}{n}
\leq
\sum_{c\in V(C)}\deg(c)
=
\sum_{x\in V(G)}|N_G(x)\cap V(C)|
\leq2N.
\]

Since \(N>0\),

\[
\ell\leq n.
\]

Together with \(\ell\geq n\), this gives

\[
\ell=n.
\]

Every inequality in the incidence count is equality. In particular, every vertex of \(G\) has exactly two neighbours on \(C\).

This immediately rules out any separate component. Every vertex is adjacent to the selected cycle.

### Step 4. Partition into the cycle classes

For \(i\in\mathbb Z_n\), define

\[
A_i=
\{x:N_G(x)\cap V(C)=\{c_{i-1},c_{i+1}\}\}.
\]

The preceding argument proves that these classes partition \(V(G)\).

Each class is nonempty because \(c_i\in A_i\).

Each \(A_i\) is independent. Two adjacent vertices in the same class would form a triangle with their common neighbour \(c_{i-1}\).

### Step 5. Edges only join consecutive classes

Suppose \(x\in A_i\), \(y\in A_j\), and \(xy\in E(G)\).

For every choice of signs \(\sigma,\tau\in\{-1,1\}\), there is a walk of length three

\[
c_{i+\sigma},x,y,c_{j+\tau}.
\]

Let \(e\) be the even arc length on \(C\) between its endpoints, allowing \(e=0\) when the endpoints coincide.

Combining the walk with that even arc gives a closed odd walk of length \(3+e\). Therefore

\[
3+e\geq n.
\]

The complementary odd arc, for distinct endpoints, has length at most three. Coincident endpoints would give a forbidden closed walk of length three.

Consequently each of the differences

\[
j-i,\qquad j-i-2,\qquad j-i+2
\]

must belong modulo \(n\) to

\[
\{-3,-1,1,3\}.
\]

For \(n=7\) or \(9\), the only possible values of \(j-i\) are \(1\) and \(-1\). The same conclusion holds for odd \(n\geq5\), with the small case \(n=5\) checked directly.

For clarity, when \(n=7\) or \(9\), if \(j-i=3\), choosing the endpoint difference \(5\) violates the allowed set. If \(j-i=-3\), the difference \(-5\) violates it. The two remaining possibilities are consecutive classes.

Hence

\[
E(G)\subseteq
\bigcup_{i\in\mathbb Z_n}E(A_i,A_{i+1}).
\]

The use of closed walks makes this argument valid even when \(x\) or \(y\) lies on \(C\).

### Step 6. All classes have equal size and all joins are complete

Write \(a_i=|A_i|\).

For every \(x\in A_i\),

\[
\frac{2N}{n}\leq\deg(x)\leq a_{i-1}+a_{i+1}.
\]

Sum over the class indices, choosing one vertex in each nonempty class:

\[
2N
\leq
\sum_i(a_{i-1}+a_{i+1})
=2N.
\]

Therefore

\[
a_{i-1}+a_{i+1}=\frac{2N}{n}
\quad\text{for every }i.
\]

Moreover, every vertex must be adjacent to every vertex available in its two neighbouring classes. All consecutive joins are complete.

Subtracting the equations for \(i\) and \(i+2\) gives

\[
a_{i-1}=a_{i+3}.
\]

Thus \(a_i=a_{i+4}\) cyclically. Since \(n\) is odd, \(\gcd(4,n)=1\), and every class has the same size.

It follows that

\[
a_i=\frac Nn
\quad\text{for all }i.
\]

This proves the rigidity theorem. \(\square\)

## 2.5 Equality classification for the certified theorems

Combining certified regularity, positive equality and the independent rigidity theorem gives the following complete classification.

> For \(n\in\{7,9\}\), every nonempty finite simple graph of odd girth at least \(n\) satisfies
> \[
> D_2(G)=N^2/n^2
> \]
> if and only if \(G\) is a balanced blow-up of \(C_n\).

The reverse implication follows from the edge-disjoint-cycle construction.

In particular, equality requires \(n\mid N\).

### Adversarial checks against exceptional examples

| Candidate | Resolution |
|---|---|
| \(N=0\) | Unnormalized equality holds trivially. Exclude from the nonempty classification or permit zero-size parts by convention. |
| \(C_7\sqcup C_7\) | Degree two, whereas \(2N/7=4\). It fails regularity at the required scale. |
| Two disconnected regular nonbipartite components | Impossible by equality in the cycle-incidence count. |
| Petersen graph | Odd girth five, so excluded from both hypotheses. |
| Bipartite regular examples | Genuine counterexamples to regularity alone. Their \(D_2\) is zero. |
| Unequal cycle blow-up | The class-size recurrence forces equality of all sizes. |
| Missing edges between neighbouring classes | The saturated degree inequalities force every such edge to exist. |

**The manuscript can remove its OPEN designation for exact equality uniqueness.** Quantitative edit-distance stability remains a separate question. The degree mean-square calculation alone does not establish that stronger assertion.

---

# 3. Audit of U-3

## 3.1 Exact five-cycle normalization against `math0#309`

**Verdict: The improvement factor \(120/101\) is genuine.**

I checked the earlier Lean theorem directly in [Erdos23EndToEnd.lean at commit 1b0c483](https://github.com/Foundation-0/math0/blob/1b0c483/studies/erdos23-odd-girth-7-sharp/Erdos23EndToEnd.lean).

The public theorem uses

\[
60000\,\operatorname{countC5}(G)\leq N^5.
\]

The Lean source explicitly relates the ordered count to the once-per-cycle count by

\[
\operatorname{orderedC5}(G)
=
10\,\operatorname{countC5}(G).
\]

Its intermediate ordered-count hypothesis is

\[
6000\,\operatorname{orderedC5}(G)\leq N^5.
\]

The new certificate uses the ordered-walk denominator 5050.

For every triangle-free simple graph, a closed walk of length five must traverse five distinct vertices before returning to its start. Otherwise splitting at a repeated vertex would produce a shorter odd closed walk, necessarily containing a triangle or a loop.

Each unoriented five-cycle contributes five starting positions and two orientations.

Hence

\[
W_5
:=
\Pr(v_0v_1,v_1v_2,v_2v_3,v_3v_4,v_4v_0\in E)
=
\frac{10\#C_5}{N^5}.
\]

The new condition

\[
W_5\leq\frac1{5050}
\]

is therefore precisely

\[
\boxed{\#C_5\leq\frac{N^5}{50500}.}
\]

The relative increase over the earlier threshold is

\[
\frac{1/50500}{1/60000}
=
\frac{60000}{50500}
=
\frac{120}{101}
\approx1.1881188.
\]

There is no hidden factor-of-ten discrepancy.

## 3.2 Independent B25 certificate audit

The triangle-free three-colour lift forbids only \(111\) and \(011\).

Colour two continues to record a common neighbour. The additional triple \(122\) is permitted because five-cycles are permitted.

| Quantity | Independent check |
|---|---:|
| Admissible labelled patterns | 19,091 |
| Orbits | 279 |
| Cut rows | 14 |
| Raw cut multiplier sum | 49,900,330 |
| Positive-definite matrices | 9 |
| Matrix ranks | 20, 16, 22, 17, 24, 14, 18, 27, 15 |
| `kap` | 25 |
| `inv` | 5050 |
| \(\nu\) | 3,672,335 |
| Zero symmetrized scores | 0 |
| Largest symmetrized score | \(-2,736,240\) |

All nine matrices passed independent exact rational positive-definiteness tests.

In this certificate \(R\) is null, so the matrices themselves serve as the quadratic forms.

Let \(I_5\) denote the closed five-walk indicator for a single ordering. The additional score is

\[
\nu(1-5050I_5).
\]

When summed over the 120 permutations, this becomes

\[
\nu(120-5050w),
\]

where \(w\) is the number of permutations satisfying all five required adjacencies.

That is exactly the correction implemented in `theorem_b_plus()`.

Taking expectations gives

\[
0>
\mathbb E[\phi_{\mathrm{B25}}]
\geq
Q+8Z(G)(25F-1)+\nu(1-5050W_5).
\]

If \(F\geq1/25\) and \(W_5\leq1/5050\), every term on the right is nonnegative. This is impossible.

The certificate actually supplies the slightly stronger conclusion

\[
\boxed{
N>0,\quad
\#C_5\leq N^5/50500
\quad\Longrightarrow\quad
D_2(G)<N^2/25.
}
\]

The manuscript's non-strict conclusion is therefore valid.

Some B25 root types have zero cut mass. Unlike the cycle certificates, B25 does not require a strictly positive total cut mass to derive the contradiction, because its entire symmetrized score is strictly negative.

The maximum individual corrected score observed independently was \(5,181,527,096\). Once again, the negativity is a symmetrized statement.

## 3.3 Balanced \(C_5\) test

For a balanced \(C_5\) blow-up with part size \(m\),

\[
N=5m,\qquad \#C_5=m^5=\frac{N^5}{3125}.
\]

The ratio of the certified threshold to this extremal count is

\[
\frac{3125}{50500}
=\frac{25}{404}.
\]

This agrees with the manuscript. The strict B25 conclusion does not threaten sharpness of the unrestricted triangle-free conjecture because the balanced extremizer lies outside the certified range.

## 3.4 Independent trade-off certificate audit

Define

\[
S=\Pr\bigl[
xy\in E,\ 
N(x)\cap N(z)\ne\varnothing,\ 
N(y)\cap N(z)\ne\varnothing
\bigr],
\]

where \(x,y,z\) are independent uniform vertices.

In a triangle-free graph this is exactly the ordered colour event

\[
(c(x,y),c(x,z),c(y,z))=(1,2,2).
\]

My independent certificate checks gave the following results.

| Quantity | Independent result |
|---|---:|
| Orbits | 279 |
| Cut rows | 96 |
| Raw cut multiplier sum | 79,627,831 |
| Positive-definite matrices | 9 |
| Matrix ranks | 20, 15, 21, 16, 23, 12, 18, 23, 14 |
| Distinct unordered root types | 8 |
| Minimum adjusted multiplier \(\ell_0\) | 3,400,719 |
| Slope | \(2/5\) |
| Zero corrected orbits | 32 |
| Strictly negative corrected orbits | 247 |
| Largest strictly negative corrected score | \(-16,605,512\) |

All eight permissible unordered root types occur.

### Root-type normalization

For each represented ordered root type \(t\), write \(a_t\) for the number of distinct ordered variants of its unordered colour triple.

Exchangeability yields

\[
\Pr(t)=\frac{\Pr([t])}{a_t}.
\]

Let \(L_t\) denote its total cut multiplier. Then

\[
Z(G)=\sum_tL_t\Pr(t)
=
\sum_t\frac{L_t}{a_t}\Pr([t])
\geq\ell_0,
\]

where

\[
\ell_0=\min_t\frac{L_t}{a_t}.
\]

The independently computed positive value agrees with the code.

### The factor 30

For each three-subset of the five sampled positions, the probability of unordered colours \(122\) is \(3S\), since there are three disjoint possibilities for which pair is the edge.

There are ten three-subsets. Thus, writing \(n_{122}\) for their count,

\[
\mathbb E[n_{122}]=30S.
\]

The implemented correction

\[
960\cdot49\cdot\frac25\ell_0\frac{n_{122}}{30}
\]

therefore has expectation

\[
120\cdot8\cdot49\cdot\frac25\ell_0S.
\]

All factors are correct.

### Sign qualification

There is a small logical qualification needed in the code's explanatory comment.

Replacing \(Z(G)\) by its lower bound \(\ell_0\) inside

\[
8Z(G)(49F-1)
\]

is valid in the desired lower-bound direction when \(49F-1\geq0\).

If \(F\leq1/49\), the claimed trade-off holds immediately because \(S\geq0\). Otherwise, the multiplier substitution is justified and the certificate yields

\[
8\ell_0(49F-1)
\leq
8\cdot49\cdot\frac25\ell_0S.
\]

Dividing by the positive factor gives

\[
\boxed{
\frac{D_2(G)}{N^2}
\leq
\frac1{49}+\frac25S.
}
\]

This case distinction belongs under **P1.1**. It repairs an overbroad explanatory inequality without changing the theorem.

## 3.5 Consequences and interpretation

The manuscript's numerical consequences are exact:

\[
S\leq
\frac{1/25-1/49}{2/5}
=
\frac{12}{245}
\quad\Longrightarrow\quad
D_2(G)\leq N^2/25.
\]

For the balanced \(C_5\) blow-up, the first two sampled parts are adjacent with probability \(2/5\), and exactly one of the five parts is simultaneously at distance two from both ends. Therefore

\[
S=\frac25\cdot\frac15=\frac2{25}.
\]

Any universally valid slope \(\alpha\) must satisfy

\[
\alpha\geq
\frac{1/25-1/49}{2/25}
=\frac{12}{49}.
\]

The certified slope exceeds this floor by the factor

\[
\frac{2/5}{12/49}=\frac{49}{30}.
\]

Finally, the event defining a closed five-walk implies the projected common-neighbour event defining \(S\). Conversely, a positive occurrence of that common-neighbour event supplies a closed five-walk, hence a five-cycle in a triangle-free graph.

Thus both statements are correct:

\[
S=0\iff \#C_5=0,
\qquad
\frac{10\#C_5}{N^5}\leq S.
\]

The distinction between \(S\) and the five-cycle density is mathematically important and correctly recognized in the manuscript.

---

# 4. Audit of U-4

## 4.1 MaxCut, signed graphs and Ising normalization

The identity

\[
D_2(G)=|E(G)|-\operatorname{MaxCut}(G)
\]

is exact for every finite simple graph.

Any bipartite spanning subgraph admits a bipartition, so all its edges belong to a cut. Conversely, retaining all edges of a cut gives a bipartite spanning subgraph.

For the all-negative signed graph, violations are precisely same-side edges. Hence the frustration index is exactly \(D_2(G)\).

Under the Ising convention

\[
H(\sigma)=\sum_{uv\in E}\sigma_u\sigma_v,
\]

we have

\[
H(\sigma)=2M(\sigma)-|E|,
\]

where \(M(\sigma)\) is the number of monochromatic edges. Consequently,

\[
D_2(G)=\frac{\min_\sigma H(\sigma)+|E|}{2}.
\]

**P2.2.** The manuscript's phrase “ground-state defect” is accurate provided this shifted and scaled normalization is intended. The raw ground-state energy is generally different.

The implemented four-vertex test uses the correct identity.

## 4.2 Screening of named graphs

**Verdict: All 19 numerical rows independently reproduced.**

I reused the supplied graph constructors, inspected their definitions, and replaced both numerical evaluation algorithms with independent calculations.

The alternative cut algorithm eliminates binary variables by combining incident cost functions and minimizing over the removed variable. The alternative odd-girth calculation iterates exact-length walk-reachability sets and detects the first positive odd length returning to a starting vertex.

| Graph | \(N\) | Odd girth | \(D_2\) | Ratio to conjectured cap |
|---|---:|---:|---:|---:|
| \(C_5\) | 5 | 5 | 1 | 1 |
| Petersen | 10 | 5 | 3 | \(3/4\) |
| Clebsch | 16 | 5 | 8 | \(25/32\) |
| Möbius ladder \(M_8\) | 8 | 5 | 2 | \(25/32\) |
| \(C_{13}(1,5)\) | 13 | 5 | 6 | \(150/169\) |
| \(C_7\) | 7 | 7 | 1 | 1 |
| \(GP(7,2)\) | 14 | 5 | 4 | \(25/49\) |
| Möbius ladder \(M_{12}\) | 12 | 7 | 2 | \(49/72\) |
| \(C_{17}(1,4)\) | 17 | 5 | 8 | \(200/289\) |
| Coxeter | 28 | 7 | 6 | \(3/8\) |
| \(KG(7,3)\) | 35 | 7 | 10 | \(2/5\) |
| \(C_9\) | 9 | 9 | 1 | 1 |
| Möbius ladder \(M_{16}\) | 16 | 9 | 2 | \(81/128\) |
| \(C_{21}(1,8)\) | 21 | 7 | 6 | \(2/3\) |
| \(C_{25}(1,7)\) | 25 | 7 | 8 | \(392/625\) |
| \(GP(9,2)\) | 18 | 5 | 5 | \(125/324\) |
| \(GP(13,5)\) | 26 | 7 | 6 | \(147/338\) |
| \(C_{11}\) | 11 | 11 | 1 | 1 |
| Möbius ladder \(M_{20}\) | 20 | 11 | 2 | \(121/200\) |

The JSON screening table matched exactly, including all reduced fractions.

The supplied frontier dynamic program is also sound. Its state retains precisely the processed vertices still incident to unprocessed edges. When a new vertex receives a side, every edge to a processed neighbour is charged exactly once. Previously forgotten vertices cannot participate in any later edge charge.

The closest non-cycle in the screened list is indeed \(C_{13}(1,5)\), with ratio \(150/169\).

The conclusion is limited to the examined graphs and their uniform vertex weights.

## 4.3 Spectral and neighbourhood comparisons

For a \(d\)-regular graph, the least-eigenvalue bound gives

\[
D_2(G)\geq\frac{N(d+\lambda_{\min})}{4}.
\]

On an odd cycle \(C_n\),

\[
d=2,\qquad \lambda_{\min}=-2\cos(\pi/n).
\]

Consequently,

\[
\frac{D_2(C_n)}{n^2}
\geq
\frac{1-\cos(\pi/n)}{2n}.
\]

The three quoted polynomials for \(\cos(\pi/n)\) are correct, and their selected roots are isolated by the stated rational intervals.

The spectral values fall strictly below the true \(1/n^2\) for \(n=5,7,9\).

The neighbourhood cut on \(C_n\) places the two neighbours of a vertex on one side and the remaining vertices on the other. Exactly four cycle edges cross, leaving \(n-4\) monochromatic edges.

The normalized value is therefore

\[
\frac{n-4}{n^2}.
\]

It agrees with the truth at \(n=5\) and exceeds it at seven and nine.

One minor verifier improvement under **P1.6** is to compare the final upper rational bracket directly with the displayed rounded lower endpoint plus \(10^{-6}\). A small bracket width by itself does not logically rule out crossing a decimal rounding boundary.

## 4.4 Lower-colour obstruction

The stated witnesses are valid.

| Target \(k\) | Witness | New forbidden patterns |
|---:|---|---|
| 4 | \(C_7\) | \(133,223\) |
| 5 | \(C_9\) | \(144,234,333\) |
| 6 | \(C_{11}\) | \(155,245,335,344\) |

The witness satisfies the preceding level's shortest-walk colour rules. Its bipartization density is

\[
\frac1{(2k-1)^2},
\]

which exceeds the proposed target \(1/(2k+1)^2\).

**P1.8.** The demonstrated obstruction concerns the particular preceding-level colour semantics and constraints. It cannot establish a universal lower bound on the number of colours needed by every conceivable encoding, row system or proof.

The same caution applies to the order-six pseudo-distribution. The snapshot verifies the rational comparison

\[
\frac{3728561333}{80150983996}
>
\frac{93}{2000}
>
\frac1{25}.
\]

It does not contain the full earlier pseudo-distribution verification underlying the claimed obstruction. That provenance is appropriately external to this audit.

---

# 5. Audit of U-5

## 5.1 Proposed research directions

| Proposed direction | Referee assessment |
|---|---|
| Formalize \(k=4\) in Lean | Well motivated. The independently verified finite arithmetic supplies a concrete target. |
| Find a \(k=5\) certificate | Meaningful open direction within the supplied method. No such certificate appears in the snapshot. |
| Prove uniqueness of equality | Resolved above for \(n=7,9\). |
| Improve the trade-off slope | Meaningful. The balanced \(C_5\) lower bound \(12/49\) is rigorous. |
| Improve the five-cycle threshold | Meaningful. Current numerical discovery results cannot certify a ceiling. |

### P1.7. The uniqueness kill gate

The proposed gate says to stop if a twin-free graph other than \(C_n\) has all its five-point patterns in the cycle support.

That condition is insufficient to falsify uniqueness.

For example, \(K_2\) is twin-free under the usual equal-open-neighbourhood definition. Its entire with-replacement coloured pattern support occurs by sampling two adjacent vertices of \(C_n\).

Yet

\[
D_2(K_2)=0.
\]

Even if one chooses a twin convention that excludes this example, the logical difficulty persists. A necessary local support condition does not force the global equality assumptions.

An actual counterexample to uniqueness would have to satisfy the relevant extremal equality. The rigidity theorem eliminates that possibility for nonempty \(n=7,9\) instances.

## 5.2 Spectral cross-pillar claims

The manuscript correctly observes that the elementary least-eigenvalue bound fails to recover the sharp cycle value.

Some of the embedded JSON wording is stronger, suggesting that the comparison proves eigenvalue sums do not determine \(D_2\).

That inference is unsupported by the supplied calculation. A particular spectral inequality being non-sharp does not establish the impossibility of every spectral reconstruction or every spectral certificate.

This belongs under **P1.8**.

The proposed analogy with Brouwer-type spectral questions remains an interpretation. The exact reduction to MaxCut and signed frustration is considerably stronger and mathematically established.

The rejection of the weight-quantization analogy is reasonable. The three cut states encode probabilities. The certificate supplies no objective-preserving reduction to a quantized-weight optimization problem.

## 5.3 Numerical discovery versus exact obstruction

The recorded floating-point solver margins have the correct evidentiary status in most of the manuscript.

The negative numerical margins do not establish:

- Infeasibility of an entire row family.
- An exact threshold at \(1/50000\).
- Impossibility of the \(k=5\) bound.
- Optimality of the slope \(2/5\).
- Necessity of a particular number of sampled positions under every formulation.

A rigorous impossibility claim would require a verified separating object applicable to the precisely specified family, or an independent mathematical obstruction.

An exact pseudo-distribution blocking a particular \(k=5\) family would falsify sufficiency of that family. Its scope would depend on the exact constraints it covers.

## 5.4 Historical and bibliographic scope

The attribution to Erdős is supported by [Füredi and Simonovits, Conjecture 14.12](https://arxiv.org/pdf/1306.5167#page=84).

The survey states the conjecture for a number of vertices divisible by \(2k+1\). The snapshot proves an all-\(N\) formulation.

These formulations are compatible. One can replace every vertex of an arbitrary graph by \(2k+1\) independent twins and every original edge by a complete join. The odd-girth hypothesis is preserved and the bipartization number scales quadratically. The latter follows by randomly choosing one representative per part of an arbitrary cut for the lower bound and lifting an optimal original cut for the upper bound.

Thus divisibility is no obstruction to the intended general interpretation.

I verified the cited earlier Lean theorem's five-cycle normalization, but did not perform a fresh Lean kernel build or a comprehensive literature-priority search. The snapshot's novel numerical discovery history and historical tamper-test receipt also remain distinct from the independently replicated arithmetic.

This is **P2.3**.

## 5.5 Exposition and maintenance corrections

The following minor corrections fall under **P2.2**.

- The Python module docstring mentions certificates for odd girth eleven. The embedded certificate set contains no K5 payload.
- The `rules()` docstring should qualify its self-colour statement for nonisolated vertices.
- The cycle theorem's strictness comment suggests absence of isolates. The proof needs only one nonisolated vertex.
- The `law5()` comment mentions \(K_5\) and \(C_5\) in addition to the 64 four-vertex graphs. Its implemented identity loop checks the latter 64 graphs.
- The script's printed lens numbers and the manuscript's section numbers should be synchronized.
- `max_nonzero_phi` should identify the symmetrized sum explicitly.

These issues do not invalidate the computed results.

---

# 6. Final disposition

| Claim | Final mathematical assessment |
|---|---|
| Odd girth at least nine implies \(D_2\leq N^2/81\) | **Verified** |
| Sharpness on balanced \(C_9\) blow-ups | **Verified** |
| Exactly 59,417 labelled patterns and 777 orbits | **Independently verified** |
| Exactly 73 tight orbits, equal to \(C_9\) support | **Independently verified** |
| All 14 \(k=4\) PSD blocks | **Independently verified** |
| Degree stability constants 650 and 2942 | **Independently verified** |
| Regularity alone forces a balanced blow-up | **False because of bipartite examples** |
| Positive extremal equality forces a balanced blow-up | **Proved in this audit** |
| Five-cycle threshold \(N^5/50500\) | **Independently verified** |
| Improvement factor \(120/101\) over `math0#309` | **Verified against Lean source** |
| Trade-off \(1/49+(2/5)S\) | **Independently verified** |
| All 19 finite screening rows | **Independently reproduced** |
| Odd girth eleven sharp bound | Unsettled by this snapshot |
| Unrestricted triangle-free sharp conjecture | Unsettled by this snapshot |
| Quantitative edit-distance stability | Unsettled by this snapshot |

**Final referee judgment:** The principal exact mathematical results survive independent scrutiny. The requested scope corrections are substantive but repairable without replacing the supplied certificates. The most consequential additional result is that the claimed regularity stability already yields a complete equality classification, once combined with positive bipartization distance and the shortest-odd-cycle incidence argument above.

No snapshot file was modified.
