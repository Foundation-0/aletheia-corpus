# Adversarial audit of the odd-girth 11 deletion bound

**R1 · 22 December 2026 · Verdict PASS for mathematical soundness and independent reproduction.** The supplied certificate proves $D_2(G)\le N^2/121$ for every finite simple graph of odd girth at least 11, conditional only on the usual reliability of exact computer arithmetic. I found no mathematical gap in the reduction or the finite check. This is a computer-assisted audit without proof-assistant formalization.

**Novelty is CONDITIONAL, provisionally N2 for the unrestricted $k=5$ statement.** I found prior special cases and no prior proof of the unrestricted bound in the sources searched. The numbered Erdős problem 23 concerns $k=2$. This proof leaves it open.

| Challenge | Finding |
|---|---|
| Arbitrary finite graphs, including coincidences and disconnected components | PASS. Each putative counterexample gives its own finite simplex optimization. |
| Stationarity at arbitrary uniform weights | FAIL as a stronger statement. A minimal example is $C_{11}\sqcup K_1$. The candidate only uses the valid maximizing-weight formulation. |
| All rows under the hypotheses actually used | PASS. The 42 identities require an appropriate mixture. |
| Balanced blow-up and sharpness | PASS. Independent representatives prove exact scaling even for cuts splitting classes. |
| Rational certificate | PASS. All 1,359 orbits, 234 pivots and both endpoints checked. The tight set and rank also match. |
| Supplied verifier documentation | Minor corrections needed to the opening formula and notation. Its executed arithmetic is correct on this snapshot. |

## 1. Scope and chain of evidence

I read the frozen report and JSON, wrote and ran the independent program, then inspected the supplied verifier. I used only the three snapshot files as local evidence. Public literature searches were confined to the separately requested prior-art review. I did not consult project notes, search implementations, other audits or the real-graph script mentioned in the report. All test graphs were generated anew.

The read-only input directory was
~~~
[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/erdos23_k5_audit/r1/
~~~

| Input | SHA-256 |
|---|---|
| REPORT_LPI283_G1_ERDOS23_K5.md | 7ab5dd0a532c69beadcc44efc5124b1524d88b02e3e6d4a382d608d362fe4404 |
| ERDOS23_K5_CERT.json | 9486070a64a341defddc8e3dd96d457e83449d86e7f29a1ad37bd7678309179a |
| verify_erdos23_k5_4col.py | 2e10bdf268bdaa58ca376193e9fbdd88b756fa0cea2cab28f5343f64c5eae03b |

## 2. Finite reduction and boundary cases

A cut is any map $\chi:V\to\{0,1\}$, allowing an empty side. For a given cut, deleting all monochromatic edges suffices. Conversely a two-colouring after any successful deletion extends to all vertices, including isolates, and every original edge monochromatic in that colouring was deleted. Thus
$$
D_2(G)=\min_\chi \#\{uv\in E:\chi(u)=\chi(v)\}=e(G)-\operatorname{maxcut}(G).
$$
The report's “minimum cut” minimizes this *uncut* cost. A minimum number of crossing edges would give the wrong optimization. All edge sums here count unordered edges once.

* For $N=0$ the result is immediate. No probability weighting is needed. For each $N=1,\ldots,10$ every allowed graph is bipartite, since there is no room for an odd cycle. For $N=11$ the only nonbipartite possibility is $C_{11}$. A chord would split the cycle into two shorter cycles of opposite parity. Its deletion distance is 1 by parity and deletion of one cycle edge.
* The distance is additive across components since one can choose their cuts separately. Isolates contribute zero. A bipartite graph has value zero for every nonnegative weighting. No part of the argument requires a distinguished bad edge, a unique optimizer or connectivity.
* The theorem explicitly concerns simple graphs. A loop is a closed odd walk of length 1 and would also invalidate the random-edge half probability. With parallel edges counted with multiplicity the claimed numerical bound is false. Doubling every edge of $C_{11}$ gives odd girth 11 and deletion distance 2 on 11 vertices. No extension to those inputs is implied.

For a probability vector $w$, define
$$
f_\chi(w)=\sum_{uv\in E}w_u w_v [\chi(u)=\chi(v)],\qquad
L(w)=\min_\chi f_\chi(w).
$$
Uniform $w$ gives exactly $D_2(G)/N^2$. There is no factor $N/(N-1)$. A strict counterexample would give $\max_w L(w)=F>1/121$ on **this graph**. A finite minimum of continuous polynomials is continuous and the finite simplex is compact. Restrict to the positive support of a maximizer and take its induced graph. Every support cut extends, every original cut restricts and zero-weight edges contribute nothing. Every new weighting extends by zeros, so maximality persists. Odd girth cannot go down on deletion. Recompute the colours on this support, since deleting vertices can change shortest walks. No compactness across graphs, attainment of a global supremum or limit interchange occurs.

Independent fair bits give
$$
F\le \tfrac12\sum_{uv\in E}w_u w_v
\le \tfrac14(1-\sum_u w_u^2)<\tfrac14.
$$
For uniform weights, triangle-freeness also gives $D_2\le e/2\le N^2/8\le N^2/4$. Indeed $d(u)+d(v)\le N$ on every edge, so $4e^2/N\le\sum_v d(v)^2\le Ne$ when $N>0$. In the weighted triangle-free case, move the combined weight of two positive nonadjacent vertices to the one with larger neighbour mass. The edge sum cannot decrease, since it is linear in that transfer. Repeat to a clique of size at most two, whose edge sum is at most $1/4$. Thus even the weighted $F$ is at most $1/8$. The weaker endpoint in the certificate is safe.

## 3. Blow-ups, diagonals and sharpness

Let $G[m]$ replace each vertex by an independent class of $m\ge1$ twins and each edge by a complete join. Lifting an optimal cut gives $D_2(G[m])\le m^2D_2(G)$. Fix *any* cut of the blow-up of cost $B$. Independently select one uniform representative per class and use its side to cut $G$. For a base edge $uv$, exactly the fraction $B_{uv}/m^2$ of representative pairs are monochromatic, where $B_{uv}$ counts uncut edges of that join. By linearity,
$$
D_2(G)\le \mathbb E[\text{representative cost}]=B/m^2.
$$
Taking the minimum proves equality for every finite simple base graph. Splitting can tie the optimum. It cannot improve it. The same calculation with class sizes $m_v$ gives $\min_\chi\sum_{uv\in E}m_u m_v[\chi(u)=\chi(v)]$ for the unequal blow-up, omitting empty classes. Odd cycles project to odd closed walks, and every base cycle lifts if all classes are nonempty. In particular $C_{11}[m]$ has odd girth 11 and distance $m^2=(11m)^2/121$. This reasoning also converts an exact theorem for multiples of 11, or a uniform asymptotic upper bound with a vanishing normalized error, to every order by blowing up a fixed input.

The proof itself samples **with replacement**. Each tuple has mass $w_{p_0}w_{p_1}w_xw_y$, exactly $N^{-4}$ at uniform weights. Four independent uniform clone draws project to four independent uniform base draws for every $m$. Coincident base vertices retain their full probability, even when distinct clones are drawn. Split cuts can give different clone bits and are handled on the actual clone graph. There is no rule equating all twins' labels.

* When $x=y$, both edge indicators on $xy$ vanish. Each active cut or minimum row still contributes its constant $-F$ before multiplication. A signed equality multiplier can reverse its sign. The rooted square uses a nonnegative diagonal entry.
* When $p_0=y$, the stationarity indicator vanishes and the offset remains $-2F$ on that key. The unrooted block is diagonal only if its two pair flags agree. Other coincidences impose the corresponding actual colours and bits without deleting any terms. There is no general sign rule for all cross-terms from collisions.
* No diagonal subtraction, injective sampling or asymptotic correction occurs in any row. Exchangeability of positions holds even on repeated points.

## 4. Five colours and all forbidden triples

Define $c(u,v)$ by the least **positive** walk length at most 4, or 0 when there is none. Distinct vertices use ordinary truncated graph distance. A nonisolated vertex paired with itself has colour 2 by backtracking. An isolate paired with itself has colour 0. Colour 1 means adjacency exactly. Long distances and different components use 0. There is no reference to distance from a cut. This construction applies before or after restriction to the support.

For sorted $a\le b\le c$, two or three zeros impose no listed restriction. If only $a=0$, the walks of lengths $b,c$ cannot concatenate to length at most 4. For three positive entries, $c>a+b$ contradicts shortest length. An odd sum at most 9 concatenates to a forbidden odd closed walk. At any internal repetition one can split the walk into shorter closed walks, one odd, until a simple odd cycle remains. These arguments allow the three sampled vertices to coincide. In particular they never use a zero-length walk to disprove minimality.

The sorted forbidden list, with digits denoting the three colours, is
~~~
011 012 013 022 111 113 114 122 124 133 144 223 234 333
~~~
There are 75 allowed ordered triples. The test uses all four triangles of the six-pair word. These conditions need only be necessary. Allowing extra unrealizable patterns strengthens the pointwise certificate test.

## 5. Stationarity and the limits of its use

Write $A$ for the nonempty set of minimizing cuts at the positive maximizer on the support. The gradient of $f_\chi$ at $v$ is
$$m_\chi(v)=\sum_{u\sim v} w_u[\chi(u)=\chi(v)].$$
Project these gradients for $\chi\in A$ onto $T=\{d:\sum d_v=0\}$. If their convex hull missed the origin, its closest point $d$ would be nonzero. Differentiating squared norm on the segment from $d$ to each projected gradient $g$ gives $d\cdot g\ge\|d\|^2>0$. Hence every active cost strictly increases at $w+\epsilon d$ for small positive $\epsilon$. Positivity makes this perturbation feasible. Finitely many inactive costs were strictly above $F$ and stay above $F$ for sufficiently small $\epsilon$. This contradicts maximality of the minimum.

Thus a convex combination of projected gradients vanishes. The associated probability law $\mu$ on active cuts gives a constant mean gradient on the support. Dotting with $w$ gives the constant $2F$ because every monochromatic edge contributes twice. This proves the required alternative without assuming differentiability of the minimum, concavity of the envelope, uniqueness of a cut, or sufficiency of stationarity for maximality.

Draw $\chi\sim\mu$ independently of the four iid points. For any label-free function $H$ of the first three points, conditioning on those points gives
$$
\mathbb E\big[H([p_0y\in E,\ \chi(p_0)=\chi(y)]-2F)\big]
=\mathbb E\big[H(\mathbb E_\mu m_\chi(p_0)-2F)\big]=0.
$$
Here the law of $y$ is still $w$ even if a root repeats. Conditioning on cut bits in $H$ would require extra justification. No such bits appear in the 42 keys.

### Minimal failed stronger interpretation

For uniform $C_{11}\sqcup K_1$, $F_{\rm unif}=1/144$. The isolate has gradient zero under every minimum cut. The failure reaches an actual certificate key, $H=[c(p_0,p_1)=c(p_0,x)=c(p_1,x)=0]$. For each cycle root there are five ordered choices of $(p_1,x)$ giving $H=1$. Of the two cycle vertices at distance 5 and the isolate, at least one choice must be the isolate. For the isolated root there are $11\cdot3+12=45$ choices. The sum of $m_\chi(v)$ over cycle vertices is $2/12$ for *every* minimum cut. Thus the row is
$$
\frac{5(2/12)-(55+45)(2/144)}{12^3}=-\frac5{15552}.
$$
No mixture repairs it at uniform weights. This is minimal in order for failure of the uniform-weight existence claim. Smaller allowed graphs are bipartite or $C_{11}$, where averaging the 11 single-defect cuts works. Maximization on the 12-vertex example puts zero weight on the isolate since rescaling a positive-value component to total mass 1 strictly increases its value. The counterexample therefore supplies no gap in the candidate.

## 6. Exact interpretation of the rows

Use positions $(0,1,2,3)=(p_0,p_1,x,y)$, labels $\ell_i=\chi(v_i)$, pair colours $c_{ij}$ and edge indicators $E_{ij}=[c_{ij}=1]$. Put $M_{ij}=E_{ij}[\ell_i=\ell_j]$. The root type is $t=(\ell_0\oplus\ell_1,c_{01})$. A rooted extension $z$ has index in the lexicographic list of $(\ell_z\oplus\ell_0,c_{0z},c_{1z})$ retained when the colour triangle with $c_{01}$ is allowed. Write $i,j$ for the extension indices of $x,y$.

| Row | Single ordering, before its multiplier | Validity |
|---|---|---|
| Cut | $E_{23}(s_i s_j+(2-s_i)(2-s_j))/8-F$ | Nonnegative expectation conditional on the roots and original cut for every weighting with $F=L(w)$ |
| Minimum | $M_{23}/2-F$ | Zero expectation for each optimal cut at any weighting |
| Stationarity | $M_{03}-2F$ | Zero expectation on each label-free key under the mixture just proved |
| Rooted square | $Q_t[i,j]$ | Nonnegative conditional expectation given the roots and original cut |
| Pair square | Sum of two entries described below | Nonnegative conditional expectation given the original cut |

The first two rows include the indicator of the matching root type. The third includes the indicator of its matching key. A missing equality coefficient is zero. A type or key with zero sampling probability contributes zero. The signs of equality multipliers are unrestricted.

**Cut derivation.** Given $\chi,p_0,p_1$, assign each vertex independently to a fresh first side with probability $s/2$, where its own flag determines $s\in\{0,1,2\}$. This is a single random cut of the whole support, including the roots. Original labels specify the rule and never constrain the new assignment. For distinct adjacent endpoints the probability of agreement is $(s_i s_j+(2-s_i)(2-s_j))/4$. Ordered sampling counts each unordered edge twice, giving the additional factor $1/2$. The rule for a repeated vertex requires only one coin because its edge indicator is zero. Every outcome costs at least $L(w)$. The 260 strictly positive coefficients preserve the inequality. The same ordered-edge factor gives the eight equalities for the original optimal cut. Neither family requires the weight maximum.

**Stationarity index.** The key is
$$
(\max(c_{01},c_{02}),\min(c_{01},c_{02}),c_{12}).
$$
The two incident distances are interchangeable. There are 45 admissible keys after sorting. The absent ones are $(2,1,1),(4,2,4),(2,0,0)$. No extra factor for ties or distinct distances is needed. Ordered samples already have their multiplicities.

**Squares.** Given the cut and roots, the two flags are independent draws from the same distribution $d$. Weighting by the type indicator gives the conditional quadratic form $d^\top Q_t d$. For the unrooted block fix the cut alone. In orientation $b\in\{0,1\}$ the pair index for $u,v$ is
$$
J_b(u,v)=5((\ell_u\oplus b)+(\ell_v\oplus b))+c_{uv}.
$$
Use $Q_*[J_b(0,1),J_b(2,3)]$ **summed** over $b=0,1$. Each orientation separately gives a quadratic form for two iid pair flags. The sum permits global bit normalization. Using a sample-dependent orientation alone could destroy the needed independence. No entrywise positivity of $Q$ is assumed.

**Reconstruction from the snapshot.** The report leaves some index and normalization conventions implicit. Before reading the supplied source I used the JSON key order, cycle flag distributions and tight equations to resolve them. A trial with ordered incident distances and an averaged pair block failed 333 lower-endpoint tests. Sorting the key and summing both orientations passed. Each convention above defines a legitimate row independently of how it was inferred. I subsequently confirmed the conventions in the supplied code.

### Signs, scaling and interpolation

Let $D$ be the common positive JSON denominator and $K=RPR^\top$ the integer numerator of a block. For an ordering, let $\lambda$ run over active cut numerators, let $g,h$ be the matching equality numerators, and set $U=s_i s_j+(2-s_i)(2-s_j)$ separately for each cut. Multiplying by $8D$ gives
$$
A+BF=\sum\lambda(E_{23}U-8F)+g(4M_{23}-8F)+h(8M_{03}-16F)
+8K_t[i,j]+8\sum_b K_*[J_b(0,1),J_b(2,3)].
$$
Sum $A,B$ over 24 permutations, retaining their multiplicities. My signed $B$ is the negative of the supplied verifier's subtracted coefficient. The two integer slacks are $-(121A+B)$ and $-(4A+B)$. Every multiplier, index and matrix is fixed for a fixed pattern. The sampling law may depend on $F$ and need never be interpolated. For $\theta=(F-1/121)/(1/4-1/121)$ with $0<\theta\le1$, the pattern value is the convex combination with weights $1-\theta,\theta$ of the endpoint values. It is strictly negative for every pattern. Independently, the signed slopes for this particular file were all strictly negative.

By exchangeability of the four points, the expectation of the symmetrized expression is 24 times the expectation for one ordering. All cut and square contributions are nonnegative in expectation and all equality contributions vanish. This contradicts strict negativity. Thus $L(w_{\rm unif})\le F\le1/121$ on every nonempty allowed graph. Integer deletion cost automatically gives the floor when necessary.
