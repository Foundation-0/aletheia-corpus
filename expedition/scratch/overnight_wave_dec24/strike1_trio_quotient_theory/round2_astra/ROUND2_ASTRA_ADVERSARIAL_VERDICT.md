# Round 2 adversarial verdict · Astra 6.3 → Opus 5.6

**Decision for Round 3.** Keep the exact rank-one growth classification. Delete the inference to singularity degree ≤ 1. For the standard trace-optimal Gram SDP, every connected tight case has **degree 2**, already at size 2 × 2. The two numbers describe different properties. A stronger elementary bound uses the minimum marginal and needs no strictly positive lower bound on individual flow entries.

| Claim | Verdict | Decisive test | Law 4 |
|---|---|---|---|
| 1A | SURVIVED with definition repair | One vertex, two loops. Require sign agreement with the image weight. | N0 mechanism, N1 local repair |
| 1B | SURVIVED, strengthened | Take fibre minima after a gauge change. No finite base or cycle theorem needed. | N0 technique, N1 local extension |
| 1C | SURVIVED on the specified automaton | Greatest anchored potential. An open extremal word does not force necessity. | N0 algebra, N1 local formalization |
| 2A / 2B | SURVIVED / REPAIRED | Add connectivity to Gibbs. Two isolated matching edges refute the five-way statement. | N0 |
| 2C | SURVIVED for growth, KILLED for degree ≤ 1 | Tight cut ray, marginal estimate, two exact facial reductions | N1 quantitative specialization, no N2 claim |
| 3 | REPAIRED | Clamp threshold needs a positive return. Deletion hits lifted simple cycles. | N0 duality, N1 corrections |
| 4 | KILLED as a general theorem | Strong lumping and deterministic skips can erase bits. The finite split example loses only at order one. | N0 theory, N1 audit |

I use N1 for a concrete advance over the local claim, including a falsification. It confers no literature priority. The evidence below separates proofs, exact finite checks, and compiled Lean. The primary inputs were [Findings](../FINDINGS.md), the [full blueprint](../ROUND1_NEON_BLUEPRINT.md), and the [Round 1 verifier](../verify_round1_witnesses.py). Cost conventions are \(d\phi(e)=\phi(v)-\phi(u)\le c_e\), with \(c=-r\) for rewards. Graphs may have parallel edge IDs and loops. All vertices count unless a reachable subgraph is explicitly selected.

## 2. Rank-one recovery and the obstruction to one facial reduction

### 2A. Exact statement and decomposition

Take nonempty finite row and column sets, positive unit vectors \(u,v\), \(M=uv^\top\), \(a_i=u_i^2,\ b_j=v_j^2\), observed cells \(E\) and **exact agreement** on \(E\). A feasible nonnegative table has row sums \(a\), column sums \(b\), and vanishes off \(E\). For incidence “head minus tail” and row-to-column arcs its boundary is \((-a,b)\). Reverse the arcs to use Neon's \((a,-b)\). Write \(c_G\) for the number of weak components and \(m\) for the number of active blocks. The latter counts vertices of a DAG. Its longest chain may be shorter.

Feasibility is equivalent to \(a(I)\le b(N(I))\) for all row sets, by the source-row-column-sink max-flow cut test. It is also equivalent to nuclear optimality. Indeed a supported norm subgradient \(Y\) exists at an optimum by affine stationarity for a continuous convex function. It satisfies \(Yv=u,\ Y^\top u=v,\ \|Y\|_{\rm op}\le1\). Restricting the input to \(v_{N(I)}\) gives the cut test. Conversely set \(Y_{ij}=F_{ij}/(u_i v_j)\) on the support and zero elsewhere. Jensen with weights \(F_{ij}/a_i\) gives
\(\|Yz\|^2\le\sum_{ij}F_{ij}(z_j/v_j)^2=\|z\|^2\).
It attains the dual value 1. This part already appears in [Wave 1A, lines 123–144](../../wave1a_math_agentfound/PORTAL_2612_05894_WHY_PEEL.md#L123).

**Constructive proof of the quotient.** Fix any feasible table. Direct every allowed cell row → column and add its reverse when its flow is positive. The strongly connected components are precisely the active blocks. A zero cell inside an SCC can gain flow along a directed residual cycle by an amount below every reverse-edge flow on it. Conversely a positive cell is internal, and a cut closed under outgoing residual arcs cannot pass positive flow in either direction for any table, by balance. Taking the successor closure of the head separates each inter-SCC arc from its tail. Thus the union of possible supports is exactly all internal observed cells.

Every vertex has positive incident flow. Each SCC has both types of vertices and balanced mass. A closed union has column part exactly the neighbourhood of its row part, by forward closure and positive column inflow. A tight row cut with that neighbourhood is closed because the rows exhaust the column capacity. This bijection proves union/intersection closure, separation of the blocks by membership signatures, and the DAG description. Each block is connected and has a table positive on all its edges by finite averaging. A proper internal tight cut would disconnect that support. Contracting connected blocks preserves weak connectivity. No genericity or equal-load assumption occurs.

### 2B. Five-way equivalence after repair

Under feasibility the following are equivalent.

1. A supported \(Y=uv^\top+W\) exists with \(Wv=0,\ W^\top u=0,\ \|W\|_{\rm op}<1\).
2. \(m=1\).
3. \(G\) is connected and has no forced-zero cells.
4. **\(G\) is connected** and the entropic optimizer for every finite cost array and positive temperature has finite row/column prices on all allowed cells. One such cost and temperature suffices.
5. Some \(c_1>0\) satisfies \(\|M+H\|_*-1\ge c_1\|H\|_F\) for every \(H|_E=0\).

For 1–3, equality in the averaging proof forces \(z_j/v_j\) constant on the columns of each active block for a full-active-support flow. Conversely **any** supported contraction attaining 1 must map \(v_{N(I)}\) to \(u_I\) on tight cuts, padding by zero. Its norm budget is exhausted there, and its transpose maps back. These vectors span the \(m\) block directions by taking differences of principal successor sets and their strict successors. The least possible multiplicity of the singular value 1 is exactly \(m\). This argument works even for signed certificates.

For 4, a feasible positive table excludes a zero at the optimum by mixing towards it and using the negative infinite derivative of \(x\log x\) at zero. Interior stationarity gives the finite exponentials for entropy \(\sum F(\log F-1)\). Conversely finite prices give positivity. **Counterexample without connectivity** — the two diagonal cells with masses \(1/2,1/2\) have a unique positive table for any costs, \(m=2\), no strict dual and a continuum of optima. The shorthand “no forced zeros” also needs connectivity.

For 5, the tangent space consists of \(H_{ij}=u_iv_j(x_i+y_j)\). Connected observation forces the only such null perturbation to be zero. On the nullspace unit sphere, compactness gives \(\|\Pi_{T^\perp}H\|_*\ge\kappa\|H\|_F\) with \(\kappa>0\) (vacuous for full observation). Pairing with \(uv^\top\) plus the normal polar factor and subtracting the supported dual gives \(c_1=(1-\|W\|_{\rm op})\kappa\). The tight ray below rules out 5 whenever \(m>1\).

### 2C. Exact exponent and a stronger constant

Use the infimum over \(\gamma\ge1\) for a positive growth constant on the Frobenius unit ball in the observation nullspace, with empty infimum \(+\infty\). Then

| Condition under feasibility | \(\gamma^*\) | Trace-optimal SDP degree |
|---|---:|---:|
| \(m=1\) | 1 | 1 |
| \(c_G=1<m\) | 2 | 2 |
| \(c_G>1\) | \(\infty\) | 1 if \(m=c_G\), otherwise 2 |

If feasibility fails, \(M\) is suboptimal and convex interpolation to a better point gives empty infimum too. This differs from nonuniqueness.

**Tight ray.** For a proper nonempty tight \(I\), put \(J=N(I)\), \(a(I)=\alpha\in(0,1)\), \(s=\sqrt{\alpha(1-\alpha)}>0\), and \(U=\widehat u_I\widehat v_{J^c}^{\,\top}\) with unit restricted factors. Then \(\|U\|_F=1,\ U|_E=0\). Use \(M-\epsilon U\), or \(M+\epsilon H_I\) with Neon's **negative** \(H_I=-U\). In orthonormal cut coordinates the nonzero part is
\[
\begin{pmatrix}\alpha&s-\epsilon\\s&1-\alpha\end{pmatrix}.
\]
The determinant is \(s\epsilon\). Adding twice its absolute value to the squared Frobenius norm gives \(1+\epsilon^2\) for \(\epsilon\ge0\), and \(1+\epsilon^2+4s|\epsilon|\) for \(\epsilon<0\). Reversing the sign invalidates the witness. The gap on the good side is at most \(\epsilon^2/2\), excluding **every** exponent below 2. A rational alternative uses \(M-t\,u_I v_{J^c}^{\top}\), with squared norm \(1+t^2\alpha(1-\alpha)\) for \(t\ge0\).

**Global estimate.** Set \(\mu=\min(\min_i a_i,\min_j b_j)>0\), \(D\) the undirected diameter of connected \(G\), and \(A=(1+D^2)^2\). For any real feasible \(X=PQ^\top\), define the factor gap \(\eta=(\|P\|_F^2+\|Q\|_F^2)/2-1\). I obtain
\[
 \boxed{\ \|X-M\|_F^2\le4A\big(\eta/\mu+(\eta/\mu)^2\big).\ }
\]
Any feasible flow suffices. Since \(\mu\ge f_{\min}\) for the smallest positive flow entry, this implies the original estimate. Here is the full audit.

1. Normalize row factors \(p_i=P_i/u_i,\ q_j=Q_j/v_j\). Set \(s_i=\|p_i\|^2-1,\ t_j=\|q_j\|^2-1\). On **all observed** cells \(p_i\cdot q_j=1\), so \(h_{ij}=s_i+t_j=\|p_i-q_j\|^2\ge0\). Summing with the table gives \(2\eta=\sum F_{ij}h_{ij}\). No missing-entry sign restriction occurs.
2. On an incident edge Cauchy–Schwarz gives \(-s_it_j\le h_{ij}\), hence \(s_i^2+t_j^2\le h_{ij}^2+2h_{ij}\). For each vertex **choose one** incident positive-flow edge with \(h_{ij}\le 2\eta/\text{vertex mass}\), by its weighted average. These edges need not match. With \(z=2\eta/\mu\), the maximum absolute deviation \(B\) satisfies \(B^2\le z^2+2z\). This is where the margin improvement enters.
3. Every observed edge, even forced-zero, has squared length \(\le2B\). A path of length \(\ell\) has squared displacement at most \(\ell\) times the sum of its squared steps, hence \(\le2\ell^2B\). Connectivity supplies such paths for every row-column pair. Neon's verifier uses \(1+4\) for the missing first-row/last-column pair in its three-block chain. That path has length **5**, so the diameter proof supplies \(1+25\). Passing a stronger sample inequality does not prove the path step.
4. Polarization yields \(2(p_i\cdot q_j-1)=s_i+t_j-\|p_i-q_j\|^2\). Bound the absolute value of the dot error by \((1+\ell^2)B\), square and average with \(a_i b_j\). One can replace \(A\) by the corresponding weighted mean of \((1+\ell_{ij}^2)^2\).

For balanced SVD factors \(\eta=\delta=\|X\|_*-1\), by splitting singular values evenly. In general \(\eta\ge\delta\) by the polar pairing and Young's inequality. An arbitrary factor check alone cannot replace \(\eta\) by a smaller number. Even Round 1's claimed balanced factors at \(t=1/2\) have unequal Gram matrices (first diagonal entries before common scaling are \(22/9\) and \(25/16\)). The algebra above uses arbitrary width. The passage to the real nuclear norm still needs the SVD or an equivalent factorization theorem.

For \(\delta\le\mu\) the bound gives \(\delta\ge\mu\|H\|_F^2/(8A)\). For \(\delta>\mu\) the same conclusion holds on \(\|H\|_F\le1\) trivially. A pure global quadratic lower bound on an unbounded nontrivial fibre is impossible by the triangle inequality. The mixed estimate is global.

At zero gap the proof makes each normalized vector unit and identical along every observed edge. In different components choose arbitrary unit vectors. Thus the full optimal set is \(X_{ij}=u_iv_j C_{g(i),g(j)}\) where \(g\) is component membership and \(C\succeq0,\ \operatorname{diag}C=1\). Every such Gram choice attains value 1, and every component has both types of vertices, making the correspondence injective. The elliptope has dimension \(\binom{c_G}{2}\) by its positive definite relative interior. A segment from the all-ones correlation to the identity supplies arbitrarily small nonzero zero-gap perturbations when disconnected.

**Scale and support.** For arbitrary positive factors \(x,y\) set \(\sigma=\|x\|_2\|y\|_2,\ u=x/\|x\|,\ v=y/\|y\|\). Use squared normalized margins. For actual gap \(\Delta=\|X\|_*-\sigma\), the RHS becomes \(4A(\sigma\Delta/\mu+\Delta^2/\mu^2)\). Sign flips of nonzero target coordinates are orthogonal. Zero coordinates require separate treatment. With \(u=(1,1,0)/\sqrt2,\ v=(1,1)/\sqrt2\), observe the first two diagonal entries and both entries of row three. This graph is connected but replacing the top block by \(I_2/2\) preserves the optimum. The zero row transmits no direction.

### 2D. Exact facial-reduction count

Fix the formulation to avoid a representation-dependent claim. The variable is \(Z\in\mathbb S_+^{p+q}\) with \(Z_{i,p+j}=u_iv_j\) on \(E\) and \(\operatorname{tr}Z=2\). Before fixing optimal trace, large diagonal blocks give Slater. With optimal trace, the maximal feasible rank is \(c_G\) by the preceding Gram argument applied to any factor of \(Z\).

* **Lower bound.** Every nonzero first reducing matrix is a positive multiple of
\[
 W(Y)=\begin{pmatrix}I&-Y\\-Y^\top&I\end{pmatrix}
\]
for a supported contraction with \(u^\top Yv=1\). Indeed it is PSD in the span of the affine normals with zero right-hand pairing. Its common diagonal multiplier must be positive since zero diagonal forces a PSD matrix to vanish. The Schur complement gives contraction. Equality forces the paired singular vectors. The tight-cut argument in 2B gives nullity at least \(m\) for **every** such matrix. When \(m>c_G\), one reduction cannot reach the minimal face.
* **Upper bound.** A full-active-support flow attains nullity exactly \(m\). The remaining variable is \(Z=B C B^\top\), with column \(r\) of \(B\) the concatenated restricted factors \((u_{U_r},v_{V_r})\) padded by zero. The columns are independent. The equations become \(C_{rr}=1\) and \(C_{rs}=1\) along each undirected quotient edge. The graph Laplacian is a PSD exposing matrix in the linear span of these equations. Its right-hand pairing vanishes since each term pairs to \(1+1-2=0\). Its kernel consists of vectors constant on components. The remaining correlation system on \(c_G\) vertices admits \(I_{c_G}\). This proves exactly one step if \(m=c_G\), exactly two otherwise.

The smallest connected failure has \(u=v=(1,1)/\sqrt2\), observations \(11,21,22\). The only supported contraction attaining equality is \(I_2\), the first kernel has dimension 2, and the unique optimal lift has rank 1. Starting from the **already reduced** correlation system counts just one further step. Neither the projected growth exponent nor a one-pass estimate counts facial reductions.

### 2E. Constants, depth and higher rank

**Quotient diameter alone fails even for two blocks with a forced edge.** In one block use a path of \(2n\) vertices alternating row and column starting at a row. Give every path edge flow \(1/(4n-2)\). Add an independent pair of mass \(1/2\) and the observed zero-flow edge from its row to the last path column. Take margins from these flows. The full graph is the path indexed \(0,\ldots,2n+1\), the weak quotient diameter is 1. Put normalized factors at angles \(k\theta\) with row lengths 1 and column lengths \(1/c\), \(c=\cos\theta=(4n^2-1)/(4n^2+1)\). Every observed product equals 1. The factor gap is \((c^{-2}-1)/2\), so even using this upper bound for the actual gap, \(z'=\eta/f_{\min}=O(1/n)\). The predicted RHS \(16(z'+z'^2)\) tends to zero. The extra row and first half of the path columns have nonvanishing average squared error since their angles differ by about 1 to 2 radians. At \(n=320\) the rational cosine recurrence gives a lower bound \(1516423/12780000\) on that contribution alone, larger than the proposed RHS. The long path within a single active block matters.

**A sharp order for the directed uniform chain.** Take \(m\ge2\), \(u_i=v_i=1/\sqrt m\), observations \(i=j\) and \(i=j+1\) only, indices from zero. Let \(c_m\) be the best constant for \(\delta\ge c_m\|X-M\|_F^2\) on the feasible unit ball. Then \(c_m=\Theta(m^{-2})\). Here \(D=2m-1\) and the weak quotient diameter is \(m-1\), so this family alone cannot distinguish them.

* For the lower bound use balanced factors and write \(h_i=s_i+t_i,\ H_0=\sum h_i=2m\delta\). Then \(\sum(s_i^2+t_i^2)\le H_0^2+2H_0\). Between indices \(i<j\) the sum of squared cross steps is \(\sum_{k=i+1}^j(s_k+t_{k-1})=s_j+t_i+\sum_{i<k<j}h_k\). The diagonal steps add at most \(H_0\). For either direction, putting \(b_i'=|s_i|+|t_i|\), the squared distance is at most \(2m(b_i'+b_j'+2H_0)\), also valid on the diagonal. Polarization and the five-term square inequality bound the mean squared dot error by
\[
 5(1+2m)^2\left[2(H_0^2+2H_0)/m+4H_0^2\right].
\]
For \(\delta\le m^{-2}\) this is \(O(m^2\delta)\) with an absolute constant. Otherwise use the unit ball.
* For the upper bound set \(c=e^{-\tau}=\cos\theta\), \(\tau\downarrow0\). At index \(i\) take both directions at angle \(i\theta\), with row length \(c^{(m-1)/2-i}\) and reciprocal column length. Normalized products \(c^{j-i}\cos((i-j)\theta)\) fit both observed diagonals. The mean factor excess is \((m^2-1)\tau^2/6+O_m(\tau^4)\) by expanding the mean of \(\cosh((2i-m+1)\tau)-1\). The first-order dot error is \((k-k^2)\tau\) with \(k=i-j\), since \(\cos(k\theta)=1-k^2\tau+O_m(\tau^2)\). Averaging \((k-k^2)^2\) gives \((m^4-1)/15\) by summing \(2\sum_{k=1}^{m-1}(m-k)(k^4+k^2)/m^2\). Thus \(c_m\le5/[2(m^2+1)]\) since the true gap is no larger than the factor gap. No equality of the two gaps is needed.

**Rank-two boundary.** The proof covers competitors of every rank. For a rank-two *target* a natural proposed extension uses normalized row and column leverage scores. In \(2\times2\) these are always uniform at full rank. Observe everything except \(12\). The positive full-rank target \(\left(\begin{smallmatrix}1&2\\1&1\end{smallmatrix}\right)\) has squared nuclear norm 9, reducible to 4 by changing 2 to 1 despite feasible transport. The positive definite target \(\left(\begin{smallmatrix}2&1\\1&2\end{smallmatrix}\right)\) is uniquely optimal on the same mask by the trace lower bound with equality only at symmetric PSD matrices. The first target’s polar factor \(\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)\) in this particular example is a nonnegative swap because the diagonals coincide. To see strict sign cancellation directly take instead \(\left(\begin{smallmatrix}1&2\\1&3\end{smallmatrix}\right)\) with unequal off-diagonals. Its polar factor is \(\left(\begin{smallmatrix}4&1\\-1&4\end{smallmatrix}\right)/\sqrt{17}\) and changing 2 to 1 lowers squared norm from 17 to 16.

Even strict transport fails as a sufficient test. Observe all but \(11\) of
\(\left(\begin{smallmatrix}2&3&1\\3&6&3\\1&3&2\end{smallmatrix}\right)\).
This PSD rank-two target has unit null vector \(w=(1,-1,1)/\sqrt3\) and uniform normalized leverage scores. The mask has strict proper cuts. Every subgradient is \(I-ww^\top+\lambda ww^\top,\ |\lambda|\le1\), so entry \(11\) is at least \(1/3\). None is supported. The oracle certifies an improvement by subtracting \(1/10\) there.

### 2F. Law 4 prior art and independent check of the exponent

* **N0.** The ideal representation is [Birkhoff's finite distributive lattice theorem, IV.12](https://www.math.colostate.edu/~hulpke/lectures/m502/fa20.pdf#page=54). The graph construction specializes the [Picard–Queyranne description of minimum cuts](https://www.euro-online.org/media_site/reports/EGM2016_MQ.pdf) and, in the square matching case, the [Dulmage–Mendelsohn decomposition](https://www.keisu.t.u-tokyo.ac.jp/data/2016/METR16-14.pdf#page=6). The weighted proof uses residual flow directly. Full-support scaling is classical [Idel, Theorem 3.1](https://arxiv.org/pdf/1609.06349#page=5). The strict-certificate route to sharpness fits [Fadili, Nghia and Tran on sharp and strong minima](https://arxiv.org/abs/2111.05444).
* [Sturm, 2000](https://doi.org/10.1137/S1052623498338606) gives a general LMI error estimate. [Drusvyatskiy, Li and Wolkowicz, 2017, Theorem 2.3](https://archive.ymsc.tsinghua.edu.cn/pacm_download/351/11862-Drusvyatskiy2017_Article_ANoteOnAlternatingProjectionsF_1.pdf) state the \(2^{-d}\) Hölder regularity guarantee and apply it to alternating projections. This is a guaranteed distance exponent for feasibility residuals. There is no converse from a better growth rate to a smaller degree. Here a balanced lift with trace error \(2\delta\) is PSD and within \(O(\delta)\) of the affine space by a diagonal correction. Degree 2 gives a generic \(O(\delta^{1/4})\) distance guarantee on bounded sets. The direct proof gives \(O(\delta^{1/2})\) for the completion. [Cosse and Demanet](https://arxiv.org/abs/1801.00368) analyze a stronger two-round relaxation and measurement stability. Their recovery formulation differs from growth on this exact observation fibre.
* **Closest overlap.** [Fadili, Nghia and Phan, Theorem 5.2(iii)](https://arxiv.org/pdf/2308.09224#page=24) already characterize quadratic growth by trivial intersection of the measurement kernel with the tangent to the inverse nuclear subgradient at a certificate. Indeed for the full-active flow certificate the inverse subgradient consists of paired top singular spaces with a PSD coefficient matrix (equality in spectral/nuclear duality). Rescale the block basis by the positive block norms. The target coefficient becomes \(\mathbf1\mathbf1^\top\). A tangent coefficient \(T\) has nonnegative compression to \(\mathbf1^\perp\), by testing PSD approximants there. Null observations set its diagonal and all quotient-edge entries to zero. Each \(e_r-e_s\) along a quotient edge gives zero quadratic form and hence lies in the kernel of the compression. Connectivity spans \(\mathbf1^\perp\), so \(T=\mathbf1 z^\top+z\mathbf1^\top\), and its zero diagonal gives \(T=0\). This independently recovers qualitative quadratic growth from an existing theorem.
* **N1 locally.** The explicit marginal constant, the exact one-sided ray, the count for this lift and the uniform chain modulus are useful specific refinements. The sources checked do not establish priority for them. The general growth mechanism already has a published criterion. No N2 attribution or claim of a new general SDP law is warranted.

## 1. Excursion quotients

### 1A. Soundness survived. The two sign definitions differ.

At cap \(L\), negative costs increment the counter when below \(L\), while every nonnegative cost resets to zero. A one-vertex concrete graph with loops of costs \(-1,0\) has the lifted cycle \(0\to1\to0\) of cost \(-1\) for every \(L\ge1\). Pairwise minimization keeps only \(-1\) and admits \(\phi(i)=-i\). This is minimal in both vertex and edge counts for this collapse. With no parallel edges or loops use two vertices with an alternating \(-1,0\) circuit collapsed to one vertex. The Round 1 six-state example also passes. At \(L=0\) all negative edges are disabled and the zero potential works universally. A particular quotient potential need not pull back if it omits a reset between distinct vertices.

For each concrete edge require an image with projected endpoints, \(w\le c\) and **\(w<0\iff c<0\)**. Then the lifted transition exists with the same next counter, and the projected inequality implies the concrete inequality pointwise. This handles every nondeterministic edge choice and loop. Splitting endpoint classes by sign and taking attained minima gives exactly this guarantee. Empty classes give no edge. Infima require existence in the group and preservation of the grade. The blueprint's Definition 2.1 merely asks preimages to agree with one another. Map the two loops to two distinct negative loops, lowering the zero to \(-1\). Both preimage classes are singletons, yet the quotient fails. For a cooldown that treats zero as idle, split by the full transition rule, possibly three grades.

The two classes are the coarsest **uniform local partition preserving this counter transition** for \(L\ge1\). Minimality among all feasibility-preserving reductions is unsupported. A redundant edge can be irrelevant on a fixed graph. Reflection also fails for arbitrary sign quotients. Collapsing the open chain \(a\xrightarrow{-1}b\xrightarrow0 c\) gives the same refuting pair.

### 1B. Exact transfer with gauge and flexible fibres

Work directly on lifted vertices \(x\mapsto q=\pi x\), with a surjection and compatible allowed transitions. Fix any potential offset \(h\) on the lifted concrete space. Define adjusted cost \(\bar c(x,y)=c(x,y)+h(x)-h(y)\).

* For pullback, each concrete arc needs a matching quotient arc of cost \(w\le\bar c\). Then \(\phi_S(x)=\phi_Q(\pi x)+h(x)\).
* For descent, for every source \(x\) and every quotient arc \(\pi x\to q'\), require **some** lift \(x\to y\) with \(\bar c\le w\). For a concrete solution put \(g=\phi_S-h\) and \(\phi_Q(q)=\min_{\pi x=q}g(x)\). At a minimizing source lift the given arc. Then \(\phi_Q(q')\le g(y)\le g(x)+w=\phi_Q(q)+w\).
* Thus nonempty finite fibres suffice, without any uniform fibre bound, finite base, finite memory, unique lift or finite edge set. Existence of lifts alone is weaker than the categorical unique-lift meaning of “discrete opfibration”. With one shared edge map all projected adjusted costs may exceed the quotient cost as long as each source realizes equality for each outgoing quotient arc. An arbitrary exact coboundary works without boundedness. Grade compatibility is independent. With cap 1, quotient cycle costs \((-2,0)\) become \((-1,-1)\) under a vertex gauge. Recomputing signs destroys the refutation. Use pulled-back labels or require identical updates.

**Infinite fibres.** Attained minima suffice, and so do existing group-valued infima by taking the infimum of \(\phi_Q(q')\le g(x)+w\) over sources. A uniform theorem dropping the fibre condition fails on the countable ray \(n\to n+1\) of cost \(-1\) over one negative loop, with \(\phi(n)=-n\). This uses the smallest nonempty base and smallest infinite cardinality. At any finite positive cap add the zero self-loop at each \(n\) and downstairs. The same potential ignores the counter, while downstairs the two-edge cycle refutes. This cover even has unique outgoing lifts. Infinite fibres can also work, for instance disjoint copies of the base. Mere lower boundedness fails in lexicographic \(\mathbb Z^2\) with \(\phi(n)=(0,-n)>(-1,0)\) and step \((0,-1)\). The infimum is absent. Over the reals bounded-below adjusted fibres suffice. A bounded edge error without exact telescoping fails already on a single loop with quotient \(-1\), concrete 0. A missing fibre can hide an entire negative loop. Sign-preserving laxity alone fails on \((-1,0)\) downstairs and \((-1,1)\) upstairs.

A cycle-based alternative requires only some closed lift of a positive power of every bad quotient circuit with still negative cost, plus finite-graph duality downstairs. This is useful for infinite fibres with periodic lifts. Absence of negative cycles alone does not give a potential on arbitrary graphs, even with two vertices and infinitely many parallel costs \(-n\) from one to the other.

### 1C. Threshold, extremality and laundering

For \(L,R\ge1,\ r,d\ge0\) in a linearly ordered abelian group, with negative-run and recovery **labels** fixed as in Round 1, feasibility iff \(Lr\le Rd\). Normalize the ready state to zero. Every potential is bounded above along the full ring by
\[
 \phi(o,j)=-jr,\qquad \phi(e,i)=-Lr+id\quad(1\le i<R).
\]
These values attain the bounds. Run and interior recovery steps are equalities, the last return has slack \(Rd-Lr\), an early exit has the additional slack \((L-j)r\), and the ready self-loop has slack \(d\). For \(R=1\) combine the exit and return slacks on the same edge. Telescoping the full ring proves necessity. This is the greatest anchored solution. Equality forces uniqueness by saturation of the spanning ring. For strict slack subtract \(Rd-Lr\) at every nonready state to get another solution. No division or Archimedean property enters. If signs determine the labels, retain \(r,d>0\).

A zero idle self-loop preserves the result. A zero reset from \(o,j\) to ready creates cost \(-jr<0\) in **\(j+1\)** steps for \(r>0\), two only at \(j=1\). Partial recovery shortcuts require recounting paid steps, e.g. a free \(o,L\to e,1\) yields the sharper condition \(Lr\le(R-1)d\) by the ring test and shortest returns (the original early exits cost at least as much). For \(L=0\) define a no-run ready state. For \(R=0<L\) explicitly specify immediate restart, yielding a negative circuit whenever \(r>0\). Neither boundary is literally the displayed positive-index graph.

On a product the inequality with \(r_{\max},d_{\min}\) suffices by projection. Necessity follows if a positive power of the extremal full word closes in the product, including all costs at their adverse extrema. One open occurrence does not suffice. Even the alternating path of costs \(-2,+1\) with \(L=R=1\) is feasible. A mixed directed ring \(-3,+3,-1,+1\) is feasible but fails the extremal comparison. The exact arbitrary finite topology test is nonnegative total cost on each product simple circuit. For two constant weights, equivalence to the full threshold **uniformly over positive real rates** requires attainment of run/recovery count ratio \(L/R\) on a circuit. Every circuit with runs has ratio at most this, equality requires only full runs and minimal recoveries (ignoring genuine idle steps), and a strictly smaller finite maximum leaves a real interval of separating rates. This avoids assuming any particular residue quotient realizes a closed word.

## 3. Return clamps, zeroing and deletion

**3A REPAIRED.** Over real returns take \(n\ge2\), additive repeatable laps with \(g>0\), prefix plus any fixed suffix \(P\), and all other returns \(\le M\). Require \(P+mg>\max(0,M)\) for a strict positive maximum. Then the stated positivity hypothesis on the operator suffices. Neon's bound fails for \(P=M=-2,\ g=m=1\). Returns \((-1,-2)\) give clamped first advantage 0. For the specified unnormalized safe operator the first advantage is \((n-1)(P+mg-\bar R_{\rm other})/n=\Omega(m)\) once above threshold. An arbitrary sign-preserving saturating operator need not grow. No claim for a singleton batch, discounting, a horizon forbidding repeats, or a general ordered group with noncofinal positive increments. Clipping individual rewards above at \(1/2\) flips \((2,-1)\) to a losing cycle.

**3B SURVIVED.** For additive zeroing test all original simple cycles with the retained reward sum \(\le0\). Hitting the original positive cycles is necessary and insufficient. Both two-edge examples survive. Zeroing one \(+1\) in \((1,1)\) leaves \(+1\). Zeroing \(-2\) in \((-2,1)\) creates \(+1\). In a sign-driven lift, changing a weight can also change the transition rule.

**3C SURVIVED.** On a finite edge-ID graph a potential after deletion exists iff every original strictly positive simple reward cycle meets \(D\). Necessity telescopes. Split a repeated-vertex closed walk into shorter closed walks. A strict positive total requires a positive summand. For sufficiency attach a zero-cost source to all vertices and take minimum cost over simple paths. Removing nonnegative-cost loops never increases cost, so the minima satisfy all arcs. This works in any linearly ordered abelian group. A self-loop counts, each parallel ID counts separately, disconnected components are tested independently, and a zero cycle forces equality on each inequality without forcing constant potential. Sink redirection preserves this feasibility result when the sink has no return and only zero loops. It preserves prefix reward, so calling it an exact retrospective erasure of a whole episode is false.

**Exact capped version.** Lift once using the original costs \(-r\) and associate every copy with its base ID. Delete all copies of \(D\). The minimum deletion problem is a hitting set on **base-ID supports of positive simple lifted cycles**, equivalently all positive closed base walks of length \(\le(L+1)|V|\) whose arbitrary repetitions respect the cap. Projection gives the repetition property. Conversely a repeatable nonempty word has a reset, so starting with its terminal run length closes the lifted counter. Split there into simple cycles. A one-pass run check misses wraparound, e.g. reward word \((1,0,1)\) at cap 1.

Ordinary simple cycles overconstrain this problem. A lone positive loop has no repeatable lift at finite cap. Restricting to repeatable **base-simple** cycles misses the one-vertex reward loops \(1,0\), whose concatenation refutes at cap 1. The length bound is sharp. For \(n\) vertices give each a \(+1\) loop and use a directed ring of resetting connectors, all zero except one of reward \(-(nL-1)\), for \(L\ge1\). A closed walk needs full revolutions and at most \(L\) loops per visit. A single profitable lap needs all \(nL\) loops. For multiple laps positivity needs more than \(k(nL-1)\) loops in \(k\) laps, hence no shorter witness. The full lap is lifted-simple. This is a grouped hitting problem when a base deletion costs once for all copies.

## 4. Entropy and memory

### The finite examples

I checked the [Wave 1C A18 code](../../wave1c_ml_theory/verify_multilayer_chunking_and_rl_math.py#L249) against its grammar. For the stationary four-symbol chain with \(P_{ij}=w_{j-i\bmod4}/8,\ w=(4,2,1,1)\), stationarity is uniform and row entropy is \(7/4\) bits. In the eight-symbol grammar, four-symbol blocks alternate a constant block and an injective symbol block, at either alignment. The previous block tells the phase. Before an informative block it contains no prior symbol. The previous two blocks recover that symbol. Thus A18's numerical order-one result stands. Its comparison cannot isolate alignment.

| Representation | Entropy unit | \(k=1\) | \(k=2\) | \(k=3\) |
|---|---|---:|---:|---:|
| A18 aligned or offset 1 | per 8 input symbols | 2 | 7/4 | 7/4 |
| Two informative bits aligned | per 4 input symbols | 7/4 | 7/4 | 7/4 |
| Two informative bits offset 1 | per 4 input symbols | \(>7/4\) | 7/4 | 7/4 |

Write \(S_t=2A_t+B_t\), \(Y_t=(B_t,A_{t+1})\), suppressing constant pads. Given \(Y_{t-2},Y_{t-1}\) one knows \(S_{t-1},A_t\). By the Markov property, the law of \(B_t,A_{t+1}\) depends on nothing earlier. Moreover
\[
 H(Y_t\mid Y_{t-2},Y_{t-1})
 =H(B_t\mid S_{t-1},A_t)+H(A_{t+1}\mid S_t)
 =H(S_t\mid S_{t-1})
\]
by stationarity. Every order \(k\ge2\) is exact. With \(Y_{t-1}=(0,0)\), preceding pairs \((0,0)\) and \((0,1)\) select \(S_{t-1}=0,2\), giving respective probabilities \(2/3,1/2\) of \(B_t=0\). Both histories have positive mass, so strict concavity proves the order-one excess. For an independent uniform source it disappears.

**Terminology correction.** All seven order-one probabilities \(3/32,9/64,5/32,15/64,9/32,25/64,15/32\) are dyadic rationals. None is a power of two. The [Round 1 code](../verify_round1_witnesses.py#L598) tests the latter property. Phase-blind \(1/28\) really is non-dyadic. The exact entropy inequality is independent of that mistake.

### General theorem killed and repaired

* **Strong lumpability can lose entropy.** A fair independent two-state chain maps strongly to a singleton. All return times can be 1 and no states need be skipped. Entropy drops from one bit to zero. More generally, for a strong lump \(Z=q(X)\), the per-step loss is exactly \(H(X_{t+1}\mid X_t,Z_{t+1})\) by conditional chain rule and lumpability. Equality iff each positive-mass source has at most one supported successor in each destination class.
* **Deterministic skipped transitions can erase a branch.** From \(a\) choose \(b\) or \(c\) fairly. Both return deterministically to \(a\). The recurrent section \(\{a\}\) has constant return 2. Start with stationary masses \((1/2,1/4,1/4)\). One bit per excursion becomes zero, one free probability disappears. For a general section meeting all stationary classes with constant return \(\ell\), the return chain starts under the stationary law conditioned on the section. The expected path entropy given its start is \(\ell h(X)\) by summing transition entropies over a return cycle (each phase has stationary weight \(1/\ell\)). Subtracting return-chain entropy leaves precisely the entropy of the interior path given both endpoints. Zero loss iff the supported interior path is determined by its endpoints almost surely.
* **Non-lumpability alone is inconclusive.** Rows \((p/2,p/2,1-p)\) with \(p=1/4,3/4,1/2\) on three states fail strong lumpability for \(\{1,2\}\mid\{3\}\). At stationarity \((1/4,1/4,1/2)\), conditional on entering the first class the two hidden states are equiprobable regardless of observed history. The class process is independent fair, so order one is exact for it. A split likewise need not cost entropy. The exact order-one test for a stationary finite process is vanishing conditional mutual information between the next output and every finite older history given the last output.
* **Stochastic skips and parameter counts.** With two states and a singleton recurrent section of constant return 2, the only skipped state must return deterministically. The proposed two-state stochastic example cannot exist under those premises. Use \(a,c\to b\) deterministically, \(b\to a,c\) fairly, section \(\{a,c\}\). A skipped stochastic row transmits its bit intact, but the return chain has two equal rows. Counting free row-simplex coordinates independently gives 2 instead of 1. The true induced family ties them. Conversely in the deterministic merger above the true dimension drops. A stochastic hidden branch can also vanish by inserting a deterministic \(a\to b\) before a fair \(b\to c,d\) with both returning to \(a\).
* **Composable replacement.** At each return and subsequent lump require zero loss by the two conditional-entropy tests above, positive recurrent coverage and compatible induced maps. To induce the second section downstairs require it to be saturated under the first quotient, and the final labels to factor there. Apply the loss identities at each step with multiplicities to compare entropy per common macro-cycle. For independent supported rows, the free count is \(\sum_i(|\operatorname{supp}P_i|-1)\). Claim preservation only with a specified parameter family and dimension-preserving correspondence, e.g. invertible relabelling of free rows and deterministic unique expansions. Constant times multiply to \(\ell_1\ell_2\) regardless of entropy. Original elapsed-time attenuation stays \(\rho^{\ell_1\ell_2}\). The sequence \(\rho^{\ell_1\ell_2},\rho^{\ell_2},\rho\) assumes **reassigning** the same factor per retained step at each resolution.

## Verification record and SOP-27

The [independent oracle](adversarial_round2_oracle.py) imports only Python standard-library modules. It does not execute, import, or reuse Round 1 routines. I used min-plus elimination and edge-ID subset dynamic programming, independent integer transportation table enumeration (integral margins and bipartite incidence integrality), exact spectral enclosures, and integer path counts. Finite tests check consequences. The universal claims rest on the proofs above.

| Obstruction | T1 prototype or capacity control | T2 representation and matched null | T3 dual or inverse test | T4 exact boundary |
|---|---|---|---|---|
| Sign and fibres | Two loops remove size effects | Fixed labels versus recomputed sign | Minimum of gauge-adjusted solutions | Compatible transitions suffice. Lex ray defeats bare lower bounds. |
| Cooldown | Check \(L=R=1\) and larger rings | Lex order versus integers, zero idle versus shortcut | Anchored greatest potential | Full ring telescopes. Open words do not. |
| Growth and SDP | Rectangular nonuniform chains and signed higher-rank competitors | Projected matrix versus lifted Gram | Tight ray versus flow energy | Edges force the precise growth exponent. First-nullity lower bound and Laplacian force the degree. |
| Intervention | Singleton loops, disconnected graphs, duplicate IDs | Original versus product cycles | Cycle support versus potential | Sharp length example and negative maximum refute both overclaims. |
| Memory | Compare equal block size and order | Shift alignment with independent null | Reconstruct symbol from two prior blocks | Conditional entropies characterize loss exactly. |

**Q1.** The shared graph invariant is feasibility of edge inequalities on the actual product. Nuclear growth also needs inner-product geometry, while memory loss is a conditional-law question. There is no demonstrated universal reduction of the latter two to cycle feasibility.

**Q2.** In [the oracle, lines 53–68](adversarial_round2_oracle.py#L53) counter construction ends at a cost graph with IDs. The minimization routine no longer knows the automaton. In [lines 380–399](adversarial_round2_oracle.py#L380) spectral verification sees only a matrix. In [lines 577–590](adversarial_round2_oracle.py#L577) entropy verification sees only counts.

**Q3.** Cycle supports and minimum-cost feasibility meet at [lines 224–233](adversarial_round2_oracle.py#L224). The independent spectral lower certificate meets the geometric bound at [lines 466–474](adversarial_round2_oracle.py#L466). The inverse check on our own conclusion is the long internal path in 2E. Contraction preserves cut order but destroys the metric needed for the constant. The general optimum constant for arbitrary masks remains unclassified.

### What was actually tested

* 16,384 two-vertex graph/cap instances, 500 additional multigraph quotients, 800 finite covers with gauge and extra slack, and 900 lexicographic cooldown cases. The infinite ray is proved symbolically and sampled for 500 steps.
* 5,264 masks including rectangular cases, 1,606 feasible and 71 disconnected with full support. Enumeration of tables is independent of the cut test. Both square three-site block distributions match. This run did not repeat Round 1's 65,536 four-site enumeration.
* For \(m=3,4,5\), 36 rational \(m\times(m+1)\) chains with split columns, 432 ray cases including opposite signs, 144 asymmetric matrices of exact ranks 3, 4 and 5 (48 each), 108 unbalanced factor tests, and both Laplacian nullities. The oracle clears denominators, forms an integer Gram matrix, computes its characteristic polynomial by Newton identities and counts roots above integer squares by sign variations after shifting. Descartes' rule is exact here since all roots are real, including multiplicities with zeros removed. Bisection gives lower and upper rational singular-value sums. For the increasing RHS the **lower** endpoint, clipped at the proven optimum, suffices to certify the inequality. Rays also use exact sums of squared two-minors. There is no floating SVD or tolerance-based decision.
* 100 rank-two failure/control pairs, a strict three-site counterexample, disconnected correlations, the two-block diameter test and directed chains through 12. The oracle checks 11,024 deletion choices across caps, reproduces the 138/256 zeroing disagreements, and checks entropy at orders 1–3. For rational entropy thresholds it clears integer exponents in the product of conditional probabilities. It does not approximate logarithms.

Run from this directory with CPython 3.14.8.

    python3 -I -B adversarial_round2_oracle.py
    python3 -I -O -B adversarial_round2_oracle.py
    python3 -I -B -W error adversarial_round2_oracle.py

All exited 0, stdout byte-for-byte identical by `cmp`. SHA-256 of **complete stdout including final newline** is `883bb5d502a2e5b3bcf82889d6d07b0e358d0b32f998f7465d5dac2659948314`. Source SHA-256 is `92ec24745ea62dc69cd019d765659e1e8046df68cb683392c600ec8259cbcd36`. An external AST scan counted zero bare assertions and zero float or complex literals.

## Lean 4 handoff

The final fenced block is a complete standalone **compiled** file. Extract it unchanged into `Astra.lean` and use `lean +leanprover/lean4:v4.36.0 Astra.lean`. Only `Init` is imported. The seven axiom reports are subsets of `propext, Classical.choice, Quot.sound`. These are the compiled parts, followed by the proposed module boundaries.

1. **QuotientExcursion.lean** — `signedPull` and `twoLoops` use a ternary cost relation. The witness gives both feasibility propositions. The input minimum is visibly \(-1\). `gaugeIff` with `listsGiveMins` proves the stronger equivalence for arbitrary lifted vertex types. For the product use \((s,i)\mapsto(\pi s,i)\) and enumerate each fibre with the same \(i\). Collapse identical triples only for feasibility. Retain IDs separately for deletion.
2. **Cooldown.lean** — `A 0 = B R` is ready, `B 0 = A L` is the last run state. `A j` names run state \(j\ge1\), `B i` names recovery state \(1\le i<R\). The repeated terminal exit inequality is harmless. Nat indices outside these guards are unused. `times` is repeated addition, so no field or division is needed. The compiled theorem does not need strict rates.
3. **Rank1QuadraticStability.lean** — `ray` is a polynomial identity even without the Pythagorean hypothesis. To interpret it as the squared trace norm, separately prove \(s^2=\alpha(1-\alpha),\ s\epsilon\ge0\) and the determinant formula. `pinch` proves the vertex inequality. For the next rational theorem take finite arrays \(P,Q\) **already normalized by target coordinates**, positive rational weights \(a,b\) each summing to one, \(0<\mu\le a_i,b_j\), a nonnegative table on \(E\) with those exact margins, dot 1 on every \(E\) cell, and for every row-column pair an alternating path of length at most \(D\). Define
\[
  2\eta=\sum_i a_i\|P_i\|^2+\sum_j b_j\|Q_j\|^2-2,\qquad z=2\eta/\mu.
\]
Prove \(0\le\eta\) and \(\sum_{ij}a_i b_j(P_i\cdot Q_j-1)^2\le(1+D^2)^2(z^2+2z)\). Suggested order is flow averaging, `pinch`, the path sum-of-squares inequality by pairwise differences, then polarization. The Round 1 Lean signature left \(E,D\) implicit or unbound and omitted unit normalization, support, flow margins and the bound relating `fmin` to flow. Without the latter even scaling `fmin` arbitrarily refutes it. This rational target remains **uncompiled**. Real SVD, the optimal-face classification and singularity degree remain mathematical proofs outside the compiled file.
4. **CycleTransversalSeparation.lean** — I inspected `studies/excursion_deficit_composition/lean/ExcursionDeficit` at local commit `777c961` above `2b4f82c`. In `Dichotomy.lean:20–26,122–149` the actual predicates are `IsExcursionPotential` and `RefutingCycle`, the latter requiring bounded repetitions. `infeasible_iff_short_refutingCycle` supplies exactly the finite conversion for an edge list `E` and vertex list `vs` with `EndsIn (· ∈ E) vs`. Use `Edge.src, Edge.wt, Edge.dst` in that order, `LiftRel` and `bump` from `Lift.lean`. For a predicate `D` on triples take `live = E.filter (fun e => !D e)`. Prove
\[
 (\exists\phi,\ \mathrm{IsExcursionPotential}\ L\ (\cdot\in live)\ \phi)
 \iff
 \forall u\,w,\ \mathrm{RefutingCycle}\ L\ (\cdot\in E)\ u\ w
 \to |w|\le(L+1)|vs|\to\exists e\in w,\ D(e)=\mathrm{true}.
\]
Transport `IsWalk` across filtering by list induction. For separately deletable duplicate triples index the input by IDs, filter **before** forgetting IDs, and formulate the RHS on ID lists whose mapped triples satisfy `RefutingCycle`. A surviving triple walk admits pointwise surviving ID choices. Use `Walk.lean`'s `potential_or_negCycle` and repeated-vertex splitting for ordinary simplicity. These adapters remain uncompiled.
5. **SplitBoundary.lean** — compile a finite counting identity on `Fin 4` with weights `[4,2,1,1]`. Compare prefix counts by cross multiplication. Target the distinct \(2/3\) and \(1/2\) forecasts and equality of all three-history rows to their two-history suffix rows. General all-order sufficiency needs the Markov factorization argument in §4. Never identify the power-of-two predicate with dyadic rationality.

### Compiled Lean source

```lean
import Init
namespace Astra
variable {K : Type} [LE K] [LT K] [Lean.Grind.IntModule K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedAdd K]

def times (x : K) : Nat → K
  | 0 => 0
  | n+1 => times x n + x

def OK (L R : Nat) (r d : K) (A B : Nat → K) : Prop :=
  A 0 = B R ∧ B 0 = A L ∧ A 0 ≤ A 0 + d ∧
  (∀ j, j < L → A (j+1) ≤ A j - r) ∧
  (∀ j, 0 < j → j ≤ L → B 1 ≤ A j + d) ∧
  (∀ i, i < R → B (i+1) ≤ B i + d)

theorem monoTimes {r : K} (hr : 0 ≤ r) (n : Nat) :
    ∀ j, j ≤ n → times r j ≤ times r n := by
  induction n with
  | zero => intro j hj; have : j = 0 := by omega
            subst j; grind
  | succ n ih =>
    intro j hj
    by_cases he : j = n+1
    · subst j; grind
    have h := ih j (by omega)
    rw [times]
    grind

theorem cooldown {L R : Nat} (_hL : 0 < L) (hR : 0 < R)
    {r d : K} (hr : 0 ≤ r) (hd : 0 ≤ d) :
    (∃ A B, OK L R r d A B) ↔ times r L ≤ times d R := by
  constructor
  · rintro ⟨A,B,ha,hb,_,hn,_,hp⟩
    have down (j : Nat) (hj : j ≤ L) : A j ≤ A 0 - times r j := by
      induction j with
      | zero => rw [times]; grind
      | succ j ih =>
        have := ih (by omega)
        have h := hn j hj
        rw [times]; grind
    have up (i : Nat) (hi : i ≤ R) : B i ≤ B 0 + times d i := by
      induction i with
      | zero => rw [times]; grind
      | succ i ih =>
        have := ih (by omega)
        have h := hp i hi
        rw [times]; grind
    have h := down L (by omega)
    have g := up R (by omega)
    grind
  · intro h
    refine ⟨fun j => -times r j,
      fun i => if i = R then 0 else -times r L + times d i, ?_⟩
    unfold OK
    dsimp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [times]; grind
    · simp [times, Nat.ne_of_lt hR]; grind
    · grind
    · intro j hj; rw [times]; grind
    · intro j hj hjL
      have := monoTimes hr L j hjL
      split
      · subst R; simp only [times] at h; grind
      · simp only [times]; grind
    · intro i hi
      rw [ite_eq_right (Nat.ne_of_lt hi)]
      split
      · subst R; rw [times] at h; grind
      · rw [times]; grind
#print axioms cooldown
end Astra

namespace Astra
theorem ray (a s e : Rat) :
    a*a+(1-a)*(1-a)+s*s+(s-e)*(s-e)+2*(a*(1-a)-s*(s-e)) =
    1+e*e := by grind

theorem pinch (s t z : Rat) (h : 1 ≤ (1+s)*(1+t)) (lo : 0 ≤ s+t)
    (hi : s+t ≤ z) : s*s + t*t ≤ z*z + 2*z := by
  have step : 0 ≤ (z-(s+t))*(z+(s+t)) := by exact Rat.mul_nonneg (by grind) (by grind)
  grind
#print axioms ray
#print axioms pinch
end Astra

namespace Astra
variable {S Q K : Type} [LE K] [LT K] [Lean.Grind.IntModule K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedAdd K]

def Pot {V : Type} (E : V → V → K → Prop) (p : V → K) : Prop :=
  ∀ x y w, E x y w → p y ≤ p x + w

theorem gaugeIff (C : S → S → K → Prop) (W : Q → Q → K → Prop)
    (π : S → Q) (h : S → K)
    (project : ∀ x y c, C x y c →
      ∃ w, W (π x) (π y) w ∧ w ≤ c + h x - h y)
    (lift : ∀ x b w, W (π x) b w →
      ∃ y c, C x y c ∧ π y = b ∧ c + h x - h y ≤ w)
    (mins : ∀ f : S → K, ∀ a : Q,
      ∃ x, π x = a ∧ ∀ y, π y = a → f x ≤ f y) :
    (∃ p, Pot C p) ↔ ∃ q, Pot W q := by
  constructor
  · rintro ⟨p,hp⟩
    let f : S → K := fun x => p x - h x
    let r : Q → S := fun a => Classical.choose (mins f a)
    have hr (a : Q) : π (r a) = a ∧ ∀ y, π y = a → f (r a) ≤ f y :=
      Classical.choose_spec (mins f a)
    refine ⟨fun a => f (r a), ?_⟩
    intro a b w e
    have e' : W (π (r a)) b w := by rw [(hr a).1]; exact e
    obtain ⟨y,c,hc,hy,hw⟩ := lift _ _ _ e'
    have h₁ := (hr b).2 y hy
    have h₂ := hp _ _ _ hc
    dsimp [f] at h₁ ⊢
    grind
  · rintro ⟨q,hq⟩
    refine ⟨fun x => q (π x) + h x, ?_⟩
    intro x y c e
    obtain ⟨w,hw,hle⟩ := project x y c e
    have := hq _ _ _ hw
    grind
#print axioms gaugeIff
end Astra

namespace Astra
variable {S Q K : Type} [LE K] [LT K] [Lean.Grind.IntModule K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedAdd K]

theorem listsGiveMins (π : S → Q)
    (fib : ∀ a, ∃ x xs, ∀ y, y ∈ (x :: xs : List S) ↔ π y = a)
    (f : S → K) (a : Q) :
    ∃ x, π x = a ∧ ∀ y, π y = a → f x ≤ f y := by
  have aux (x : S) (xs : List S) :
      ∃ z, z ∈ x :: xs ∧ ∀ y, y ∈ x :: xs → f z ≤ f y := by
    induction xs generalizing x with
    | nil => exact ⟨x, by simp, by simp⟩
    | cons u us ih =>
      obtain ⟨z,hz,hmin⟩ := ih u
      by_cases h : f x ≤ f z
      · refine ⟨x, by simp, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | h'
        · grind
        · have := hmin y h'; grind
      · refine ⟨z, List.mem_cons_of_mem x hz, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | h'
        · grind
        · exact hmin y h'
  obtain ⟨x,xs,hx⟩ := fib a
  obtain ⟨z,hz,hmin⟩ := aux x xs
  exact ⟨z, (hx z).mp hz, fun y hy => hmin y ((hx y).mpr hy)⟩
#print axioms listsGiveMins
end Astra

namespace Astra
variable {S Q K : Type} [LE K] [LT K] [DecidableLT K]
  [Lean.Grind.IntModule K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
  [Lean.Grind.OrderedAdd K]

def lifted {V : Type} (L : Nat) (E : V → V → K → Prop)
    (x y : V × Nat) (c : K) : Prop :=
  E x.1 y.1 c ∧ x.2 ≤ L ∧ y.2 ≤ L ∧ y.2 = (if c < 0 then x.2 + 1 else 0)

theorem signedPull (L : Nat) (π : S → Q)
    (C : S → S → K → Prop) (W : Q → Q → K → Prop)
    (sim : ∀ x y c, C x y c →
      ∃ w, W (π x) (π y) w ∧ w ≤ c ∧ (w < 0 ↔ c < 0))
    (q : Q × Nat → K) (hq : Pot (lifted L W) q) :
    Pot (lifted L C) (fun x => q (π x.1, x.2)) := by
  rintro x y c ⟨he,hx,hy,hstep⟩
  obtain ⟨w,hw,hle,hs⟩ := sim _ _ _ he
  have he' : lifted L W (π x.1,x.2) (π y.1,y.2) w :=
    ⟨hw,hx,hy,by simp only [hs]; exact hstep⟩
  have := hq _ _ _ he'
  grind

theorem twoLoops :
    (¬ ∃ p, Pot (lifted 1 (fun _ _ : Unit => fun c : Int => c = -1 ∨ c = 0)) p) ∧
    (∃ p, Pot (lifted 1 (fun _ _ : Unit => fun c : Int => c = -1)) p) := by
  constructor
  · rintro ⟨p,hp⟩
    have h := hp ((),0) ((),1) (-1) (by simp [lifted])
    have g := hp ((),1) ((),0) 0 (by simp [lifted])
    omega
  · refine ⟨fun x => -Int.ofNat x.2, ?_⟩
    rintro x y c ⟨rfl,hx,hy,hstep⟩
    simp at hstep
    dsimp
    omega
#print axioms signedPull
#print axioms twoLoops
end Astra
```
