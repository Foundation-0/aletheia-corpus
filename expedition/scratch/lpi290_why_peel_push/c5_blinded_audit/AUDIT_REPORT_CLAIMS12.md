# Independent audit of the odd-girth and weighted spectral claims

22 December 2026. I used only CLAIMS_UNDER_AUDIT.md from the snapshot. Neither supporting program was opened or run. The verifier transcribes the vectors and upper-triangular neighbor lists from that document. The mathematical verdicts concern the two results, separate from the pilot experiments, conjectural commentary and priority assessments.

| Result | Verdict | Priority assessment |
|---|---|---|
| Uniform odd-girth deletion | **PASS** | **N1**. Komlós proved the order with an explicit coefficient. The audited proof improves that coefficient. |
| Exact optimization identity and weighted counterexample | **PASS** with the domain conventions below | **N2 provisional** for failure already at three positive terms with clique number three. The variational method has direct rank-two precedent. |

## Claim 1 — VERDICT: PASS

### Set-up and normalization

Take integer \(k\ge1\). The empty graph satisfies the conclusion immediately. For \(N>0\), a cut \(C\) is a binary labeling, allowing an empty class. The minimum number of monochromatic edges equals \(D_2\). Deleting them leaves a bipartite graph, and any deletion to bipartiteness contains every monochromatic edge for a coloring of the remainder.

On the closed probability simplex define
\[
 q_C(x)=\sum_{\{u,v\}\in E,\ C(u)=C(v)}x_u x_v
       =\tfrac12 x^\top M_C x,\qquad
 f(x)=\min_C q_C(x),\qquad F=\max_x f(x).
\]
Here \(M_C\) is the symmetric 0–1 adjacency matrix of the monochromatic edges. A finite minimum of continuous functions is continuous, so a maximizer \(x\) exists. Uniform weights give **exactly** \(f(\mathbf1/N)=D_2/N^2\). If \(F=0\) we are done. For a single triangle at uniform weights the cheapest loss is \(1/9\), and mixing its three possible bad edges gives expected degree \(2/9\) at each vertex. This checks both factors independently.

### Stationarity at the maximizing weights

The function need not be concave even on the simplex. On two disjoint triangles, the distributions uniform on one triangle each have value \(1/9\), and their midpoint has value \(1/18\). Neither concavity of a minimum of affine functions nor a minimax swap in the original weights is justified.

Let \(S=\{v:x_v>0\}\), \(I=\{C:q_C(x)=F\}\), and \(T=\{h:\operatorname{supp}h\subseteq S,\ \sum h_v=0\}\). For a cut write
\[
 g_C(v)=(M_Cx)_v=\sum_{u\sim v,\ C(u)=C(v)}x_u .
\]
This is the gradient of the individual cost. The two symmetric entries cancel the half in the quadratic form. For fixed \(h\in T\), both signs of a sufficiently small perturbation are feasible. The one-sided derivative at \(x\) is
\[
 f'(x;h)=\min_{C\in I}g_C\cdot h\le0 .
\]
Indeed, finitely many inactive cuts with strictly positive gaps remain inactive locally, and each active cost has expansion \(F+t g_C\cdot h+t^2q_C(h)\). The inequality needs only a local maximum on this face.

Project the active gradients orthogonally onto \(T\). If their convex hull missed zero, its nearest point \(p\) to zero would satisfy \(p\cdot g_C\ge\|p\|^2>0\) for all active cuts, by differentiating squared distance along each segment from \(p\). Taking \(h=p\) contradicts the derivative inequality. Hence there are probabilities \(p_C\) on \(I\) with \(\sum p_Cg_C\) constant on \(S\). Its common value equals its dot product with \(x\), which is \(\sum p_C\,2q_C(x)=2F\). No value is prescribed off \(S\). This gives **one mixture for all balls**. A global maximum is used to dominate uniform weights. Stationarity alone does not certify a maximum.

### Step 1. Distances and odd cycles

Use ordinary distances in the entire graph, including zero-mass vertices. Other components have infinite distance. Let \(S_j\) be the finite level \(j\) and \(B_i=\bigcup_{j=0}^i S_j\). If two distinct vertices of \(S_j\) are adjacent, take their paths in one BFS tree. Below the last common ancestor at depth \(d<j\) the paths are internally disjoint. Their union with the edge gives a simple odd cycle of length \(2(j-d)+1\le2j+1\). Equivalently, splitting an odd closed walk at repeated vertices retains a shorter odd closed walk until a cycle remains. Simplicity excludes loops at level zero.

Thus every \(S_j\) for \(j<k\) is independent. Adjacent finite distances differ by at most one, so distance parity properly colors every \(B_i\) with \(0\le i<k\). Its entire edge boundary runs between \(S_i\) and \(S_{i+1}\). No independence of \(S_k\) is needed.

### Steps 2 and 3. Switching and the two factors of two

Write \(s_i=x(S_i)\), \(W_i=x(B_i)\), \(W_{-1}=0\), and \(e_i=\sum_{u\in S_i,v\in S_{i+1},u\sim v}x_ux_v\). Each boundary edge occurs once. Fix a cheapest cut and denote its monochromatic weights internal to the ball and crossing the boundary by \(L,H\). In the two parity orientations internal loss is zero, and the boundary losses sum to \(e_i\). All outside-only edges keep their cost. By optimality,
\[
 L+H\le e_i/2,\qquad
 \sum_{v\in B_i}x_v g_C(v)=2L+H\le 2(L+H)\le e_i .
\]
The **weighted** degree sum counts internal edges twice and boundary edges once. Averaging the left side gives \(2F W_i\), including when the ball contains zero weights. Thus \(FW_i\le e_i/2\). The first half comes from orientation averaging. The second degree-counting factor cancels the two from the gradient identity.

### Steps 4 and 5. Recurrence, endpoints and conclusion

Nonnegative weights and simplicity give
\[
 2FW_i\le e_i\le s_i s_{i+1}\le (s_i+s_{i+1})^2/4,\qquad
 W_{i+1}-W_{i-1}\ge2\sqrt{2FW_i}.
\]
The square root has the correct sign. At \(i=0\), every level-one vertex is a neighbor, so \(e_0=s_0s_1\). The **product** inequality, before AM–GM, yields \(s_1\ge2F\) by canceling \(s_0>0\). The displayed square-root recurrence by itself does not justify that cancellation. An unsupported root gives only \(0\le0\) here.

Set \(c=\sqrt{F/2}\). Then \(W_0=s_0\ge c^2\,0^2\) and \(W_1=s_0+s_1\ge2F=4c^2\ge c^2\). For \(1\le i<k\), inserting both induction hypotheses gives
\[
 W_{i+1}\ge c^2(i-1)^2+2\sqrt{2F c^2i^2}
          =c^2((i-1)^2+4i)=c^2(i+1)^2 .
\]
For \(k=1\) the bases suffice. For \(k=2\) only \(i=1\) is used, yielding \(W_2\ge4c^2\). Empty higher levels cause no logical gap. With \(F>0\), \(W_i\ge s_0>0\) forces \(e_i>0\) for \(i<k\), excluding a supported isolate or a supported root of eccentricity below \(k\) within its component. Other components need not be reached. The only mass bound needed is \(W_k\le1\). Therefore
\[
 \boxed{D_2/N^2\le F\le2/k^2}.
\]

### Independent stress tests and limitations of the pilot remarks

The verifier enumerates cuts modulo global complement, with integer vertex masses \(w\), total \(T\) and cheapest integer cost \(m\). It tests \(2m\,w(B_i)\le T\,w(E_{\rm bdry})\) at a certified mixture, where an edge has mass \(w_uw_v\). It checks the switch inequality for every cheapest labeling even without stationarity. Odd girth is the minimum \(2j+1\) over same-level edges and roots. Step 1 proves one direction. For the reverse, start at a vertex of a shortest odd cycle. Some cycle edge has equal endpoint distances by parity, both at most half the cycle length rounded down. All allowed \(k\) up to the finite limit are checked. For bipartite cases \(D_2=0\) is checked directly, with additional radii through \(N+2\).

* For every one of the 1,099 labeled simple graphs on 1–5 vertices, both uniform and powers-of-three masses were tested. The exact feasibility search at uniform weights found 457 mixtures, 30 with positive cost. It enumerates independent column subsets of distinct active degree profiles augmented by a row of ones, with target degree \(2m/T\) on the support. Dependent positive columns can always be reduced by moving along a dependence until a probability vanishes. All systems and substitutions use rationals.
* The larger tests include odd cycles through 17, a forest, two triangles sharing a vertex, disconnected odd components, a zero-weight tail and isolate, \(K_9\), the Grötzsch graph, and unbalanced split vertices. For the cycle-based maximum tests, a homomorphism to \(C_g\) lets one pull back each labeling with one bad cycle edge. For fiber masses \(z_i\) summing to one, the minimum adjacent product is at most \((\prod z_i)^{2/g}\le1/g^2\). Exhaustive cuts attain that upper bound at the test masses. Thus these include genuine non-transitive global maximizers.
* For example, on the split \(C_7\) the vertex fibers in order are \(0,1,2,3,4,5,6,0,1,4\) with masses \(9,4,10,10,2,10,10,1,6,8\) divided by 70. The solver found masks \(298,330,362,596,842,850,852\) with probabilities \(1/7,3/28,1/7,1/21,5/28,1/7,5/21\). Bit \(v\) is vertex \(v\)'s color. The common normalized degree is \(2/49\). On the uniform bowtie the common degree is \(4/25\), yet concentrating on one triangle improves \(2/25\) to \(1/9\).
* Negative controls reject unconditional use of the ball bound. A heavy isolate next to a separate \(C_5\) has positive mass and zero boundary. On \(C_5\) with masses 100 each and a two-edge tail of masses 1 and 700, the heavy tip at radius zero gives \(2(10000)(700)>1201(700)\) in integer units. Both fail mixture feasibility as expected.

Two ancillary statements need qualification. In the limiting paired profile, equality concerns the product constraints as \(s_0\to0\). AM–GM is strict between unequal consecutive levels. Also the claimed interlevel density \(1/2\) on cycle blow-ups need not hold for vertex-rooted balls. In a balanced \(C_5\) blow-up of part size \(t>1\), level one has \(2t\) vertices and level two includes the other \(t-1\) root twins. There are \(2t^2+2t(t-1)\) edges out of \(2t(3t-1)\) possible, strictly more than half. Neither assertion enters the theorem. The sharper suggested target cannot include \(k=1\) without qualification, since \(D_2(K_5)=4>25/9\).

### Claim 1 priority — N1

The decisive source is János Komlós, [Covering odd cycles](https://doi.org/10.1007/BF01215920), Combinatorica 17 (1997), 393–400. I checked the [author-uploaded paper, §1.3 and §3, pp. 394 and 396–397](https://www.researchgate.net/profile/Janos-Komlos/publication/220441458_Covering_odd_cycles/links/5ebcf743458515626ca80163/Covering-odd-cycles.pdf#page=4). His edge hitting number equals \(D_2\). Theorem 2 settles the order, and the proof explicitly gives \(8eN^2/(g-1)^2\), or **\(2eN^2/k^2\)** for \(g=2k+1\), where \(e\) is Euler's number. He peels BFS balls, paying the whole interface, and his Lemma 3 gives \(2e/t^2\) for the normalized consecutive-level product. He even identifies \(4/t^2\) as the continuous heuristic. [Krivelevich, Nutov, Salavatipour and Verstraete, Lemma 2.8](https://mathweb.ucsd.edu/~jverstra/PAPERS/cycle%20packing.pdf#page=10) reproduce the sequence bound.

A cross-check also locates the improvement precisely. In any current graph of order \(n\), some \(i<k\) has \(s_i s_{i+1}\le4n W_i/k^2\) for level and ball **counts**. Otherwise the same induction with \(F=2n/k^2\) gives \(W_k>n\) (strict base at 1 and strict steps). Color the remainder recursively and extend by the cheaper parity orientation. For \(b=W_i\), total loss is at most \(2((n-b)^2+nb)/k^2\le2n^2/k^2\). This independent derivation needs no stationarity. The improvement fits directly into Komlós's method. I found no earlier matching or stronger all-\(k\) coefficient in the checked sources. The priority judgment is limited to the sources I could verify.

| Other source checked | Bearing on the bound |
|---|---|
| [Erdős–Faudree–Pach–Spencer (1988), Theorems 1–2](https://www.renyi.hu/~p_erdos/1988-12.pdf) | Triangle-free estimates in terms of edge count and a bound below \(N^2/18\) asymptotically. No inverse-square odd-girth parameter there. |
| [Győri–Kostochka–Łuczak (1997)](https://kostochk.web.illinois.edu/docs/old/dm97gl.pdf) | For odd girth at least \(\varepsilon N\), the edge estimate has a squared logarithmic loss, \(200\varepsilon^{-2}\log^2(10/\varepsilon)\). Their vertex deletion estimate is a different quantity. |
| [Sudakov (2007)](https://kam.mff.cuni.cz/~matousek/cla/sudakov-making-bipartite.pdf) | Sharp \(N^2/9\) for \(K_4\)-free graphs. |
| [Fox–Sudakov](https://arxiv.org/abs/0906.3530) and [Fox–Keevash–Sudakov](https://arxiv.org/abs/0809.4690) | Small-diameter edge pieces can share vertices and their colorings can conflict. The related inverse-square feedback bound concerns directed girth and deleting arcs. |
| [Korándi–Roberts–Scott](https://arxiv.org/abs/2004.10685) | Exact stability near Turán density with clique exclusion. The density hypothesis is substantial. |
| [Beke–Janzer](https://arxiv.org/abs/2309.13027) | Maximizes odd-cycle counts under cycle exclusion. Counting copies does not directly bound the minimum hitting set for all odd cycles. |
| [Balogh–Clemen–Lidický (2021)](https://arxiv.org/abs/2103.14179) | Triangle-free bound \(N^2/23.5\) and sharp ranges by density. This can be stronger for small \(k\). |

## Claim 2 — VERDICT: PASS

### Domain and exact equality

Use a finite simple graph with at least one edge, integer \(\ell\ge1\), and nonzero real symmetric **entrywise** nonnegative \(A\) supported on edges. This forces \(A_{ii}=0\). Write \(\lambda_1\ge\cdots\ge\lambda_n\), \(\lambda_i^+=\max(\lambda_i,0)\), and \(P_\ell(A)=\sum_{i\le\min(\ell,n)}(\lambda_i^+)^2\). The vector family must also be nonzero. For an edgeless graph the matrix ratio has empty domain, while the vector objective is zero for nonempty vertex set. Thus the phrase “for each graph” needs either the edge hypothesis or the convention that the best nonnegative inequality constant is zero on edgeless graphs, including the null graph. An ordinary supremum of an empty set does not give the asserted identity.

Put \(B=XX^\top\) with rows \(x_i\in\mathbb R^\ell\). These are exactly the PSD matrices of rank at most \(\ell\), by spectral factorization and padding. Define \(H(B)_{ij}=\max(B_{ij},0)\) on edges and zero elsewhere. Frobenius products sum over **ordered** pairs. The numerator \(\|H(B)\|_F^2\) counts each undirected edge twice. The denominator \(\|B\|_F^2\) includes the diagonal \(\sum_i\|x_i\|^4\) and all nonedges. Clipping acts entrywise only in \(H\).

1. Given \(A\), let \(B=\sum_{i\le\min(\ell,n)}\lambda_i^+v_iv_i^\top\) in an orthonormal eigenbasis. A positive entry ensures a positive Rayleigh quotient on the all-ones vector, so \(B\ne0\). Then
   \[
   P_\ell(A)=\|B\|_F^2=\langle A,B\rangle
      \le\langle A,H(B)\rangle\le\|A\|_F\|H(B)\|_F .
   \]
   Squaring and dividing yields \(P_\ell(A)/\|A\|_F^2\le\|H(B)\|_F^2/\|B\|_F^2\).
2. For arbitrary PSD \(B\) of rank \(r\le\ell\), expand it in orthonormal eigenvectors \(u_j\) with decreasing positive coefficients \(b_j\). For each \(j\le r\), \(\sum_{a\le j}u_a^\top A u_a\le\sum_{a\le j}\lambda_a\). Indeed the weights on the eigenvalues in this sum are squared projection lengths in \([0,1]\) adding to \(j\), maximized by filling the first \(j\) places. Multiply by \(b_j-b_{j+1}\) with \(b_{r+1}=0\) and sum. Thus
   \[
   \langle A,B\rangle\le\sum_{j=1}^r b_j\lambda_j
      \le\sum_{j=1}^r b_j\lambda_j^+
      \le\|B\|_F\sqrt{P_\ell(A)} .
   \]
   Choose \(A=H(B)\). If nonzero then \(\langle A,B\rangle=\|A\|_F^2\), giving the reverse comparison after squaring and dividing. If zero the vector ratio is zero and cannot improve the positive optimum. No division by zero or squaring of a negative left side is needed.
3. Both objectives are homogeneous in their own matrices. Restrict each to Frobenius norm one. The constraints are closed, including rank at most \(\ell\) by vanishing minors. The resulting compact sets are nonempty, and the objectives are continuous. Both maxima exist and agree. The constructions send optimizers to optimizers up to scaling. There is no claim that an arbitrary trial Gram matrix is the spectral truncation of its clipped matrix.

### Integer witness and independent spectral calculation

Exhaustion of the 330 four-sets found zero cliques of size four. The 35-edge host has 32 triangles, including \(\{0,2,4\}\). Clipping leaves 28 positive edges. The support retains \(\{0,2,6\}\) with weights \(128,76,104\), so **both clique numbers are three**. The first three vector rows have determinant \(-446\), hence the Gram rank is three. The verifier prints every entry of both integer matrices. The clipped-off host edges are \((0,4),(0,9),(1,8),(1,10),(2,4),(2,7),(3,8)\).

The exact checks give
\[
 \sum_{\{i,j\}\in E}(B_{ij})_+^2=233021,\quad
 \langle A,B\rangle=\|A\|_F^2=466042,\quad
 \|B\|_F^2=696303 .
\]
Consequently
\[
 \frac{\sum_{i\sim j}^{\rm ordered}(B_{ij})_+^2}{\sum_{i,j}B_{ij}^2}
 =\frac{\langle A,B\rangle^2}{\|A\|_F^2\|B\|_F^2}
 =\frac{466042}{696303}=\frac23+\frac{1840}{696303}.
\]
This alone proves violation by the variational bound. To test the actual eigenvalues independently, the verifier computes \(p(t)=\det(tI-A)\) by the Faddeev–LeVerrier recurrence \(R_0=I,\ c_j=-\operatorname{tr}(AR_{j-1})/j,\ R_j=AR_{j-1}+c_j I\). It checks exact division, \(R_{11}=0\) and \(-2c_2=\|A\|_F^2\). Coefficients in descending order are

~~~
1  0  -233021  -28054266  14936879402  3301998416164
-100815375450772  -87935808498817100  -9649624562202539663
-434505955185395064312  -7168399647614731966128  1261015919289712920064
~~~

The Sturm chain starts at \(p,p'\) and takes negative remainders over \(\mathbb Q\), clearing denominators and content by positive scalars only. The last term is a nonzero constant. One plus the maximum absolute row sum is 528. Variation counts at \(-528,0,528\) are \(11,4,0\). Hence there are four positive and seven negative simple eigenvalues. The following integers specify open isolating intervals \(I_j=(a_j/10^{42},(a_j+1)/10^{42})\). At the left and right endpoints the variation counts are \(j,j-1\) respectively, so no higher root is missed.

| \(j\) | \(a_j\) |
|---|---:|
| 1 | 433513829689161800975427916411382843441426509 |
| 2 | 267428726388783063071035157215456616739209626 |
| 3 | 229799805462625047554908866578864783976482121 |

**Exact algebraic value.** Let \(\alpha_j\) be the unique root of the displayed polynomial in \(I_j\). The required ratio is
\[
 R=(\alpha_1^2+\alpha_2^2+\alpha_3^2)/466042 .
\]
With \(d=6700261238694162651655908747486736620665\), the endpoint squares give the certified enclosure
\[
 \frac23<\frac{466042}{696303}
 <\frac{d}{10^{40}} < R <\frac{d+1}{10^{40}} .
\]
In particular \(R=0.6700261238694162651655908747486736620665\ldots\). The rational witness is a strict lower bound.

Adding \((0,1)\) creates the clique \(\{0,1,4,8\}\), detected by the clique scan before any edge-count check. Changing the first coordinate of \(x_0\) from 10 to 11 fails the ratio test. Incrementing both \(A_{02},A_{20}\) by one fails reconstruction while preserving symmetry. The verifier requires the specific rejection in each case.

### Claim 2 priority — provisional N2 for the weighted rank-three failure

* [Bollobás–Nikiforov, Conjecture 1](https://arxiv.org/pdf/math/0608453#page=2) ([2007 publication](https://www.sciencedirect.com/science/article/pii/S0095895606001420)) concerns the two largest adjacency eigenvalues. The usual noncomplete restriction matters for an untruncated second eigenvalue, since \(\lambda_2(K_n)=-1\). The positive-part formulation removes this issue.
* [Elphick–Linz–Wocjan, §4, Conjecture 2](https://arxiv.org/pdf/2101.05229#page=6) ([2024 publication](https://doi.org/10.1016/j.laa.2023.12.010)) uses ordinary adjacency matrices, \(2m\), and \(\min(n^+,\omega)\) terms. [The later positive square-energy bound](https://arxiv.org/abs/2607.18044) has \(n^2(1-1/\omega)^2\) on the right after squaring and concerns their other conjecture.
* [Coutinho–Spier–Zhang, §3.1, program (8) and Lemma 9](https://arxiv.org/pdf/2411.08184#page=11) already use bounded-rank Gram matrices and a conic comparison. [Coutinho–Liu–Spier–Tang–Zhang's weighted result](https://github.com/shengtongz/BN) and [their proof, especially the variational lemma and Gram bound](https://raw.githubusercontent.com/shengtongz/BN/main/docs/sol.tex) explicitly cover two positive eigenvalues and use positive-part clipping on edges. [Zhang–Yuan, reference 3](https://arxiv.org/pdf/2610.36912#page=16) identifies the September 2026 source record. The two-term statement has direct precedent (N0). The all-rank equality is a useful elementary extension of those arguments. I would not position that duality alone as the main novelty.
* The search found December 2026 preprint reports of unweighted counterexamples at **large** ranks. [Hu's indexed record](https://aixiv.online/abs/2612.04205) reports \(3^{56}+1\) terms and [a subsequent indexed record](https://aixiv.online/abs/2612.05707) reports an upper bound of \(735{,}587{,}265\) terms. I could access their index records but could not retrieve the linked Zenodo PDFs. I treat these as priority leads only. If valid they also imply failure of the unrestricted weighted extension at some rank. Neither indexed result supplies a three-term obstruction.
* I searched the named literature, web and arXiv results under weighted spectral Turán, bounded-rank Gram programs, positive square energy, spectral clique bounds, the author names, rank three and the witness integers. I found no prior **three-term, clique-three, nonnegative edge-weighted** counterexample. N2 is restricted to that statement, subject to unindexed or inaccessible work. No minimality of 11 vertices or optimality of the ratio follows.

Here rank three describes the test Gram matrix and number of selected terms. The matrix \(A\) itself is invertible. This example also fails the product constraint for a vertex blow-up. On the positive four-cycle \(0,2,3,6,0\), opposite products \(128\cdot108\) and \(64\cdot76\) differ, impossible for weights \(a_i a_j\), including the normalized quotient of an independent-set blow-up. Thus this witness does not decide the unweighted three-term question.

## Reproducibility

Python 3.14.8, standard library only. Checks raise exceptions explicitly and remain enabled under optimization. From the output directory I ran

~~~sh
python3 -I -B ./independent_audit_claims12.py
python3 -I -O -B ./independent_audit_claims12.py
python3 -I -B -W error ./independent_audit_claims12.py
~~~

All exited zero and ended in PASS. Pairwise comparisons against the first captured stdout matched byte for byte. SHA-256 of each stdout was c736b6e10423afa6746ca4303648e5f199f07ebf4f8e7f55620252598274ecd1. No Python bytecode cache directory was found in either allowed tree. The receipt records the input and deliverable hashes.
