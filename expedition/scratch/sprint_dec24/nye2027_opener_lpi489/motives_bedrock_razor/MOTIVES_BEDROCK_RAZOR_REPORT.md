# LPI-479 | What three jet filtrations can certify

**ESCALATE_TO_PROVER · N1.** Formalize the sharp zero bound (II) and the multiplication test (III). A universal sign test for algebraic origin fails even on curves.
The strongest distinction here is between two inputs with **identical flags**. A single extra product dimension rules out one as the full three-point jet system of $\mathcal O_{\mathbf P^1}(n-1)$.

## The operator question and its limit

For smooth projective $X$ of dimension $d$, seek a universal $h(X)$ on which cycles act by composition, with duality and a trace computed by intersection with the diagonal.
If $T$ is a degree-zero correspondence, an algebraic degree projector $\pi_i$ gives $\deg(\Delta_X\cdot\pi_i T^r)=(-1)^i\operatorname{Tr}(T^r|H^i)$. Newton identities then recover that degree’s spectrum in characteristic-zero coefficients.
The hard steps include producing the projectors and Lefschetz inverse by cycles, separating homological from numerical triviality, and proving $(-1)^r\deg(x^2 L^{d-2r})>0$ on nonzero primitive algebraic classes of codimension $r\le d/2$, for ample $L$.
This is the common-trace mechanism for Betti, de Rham, étale and crystalline realizations where applicable. It presupposes realization theorems. [Grothendieck](https://webusers.imj-prg.fr/~leila.schneps/grothendieckcircle/StandardConjs.pdf) · [Milne §5](https://www.jmilne.org/math/xnotes/MOT.pdf)

**No-go.** On $n$ split points rational correspondences give every matrix and the trace of functions gives the positive dot product. Every rational flag triple occurs as images of three chains of projectors, using an adapted basis for each. Even fixed positive pairing permits all these triples.
For a genuine mixed example take $H^1(\mathbf G_m,\{1,2\})$. In path and loop periods $W_0=\langle(1,0)\rangle$, $F^1=\langle(\log 2,2\pi i)\rangle$ and its conjugate are three distinct lines, giving $m_{000}=-1$ after compressing jumps. [Kummer example](https://people.dm.unipi.it/gaiffi/webpagePisafeb2016/slides/dupont.pdf#page=63)
There is also a [Drinfeld shtuka](https://www.math.uni-bonn.de/people/scholze/Berkeley.pdf#page=11) with **any** prescribed triple of target flags in a fixed trivialization over $\mathbf F_p$, $p\ge3$, allowing an extra leg at infinity.
On the trivial bundle on $\mathbf P^1$ select adapted $G_a\in SL_n(\mathbf F_p)$ at three finite marks and weights $w_{ai}$ equal to column depths. Lift all three to one $G(t)\in SL_n(\mathbf F_p[t])$ by writing each as elementary factors and multiplying their off-diagonal parameters by the corresponding Lagrange indicator ($n=1$ is immediate).
Use $\Phi=G(t)\operatorname{diag}_i\prod_a(t-a)^{-w_{ai}}$ as the meromorphic Frobenius map over the prime field. At $u=t-a$, $L=\mathbf F_p[[u]]^n$, the image of $u^j\Phi L\cap L$ modulo $u$ is precisely the span of $G_a e_i$ with $w_{ai}\ge j$.
The [Krichever–Drinfeld analogy](https://math.mit.edu/~sdlh/notes/shtukas_intro.pdf#page=5) replaces differentiation by Frobenius in the operator picture. We retain actual local multiplication below. No KdV equivalence or absolute-shtuka realization theorem is assumed.

## I · What the signed cells lose

Use finite decreasing flags from $D=k^n$ to zero, $\Delta_i d=d_i-d_{i+1}$. The pair table classifies the pair. Its shift multiset $\mathrm{pos}$ can forget entries, e.g. zero-based permutations $(0,2,1),(1,0,2)$ both give $(-1,0,1)$.
At $U=P^i\cap Q^j\cap R^k$ write $A,B,C$ for the three immediate successors and $d=\dim U$. Put
$$b=\dim U/(A+B+C),\qquad h=\dim\frac{(A+B)\cap C}{(A\cap C)+(B\cap C)},\qquad H=\sum h.$$
Dimension addition gives $m=\Delta_i\Delta_j\Delta_k d=b-h$, hence $\sum b=n+H$. Lifting bases of all $b$ quotients generates every intersection by descending induction. Any such family must span each quotient using vectors at that cell, so this count is minimal. Thus $H=0$ iff a common adapted basis exists.
If one flag is complete, say $P$, then $b>0$ forces $B,C\subseteq A$ since $\operatorname{codim}_U A\le1$. Hence $H=\sum(-m)_+$ and nonnegative cells characterize splitting.
Without completeness, three distinct coplanar lines in dimension three have $b=h=1$ at the origin, with the same entire $d$ as three independent axes. This is minimal since in dimension two every nontrivial proper step has codimension one after deleting repeats.

**Deligne boundary.** For an opposed triple $(W_{-i},F^j,G^k)$ with integral indices, $m\ge0$ everywhere again characterizes splitting. Opposition on $\operatorname{gr}^W_w$ puts pure types $(p,q)$ on $p+q=w$. A nonzero intersection has a leading weight $j+k\le w\le-i$, so $m$ vanishes above $i+j+k=0$.
Also $\sum(i+j+k)m=0$ by the three one-variable marginals, since each pure type contributes $-w+p+q$. Thus nonnegativity forces support on that plane. There $m=d$, and the intersections inject into distinct pure types on the respective gradeds. Their dimensions sum to $n$, giving a common splitting by lifting the pure bases. The converse follows by counting basis vectors.

**Trace tensor law.** For any such minimal lifts $x_s$ and any nonzero weights $\lambda_s$, the ordinary and border ranks of $\sum_s\lambda_s x_s^{\otimes4}$ are both **$n+H$**. This is the fourth moment of coordinate multiplication on $k^{n+H}$ probed by $\ell\mapsto(\ell(x_s))_s$.
Indeed the $x_s^{\otimes2}$ are independent. At fixed $(i,j)$ their first images in $P^i/P^{i+1}$ are independent by taking the smallest $k$ in a relation, since later lifts lie in $C$. Their second images in $Q^j/Q^{j+1}$ are nonzero.
In a square relation pick a componentwise minimal $(i,j)$ present and apply these two quotient maps extended linearly to $D$. Every other pair dies. Independence follows, so the $2|2$ flattening $X\operatorname{diag}(\lambda)X^\top$, $X=[x_s^{\otimes2}]$, has full column-count rank over every field.
Degree three can fail even with positive weights. For independent rational $e,f$, writing powers for tensor powers, $3e^3+3f^3+6(e+f)^3=(2e+f)^3+(e+2f)^3$ has rank two by flattening, whereas the three lines have $H=1$.

## II · Sharp zero bound from the negative mass

For complete flags ($n\ge1$) put $N=n-1$, $o_P(v)=\max\{i:v\in P^i\}$ for $v\ne0$, and similarly for $Q,R$. Define
$$g=\max_{v\ne0}(o_P(v)+o_Q(v)+o_R(v))-N,\qquad D_0=\binom n2-H.$$
**Theorem.** Over every field, at every $0\le g\le2N$, the **minimum** possible $D_0$ is $\min(g,N)$. In particular $D_0<N$ forces total multiplicity $\le N+D_0$. At $D_0=N$ even $3N$ is possible.

**Proof.** Let $T_i$ be the support of the pair table $\Delta_j\Delta_k d_{ijk}$ on $P^i$. It has $n-i$ unit pivots by pair splitting, at most one per row and column. Since $m=1_{T_i}-1_{T_{i+1}}$,
$$H=\sum_i|T_{i+1}\setminus T_i|,\qquad D_0=\sum_i|T_i\cap T_{i+1}|.$$
Call a common pivot a survivor. When $P^i\cap Q^j\cap R^k$ stays unchanged, every pivot in its southeast rectangle survives, by equality of all intersections there.
Induct on $n$, with $g=0$ immediate. By symmetry take a maximizing $v$ of orders $(a,b,c)$ with $a>0$. Restrict to $P^1$ and compress the induced flags. Then
$$D_0=D'_0+s,\quad s=|T_0\cap T_1|,\qquad g'\ge g-\epsilon-\eta,\quad \epsilon=1_{Q^b\subseteq P^1},\quad\eta=1_{R^c\subseteq P^1}.$$
Indeed deleting repeated levels leaves the pivot counts unchanged. Each induced flag loses one jump, so the order $b$ becomes $b-\epsilon$ by computing $\operatorname{codim}_{P^1}(P^1\cap Q^b)$, and likewise for $c$.
If $s=0$, every nonzero pair intersection drops one. The initial pivots are opposite ($j+k=N$), since a pivot strictly northwest of another would see all four dimensions drop and survive. Hence $b+c\le n-2$ as $v$ survives, $\epsilon=\eta=0$, and $g\le n-2$. Induction suffices.
If $s\ge\max(1,\epsilon+\eta)$ the bound follows from $s+\min(g',n-2)$. The only remaining case is $s=1,\epsilon=\eta=1$. All $n-b$ pivots in $Q^b$ and all $n-c$ in $R^c$ survive, forcing $b=c=N$.
This common deepest line survives for $a$ steps. At step $a$ all other $n-a-1$ pivots survive since $v$ lies in all four defining intersections of each and then leaves. Thus $D_0\ge N$.

**Equality constructions.** Cutting an opposite pair by the sum of its coordinate forms leaves an opposite pair after compression, with consecutive basis differences as axes. Every nonempty coordinate interval drops one, so no pivot survives.
For $g\le N$ take opposite $Q,R$ and keep their last $Q$-axis $v$ for the first $g$ cuts defining $P$, summing on all other axes each time. Only $v$ survives each such cut. Finish with full sums. Then $v$ witnesses excess $g$ and the bound forces equality (opposition caps excess at $N$).
For $g\ge N$ make $v$ deepest for both $Q,R$ with opposite complement. Keep it for $g-N$ cuts as above, then remove it by taking the complement, preserving all remaining pivots. Finish with full sums. This costs $N$ survivors and every vector off the line has $Q,R$ order sum at most $n-2$.

**Jet interpretation.** Take isomorphisms $J_a:D\to B=k[t]/t^n$ defining the three order flags. A nonzero auxiliary satisfying prescribed prefixes exists iff their stacked rows have rank $<n$. Thus $g=0$ iff all total-$n$ prefix stacks are invertible iff $d_{ijk}=(n-i-j-k)_+$ by extending or truncating stacks.
This is also equivalent to $D_0=0$ since the displayed $d$ gives $m=+1,-1$ on total degrees $N,N-1$ respectively and zero elsewhere. Three distinct points on $\mathbf P^1$ attain this by factoring out the prescribed linear forms from degree-$N$ binary forms. Genuine jets **maximize** negative mass.

**Sparse Stepanov test.** In characteristic $p$ take monomials $x^{a_0},\dots,x^{a_N}$ with strictly increasing nonnegative exponents. Compress orders at $0,\infty$ to indices. Keep actual Hasse rows $\binom{a_i}{s}$ at $1$.
The first $n$ rows are invertible **and** $D_0=0$ iff $v_p(a_j-a_i)=v_p(j-i)$ for every $i<j$. Here the total order uses compressed endpoint indices.
Indeed endpoint constraints leave a contiguous window $I$. Its first $|I|$ rows have determinant $\prod_{i<j\in I}(a_j-a_i)/(j-i)$ over the integers by the binomial basis Vandermonde identity. Each window valuation sums pairwise valuation differences. Taking differences in both endpoints recovers each summand.
The full determinant alone fails first at $n=3$, $p=2$, $(0,2,3)$ with determinant $3$ but singular first two columns on the first two rows.

## III · The multiplication test for a specified algebraic family

Write $J=(J_a)$, let $A=B^3$ with coordinatewise multiplication and let $\tau$ sum the top coefficients, a perfect Frobenius pairing via $\tau(xy)$. The trace functional here is distinct from the Frobenius transport $\Phi$.
**Theorem.** Assume $n\ge2$, opposite first two flags and nonzero third residue on every simultaneous axis. Put
$$W=\langle Ju\,Jv:u,v\in D\rangle,\qquad e=\dim W-(2n-1).$$
This is the output flattening rank of $\tau(Ju\,Jv\,z)$ minus $2n-1$, with $z$ ranging over **all** $A$. Then $e\ge0$, with equality iff these are exactly the jets of $H^0(\mathbf P^1,\mathcal O(N))$ at $0,\infty,1$ up to source basis, local parameters and local unit trivializations. Even a single third value suffices if only that much data is supplied.

**Proof by recovering a shift.** Choose $f_i\in P^i\cap Q^{N-i}$ with third residue one. Denote their three images by $a_i,b_i,c_i$ and products by $w_{ij}=Jf_i\,Jf_j$. Here $a_i,b_i$ have orders $i,N-i$.
The $2n-1$ columns $w_{0i}$ and $w_{Nj}$ for $j>0$ are independent already at the first two places. The first block isolates the $w_{0i}$ and the second separates the rest.
If $e=0$, projection onto the first two places is injective on $W$. For $i+j=N$ only $w_{0N}$ can occur by the two top orders, and the third residue forces equality. For $i+j<N$ only $w_{0s}$ with $s<N$ occur since the second block is zero, and their coefficients sum to one.
Define $\phi,\psi$ on the first ring by $\phi(a_0a_i)=[i=N]$, $\psi(a_0a_i)=1$. Their product forms in basis $a_i$ are therefore
$$F_{ij}=[i+j=N],\qquad G_{ij}=[i+j\le N].$$
Since $F$ is invertible there is $h$ with $\psi(x)=\phi(hx)$. Multiplication by $h$ has matrix $F^{-1}G=(I-S)^{-1}$ for $S a_i=a_{i+1}$, $S a_N=0$. Hence $S$ is multiplication by $1-h^{-1}$, necessarily of order one.
Reversing indices gives the second progression. Thus equal index sums give equal products at both ends, hence also in the third ring by injectivity. So $c_i=c_0(c_1/c_0)^i$. The ratio has residue one and, for full jets, differs from one by a uniformizer since its powers span.
These are the monomials in local coordinates. Conversely their products depend only on $i+j$, giving equality. The proof works unchanged for the third ring $k$.

**Exact residual.** Expand $a_i a_j=\sum_s x_s a_0a_s$ and $b_i b_j=\sum_s y_s b_Nb_s$. Then $e$ equals the rank of the following columns over all $i\le j$.
$$\left(x_N-y_0,\ c_ic_j-\sum_s(x_s c_0c_s+y_s c_Nc_s)+x_Nc_0c_N\right).$$
This linear projection on the ambient product kills those $2n-1$ independent columns and surjects onto $k\oplus B$ by varying the first and third blocks. Its kernel is exactly their span.

**Flags alone.** Normalize $f_i$ by any common functional with kernel $R^1$. On $Q^1=\langle f_0,\ldots,f_{N-1}\rangle$ define $Sf_i=f_{i+1}$. The exact test for the three projective-line flags is
$(S-I)(R^j\cap Q^1)\subseteq R^{j+1}\quad(0\le j<N).$
Indeed identify $f_i$ with $x^i$. The operator is multiplication by $x-1$ after subtracting the identity. Starting with all polynomials, the inclusions force $R^j=(x-1)^j k[x]_{\le N-j}$ by dimension at every step. The converse is immediate.

**Sharp failures.** Over $\mathbf F_3$ take $n=3$, $a_i=t^i$, $b_i=t^{2-i}$, $c_0=1$, $c_1=1+t$. All three choices below have maximal negative mass and identical $d$.

| $c_2$ | $\dim W$ | Diagnosis |
|---|---:|---|
| $1+2t+t^2$ | 5 | Genuine jets |
| $1+t^2$ | 6 | The flags fail since $(S-I)(f_1-f_0)\notin R^2$ |
| $1+2t+2t^2$ | 6 | The flags agree exactly with the first row, but $c_0c_2\ne c_1^2$ |

Dimension three is minimal since $n=2$ has only three symmetric products. Dropping the third value can also fool the test. In $\mathbf F_3[t]/t^4$ take $(a_i)=(1,2t,t^2,t^3)$ and $(b_i)=(t^3,t^2,2t,1)$. The two-place rank is seven, yet none of the sixteen nonzero-on-each-axis value assignments preserves seven.

## IV · Ordinary tensor rank and the field

For the different cubic $T(v,x,y)=\tau(Jv\,x\,y)$ with $x,y\in A$, the first-slice matrix rank at $v\ne0$ is $3n-\sum o_a(v)$ by truncated multiplication. Its minimum is $\mu=2n+1-g$. This makes II a sharp bound on $\mu$, independently of III.
**Ordinary rank** satisfies $\operatorname{R}(T)\ge4n-1$. In any decomposition the second forms restricted to the last two blocks span their dual since no nonzero second vector annihilates all products. Kill $2n$ independent restrictions by taking the common kernel of the corresponding forms on $A$, a graph over block one.
Restrict the third input to block one. The remaining terms compute multiplication on $B$ paired by its trace. Among their first forms choose $n-1$ independent modulo the residue functional, possible since all first forms span the dual. Kill them at a vector with residue one. Its slice has rank $n$, proving the bound.
For genuine jets over $|k|\ge4n-1$, move the marks to finite points. By Chinese remaindering multiply polynomials of degrees $<n$ and $<3n$ via $4n-1$ evaluations, interpolate and reduce. Thus equality holds.
Over $\mathbf F_q$, summing ranks over $v$ also gives $\operatorname{R}(T)(q-1)q^{n-1}\ge3\sum_{j=0}^{n-1}(q^n-q^j)$ since each nonzero linear form is active that often and each order flag is complete.
For the binary $n=2$ triple the rank jumps to **8**. The three nonzero slices have ranks $5,5,5$. In multiplication coordinates let $M=\operatorname{diag}(U,I,I)$, $L=\operatorname{diag}(I,U,I+U)$, $U=E_{12}$ of size two.
With $Z=(e_1+e_3)(e_2+e_4)^\top+e_5e_5^\top$, the ranks of $Z,M-Z,L-Z$ are $2,3,3$, giving eight terms via $sM+tL=(s+t)Z+s(M-Z)+t(L-Z)$.

## Priority and verification

**N0.** [Deligne §1.2](https://www.numdam.org/item/10.1007/BF02684692.pdf#page=8) imposes opposition on weight gradeds. [Kashiwara §§1.6–1.7](https://ems.press/content/serial-article-files/42282?nt=1#page=5) and [Sabbah–Schnell §15](https://perso.pages.math.cnrs.fr/users/claude.sabbah/MHMProject/mhm_chap15.pdf) cover compatibility and distributivity. [Eriksson–Linusson](https://fpsac-archive.github.io/FPSAC96/ARTICLES/18Eriksson.pdf), [Terwilliger](https://arxiv.org/abs/1408.0143) and [universally decodable matrices](https://arxiv.org/abs/cs/0601075) precede the array, generic flags and prefix criterion.
**N1, no N2 claim.** The sharp minimum in II, quartic lift identity and explicit two-form reconstruction in III are the proposed synthesis. III is a special [Castelnuovo-type](https://eisenbud.github.io/papers/pdfs/1982-002.pdf#page=10) statement for thick points, close to [product-code rigidity](https://arxiv.org/abs/1501.06419). [Scholze–Weinstein §11](https://www.math.uni-bonn.de/people/scholze/Berkeley.pdf) requires bundle and Frobenius data beyond these flags. No conclusion about all cycle classes, global heights or absolute shtukas follows.

The proofs above are field-independent unless specified. The oracle exhausts unordered binary partial triples through $n=3$, fixes one flag and permutes the second after simultaneous splitting for complete triples, and enumerates normalized triangular ends with full-rank third jet of length $1$ or $n$ for $(n,p)=(2,2),(2,3),(3,2),(3,3),(4,2)$. Sparse tests use nonempty subsets of $0,\dots,11$ at $p=2,3,5,7$.

Run `python3 -I -B verify_motivic_razor.py`. SHA-256 of the script is `25a8eaa06a6726c85db8a2fbb6d72cbcf9863440a260c21b6b7451b74a1b668b`.
SHA-256 of stdout including the final LF is `52a392c1337697f5d297afdb573eead5986554da6f28c4c8590c1c9c6591be52`.

```text
F2 partial n<=3 unordered=8457 split=5572 hidden=7
F2 complete n<=4 cases=7693 minLoss(n=4)=[0, 1, 2, 3, 3, 3, 3] extremizers(n<=9)=81
F3,F5 complete n=3 cases=1428 stability+sliceSum=OK
Hasse sparse=16380 allWindows=1886 fullOnlyFalsePos=2426
normalized jets cases=17914 rigid=358 gaps=[(0, 358), (1, 7044), (2, 3856), (3, 6656)]
F3 n=3 identical d, product ranks=[5, 6, 6] two-leg n=4 rank=7 extensions=0/16
Q cubic rank=2 vs quartic=3 | F2 pencil sum=15 witness=[2, 3, 3] rank=8
PASS
```
