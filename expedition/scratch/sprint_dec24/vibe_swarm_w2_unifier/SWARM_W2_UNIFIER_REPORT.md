# Second Witt obstructions under changes of lift and presentation

**astra-unifier · clock-hodge-w2-unifier · 31 December 2026**

## Executive verdict

The common invariant is a divided residual in a specified cokernel. Its meaning depends on which entries are unknowns. A tensor flip changes the space of allowable corrections. Changing a matrix lift can translate the residual while the vector correction space stays fixed. These operations have different tests.

The main transfer is a single Smith theorem for a residual unipotent block. It gives the ramified clock law in dimension two and the full return filtration for **every linear lift** of a cusp block of odd size $n<p$. For odd $p$, separate formulas at $n=p-1$ and $n=p$ complete the list of Smith valuations for all such blocks of sizes $2$ through $p$, including infinite valuations. Defect rank alone cannot recover this filtration.

| Result | Verdict | Exact scope |
|---|---|---|
| Square-zero linearization, dual obstruction and kernel counts | N0 | A fixed polynomial system over $\mathbb Z/p^2$ |
| Universal Second-Witt Obstruction Split Theorem, §1 | N1 formulation | Necessary and sufficient tests for gauge descent, move escape and dependence on external lifts, including a count of the parameters on which any specified move switches the outcome |
| A, B, C, D source witnesses, §§2–3 | Prior results, N1 replay | Small switches, a four-flip integer certificate, clock counts, both degree-35 signs and two mod-nine lifts |
| Defect spectrum and simultaneous clock–cusp Smith theorem, §§4–5 | N1 derivation | All linear lifts, with the short-block formula for $2\le n\le p-2$ and a separate valuation test at $n=p-1$ |
| Boundary theorem and conductor criterion, §§6–7 | N1 derivation | All $n=p$ lifts at every precision, plus a specified polynomial action on the defect image |
| Three mutually exclusive intrinsic types, universal rank test, residual determination of the conductor identity | Refuted | Counterexamples in §§1–5 |
| Publication priority | No N2 claim | No literature-priority determination |

N0 means standard mathematics. N1 means a derivation, sharpened statement or certificate established here. The new transfer goes beyond the supplied clock computation and the translation-only iterate calculation. N2 would require independent evidence of research priority.

## 1. Universal Second-Witt ($W_2(\mathbb F_p)$) Obstruction Split Theorem

### 1.1 Data and cohomology

Write $k=\mathbb F_p$ and $R=W_2(k)=\mathbb Z/p^2$. Identify $pR$ with $k$ by $pa\mapsto\bar a$. Use finite free coordinates and fix a polynomial system $F(x,\lambda)=0$ over $R$, a residual solution $(x_0,\lambda_0)$, and reference lifts $(\hat x,\hat\lambda)$. Unknown corrections are $u\in U$ and allowed external parameter corrections are $a\in P$. These are vector spaces over $k$, with any linear restrictions incorporated into the coordinate maps. A **gauge change** here means changing the reference lift of the unknown in its allowed affine fiber.

Set
$$
 b=F(\hat x,\hat\lambda)/p\bmod p,\quad
 J=d_xF\bmod p,\quad D=d_\lambda F\bmod p,\quad
 C=[U\xrightarrow{J}V]\quad\text{in degrees }0,1.
$$
Thus $H^0(C)=\ker J$, $H^1(C)=V/\operatorname{im}J$. Let $q$ be the quotient map, $c=qb$ and $\delta=qD$. A change of presentation is specified separately by a graph of residual solutions with possibly different complexes $C_s$. Its edges must preserve the declared underlying task, for example the target tensor. Write $c_s(a)$ for the corresponding class when parameters are fixed consistently. Edges can be directed.

### 1.2 Statement

1. **Rigid / gauge-canonical.** A family of residuals descends to a single class precisely when every allowed difference belongs to $\operatorname{im}J$, equivalently every $\ell\in\ker J^*$ kills all differences. This always holds under gauge changes here. At parameter $a$, liftability is equivalent to $c+\delta a=0$. A nonempty solution fiber is a torsor under $H^0(C)$. Rigidity under *all* parameter changes is equivalent to $\delta=0$. If moves come with specified cohomology isomorphisms $\tau_e$, class compatibility also requires and suffices that $c_t(a)=\tau_e c_s(a)$ on every edge $e:s\to t$ for every allowed $a$. Without transport, rigidity of the **outcome** under moves means exactly that the zero/nonzero bit agrees across every edge.

2. **Move-escapable / flip-mutable.** At fixed parameters an obstructed presentation $s$ escapes exactly when some reachable $t$ has $0=c_t(a)\in H^1(C_t)$. Equivalently, along some path starting at $s$ there is a first edge whose source admits a dual detector and whose target admits none. For a common ambient $V$, put $I_s=\operatorname{im}J_s$, $I_t=\operatorname{im}J_t$. If $b_t-b_s\in I_s+I_t$, choose
   $$
   w\in(b_s+I_s)\cap(b_t+I_t),\quad
   H\subseteq I_s\cap I_t,\quad P_s=I_s/H,\quad P_t=I_t/H.
   $$
   The edge switches liftability iff $w+H\in P_s\triangle P_t$, with escape from $s$ iff $w+H\in P_t\setminus P_s$. A common detector exists iff $w\notin I_s+I_t$. If the difference hypothesis fails, test the two classes separately. No common representative exists.

3. **Lift-dependent / non-canonical.** With external parameters forgotten, the fixed-unknown class varies iff $\delta\ne0$. Its attainable set is $c+\operatorname{im}\delta$. A nonzero class is removable by parameters iff $-c\in\operatorname{im}\delta$. The liftability bit varies iff both $\delta\ne0$ and $-c\in\operatorname{im}\delta$. Allowing the parameters as unknowns gives a canonical class in $H^1(C)/\operatorname{im}\delta$. Dependence of the raw residual itself is measured by $D\ne0$ with the reference unknown held fixed.

These tests are simultaneous. For an initially obstructed vertex one may record two Boolean flags for escape by moves at fixed parameters and class variation by parameters at fixed vertex. Both zero means rigidity in those senses. Both one means a mixed case. If both operations are allowed, with a common free parameter space, escape is equivalent to
$$
 \exists\,t\text{ reachable}\quad -c_t\in\operatorname{im}\delta_t .
$$
For a restricted set of choices use the actual image of that set, without taking its linear span. Reachability here is independent of parameters and does not require solvable intermediate vertices.

### 1.3 Proof

In each monomial all terms with two corrections vanish since $(pR)^2=0$. Hence
$$
 F(\hat x+pu,\hat\lambda+pa)/p\bmod p=b+Ju+Da .
$$
The same proof works for any system with this affine expansion. The possible changes under gauge are exactly $\operatorname{im}J$. A vector outside that subspace is separated by a linear form obtained by extending a basis. This proves the descent and detector tests. Solutions of $Ju=-b-Da$ differ by exactly $\ker J$. The sequence
$$
 0\longrightarrow\ker J\longrightarrow\ker[J\ D]
 \xrightarrow{(u,a)\mapsto a}P\xrightarrow{\delta}H^1(C)
 \longrightarrow\operatorname{coker}[J\ D]\longrightarrow0
$$
is exact. Indeed a projected parameter occurs precisely when $Da\in\operatorname{im}J$, and the last quotient kills exactly the classes of $Da$. This gives all parameter tests, including the distinction between variation and hitting zero.

For an edge, the two affine cosets intersect precisely under the difference hypothesis, by writing $b_t-b_s=i_s-i_t$. Their common point $w$ belongs to $I_s$ precisely when $c_s=0$, and likewise at $t$. Passing modulo $H$ preserves both tests. A common detector must vanish on $I_s+I_t$ and take a nonzero value on $w$. Basis extension proves the converse. The graph statements follow by composing the specified transports or following the first transition to zero. Equivalently the function $s\mapsto\mathbf1_{c_s\ne0}$ is a graph $0$-cocycle precisely when no edge switches. The difference of this function along edges is a coboundary. There is no new graph $H^1$ invariant in that observation. $\square$

**Why a disjoint trichotomy fails.** Over $\mathbb Z/4$, take $F(x,\lambda)=2x+\lambda$, $\bar\lambda=0$. Allow the residual move $0\leftrightarrow1$ and the external choices $\lambda=0,2$. Here $J=0$ and the class is $\bar x+\lambda/2$. At $(1,0)$ either change separately removes the obstruction. Gauge descent still holds. Conversely a nonconstant family $(1,a)$ with $J=0$ never hits zero. A changing class and a changing solvability bit are different assertions.

### 1.4 Counting switches when moves and parameters coexist

For a common parameter space $P$ of dimension $m$, define
$$
 Z_s=\{a\in P:\delta_s a=-c_s\},\qquad
 \delta_{st}=(\delta_s,\delta_t):P\to H^1(C_s)\oplus H^1(C_t).
$$
For any linear map $D$ out of $P$ put $N(D,b)=p^{m-\operatorname{rank}D}$ if $-b\in\operatorname{im}D$, and zero otherwise. The number of parameters for which an edge $s\to t$ kills an obstruction is exactly
$$
 |Z_t\setminus Z_s|
 = N(\delta_t,c_t)-N(\delta_{st},(c_s,c_t)).
$$
Indeed the first term counts a fiber, empty or a translate of the kernel. The second counts the intersection using the simultaneous equations. Reversing the indices counts creation. Both counts vanish precisely when the edge preserves the outcome for **every** parameter. This test uses a direct sum, so it even works across different cokernel dimensions. For a prescribed initial parameter $a_0$ with $a_0\notin Z_s$, both operations are indispensable exactly when $Z_s$ is empty, every reachable $Z_t$ omits $a_0$, and at least one reachable $Z_t$ is nonempty.

For instance take $F(x,\lambda)=(2(1-x),2x+\lambda)$ over $\mathbb Z/4$, with the residual move $0\leftrightarrow1$ and $\lambda=2a$. Here $J=0$, $Z_0=\varnothing$ and $Z_1=\{1\}$. From $(x,a)=(0,0)$ the only successful pair is $(1,1)$. Separate single-operation escape tests would miss it.

## 2. A · Tensor presentations

Let $V=A\otimes B\otimes C$ over $\mathbb F_2$, with fixed integral target $M$. For a binary presentation $S$ set
$$
 F(S)=\sum_i u_i v_i w_i-M,\qquad
 I_S=\sum_i(A v_i w_i+u_i B w_i+u_i v_i C).
$$
Products denote outer products. The three summands are precisely the three partial derivatives. Thus the class of $K_S=F(\hat S)/2\bmod2$ lies in $V/I_S$. A flip preserves the reduced tensor, while replacing the presentation.

For an ordinary flip we retain both nonzero output products. If an output has a zero factor and is deleted, its derivative block must be deleted too. For the flip $ubc,ude\mapsto u(b\oplus d)c,ud(c\oplus e)$ the identity $x\oplus y=x+y-2x\odot y$ on bits gives the integer change
$$
 2u[dc-(b\odot d)c-d(c\odot e)].
$$
Let $I_0$ come from untouched terms. The divided change lies in
$$
 H=I_0+uB\langle c,e\rangle+u\langle b,d\rangle C+A(bc+de).
$$
Both opposite spans and the sum $bc+de$ are preserved modulo two. The old image is $H+Abc$ and the new one $H+A(b+d)c$, since adding the corresponding first partial to $A(bc+de)$ recovers the other partial with the same varying vector. This proves the §1 switch test with $w=K_S$. In the quotient by the sum of images both classes coincide, even on a switching edge.

**Sharp small witnesses.** Masks have low bit at coordinate zero, last tensor index fastest. With arbitrary integral target in dimensions $(2,2,2)$ use $(1,1,1),(1,2,2)$ and add twice $(2,3,1)$ to the bit target. The old second first-leg slice permits only diagonal corrections. The extra mask has an off-diagonal entry and is a new first partial. The common carry change does not affect this test. One term admits no flip.

For two terms and the canonical bit target the carry is $u(b\odot d)(c\odot e)$. Projection of the opposite factors modulo $\langle b,d\rangle,\langle c,e\rangle$ kills the old image. The projected product vanishes iff one of the two factors is in the corresponding span, in which case the carry lies in the common opposite partials. The same projection kills the new image, so switching is impossible. For a two-term merge with $b=d$ the bit target is $ub(c\oplus e)$. Lift the first term with factor $c$ and the second with factor $(c\oplus e)-c$, which reduces to $e$. This gives equality over the integers. The case $c=e$ follows by exchanging legs, and the same construction works for identical terms with zero target. With additional untouched terms, undoing a merge this way still preserves any success, using the lifted common factors. The ordinary two-output image formula need not survive deletion.

In $(2,2,3)$ take $(3,3,1),(3,1,3),(1,3,5)$ and flip the first pair. The new pair is $(3,2,1),(3,1,2)$. The target mask is 679, carries 73 and 8, and image dimensions 11 and 12. Initially the all-ones functional kills every partial because each product has at least two even-weight factors. It reads 1 on the carry. Afterward the image is full, as verified by elimination. Omitting the third term gives two successes for the corresponding bit target. Taking $(1,3,3),(1,5,5)$ in $(1,3,3)$ gives two failures by the preceding projection. This proves both minima and rules out any decision from the flipped pair alone.

**Rank-63 replay.** In the supplied zero-based $\langle4,4,5\rangle$ archive order, flip positions $(57,52),(59,57),(59,58),(60,56)$ successively, with common third leg. Update $u_s\gets u_s\oplus u_t$ and $v_t\gets v_t\oplus v_s$. The supplemental verifier reconstructs the target with ones at $(4i+j,5j+h,4h+i)$, reduces all partials by binary elimination and checks the embedded integer export.

| Step | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| Tangent dimension | 3269 | 3270 | 3270 | 3266 | 3263 |
| Liftable mod 4 | No | No | No | No | Yes |

All 6,400 integer coefficients agree at the endpoint, and the binary factors agree with the path. The successful image has the **smallest** dimension on this path. The shortest-distance and uniqueness claims rely on the original radius-four census [A, §§4–5], which this replay does not repeat.

## 3. B, C and D · Fixed returns and varying operators

### 3.1 The common linear equation

For a fixed integral return $Q$ on a free rank-$d$ lattice, a residual fixed vector $v$ has obstruction
$$
 [(Q-I)\tilde v/p]\in\operatorname{coker}(\bar Q-I).
$$
This is §1 with $J=\bar Q-I$. At full return $\bar Q=I$, write $W=(Q-I)/p\bmod p$. The class is exactly $Wv$. All $p^d$ lifts of $v$ work or all fail. Since $\ker W$ has size $p^{d-r}$ for $r=\operatorname{rank}W$, there are $p^{2d-r}$ fixed vectors upstairs. A change of basis transports $v$ and conjugates $W$, preserving the outcome. The rank of the **carry map** $W$ is the codimension of the subspace of liftable residual vectors. The rank of the **correction map** $J$ counts available correction directions. They play different roles.

If $Q=T^a$ and the matrix lift itself varies by $pH$, the additional divided correction is
$$
 \mathcal D_a(H)=\sum_{i=0}^{a-1}\bar T^i H\bar T^{a-1-i}.
$$
Expand the product and retain just one insertion. For a fixed vector the external response is $q(\mathcal D_a(H)v)$. For the different problem of lifting the relation $T^a=I$ it is the matrix differential $\mathcal D_a$ itself that supplies the correction space. In particular the matrix class in $\operatorname{End}(k^d)/\operatorname{im}\mathcal D_a$ is always canonical. The raw matrix and its rank need not descend to this quotient.

### 3.2 B · Companion matrices

Let $M=\left(\begin{smallmatrix}0&1\\1&m\end{smallmatrix}\right)$, $\Delta=m^2+4$, $\pi=\operatorname{ord}_p M$ and $Q=M^\pi$. Fixing the integer $m$ fixes the operator. At a shorter age $a$ use $J=\bar M^a-I$, which may be nonzero. At $\pi$ the previous count gives $p^{4-r}$.

| $(m,p)$ | $\pi$ | $(W_{11},W_{12},W_{22})$ | $r$ | Fixed vectors mod $p^2$ |
|---|---:|---|---:|---:|
| $(1,2)$ | 3 | $(0,1,1)$ | 2 | 4 |
| $(4,2)$ | 2 | $(0,0,0)$ | 0 | 16 |
| $(4,3)$ | 8 | $(0,0,0)$ | 0 | 81 |
| $(1,5)$ | 20 | $(1,3,4)$ | 1 | 125 |
| $(2,13)$ | 28 | $(0,0,0)$ | 0 | 28561 |

For odd $p$, the determinant forces $\pi$ even. With $U_0=0,U_1=1,U_{i+1}=mU_i+U_{i-1}$, induction gives $M^i=U_{i-1}I+U_i M$. Since $\det Q=1$, the two-by-two inverse formula gives
$$
 (Q-I)(I+Q^{-1})=Q-Q^{-1}=U_\pi(2M-mI).
$$
The second factor on the left is invertible at $p$. The rightmost matrix has a unit entry and determinant $-\Delta$, so the Smith valuations are $(s,s+v_p(\Delta))$ with $s=v_p(U_\pi)$. Away from $\Delta$ this gives rank two for $s=1$ and zero for $s\ge2$, the latter including the displayed Wall–Sun–Sun type witness. Section 5 proves $s=1$ at odd ramified primes by the same lemma used for D. At $2$ and even $m$, $M^2-I=mM$ and the residual order is two. At odd $m$ the residual order is three and $M^3=mI+(m^2+1)M$. Its carry is $\bar M$ or $I+\bar M$, both invertible since $\bar M^2+\bar M+I=0$.

**Changing the integer parameter.** The extractor supplied the following example. At $p=13$ replacing $m=2$ by $15$ preserves the residual matrix. The recurrence above at 28 gives the second carry $(6,7,7)$, whose determinant is $-7\bmod13$. Thus rank zero becomes two. The two matrices represent different integer choices of parameter. If only the reduction is fixed, B itself exhibits external dependence. Section 5 gives an opposite, frozen case.

**Which unramified ranks can occur?** For odd $p\nmid\Delta$, the two eigenvalues are distinct in $\mathbb F_{p^2}$, so $p\nmid\pi$. The image of $\mathcal D_\pi$ lies in the centralizer of $\bar M$ by telescoping the commutator. On a commuting $H$ it equals $\pi\bar M^{-1}H$, which is invertible as a map on that space. Every carry commutes with $\bar M$ by reducing the exact commutation after division by $p$. Thus the affine family of all carries is the entire centralizer. A cyclic vector identifies this algebra with $k[t]/(t^2-mt-1)$, of dimension two, so each carry has $p^2$ preimages among matrix lifts. In the irreducible case this is a field, giving ranks $\{0,2\}$. In the split case it is $k\times k$, giving ranks $\{0,1,2\}$ with respective lift counts $p^2,2(p-1)p^2,(p-1)^2p^2$. For example $m=1,p=11$ gives $\pi=10$ and the lift $\left(\begin{smallmatrix}0&1\\12&1\end{smallmatrix}\right)$ has carry $\left(\begin{smallmatrix}9&3\\3&1\end{smallmatrix}\right)$ of rank one. This lift lies outside the fixed companion family. The rank restriction for the distinguished companion therefore cannot be extended to all linear lifts.

### 3.3 C · Normalized degree-35 packets

Use the pullback Jacobi-sum convention of [C, §§5,7]. The geometric input is the identification of the return eigenvalue with $q^{-1}\prod_a G(\chi^a)$ on the character lines, and the integral orbit lattice with the scalar divided return described there. Here $q=2^{12}$, since $2$ has order 12 modulo 35. Take
$$
 A_-=(1,3,8,10,26,28,31,33),\qquad
 A_+=(1,6,11,16,21,26,28,31).
$$
For both tuples $\sum_a[ta]_{35}=140$ at every one of the 24 units $t$. Counting the pairs $(a,j)$ with $0\le j<12$ and $35\le4[2^ja]_{35}<70$ gives 25 and 24.

Here is an independent finite arithmetic proof of the signs, avoiding any inference from slopes. In the binary quotient by $x^{12}+x^6+x^4+x+1$ the powers of $x$ run through all 4,095 nonzero residues, which certifies a field and a primitive generator. Compute
$$
 c_i=\sum_{0\le j<4095,\ j\equiv i\bmod35}(-1)^{\operatorname{Tr}(x^j)},\quad
 G_a(X)=\sum_{i=0}^{34}c_iX^{ai}.
$$
The trace is the sum of the twelve iterated squares. In $\mathbb Z[X]/(X^{35}-1)$ start with $P_0=1$ and on appending $a$ replace coefficient $P_i$ by $\sum_j c_j P_{i-aj}$ simultaneously, subscripts modulo 35. Both verifiers check all coefficients of
$$
 (1-X^5)(1-X^7)\left(\prod_{a\in A_\sigma}G_a(X)-\sigma q^4\right)=0,\qquad \sigma\in\{-1,1\}.
$$
Neither prefactor vanishes at a primitive 35th root. Evaluation gives $J_q(A_\sigma)=\sigma q^3=\sigma2^{36}$, unchanged by conjugating that root. This certifies the two signs and slope three with the stated input.

On each such packet $T=F^{12}/2^{36}=\sigma I$. Thus $J=\bar T-I=0$ and $(T-I)/2\bmod2$ is $I$ for the minus packet and zero for the plus packet. On the former, $2\tilde v=0\bmod4$ forces $v=0$. On the latter every lift works. For any free rank $d$ the two image sizes are 1 and $2^d$. The tuple length eight counts character entries, and does not determine lattice rank. The two signs come from **different packets**. This says nothing against lifting the smooth hypersurface, its underlying module, or algebraic cycles. At higher levels the scalar Smith valuations of $T-I$ are all 1 or all $\infty$, immediately giving fixed counts $2^d$ or $2^{kd}$ modulo $2^k$.

### 3.4 D · The chosen translation and its alternatives

Let $p$ be odd, $n=2g+1\le p$, $g\ge1$, and $N$ the shift $Nf_i=f_{i-1}$, $Nf_0=0$. In the residual Artin–Schreier algebra $t^p=t+1$, so translation agrees with Frobenius on the degree-$<n$ subspace, using the basis $f_i=\binom ti$. Consider **linear** lifts of this restriction. No multiplicative structure is required of an alternative lift. The distinguished translation is $T_0=I+N$. Its residual order is $p$ by the binomial identity and $N^p=0$.

Over $S=\mathbb Z/p^{k-1}$, $k\ge2$, the defect $E=(T_0^p-I)/p$ equals $NU(N)$ with $U(0)=1$ by binomial expansion. The factor is invertible by nilpotence. Hence $\operatorname{im}E=\langle f_0,\ldots,f_{n-2}\rangle$ and for $z$ acting by $N$ its annihilator is $(z^{n-1})$, by applying any relation to $f_{n-2}$. This is the conductor of $S[z^2,z^{2g+1}]$ in $S[z]$. Indeed every exponent at least $2g$ occurs, and requiring both $b$ and $zb$ to belong kills every coefficient of $b$ below $2g$. The gap rank $g$ counts just the missing odd exponents.

For $(p,n)=(3,3)$,
$$
 T_0=\begin{pmatrix}1&1&0\\0&1&1\\0&0&1\end{pmatrix},\qquad
 T_1=\begin{pmatrix}-2&1&0\\-3&1&1\\0&0&1\end{pmatrix}.
$$
They agree modulo three. Direct multiplication gives $E_0=N+N^2$ and $T_1^3=I$ integrally. Thus the raw ranks are 2 and 0, while both matrix-relation classes vanish because $E_1-E_0=\mathcal D_3((T_1-T_0)/3)$ modulo three. For the vector $f_2$ the first lift fails the fixed equation and the second succeeds. This disproves rank determination from the reduction for arbitrary lifts at this size.

## 4. N1 · Which changes of matrix lift matter?

**Theorem.** Let $\bar T=I+N$ be a single block of size $2\le n\le p$ over $k$, and allow every matrix lift modulo $p^2$. The attainable first carries are
$$
 E_0+\mathcal I,\qquad E_0=\sum_{i=1}^{n-1}\frac{\binom pi}{p}N^i\bmod p,\qquad
 \mathcal I=\langle N^j:p-n\le j<n\rangle .
$$
Each occurs for $p^{n^2-\max(0,2n-p)}$ lifts. At a fixed vector $v$ the attainable classes are $E_0v+\mathcal I v$.

**Proof.** In $(I+N+pH)^p$ expand first in $N+pH$. On division by $p$ all linear terms in $H$ from powers below $p$ vanish modulo $p$, leaving
$$
 \mathcal D_p(H)=\sum_{i=0}^{p-1}N^i H N^{p-1-i}.
$$
For matrix units $e_{ab}$ with indices $0,\dots,n-1$, each surviving term lies at $(a-i,b+p-1-i)$. The diagonal offset is $j=p-1+b-a\ge p-n$. For $j<n$ every position $(r,r+j)$ occurs exactly once, with $i=a-r$ since $0\le r\le n-1-j\le a$. For $j\ge n$ there is no term. Thus the image of a unit is $N^j$ or zero. Taking $a=n-1$ and varying $b$ realizes every listed power. They are independent, proving the description and fiber count by rank-nullity. $\square$

* If $2n\le p$, every first carry is identical.
* If $p/2<n\le p-2$, the matrix varies but every carry is $N$ times an invertible polynomial in $N$. All kernels, images and ranks are fixed. Every individual vector has the same liftability bit. The vector obstruction $Ev$ varies exactly when $N^{p-n}v\ne0$.
* At $n=p$ the attainable space is the full $k[N]$. There is one zero matrix and $(p-1)p^{r-1}$ matrices of rank $r$ for $1\le r\le p$, by taking first nonzero coefficient at degree $p-r$. The choices $0$ and $I$ give both outcomes at every nonzero vector. For $p=3$, the 27 carries have rank histogram $(1,2,6,18)$ and each occurs 729 times among all $3^9$ lifts.

For odd $p$, size $n=p-1$ is even and outside the cusp family. The attainable carries fill $(N)$, with one zero matrix and $(p-1)p^{r-1}$ of each rank $1\le r\le n-1$ by the same leading-term count. A vector in $\ker N$ always lifts. For every other vector, $0$ and $N$ give opposite outcomes. At $(p,n)=(7,5)$ all 343 distinct carries have rank four, so a varying carry matrix need not change even a single solvability bit. A simultaneous change of all entries by some $pH$ is an external parameter change, whereas a tensor flip replaces the residual presentation itself.

## 5. N1 · One Smith theorem for ramified clocks and short cusp blocks

Work over $\mathbb Z_p$. A finite-level lift may be extended entrywise, and all conclusions modulo $p^k$ use only the given precision. Write $v_p(0)=\infty$. The Smith valuations of a square matrix are the exponents of its diagonal factors up to units, with infinity for zero factors. Such a reduction follows by choosing a nonzero entry of smallest valuation, clearing its row and column by divisibility, and repeating. If these exponents are $s_i$, the kernel and cokernel modulo $p^k$ each have size $p^{\sum_i\min(k,s_i)}$ by counting on the diagonal.

**Theorem.** Suppose $2\le n\le p-2$ and $T=I+L$ with $\bar L$ a single nilpotent block of size $n$. Put $a=v_p(\det L)$. For any positive integer $u$, set $b=v_p(u)$. Then
$$
 \operatorname{im}(T^u-I)=p^b\operatorname{im}L,\qquad
 (s_1,\ldots,s_n)=(\underbrace{b,\ldots,b}_{n-1},b+a).
$$
Consequently
$$
 \log_p\#\ker(T^u-I\bmod p^k)
 =(n-1)\min(k,b)+\min(k,b+a).
$$
Every value $a\ge1$ and $a=\infty$ occurs, by $L=N+p^a e_{n-1,0}$ or $L=N$. Two lifts can therefore have identical first carry ranks yet different higher counts.

**Proof.** The residual rank is $n-1$, so $L$ has $n-1$ unit factors and last valuation $a$. For $u$ prime to $p$ the geometric sum multiplying $L$ reduces to $uI$ plus a nilpotent polynomial and is a unit. For the first $p$-power write
$$
 T^p-I=pL U,\qquad
 U=I+\sum_{i=2}^{p-1}\frac{\binom pi}{p}L^{i-1}
       +L^{p-1-n}(L^n/p).
$$
The last term is integral since $\bar L^n=0$. The matrix $L^n/p$ commutes with $L$. Its reduction is a polynomial in $\bar L$, since a commuting map is determined by its value on a cyclic vector, and every such value is attained by a polynomial. Because $p-1-n\ge1$, $\bar U$ is identity plus a polynomial of zero constant term in $\bar L$. Thus $U$ is invertible.

For $X\equiv I\bmod p$, the factor $I+X+\cdots+X^{p-1}$ is $p$ times a matrix congruent to $I\bmod p$ for odd $p$. Indeed in the expansion in $Y=X-I$ the intermediate terms have coefficients $\binom pi$ divisible by $p$ and at least one $Y$, and the final $Y^{p-1}$ is divisible by $p^2$. Iterating and then taking the prime-to-$p$ part of $u$ proves the image and valuation formulas. The cyclic perturbation has determinant $\pm p^a$ by its single permutation term. $\square$

**Clock specialization.** For odd $p\mid\Delta$, $p\ge5$ since $-1$ is a square. Modulo $p$, $M=\lambda I+B$ with $\lambda=m/2$, $\lambda^2=-1$, $B^2=0$ and $B\ne0$. The scalar and unipotent parts commute and have coprime orders four and $p$. Thus $\pi=4p$, and $M^4-I\equiv4\lambda^3 B$ is a single nilpotent block of size two. From $M^2=I+mM$ one obtains $\det(M^4-I)=-m^2\Delta$. Since $p\nmid m$, take $T=M^4$ in the theorem. At age $4p^{1+j}$ the two valuations are
$$
 (1+j,1+j+v_p(\Delta)).
$$
Moreover §4 has $2n=4\le p$, so even changing the lift of $M$ arbitrarily cannot change the first full-age carry in the same residual basis. At age four the valuations are $(0,v_p(\Delta))$. In Smith coordinates each nonzero residual eigenvector has zero first coordinate and nonzero second coordinate. It has exactly $p$ lifts fixed at four if $p^2\mid\Delta$, otherwise none. This accounts for the different conclusions at the two ages.

**Cusp specialization.** For odd $n=2g+1<p$ the hypothesis $n\le p-2$ is automatic. At age $p$ the list is $(1^{[n-1]},1+v_p(\det(T-I)))$, where the bracket indicates repetition. For translation $a=\infty$ the length is $k+2g\min(k,b)$, the supplied iterate law. For arbitrary lifts the final summand can shorten. For example at $p=5,n=3,u=5,k=3$, the lengths for $a=1,2,\infty$ are $4,5,5$, although all three lengths equal 4 at $k=2$. This is a transfer through the same integral factorization. There is no identification of the discriminant with a cusp invariant.

### 5.1 The remaining size $n=p-1$

**Theorem.** Let $p$ be odd and $d=n=p-1$. Retain the single-block hypothesis on $\bar L$, and put
$$
 \Phi(t)=\frac{(1+t)^p-1}{t},\qquad
 \chi(t)=\det(tI-L),\qquad g(t)=(\Phi(t)-\chi(t))/p.
$$
The difference is divisible by $p$ since both monic polynomials reduce to $t^d$. Write $g=\sum_{i<d}g_i t^i$. The following list gives the Smith valuations at age $p$.

* If $g_0$ is a unit, they are $1$ repeated $d-1$ times and $1+v_p(\det L)$.
* If $g=0$, they are all infinite.
* Otherwise $p\mid g_0$ and $g\ne0$. Write
  $$
  1+\min_{i<d}\{d\,v_p(g_i)+i\}=qd+r,\qquad 0\le r<d .
  $$
  The list has $d-r$ entries $1+q$ and $r$ entries $2+q$.

At age $p^{1+j}u$ for $p\nmid u$ add $j$ to each entry. At age prime to $p$ use the list for $L$. This even size lies outside the odd cusp family. It completes the matrix calculation for all single blocks of sizes $2$ through $p$, together with §6.

**Proof.** A cyclic vector for $\bar L$ lifts to a cyclic basis, since the determinant of its iterates is a unit. Thus $L$ acts as $t$ on $R_\chi=\mathbb Z_p[t]/(\chi)$. The exact identity
$$
 T^p-I=L\Phi(L)=pL g(L)
$$
settles the zero case. If $g_0$ is a unit, $g(L)$ is invertible by reduction modulo $p$. The residual rank of $L$ then gives the first list.

In the remaining case $\chi(0)=p(1-g_0)$ has valuation one, and all lower coefficients of $\chi$ are divisible by $p$. In $R_\chi$, $t^d$ is $p$ times a unit. Indeed the other factor has nonzero constant term modulo $p$, hence is invertible modulo $(p,t^d)$ and thus over $\mathbb Z_p$ by the determinant test. In particular $t$ is a non-zero-divisor. Each nonzero term $g_i t^i$ is a unit times $t^{d v_p(g_i)+i}$. The least exponent occurs just once because the exponents are distinct modulo $d$. Factoring it leaves a unit, so $t g(t)$ is associated to $p^q t^r$. Multiplication by $t^r$ has rank $d-r$ modulo $p$ and determinant of valuation $r$ since $v_p(\chi(0))=1$. Its $r$ positive Smith exponents therefore all equal one. Multiplication by $p^{1+q}$ gives the claimed list, and the geometric sum argument in §5 gives the other ages. $\square$

For example $\chi=\Phi$ realizes exact order $p$. Taking $\chi=\Phi-pt$ instead gives $g=t$ and adds two units of total valuation above the initial $d$. Both choices have $v_p(\det L)=1$. Thus the determinant alone already ceases to classify at $p-1$.

## 6. N1 · Boundary theorem for all lifts at $n=p$

Assume $p$ is odd, $T=I+L$ and $\bar L$ is one nilpotent block of size $p$. The last term in the short-block factor $U$ of §5 is no longer integral in general. For $L=N+p e_{p-1,0}$ one has $L^p=pI$ and $(T^p-I)/p\equiv I+N+\cdots$ with unit constant term. All $p$ Smith valuations are 1 despite $v_p(\det L)=1$. The order-$p$ lift in §3.4 has instead all valuations infinite.

Here is a complete replacement. Let $f(t)=(1+t)^p-1$, $\chi(t)=\det(tI-L)$ and
$$
 h=(f-\chi)/p,\quad d=p-1,\quad
 \Phi=f/t,\quad O=\mathbb Z_p[t]/(\Phi),\quad \theta=t\bmod\Phi .
$$
Both monic polynomials $f,\chi$ reduce to $t^p$, so $h$ is integral of degree at most $p-1$. Put
$$
 A=h(0),\qquad B=h(\theta),\qquad C=((h(t)-A)/t)(\theta).
$$
Define $\alpha=v_p(A)$, $\beta=v_\theta(B)$, $\gamma=v_\theta(C)$ with $v_\theta(\theta)=1$, $v_\theta(p)=d$, and infinite valuation for zero.

**Theorem.** For $s\ge0$ let
$$
 m_s=\min(ds,\beta),\qquad
 r_s=\max\{0,\ s-\alpha,\ \lceil(m_s-\gamma)/d\rceil\},\qquad
 \ell_s=s-r_s+m_s .
$$
An infinite subtrahend contributes no lower bound. Then at precision $k\ge1$ the length of the fixed module for age $p$ is
$$
 K_k=\log_p\#\ker(T^p-I\bmod p^k)=p+\ell_{k-1}.
$$
With $K_0=0$, the difference $K_k-K_{k-1}$ counts the Smith valuations at least $k$. This determines the entire list. At age $p^{1+j}u$ with $p\nmid u$ add $j$ to each valuation. For $p\nmid u$ at age $u$ alone use the valuations of $L$, namely $0$ repeated $p-1$ times and $v_p(\det L)$.

**Proof.** A lift of a cyclic vector for $\bar L$ gives a cyclic basis over $\mathbb Z_p$ by the unit determinant test. The lattice is therefore $\mathbb Z_p[t]/(\chi)$ with $L$ acting by $t$ (the characteristic relation follows also by writing the last column in that basis). On it $T^p-I=p h(L)$. The cokernel of $h(L)$ modulo $p^s$ is
$$
 \mathbb Z_p[t]/(p^s,\chi,h)=\mathbb Z_p[t]/(p^s,f,h).
$$
This equality of ideals is the key change of ring. The right side is the cokernel of multiplication by $h$ on the fixed free algebra $R_f=\mathbb Z_p[t]/(f)$ reduced modulo $p^s$. It has the same size as the kernel of that multiplication.

For completeness, $\Phi$ is monic of degree $d$, constant term $p$, and all other nonleading coefficients are divisible by $p$. Hence $\theta^d=-p$ times a unit of $O$. The factor is a unit because it is 1 plus a multiple of $\theta$ and invertible modulo $p$, so multiplication by it has unit determinant. Every nonzero $\sum_{i<d}b_i\theta^i$ is a power of $\theta$ times a unit, with exponent $\min_i(dv_p(b_i)+i)$. The minimum is attained at a unique index since the finite candidate exponents are distinct modulo $d$, and after factoring it the remaining constant residue is nonzero modulo $\theta$. Such an element is invertible by the same determinant test. Multiplication by $\theta$ is injective since $\theta^d$ is associated to $p$ and $O$ is free over $\mathbb Z_p$. Each step of the $\theta$ filtration has residue field $k$. In particular $O/p^sO$ has size $p^{ds}$.

Write an element of $R_f$ uniquely as $x+t y$ with $x\in\mathbb Z_p$, $y\in O$, using representatives of degree below $d$ for $y$. This works because $t\Phi=0$. In these additive coordinates multiplication by $h$ sends
$$
 (x,y)\longmapsto(Ax,Cx+By).
$$
Modulo $p^s$ the first equation requires $v_p(x)\ge s-\alpha$. The second has a solution exactly when $Cx$ belongs to $\theta^{m_s}O$ modulo $p^s$, or $d v_p(x)+\gamma\ge m_s$. Each such $x$ has $p^{m_s}$ choices of $y$. Thus $p^{s-r_s}$ possible $x$ give total kernel size $p^{\ell_s}$. The case $s=0$ is the trivial quotient. Multiplying $h(L)$ by $p$ adds one to all $p$ valuations, yielding the formula for $K_k$. Successive differences follow on the diagonal. The geometric sums from §5 give the age shifts, including for the prime-to-$p$ part. For translation $\chi=t^p$ and $h(L)=NU(N)$ as in §3.4, so the age-$p$ exponents are $1$ repeated $p-1$ times and $\infty$. This recovers the translation length $k+(p-1)\min(k,v_p(u))$ at every positive age $u$. $\square$

## 7. N1 · When does the conductor identity survive?

For $k\ge2$ and odd $p$, fix $S=\mathbb Z/p^{k-1}$ and $E=(T^p-I)/p$ on $S^n$. Specify the action **$z=L=T-I$** on this module. This agrees with the jet action for translation. For general lifts it is an additional convention and need not agree with a fixed integral $N$. The image is stable because $L$ commutes with $E$. We compute the annihilator in $S[z]$ by acting on a generator of the image inside the cyclic algebra $S[z]/(\chi)$.

* **Short blocks, $2\le n\le p-2$.** The annihilator equals $(z^{n-1})$ iff $\chi=z^n$ over $S$. Indeed §5 gives $\operatorname{im}E=\operatorname{im}L$, the ideal generated by $z$. Killing it by $z^{n-1}$ forces $\chi\mid z^n$, hence equality by monicity. Conversely in $S[z]/(z^n)$ the annihilator of $z$ is exactly $(z^{n-1})$.

* **Size $n=p-1$.** The annihilator equals $(z^{n-1})$ iff $\chi=z^n$ over $S$ **and** $g_0$ from §5.1 is a unit. If $g_0$ is a nonunit then $\bar E=N\bar g(N)$ is divisible by $N^2$, so the polynomial $p^{k-2}z^{n-2}$ annihilates the image but lies outside $(z^{n-1})$. If $g_0$ is a unit, then $\operatorname{im}E=\operatorname{im}L$, giving the short-block test. At $k\ge3$ the polynomial equality already forces $g_0=1\bmod p$ because $\chi(0)=p(1-g_0)$. At $k=2$ the unit condition is essential.

* **Boundary, $n=p$.** The annihilator equals $(z^{p-1})$ iff for some $a\in S$
  $$
  \chi=z^{p-1}(z-a),\qquad h(a)=0\text{ in }S,\qquad [z]h\in S^\times ,
  $$
  where $[z]h$ denotes the linear coefficient and $h$ is computed before reducing to $S$.

For the boundary proof, $\operatorname{im}E=(h)$ by §6. Since $\chi$ annihilates this ideal, the proposed annihilator forces the displayed factorization, with $a\equiv0\bmod p$. Now $z^{p-1}h=0\bmod\chi$ iff $(z-a)\mid h$, by cancelling the monic $z^{p-1}$, equivalently $h(a)=0$. Under those conditions the proposed annihilator is exact iff $h,zh,\ldots,z^{p-2}h$ are independent over $S$. Independence is equivalent to independence modulo $p$. A residual dependence lifts to a nonzero relation by multiplying its lifted coefficients by $p^{k-2}$, and residual independence gives a unit minor. In $k[z]/(z^p)$, $h(0)\equiv0$, so the required independence holds exactly when its linear coefficient is a unit. This proves both implications.

Thus the conductor ideal of the polynomial inclusion always exists, while the equality with a defect annihilator requires a specified action and the stated extra conditions. No alternative matrix lift is claimed to realize a Darboux or algebra Frobenius lift.

## 8. Evidence, replay and scope

The primary verifier is [verify_w2_universal_split.py](verify_w2_universal_split.py). It checks the small switches, clock returns, packet signs, cusp examples and adversarial cases. In the switch output, true means **obstructed**. The supplemental [verify_w2_transfer.py](verify_w2_transfer.py) embeds the ASTRA121 binary masks and compressed integer export, independently computes the degree-35 products and checks the generalizations against matrix arithmetic. The boundary tests compare the formula to Smith elimination for 1,024 choices of $h$ at six precisions, and test the annihilator independently by applying powers of $L$ to the image. The 180 short-block Smith tests include shifts by 0, 1 and 2. For size $p-1$, 864 polynomial samples at $p=3,5,7$ are checked at ages $p$ and $2p^2$, with 2,592 additional annihilator tests at three precisions. For size $p$, the supplement also checks 1,024 age shifts. Sample counts include repetitions. These are finite tests of the preceding proofs.

For switch counts in §1.4 the two affine systems share the same permitted parameters. No correspondence between different presentations is inferred from the counts.

The [operator matrix](BARE_OPERATOR_W2_MATRIX.md) records the extraction. The [separate assumption audit](SOP27_WHY_PEEL_W2_UNIFIER.md) reviews the hypotheses, including the split-prime counterexample. The clock sweeps and parameter substitutions in that audit are in the supplement. Counts below refer only to the two named programs. File hashes, output hashes and group counts are in the [receipt](SWARM_W2_UNIFIER_RECEIPT.md). Each verifier uses the Python standard library. Run each file with Python 3 in the following modes.

~~~sh
set -eu
for f in verify_w2_universal_split.py verify_w2_transfer.py
do
  python3 -I -B "$f" > "$f.normal" 2> "$f.err1"
  python3 -I -O -B "$f" > "$f.opt" 2> "$f.err2"
  python3 -I -B -W error "$f" > "$f.warnings" 2> "$f.err3"
  cmp "$f.normal" "$f.opt"
  cmp "$f.normal" "$f.warnings"
  test ! -s "$f.err1" && test ! -s "$f.err2" && test ! -s "$f.err3" || exit 1
  sha256sum "$f" "$f.normal"
done
test -z "$(find . \( -name __pycache__ -o -name '*.pyc' \) -print -quit)"
~~~

### Supplied sources

* **A** · [ASTRA121, §§1–5](../portals_dec31_fmm_budnitz/astra121_flip_witt_cohomology_and_alphatensor_r47/ASTRA121_FLIP_WITT_COHOMOLOGY_REPORT.md) and [the integer export](../portals_dec31_fmm_budnitz/astra121_flip_witt_cohomology_and_alphatensor_r47/integer_445_rank63.json). The short filename in the brief was absent. The named report in the same directory was used.
* **B** · [ASTRA122, §4](../pure_math_physics/astra122_hume_metallic_clock_whypeel_bedrock/ASTRA122_CLOCK_WHYPEEL_BEDROCK_REPORT.md) for the clock convention, examples and prime-power problem.
* **C** · [CLOUD3, §§5 and 7](../codex_cloud_blitz_dec31/CLOUD3_HODGE_MOTIVES_RESULT.md) for the geometric return identification, tuples and sign witnesses.
* **D** · [CLOUD2, §§15–19](../codex_cloud_blitz_dec31/CLOUD2_SHTUKA_KDV_SPECTRAL_RESULT.md) for the jet model, distinguished translation and counterexample.

The source witnesses retain their original attribution. The cohomology here is that of the stated two-term complex. We make no claim that the four moduli problems are equivalent, that a first-order solution automatically lifts further, or that a formula for arbitrary linear lifts classifies lifts preserving extra geometry.

### Recorded run

Python 3.14.8 passed all six invocations with zero exit status, empty stderr, byte-identical output across modes per program and no bytecode cache. The primary run made 52,430 checks (A 40813, B 522, C 6372, D 4709, F 14), and the supplement made 25,537. The counts include repeated checks on finite families. They do not count independent theorems.

The primary output line reporting 1 and 256 surviving classes uses an illustrative free rank-eight module to test the scalar maps. Those numbers are not a census of geometric character lines. The proof in §3.3 applies in arbitrary rank.
