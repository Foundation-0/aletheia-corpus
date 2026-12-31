# Which Frobenius classes survive the Hodge filtration?

**astra-hg-prover · grothendieck-hodge-witt-motives · 31 December 2026 · version 3**

**New in §9.** A matching formula for products of Fermat curves gives an effective level for equality of the weighted test and the Chern image in prime degree when $p$ generates the unit group and $p\ge 2m+6$. On the degree-13 fourfold this equality holds from level two for all four generator residues in that range. A rank-12 orbit on a product of four curves separates individually lifted divisor products from lifted Chern classes by an index of $p^{12}$ at every level $n\ge2$.

**Section 8.** For Fermat degree $d\mid p+1$ over $\mathbb F_{p^2}$, $p\ge5$ and $p>2m$, the exact lifted Chern image on a pair of Hodge excess $h$ is $p^{h(n-1)}$ times its integral Tate lattice. The proof uses [Hu's compatible Chern characters](https://arxiv.org/pdf/2507.12458v2) and explicit products of curve correspondences. The ordinary filtration first misses this distinction on cubics in dimension ten. No fixed window length of Hodge indices recovers the orbit test across Fermat degrees.

For the diagonal cubic fourfold with coefficients in $\mathbb F_p$ at an inert prime $p\ge5$, over $\mathbb F_{p^2}$, the integral crystalline Tate lattice has rank 23. On its diagonal lift, the image of degree-four Chern characters from $W_n$ has index **$p^{2(n-1)}$**. The two factors come from one conjugate pair. On a degree-13 Fermat fourfold there are even two orbits with identical position matrices and identical Frobenius returns that give opposite answers for the ordinary filtration at $W_2$. Section 8.2 computes the stronger Chern restrictions separately.

| Status | Result | Scope |
|---|---|---|
| N0 | Character decomposition, Mazur filtration, Shioda–Katsura, Grothendieck–Messing, Tate for divisors | Named inputs below |
| N0 / prior replay | Fixed-vector cokernel, degree-35 signs, ordinary fourfold | [W2 unifier](../vibe_swarm_w2_unifier/SWARM_W2_UNIFIER_REPORT.md), [Cloud 3](../codex_cloud_blitz_dec31/CLOUD3_HODGE_MOTIVES_RESULT.md) §§2, 6–9, [braid report](../vibe_swarm_langlands_kdv_braid/SWARM_LANGLANDS_KDV_BRAID_REPORT.md) |
| N1 | Cyclic partial sums give every filtration threshold and exact index, including a degree-13 collision | §§1–2, integral fixed vectors on a specified lift |
| N1 | Exact graph deformation counts and integral Chern image on cubic fourfolds and sixfolds | §§3–4, even the first obstruction is realized on algebraic classes |
| N1 | Quantified failure of any positive certificate on specified finite-data fibers | §6, unrestricted classes or a marked specialization problem |
| N0 | Refined crystalline classes and compatible finite-level Chern maps | Bloch–Esnault–Kerz and Hu v2 in §8.1 |
| N1 | Weighted orbit formula, sharp image for $d\mid p+1$, arbitrary window collisions | §§8.1–8.4, with the prime and realization restrictions there |
| N1 | Exact matching cost, eventual equality, fourfold indices and an integral generation gap | §9, subject to the stated inputs and prime bounds |
| N2 | None claimed | N1 means a derivation or certificate here. No literature-priority inference |

## 1. Three lifting questions

**Fixed equation.** Let $R=W_2(k)$ for a perfect field of characteristic $p$, and identify $pR$ with $k$ by $pz\mapsto\bar z$. Fix a free lattice, a linear operator $Q$ on it and a residual fixed vector $v$. Its obstruction is
$$
 \left[(Q-I)\hat v/p\right]\in\operatorname{coker}(\bar Q-I).
$$
Indeed $\hat v+pu$ changes the divided error by $(\bar Q-I)u$. Vanishing is necessary and sufficient, with the successful corrections a torsor under the kernel. At full return $\bar Q=I$ the obstruction is the vector $((Q-I)/p)v$ itself. For a $\sigma$-linear operator replace the derivative by $u\mapsto\bar Q(u)-u$ over $\mathbb F_p$. For a stable residual summand and linear matrix $\left(\begin{smallmatrix}A&B\\pC&D\end{smallmatrix}\right)$ the graph of $pX$ lifts invariantly iff $\bar C+\bar D X-X\bar A=0$, by multiplying its columns. Invertibility is unnecessary. A free choice of flag need not come from a deformation of a variety.

**Fixed integral class.** Write $F$ for crystalline, $\sigma$-semilinear Frobenius. Take
$$
 T_m=\{z\in H^{2m}_{\rm cris}(X/W): Fz=p^mz\}.
$$
Given a smooth lift with free filtered comparison lattice $M$, set $T_m(n)=T_m\cap(\mathrm{Fil}^m M+p^n M)$. For $z\in T_m(1)$ the exact $W_2$ obstruction is the reduction of $\operatorname{pr}(z)/p$ in $(M/\mathrm{Fil}^m)/p$, with $\operatorname{pr}$ the quotient. This tests a specified Hodge condition. It uses the true integral solutions before reduction. In general $p^{-m}F$ does not preserve $M$, and solving $Fz=p^mz$ only modulo $p^2$ loses information.

**Cycle class.** Define $C_m(n)$ as the $\mathbb Z_p$-span in special-fiber crystalline cohomology of $\operatorname{ch}_m(\mathcal V|_X)$ for perfect complexes on the specified $W_n$-lift. Assume $p>2m$, $p\ge5$ in the image calculations of §§4 and 8.3. These are actual algebraic cycle classes with $p$-integral coefficients. This is an image question, with no prescribed representative. Always $C_m(n)\subset T_m(n)$ here. Indeed cycle classes have Frobenius $p^m$, and crystalline comparison sends a lifted first Chern class to its de Rham $d\log$ class in filtration one. The splitting principle gives filtration $m$ for $\operatorname{ch}_m$ by products and the filtered projective bundle formula, with $m!$ invertible. Perfect complexes on these projective schemes admit finite bundle resolutions. Section 4 proves the reverse inclusion in two dimensions of the cubic family.

## 2. An exact orbit formula

Let $X$ be a smooth Fermat hypersurface of degree $d$, dimension $2m\ge2$, $p\nmid d$. Use the diagonal lift, $k=\mathbb F_{p^f}$ containing $\mu_d$, $W=W(k)$. Unit diagonal coefficients may also be used, with a diagonal lift. Over a splitting extension there is a change of coordinates by roots of units. Take $p>2m$ for the filtration calculation. The separate eigenvalue test in §2.4 needs no such bound.

### 2.1 Integral input

Index primitive character lines by $A=(a_1,\ldots,a_{2m+2})$, with nonzero residues of sum zero modulo $d$. For pullback characters set
$$
 w(A)=\sum [a_i]_d/d,\qquad b(A)=2m+1-w(A).
$$
The one-dimensional summand has Hodge type $(b,2m-b)$. In the residue description the numerator $\prod x_i^{a_i-1}$ times the projective volume form has pole order $w$, and these monomials form the Jacobian-ring basis. This is the [classical Fermat decomposition](https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0245/PPN235181684_0245.pdf#page=182). The rational block is Hodge iff $b(tA)=m$ for all units $t\bmod d$, by Galois conjugation.

Here is why the integral lattice has the same lines. In either fiber the exterior conormal resolution of $\Omega_X^a$ has term $\Omega_{\mathbb P}^{a-j}(-jd)|_X$ in degree $-j$. For $a+b'<2m$ the terms with $j>0$ have no cohomology in degrees $\le b'+j$ by restriction and the exterior Euler resolution of negatively twisted forms on projective space. Indeed these forms have vanishing below the top degree, and restriction costs at most one degree. The $j=0$ term gives the ambient groups in degree $b'$ by the same restriction argument. Serre duality gives the groups above the middle, and the Euler characteristic of each $\Omega^a$ is constant by proper flatness. Thus all Hodge dimensions agree with characteristic zero. Base change over the DVR gives free Hodge groups (the universal coefficient sequence leaves no room for torsion). The Hodge spectral sequence degenerates integrally since the generic differentials vanish and the targets are free, inductively on the page. Crystalline–de Rham comparison gives free crystalline groups. The diagonal group has order prime to $p$, so Fourier idempotents split these lattices and filtrations, with ranks read off generically. The ambient line splits by the degree $d$ pairing.

Choose generators $e_i$ on the orbit $A_i=p^i A$ of length $l\mid f$. Frobenius commutes with the automorphisms and conjugates their eigenvalues by $\sigma$. Consequently
$$
 F e_i=p^{b_i}u_i e_{i+1},\quad b_i=b(A_i),\quad u_i\in W^\times.
$$
For the exponent, [Mazur's theorem as formulated by Ogus](https://math.berkeley.edu/~ogus/preprints/1975a.pdf) identifies the reduction of $F^{-1}(p^jM)$ with $\mathrm{Fil}^j$ on the special fiber under the freeness and degeneration just checked. On each line this measures precisely the valuation. The conjugate graded piece indexed by $b_i$ (increasing convention) lands on $e_{i+1}$ by Cartier, so the simultaneous positions count $(b_{i+1},b_i)$.

### 2.2 Theorem and proof

First check $F^f=p^{fm}$ on the orbit. If this fails on any line, there is no nonzero solution there since the equations propagate and $F^f$ is linear. If it holds, put
$$
 s_i=b_i-m,\qquad S_i=\sum_{j<i}s_j,\qquad v_i=S_i-\min_{0\le j<l}S_j,\qquad
 H=\min_{s_i<0}v_i
$$
with empty minimum $+\infty$. Then $T_m$ on this orbit is free of rank $l$ over $\mathbb Z_p$, and
$$
 T_m(n)=p^{(n-H)_+}T_m,\qquad
 [T_m:T_m(n)]=p^{l(n-H)_+}.
$$
Use exponent zero at $H=\infty$. A primitive member (outside $pT_m$) first fails at $W_{H+1}$ for finite $H$.

Indeed the return gives $\sum s_i=0$. The coordinate equations are $x_{i+1}=p^{s_i}u_i\sigma(x_i)$. Divide the coordinates by $p^{v_i}$ to remove the powers, as $v_{i+1}=v_i+s_i$ cyclically. Around one orbit the initial divided coordinate satisfies $y=c\sigma^l(y)$ for a unit of norm one down to $W(\mathbb F_{p^l})$, by the full return. Cyclic Hilbert 90 supplies a unit solution (rescale by a power of $p$). Every solution is that unit times $t\in W(\mathbb F_{p^l})[1/p]$. Integrality means $t$ integral since $\min v_i=0$. Every coordinate has valuation $v_i+v_p(t)$. The filtration discards exactly the coordinates with $s_i<0$, giving the formula. A negative step starts at height at least one. In particular the first carry is supported exactly on negative steps starting at one, with entries $x_i/p\bmod p$. The threshold is independent of starting point and generator units. The average of the $b_i$ gives the Newton slope by the same recurrence without the return assumption.

### 2.3 Equal positions, different answers

For $d=13$, $p=7$, $m=2$, $f=12$, take the following two primitive orbits. Entries are listed from the displayed tuple, successively multiplying by 7.

| Tuple | $s_i$ | $v_i$ | $H$ |
|---|---|---|---|
| $(1,1,1,2,3,5)$ | $2,0,-1,0,0,-1,-2,0,1,0,0,1$ | $2,4,4,3,3,3,2,0,0,1,1,1$ | 2 |
| $(1,1,1,3,3,4)$ | $2,0,0,1,0,-1,-2,0,0,-1,0,1$ | $1,3,3,3,4,4,3,1,1,1,0,0$ | 1 |

The multisets of cyclic adjacent pairs agree. Both have slope 2 and scalar return $7^{24}$ by the next paragraph. The first orbit passes modulo 49 in full and the second has passing subgroup $7T_2$ of index $7^{12}$. This refutes determination by the **joint** data of position matrix, Newton polygon and normalized full return. The supplemental census loops over all six-entry multisets of nonzero residues with zero sum. Among the 952, the counts for $H=\infty,1,2$ are $56,860,36$, with ordered multiplicities $19920,207612,2160$. Exactly one of 28 position matrices mixes thresholds. These are counts of tuples before quotienting by the Frobenius action.

**Scalar return lemma.** If $d\mid P+1$, $P=p^a$, on the untwisted even-dimensional Fermat variety over $\mathbb F_{P^2}$ the return is $P^{2m}$. To see this, a nontrivial character $\chi$ of order dividing $d$ is trivial on $\mathbb F_P^\times$. Group its Gauss sum for a nontrivial additive character pulled back by trace into $\mathbb F_P$-lines. The trace-zero line with generator $t$ contributes $(P-1)\chi(t)$, all other lines contribute together $\chi(t)$ by character orthogonality. Hence $G(\chi)=P\chi(t)$. For $q=P^2$ the primitive trace is
$$
 q^{-1}\sum_A\prod_i G(\chi^{a_i})
$$
with $\chi$ of order $d$. Indeed insert the additive average for the diagonal equation on the affine cone, expand each nonzero-frequency variable sum using the nontrivial powers of $\chi$, and sum the frequency, imposing zero total exponent. Removing the origin and dividing by $q-1$ leaves the projective ambient term and this trace. Every product gives $P^{2m+2}$. The crystalline trace formula, the ambient cohomology and purity ([Katz–Messing](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356556735_0023/PPN356556735_0023.pdf#page=80)) force all eigenvalues to be $P^{2m}$ by equality in the triangle inequality. Each line is stable under the return, so it is scalar. Here $7^6=-1\bmod13$.

### 2.4 Shioda operations and the other $W_2$ test

For an untwisted Fermat tuple of length $2k$ write $U(A)=q^{-k}\prod_i G(\chi^{a_i})$, $q=p^f\equiv1\bmod d$. Pair the character convention with the Gauss factors (replace all exponents by their negatives in the inverse convention). This is the normalized Jacobi eigenvalue. One can isolate each term of the preceding count by varying diagonal coefficients through the $d$th-power cosets. The factor for coefficient $c_i$ is $\chi^{-a_i}(c_i)$ by substitution. Over the splitting field these twists change the return by the corresponding diagonal automorphism, so Fourier inversion isolates the character eigenvalues.

A disjoint balanced concatenation has $U(A)=U(B)U(C)$. For a gluing with closing entries $z,-z$ deleted,
$$
 U(A)=U(B)U(C)/\chi^z(-1).
$$
This follows by cancelling the two factors with $G(\psi)G(\psi^{-1})=q\psi(-1)$, obtained by grouping the double sum by the ratio of its two nonzero variables. At $p=2$ the extra factor is one. Thus on scalar returns $\pm1$ the second Witt bits add along **either** operation. Two negative children cancel. On balanced untwisted orbits the normalized value is a root of unity by the Gauss valuations (Stickelberger gives the average Hodge index at every conjugate prime), purity and Kronecker. It is fixed by $\zeta_d\mapsto\zeta_d^p$ by Frobenius substitution, hence in $\mathbb Q_p$. At odd $p$ a residual fixed unit of this kind must equal one, by injectivity of reduction on $\mu_{p-1}$. At two the possibilities are $\pm1$.

For $d=35,q=4096$ the tuples $(1,3,8,10,26,28,31,33)$ and $(1,6,11,16,21,26,28,31)$ are balanced by summing residues over the 24 units. Their $U$ are $-1,+1$ respectively. Here is a finite proof independent of the binary digit formula. In the field defined by $X^{12}+X^6+X^4+X+1$, the powers of $X$ enumerate all 4095 nonzero residues. Form $g(Y)=\sum_{j=0}^{4094}(-1)^{\operatorname{Tr}(X^j)}Y^j$. The supplement checks all 35 coefficients of
$$
 (1-Y^5)(1-Y^7)\left(\prod_{a\in A}g(Y^a)-Uq^4\right)=0\bmod(Y^{35}-1)
$$
for each sign. Evaluation at a primitive root proves the claim. For the negative sign the fixed reduction image modulo four is zero, since $2x=0$ forces $x$ even. The other image is full. This tests §1's fixed equation. It uses the divided return, unavailable by merely reducing the undivided operator modulo four.

## 3. An obstruction on actual graph divisors

Take $p\ge5$, $p\equiv2\bmod3$, $k=\mathbb F_{p^2}$, $E$ the plane Fermat cubic with a rational flex as origin, and $\pi$ its $p$-power Frobenius endomorphism from the $\mathbb F_p$ model. Cubing is bijective over $\mathbb F_p$, so $\#E(\mathbb F_p)=p+1$ and $\pi^2=-p$. Use the diagonal lift. The order-three automorphism fixing the flex acts on the two lines of $H^1$ by opposite primitive cubic characters (scale the coordinate vanishing at the flex). Its eigenspaces are defined over $W$ and one is $\mathrm{Fil}^1$. The **linear** pullback $\pi^*$ interchanges them by $\pi\rho=\rho^p\pi$. It kills differentials modulo $p$, and has determinant $p$. Thus for a generator $\omega$ of $\mathrm{Fil}^1$, $\eta=\pi^*\omega/p$ generates the other line and $\pi^*\eta=-\omega$. This $\pi^*$ is the base change of the linear map over $\mathbb Z_p$, distinct from semilinear $F$.

For $a,b\in\mathbb Z[\zeta_3]$ consider the endomorphisms with pullback
$$
 D(a,b)=\begin{pmatrix}a&-\sigma b\\pb&\sigma a\end{pmatrix}.
$$
These are realized by adding CM maps and composites, using $\pi^*\operatorname{diag}(b,\sigma b)$ for the second term and identifying the CM embedding via $\omega$. At $W_2$ let source and target have Hodge lines generated by $\omega+ps\eta$ and $\omega+pt\eta$, $s,t\in k$. By [Grothendieck–Messing deformation theory, Theorem 5.4.3](https://matematicas.unex.es/~navarro/res/cristaux-eng.pdf#page=50) all these lines occur and a homomorphism lifts exactly when pullback sends the target line into the source line. The canonical divided powers of $p$ on $W_n$ are nilpotent for these primes. Multiplying gives the exact obstruction
$$
 \bar b+\overline{\sigma a}\,t-\bar a s=0
$$
as the success condition. For $\bar a\ne0$ each $t$ gives one $s$. For $\bar a=0$ every pair works if $\bar b=0$, and none otherwise. Among the $p^4$ residual coefficient pairs there are $1,p^2-1,p^2(p^2-1)$ with respectively $p^4,0,p^2$ successes. The full $p=5$ enumeration tests $390625$ choices. On the diagonal lifts at any $W_n$ the criterion is $p^{n-1}\mid b$, directly from the lower-left entry.

This is also exact for lifting the graph **line bundle**. A lift of the homomorphism supplies its graph divisor. Conversely a line bundle on the product induces a map from the first elliptic curve to the dual of the second by restricting to fibers and subtracting the restriction at zero. This is a pointed morphism, hence a homomorphism by rigidity. For the graph it recovers the original map under the principal polarization (up to the convention for sign). Thus even a line-bundle lift forces the test. In particular $\Gamma_\pi$ is an algebraic Tate divisor which fails for every pair of elliptic lifts over $W_2$. The ambient product lifts smoothly. The graph of $[p^{n-1}]\pi$ does lift over $W_n$ on the diagonal model.

## 4. Diagonal cubics and the integral image

Take $p\equiv2\bmod3$, $p>2m$, $p\ge5$, $k=\mathbb F_{p^2}$, and $X$ a diagonal cubic of dimension $2m$ with unit coefficients over $\mathbb F_p$. Use its diagonal lift. The coefficients have cube roots over $\mathbb F_p$ and their lifts have cube roots by Hensel, so the calculation is unchanged by passing to Fermat coordinates. For twists over larger fields this assertion needs the splitting extension.

### 4.1 All levels of the filtration

Write $k_0=m+1$. The excess $h=b(A)-m$ satisfies $3h=\#\{a_i=1\}-k_0$. There are $\binom{2k_0}{k_0+3h}$ such lines. Frobenius interchanges $A$ and $-A$, and $F^2=p^{2m}$ by §2.3. For $h>0$ choose a generator $e$ on the high line, $f'=Fe/p^{m+h}$ on the low line. Then
$$
 Ff'=p^{m-h}e,\qquad
 T_{\rm pair}=\{xe+p^h\sigma(x)f':x\in W\}.
$$
The only coordinate outside $\mathrm{Fil}^m$ is the second. The middle pairs and the ambient class always pass. Thus
$$
 \log_p[T_m:T_m(n)]
 =2\sum_{h=1}^{\lfloor k_0/3\rfloor}\binom{2k_0}{k_0+3h}(n-h)_+ .
$$
In dimension four the primitive counts at $h=-1,0,1$ are $1,20,1$. In dimension ten they are $1,220,924,220,1$ at $h=-2,\ldots,2$. The all-ones pair in dimension ten at $p=17$ passes $W_2$ entirely and loses index $17^2$ at $W_3$. At a split prime $p\equiv1\bmod3$, in contrast, the character lines are preserved and their slopes are the individual $b_i$.

### 4.2 Theorem on Chern images

For $m=2,3$ with the primes above and every $n\ge1$,
$$
 \boxed{C_m(n)=T_m(n),\qquad T_m/C_m(n)\simeq
 (\mathbb Z/p^{n-1})^{\,2\binom{2m+2}{m+4}}.}
$$
For all $m$ in §4, the special-fiber algebraic cycle classes span $T_m$ over $\mathbb Z_p$. In particular, in dimension four the index formula concerns a concrete algebraic class image. A nonzero first obstruction occurs on an actual cycle, since a span of classes with zero obstruction would still have zero obstruction. No claim is made about lifting each representative of a class.

**Step 1. Reduction using algebraic correspondences.** Use the [Shioda–Katsura construction, Theorem I](https://projecteuclid.org/journals/tohoku-mathematical-journal/volume-31/issue-1/On-Fermat-varieties/10.2748/tmj/1178229881.pdf). For $r,s\ge1$ the map from $X_r\times X_s$ to $X_{r+s}$ is $((x,u),(y,v))\mapsto(vx,-uy)$, with $X_j$ the dimension-$j$ cubic. The equation follows by cubing. Blowing up $u=v=0$ resolves its base ideal, giving a proper generically degree-three map (on the open set the common block scale is chosen by a cube root). The center is $X_{r-1}\times X_{s-1}$. All this works over $W$. Pullback followed by pushforward is multiplication by three. The codimension-two blow-up decomposition adds one copy of the center shifted by degree two and Tate twist, via pullback to the exceptional divisor followed by Gysin. Its inverse uses blow-down pushforward and negative exceptional restriction followed by projective bundle integration, by the self-intersection formula $\mathcal O(-1)$.

Apply this successively with $s=1$, also taking products with the remaining factors. This exhibits the desired cohomology as a retract of a direct sum of cohomologies of products of $E$ and split points with Tate shifts. Indeed $X_0$ consists of three split points. The maps are integral at $p$ since only three is inverted. More explicitly all pullbacks, pushforwards and the blow-up splitting arise from correspondences with integral cycle classes, and the inverse identities follow by projection and the projective bundle formula. One can check the identities rationally and use freeness on both sides for integrality of the identities. The operations respect $F$ with the indicated twists. On the diagonal lifts they also preserve Hodge bidegrees with these shifts in characteristic zero by algebraicity. The decompositions into the indicated Hodge types on the Fermat and elliptic factors are defined by the character projectors. Thus no component of a type absent on the source occurs in its pullback and splitting, by comparison in characteristic zero and torsion freeness. This last observation bounds how many Frobenius graphs are needed.

**Step 2. The integral tensor calculation.** Split off $H^0,H^2$ of elliptic factors using the origin and the degree projector. In remaining even degree $2j$ there are $2j$ copies of $H^1$. Words in $\omega,\eta$ are paired by interchanging every letter. Indeed semilinear $F$ interchanges the character lines with exponents $1,0$ and $F^2=-p$ on $H^1$ over $W$ (base change from $\mathbb F_p$). On the tensor $F^2=p^{2j}$. Select the word with $j+h$ copies of $\omega$ for $h\ge0$. The normalized fixed lattice on the pair is parametrized by its first coordinate in $W$, exactly as in §4.1, also for $h=0$.

Match each $\eta$ with an $\omega$, leaving $h$ pairs $\omega\omega$. For a mixed pair use the $H^1\otimes H^1$ component of the diagonal. For a like pair use that of $\Gamma_\pi$. The diagonal tensor is, up to a unit, $\omega\otimes\eta-\eta\otimes\omega$ by the perfect cup pairing. Pulling back on one side by $\pi$ gives the graph tensor with $\omega\omega$ coefficient a unit and $\eta\eta$ coefficient of valuation one. Consequently the product has unit coefficient on the selected word. Project it to that word and its conjugate together. The projector is defined over $\mathbb Z[1/3]$ by summing the two Fourier projectors for the separate order-three automorphisms on the factors, since conjugate character values sum to integers. It is a linear combination of graphs over $k$. Applying also the cubic automorphism on one factor multiplies the selected coefficient by a primitive cube root. A unit and that unit times the cube root span $W$ over $\mathbb Z_p$ since $p$ is inert. Thus the whole pair lattice is generated, without dividing by $p$. The argument includes the empty tensor by using point classes. Pushing through the retract proves the special-fiber spanning assertion.

**Step 3. Lifting enough generators.** For $m=2,3$ one has $|b-m|\le1$ on $X$. Decompose a member of $T_m(n)$ into its middle and exceptional pair parts, using the ambient summand too. The latter part is $p^{n-1}$ times an integral fixed vector. After Step 1, the former has only words with $h=0$, the latter only pairs with $h=1$, with the same divisibility. A mixed diagonal lifts through every level. For $h=1$ replace the single Frobenius graph by $\Gamma_{[p^{n-1}]\pi}$, which lifts by §3. Its cross component is precisely $p^{n-1}$ times the original, because multiplication acts by that scalar on $H^1$. The cross component can be obtained by subtracting the fiber components, which also lift. All order-three actions and the origin lift. This realizes the required product classes on the elliptic terms by products of lifted divisor classes.

**Step 4. Passing through the retract at finite level.** Here are the details that allow an image statement over $W_n$. Represent a lifted divisor by $[L]-1$ in $K_0$, whose leading Chern character is $c_1(L)$. Products give exactly the desired component in degree $2j$ and zero below it. Pullback preserves this property. For a projective map of our smooth relative schemes with codimension shift $c=\dim(\text{target})-\dim(\text{source})$, derived pushforward preserves perfectness and commutes with passage to the special fiber by Tor-independent base change (the schemes are flat over the base, and the map factors via a regular graph and projective space). On the smooth special fibers Grothendieck–Riemann–Roch gives
$$
 \operatorname{ch}(Rf_*V)=f_*\left(\operatorname{ch}(V)\operatorname{td}(T_{\rm source}-f^*T_{\rm target})\right).
$$
If the first possible component was $j$, the new one at $j+c$ is just $f_*\operatorname{ch}_j(V)$, since the Todd class starts with one. This rational equality gives equality in the free crystalline lattices for those leading components. In the reassembly direction the maps are pullbacks, exceptional inclusions and degree-three pushforwards. Every leading index used is at most $m$, so all required Chern denominators are units, including at $m=2,p=5$. Products with points, the projector sums and the factor $1/3$ use $\mathbb Z_p$-linear combinations of such images. This puts the desired member in $C_m(n)$. The reverse inclusion was proved in §1, and §4.1 computes the quotient. $\square$

For $h\ge2$ Step 3 would require more care. Lifting each like pair separately costs $h(n-1)$ powers in the exponent of $p$, whereas the filtration requires only $(n-h)_+$. The construction alone supplies no equality of those two bounds. Section 8 proves the larger exponent is necessary for the Chern image and explains the discrepancy.

## 5. What divisors generate

All ranks here are vector-space dimensions after rationalization. “Geometric Tate” means fixed after a finite extension with the appropriate twist. Divisor-generated means the subalgebra of cohomology generated by divisor classes in the indicated setting.

| Family and degree | Class space | Divisor-generated | Complement dimension |
|---|---:|---:|---:|
| Very general polarized Weil fourfold for $\mathbb Q(i)$, $H^4$ | 3 Hodge | 1 | 2 |
| Ordinary simple fourfold below over $\mathbb F_5$, $H^4$ | 8 Tate | 6 | 2 |
| $E^4$ of §3 over $\mathbb F_{p^2}$, $H^4$ | 70 Tate | 70 | 0 |
| Complex Fermat cubic fourfold, $H^4$ | 21 Hodge | 1 | 20 |
| Inert cubic fourfold of §4, $H^4$ | 23 Tate | 1 | 22 |

**Weil type in characteristic zero.** Take $K=\mathbb Q(i)$ on $K^4$, hermitian form $\operatorname{diag}(1,1,-1,-1)$, and alternating form given by the imaginary part, with sign chosen for the polarization. Vary the positive complex two-plane, taking the complex structure given by $i$ there and $-i$ on the orthogonal complement. This gives polarized abelian fourfolds by the Riemann relations with lattice $\mathbb Z[i]^4$. The Hodge circles are conjugates under $\mathrm{SU}(2,2)$ of the determinant-one circle with weights $1,1,-1,-1$. A rational tensor fixed for every parameter is fixed by the group, since the Lie algebra generated by the conjugate circle generators is a nonzero ideal in the simple real Lie algebra. For each other rational tensor, its fixed locus is proper real analytic, so outside a countable union the rational invariants are exactly the group invariants. The group is defined over $\mathbb Q$, hence its invariants commute with complexification. On $H^1_\mathbb C$ the representation becomes $V\oplus V^*$ for $\mathrm{SL}_4$. In degree two only the contraction survives. In degree four both determinants survive, and $\bigwedge^2V\otimes\bigwedge^2V^*$ contributes the scalar by irreducibility. Other summands have nontrivial central character. The square of the polarization is nonzero and occupies that scalar line. The two determinant lines descend together to the rational Weil space, disjoint from that square. This proves the separation without using an algebraicity conjecture. For context see [van Geemen on Weil classes](https://arxiv.org/abs/2108.02087).

**Tate matching and a finite example.** On an abelian variety over $\mathbb F_q$, choose eigenvectors of semisimple Frobenius on rational $\ell$-adic $H^1$ after scalar extension, $\ell\ne p$. Its cohomology is the exterior algebra. A $2r$-slot monomial is Tate over the base iff its eigenvalue product is $q^r$. By Tate's theorem for divisors the full degree-two fixed space after twist is spanned by divisors. Therefore the divisor products span exactly the monomials admitting a perfect matching by edges $\alpha_i\alpha_j=q$ (wedge products with a repeated slot vanish). For the geometric version use roots of unity after normalization for both tests, by taking a common extension. On the supersingular $E^4$ the return on $H^1$ is $-p$, so every pair works, giving $\binom84=70$.

Replay the first [Cloud 3 example](../codex_cloud_blitz_dec31/CLOUD3_HODGE_MOTIVES_RESULT.md) with
$$
 h(X)=X^4+(1+i)X^3+X^2+5(1-i)X+25,\qquad P=h\bar h .
$$
On $X=\sqrt5 e^{i\theta}$, $h(X)/X^2=10\cos2\theta+2\sqrt5(\cos\theta-\sin\theta)+1$ has alternating signs on the four axes, giving all four roots on that circle. At $i=6\bmod37$ no monic linear or quadratic divides $h$. At $i=4\bmod17$ there is one linear and no quadratic factor. Trial division is in the supplement. These squarefree types give a four-cycle and a three-cycle, hence $S_4$ over $K$ (an index-two subgroup would be alternating). The conjugate irreducible factors are distinct, so $P$ is irreducible over $\mathbb Q$. Its middle coefficient 51 is a unit at 5. Thus the ordinary case of [Honda–Tate](https://math.stanford.edu/~conrad/vigregroup/vigre04/hondatate.pdf) gives a simple fourfold.

Label the roots $\alpha_i$ of $h$ and $5/\alpha_i$. For a selected set let $z_i$ be the first-slot indicator minus its conjugate indicator. At $2+i$ the valuations of the four roots are $0,0,1,1$ by the lower hull of coefficient valuations $(2,1,0,0,0)$. The Galois translates of the normalized valuation equation give $2\sum_{i\in S}z_i=\sum_i z_i$ for every two-set $S$. Subtract to get constant $z$. The zero case is pairable, and the two other constants select the two quartets, both Tate since $\prod\alpha_i=25$. They admit no edges by the same valuation test in degree two. This gives six pairable and two extra degree-four classes even geometrically. It also explains why the full spectrum, unlike a bare permutation graph, suffices.

**A non-abelian variety.** The cubic fourfold is a hypersurface with $H^1=0$ and Picard rank one by weak Lefschetz. Here “non-abelian” describes the variety. Its motive is built using curves as §4 shows. In characteristic zero the 20 middle primitive lines are exactly the balanced ones. They occur in the span of planes. Indeed a plane obtained by pairing coordinates with $x_i=-x_j$ has primitive projection $[L]-H_X^2/3$ with square $3-1/3=8/3$. The self-intersection 3 follows from the degree-two term of $(1+t)^3/(1+3t)$ by the normal sequence. Its primitive projection is nonzero, and the span of its orbit under diagonal symmetries and permutations contains a character line by Fourier projection. Permutations act transitively on the 20 balanced characters, so all occur. In fact the hyperplane square belongs to the span of planes by imposing two paired linear equations and factoring the remaining binary cubic. The planes specialize over $k$ in §4 and retain rank by smooth proper base change. They span 21 there since their characteristic-zero relations also specialize. The two remaining Tate directions are accounted for by §4, or rationally by [Charles's theorem on cubic fourfolds](https://www.math.ens.psl.eu/~charles/Tate_K3.pdf). The denominator-free hyperplane direction gives just one divisor product in either characteristic.

For a separate sign test the divisor classes on $E^2$ of the two fibers and the diagonal have Gram matrix with zero diagonal and ones off diagonal, by translation and transverse intersections. Its eigenvalues are $2,-1,-1$. Orthogonality to the ample sum of the two fibers gives a negative definite plane on this span. This calculation and the positive $8/3$ above are explicit intersection statements. Matching, filtration dimensions and signs of normalized returns give no general positivity theorem.

## 6. How much can local data certify?

For data map $D:S\to B$ and desired property $P\subset S$, the largest sound positive test on $B$ accepts exactly the realized fibers contained in $P$. A decision procedure factoring through $D$ exists set-theoretically iff every fiber is homogeneous. Both assertions follow by constancy of a test on each fiber. The domain therefore matters.

**No nonempty positive test on unrestricted class residues in a proper algebraic subspace.** Let $L$ be a full integral lattice and let $A$ be the rational span of algebraic classes in $L_{\mathbb Q}$, assumed proper. For every $x\in L\cap A$ and $y\in L\setminus A$, $x+p^n y$ has identical residue and lies outside $A$. The same proof works for any finite list of precisions by multiplying their moduli. Thus even if all fixed ambient invariants are supplied, no realized residue alone can certify membership for unrestricted integral inputs. For Betti cohomology one can take a complex elliptic square in degree two, since $H^{2,0}\ne0$ and divisor classes have type $(1,1)$. This statement uses Betti residues and does not identify those with a crystalline lattice.

**Even exact special Tate classes with finite filtered data.** Fix the diagonal lift of $E^2$ in §3. In integral crystalline cohomology compare the diagonal class with that class plus $p^n[\Gamma_\pi]$. Both are integral algebraic special Tate classes, identical through level $n$. Only the first comes from a characteristic-zero divisor class on this lift. Indeed the cross component of $\Gamma_\pi$ has a nonzero $\eta\eta$ coefficient (a unit times $p$) outside $\mathrm{Fil}^1$ over the fraction field by §4. No multiple by a nonzero integer removes it in characteristic zero. All classes from generic divisors lie in $\mathrm{Fil}^1$ by comparison. The same addition defeats a positive test at every liftable input on this example if only the class residue and ambient data are retained.

**Even the entire marked $W_n$-model can coincide.** For $p\ge5$, $n\ge2$ let
$$
 E_0:y^2=x^3+1,\qquad E_n:y^2=x^3+p^n x+1.
$$
Use the smooth projective models at $p$. The marked products $E_0^2$ and $E_0\times E_n$ have the same $W_n(\mathbb F_p)$ reduction, including its diagonal. In the first product it extends globally. In the second no characteristic-zero rational divisor class specializes to that diagonal. Indeed
$$
 j(E_n)=1728\cdot4p^{3n}/(4p^{3n}+27)
$$
is nonintegral since the denominator is greater than one and coprime to $6p$. By [integrality of CM $j$](https://math.mit.edu/classes/18.783/2013/LectureNotes22.pdf), $E_n$ has no CM, whereas $E_0$ does. Isogeny would identify rational endomorphism algebras. Thus there is no nonzero geometric homomorphism, and all divisor classes on the second generic product have zero cross component by the product Picard description of §3. Specialization preserves the Künneth projections and the diagonal has nonzero cross component. The construction also works simultaneously at finitely many primes $\ge5$ by replacing $p^n$ by their odd prime-power product. This is a mixed fiber even with the entire truncated geometric input.

### NO_FORCED_LINK walls

* A finite residue cannot decide the preceding global problems. Restricted families can have sound positive certificates. Nothing here exhibits a nonalgebraic rational Hodge class or refutes a conjecture on such classes.
* A normalized fixed equation, a filtered Tate vector, an image of Chern characters, an individual algebraic cycle and a smooth lifting of the variety require separate arguments. Deligne–Illusie gives degeneration under a smooth $W_2$ lift in the dimension range. Its converse is not used.
* Failure of a selected Shioda decomposition gives no obstruction to other cycle constructions. A non-divisor-generated class can be algebraic. The cubic planes already demonstrate this.
* No Standard Conjecture, Hodge conjecture in general, or equivalence with clock Smith invariants follows. Finite computations test formulas and counterexamples. The geometric deductions depend on their explicit comparison and deformation theorems.


## 7. Reproducible checks

The [primary](verify_hg_witt_motives.py), [supplement](verify_hg_orbits.py), [weighted tests](verify_hg_weighted.py) and [tree tests](verify_hg_trees.py) are standalone standard-library programs. I supplied the primary when the peer implementation was still pending. The [extraction](HG_WITT_MOTIVES_SPEC.md) is a source of proposed tests. The statements and ranges proved here govern this report. See the [receipt](SWARM_HG_WITT_MOTIVES_RECEIPT.md) for hashes, the [peel](SOP27_WHY_PEEL_HG_WITT_MOTIVES.md) for the tests of assumptions, and [verification](verification/) for per-mode stdout and stderr. Counts denote successful calls to the check function, including repeated finite tests.

* The primary compares orbit averages against base-$p$ digit sums on eight $(d,2m)$ choices and primes through 19, omitting bad primes. For $f=\operatorname{ord}_d(p)$ the digits of $[{-a}]_d(p^f-1)/d$ rotate under multiplication by $p$ modulo $p^f-1$. Summing the rotations weights every digit by $(p^f-1)/(p-1)$. This gives the same average after summing over entries and subtracting one.
* For $d=35$ a balanced sorted eight-tuple is obtained uniquely by cutting after four and matching opposite centered signatures on half the units. A disjoint balanced split must exhibit an opposite pair or balanced quadruple. An odd split must have a triple and its forced nonzero closing residue, with the other block automatically balanced after opposite closure. Of 4975 tuples, 28 have neither split. Their sign-bit counts are 24 negative and 4 positive using the prior [binary formula](../codex_cloud_blitz_dec31/CLOUD3_HODGE_MOTIVES_RESULT.md) §7. The supplement instead certifies the two individual signs directly.
* For $d=25$, $A=(1,6,11,16,20,21)$, inverse Teichmüller characters give $4943\bmod101^2$ and $1\bmod251^2$ for the normalized return. The convolution sums products over $\sum x_i=0$ modulo $p^4$. Additive orthogonality gives $(p-1)\prod G_i/p$, so divide by $p-1$ and compare with $p^2U$ before losing precision. The Teichmüller representatives modulo $p^4$ are $x^{p^3}$ for units by Euler's theorem and reduction. This checks the leading-digit prediction independently.
* The primary exhausts residual two-by-two carries for $p=2,3,5,7$, all invertible two-by-two matrices modulo $p^2$ with their invariant residual lines for $p=2,3$, and all scalar $a,b\bmod p^2$ on the elliptic graph matrices for $p=5,11,17$. The numbers of matrix-line pairs with $0,1,p$ lifts are $(48,0,48)$ and $(1296,1944,648)$. The supplement tests the full two-parameter deformation equation over $\mathbb F_{25}$, the orbit and cubic counts, the finite Weil example and two character sums.
* As an independent intersection check, all $15\cdot3^3=405$ paired planes on the fourfold are enumerated. A component of the combined pair equations contributes one affine parameter iff its phase constraints are consistent. For affine intersection dimensions $0,1,2,3$ the intersection numbers are $0,1,-1,3$. Indeed an isolated intersection is transverse, and along a common line the excess normal bundle has degree $c_1(T_X)-2c_1(T_{\mathbb P^2})+c_1(T_{\mathbb P^1})=3-6+2=-1$ on the line. Self-intersection was computed in §5. Every Gram row sums to 135. For Gram matrix $G$ the primitive matrix scaled by three is $3G-\mathbf1\mathbf1^t$. Fraction-free symmetric elimination gives 20 positive pivots then a zero block. Each successive pivot is a leading principal minor in the chosen order by the bordered-minor determinant identity, which also proves the divisions exact. Thus the full form has positive rank 21 and nullity 384 on the formal plane span.

## 8. Version 2 addendum · The exact finite-level obstruction

On inert cubics the two tests agree through dimension eight and separate in dimension ten. Ordinary membership in $\mathrm{Fil}^m$ modulo $p^n$ demands $p^n$ on every discarded coordinate. A Chern class from $W_n$ must have **$p^{nh}$** on a coordinate $h$ steps below the cutoff. The geometric input for this strengthening is the compatible Chern construction in [Xiaowen Hu, *On the algebraic K-theory of smooth schemes over truncated Witt vectors*, v2](https://arxiv.org/pdf/2507.12458v2). We use its stated results as inputs, with separate hypotheses for necessity and sufficiency. The finite tests do not verify that preprint.

### 8.1 From the motivic obstruction to a lattice

Let $\mathcal X/W$ be the smooth projective lift, $X_n$ its reduction, $X=X_1$, and suppose every $H^b(\mathcal X,\Omega^a)$ is free with Hodge degeneration as in §2.1. For $1\le r<p$ write
$$
 B_{r,n}^a=p^{n(r-a)_+}\Omega^a_{\mathcal X/W},\qquad
 L_{r,n}=\sum_{a=0}^{r}p^{n(r-a)}\mathrm{Fil}^a H^{2r}_{\rm dR}(\mathcal X/W).
$$
Here $B_{r,n}$ has the de Rham differential, which preserves the subcomplex because the powers decrease. We use its completed version on the formal scheme. One can compute with the algebraic complex by proper formal functions term by term and the finite filtration by form degree. The pro-images of the powers of $p$ give the same completion, since for each fixed exponent their reduction systems just reindex the quotients of a free sheaf.

**Lemma.** The inclusion of $B_{r,n}$ into de Rham induces an injection on $H^{2r}$ with image $L_{r,n}$. To prove this, each column is a copy of the corresponding Hodge column by multiplication by its indicated power. The spectral sequence for $B_{r,n}$ degenerates since the first page is free and the rational sequence degenerates. Induct on the pages. On the associated graded, inclusion is multiplication by $p^{n(r-a)_+}$, hence injective. The proposed sum lies in the image by multiplying the truncation $\Omega^{\ge a}$ by $p^{n(r-a)}$. Conversely subtract such a term to eliminate the first nonzero graded component of an image element, then repeat in higher form degree. This proves the lemma without choosing a splitting.

**Geometric input and deduction.** For $n>1$ the quotient $B_{r,1}/B_{r,n}$ has column $p^{r-a}\Omega^a/p^{n(r-a)}\Omega^a$ at $a<r$ and zero above. This is exactly the complex in [Hu, Definitions 8.2–8.3, (64)–(65)](https://arxiv.org/pdf/2507.12458v2#page=51). In his triangle
$$
 \mathbb Z_{X_n}(r)\longrightarrow\mathbb Z_X(r)
 \xrightarrow{\partial_n} B_{r,1}/B_{r,n}\longrightarrow \mathbb Z_{X_n}(r)[1],
$$
the second map passes through the refined crystalline class in $B_{r,1}$ and then takes the quotient. Indeed (64) first applies the logarithmic de Rham–Witt class, transfers it through the comparison with the divided de Rham complex, and projects. Forgetting the powers yields the ordinary crystalline cycle class by [Bloch–Esnault–Kerz, Proposition 2.8 and Definition 8.2 in the arXiv version](https://arxiv.org/pdf/1203.2776#page=20). On $H^{2r}$ the special motivic group is $\mathrm{CH}^r(X)$ and this realization is the cycle map via $d\log$. Thus the lemma for $n=1$ identifies the refined class uniquely inside the ordinary lattice.

[Hu, Propositions 9.6(i) and 9.8(i)](https://arxiv.org/pdf/2507.12458v2#page=62) give compatible Chern classes and characters at these levels. At level one the construction takes the usual universal motivic Chern polynomials on the classifying space, so crystalline realization gives the usual Chern characters by the splitting principle. Equivalently apply compatibility to the integral polynomial $r!\operatorname{ch}_r$ and divide by the unit $r!$ in the lattice and in the $p$-primary obstruction. For $\xi\in K_0(X)$ exactness for the two complexes and the injection of the lemma now give
$$
 \partial_n\operatorname{ch}_r(\xi)=0
 \quad\Longleftrightarrow\quad
 \operatorname{ch}_{r,\rm cris}(\xi)\in L_{r,n}.
$$
In particular this membership is **necessary** for a lift of $\xi$ to $K_0(X_n)$ for each $r<p$. We need only compatibility for this direction. If $\dim X\le p-6$, [Hu, Proposition 11.1(i)](https://arxiv.org/pdf/2507.12458v2#page=86) gives **sufficiency** for the simultaneous vanishings with $1\le r<\dim X$. The case $n=1$ is automatic. A lift in this assertion is a virtual class, representable by a perfect complex via shifts and direct sums.

For a dimension-$2m$ hypersurface in this latter range the only possibly obstructed component is $r=m$. In other degrees $2r$ the ambient line is of type $(r,r)$ by §2.1. Thus for $p\ge 2m+6$ the middle test decides even the lifting of a **specified special $K_0$ class**. Also
$$
 C_m(n)=C_m(1)\cap L_{m,n}.
$$
Indeed tensor the kernel sequence for $K_0(X)\to H^{2m}_{\rm dR}/L_{m,n}$ with the flat $\mathbb Z_p$ over $\mathbb Z$. The target is killed by $p^{mn}$ and unchanged by this tensor. Taking the image under the middle Chern character gives the equality. This does not assume every integral Tate class lies in $C_m(1)$.

### 8.2 Weighted orbit formula

Define $T_m^{\rm wt}(n)=T_m\cap L_{m,n}$. Under §2, on each orbit where $F^f=p^{fm}$ one has
$$
 D_n=\max\bigl(\{0\}\cup\{n(-s_i)-v_i:s_i<0\}\bigr),\qquad
 T_m^{\rm wt}(n)=p^{D_n}T_m .
$$
Indeed $L_{m,n}$ has exponent $n(m-b_i)_+$ on line $i$, and §2.2 gives the coordinate valuations. Equivalently take the maximum of zero and $(n-1)(-s_i)-v_{i+1}$ over descents. A nonconstant walk reaches zero on some descent, ignoring any intervening flat steps. Thus $D_1=0$ and $D_2\ge1$ for **every nonconstant walk**. Every primitive member of such an orbit is excluded from the $W_2$ Chern image. On constant walks $D_n=0$. This is a necessary test at the primes of §2 and an exact test on special $K_0$ classes in the larger range of §8.1.

For §2.3 the ordinary exponents $(0,1)$ on the two examples become weighted exponents $(2,1)$. The descent of size two starts at heights 2 and 3 respectively. At $p=7$ this computation bounds the image, with no use of Hu's sufficiency theorem. At $p=59\equiv7\bmod13$ the same two walks and return argument apply and the specified $K_0$ test is exact. Section 9 supplies integral special generation on these two orbits. Across the 952 sorted tuples the $W_2$ histogram of (ordinary, weighted) exponents is $(0,0):56$, $(0,2):36$, $(1,1):836$, $(1,2):24$.

### 8.3 Sharpness for every Fermat degree dividing $p+1$

**Theorem.** Suppose $p\ge5$, $p>2m$, $d\ge3$, $d\mid p+1$, $k=\mathbb F_{p^2}$. Use the untwisted degree-$d$ Fermat hypersurface of dimension $2m$ and its Fermat lift, or a diagonal model carried to these over $W$. Let $N_h$ count tuples with $b=m+h$, equivalently the coefficient of $z^{d(m+1-h)}$ in $(z+\cdots+z^{d-1})^{2m+2}$. Then for all $n\ge1$,
$$
 \boxed{\displaystyle
 C_m(n)=T_m^{\rm wt}(n),\qquad
 T_m/C_m(n)\simeq\bigoplus_{h>0}(\mathbb Z/p^{h(n-1)}\mathbb Z)^{2N_h}.}
$$
Here $C_m(n)$ is the special crystalline image span of §1. This conclusion uses Hu's Chern compatibility, **without** the dimension bound of Proposition 11.1. In fact the lower bound is constructive.

**Proof.** The return lemma applies with $P=p$. Each non-self-conjugate pair has steps $(h,-h)$ up to rotation and hence $D_n=h(n-1)$ for $h>0$. Middle or self-conjugate characters and the ambient class have zero exponent. This proves the quotient calculation for the weighted lattice, and §8.1 gives the required upper bound on $C_m(n)$.

For the other inclusion repeat §4.2 Step 1 with degree $d$, replacing the minus sign in the map by a unit $\lambda$ with $\lambda^d=-1$. Such a unit exists since $(p^2-1)/d$ is even, and lifts by Hensel. The split zero-dimensional terms are now $d$ points and the degree to invert is $d$. The same blow-up calculation gives a retract through products of the Fermat curve $Y$ with Tate shifts. The type argument of Step 1 applies to this lift, defined with roots of unity over a number field. After the twists, a pair of excess $h$ maps only into words of excess $\pm h$, with at least the same external factor $p^{h(n-1)}$ on integral fixed tensors. The maps commute with Frobenius after the twists and are integral at $p$.

Set $M=H^1_{\rm cris}(Y/W)$ and $J=\operatorname{Jac}(Y)$. A point with one coordinate zero provides an origin for Abel–Jacobi over $W$. The curve version of §2.1 gives high and low lines of types $(1,0),(0,1)$ exchanged by $F$, of exponents 1 and 0. For the return, the same Gauss count with three factors gives $\#Y(k)=1+p^2+p\dim H^1$, so $F^2=-p$ by purity and the stable character lines. Choose high generators $w_i$ and low generators $u_i=Fw_i/p$. Then $Fu_i=-w_i$. Cup product is perfect and pairs the high and low parts unimodularly, with each part isotropic by the inverse character rule.

**Two-factor realization.** The tensors in $M\otimes M$ with $Fz=pz$ identify by cup contraction with $W$-linear endomorphisms commuting with $F$, using $\langle Fx,Fy\rangle=p\sigma\langle x,y\rangle$. This equality can be checked after inverting $p$ and contraction itself is integral in both directions. Such maps automatically commute with $V=pF^{-1}$. By Abel–Jacobi and the crystalline Dieudonné identification for $J$, [Waterhouse–Milne, Part II, Theorem 1](https://www.jmilne.org/math/articles/1971a.pdf#page=8) identifies this endomorphism lattice with $\operatorname{End}_k(J)\otimes\mathbb Z_p$ contravariantly. The corresponding cross divisors are obtained from the normalized Poincaré bundle via the principal polarization and Abel–Jacobi on both sides. Its cross tensor represents the identity up to sign, since on the curve square the normalized diagonal induces the identity on the Jacobian. Composing on one side therefore realizes each indicated map, with sign or transpose adjusted by duality.

Under contraction the low-low tensor block is exactly the block from $\mathrm{Fil}^1$ to the quotient, up to invertible pairings. Its vanishing modulo $p^n$ is the Grothendieck–Messing condition on the lifted Jacobian. The integral kernel on actual endomorphisms therefore gives line bundles on $Y_n^2$ by the lifted Poincaré construction. Its $\mathbb Z_p$-span is the full kernel on completed endomorphisms, by flatness and the $p^n$-torsion target, just as in §8.1. This avoids assuming a $p$-adic endomorphism is itself a morphism. Consequently a mixed-pair fixed tensor is available with no external factor. A high-high plus low-low fixed tensor is available after multiplication by $p^{n-1}$, since its low-low coefficient already contains $p$.

**Products.** For a word of length $2j$ with $j+h$ high letters, match every low letter with a high letter, leaving $h$ high-high pairs. On each selected pair its first coefficient can be any $x\in W$ and the complementary coefficient is $-\sigma(x)$ for a mixed pair or $p\sigma(x)$ for a high-high pair before the external factor. This follows by applying $F$ in the chosen basis. Take the products of the realized cross divisors, choosing arbitrary first coefficient on one pair and one on the others. Their selected word coefficient ranges over $p^{h(n-1)}W$.

To remove the other words apply the sum of the two Fourier projectors for the word and its simultaneous conjugate, using separate diagonal groups on the curve factors. The coefficients are in $\mathbb Z_p$ since $\sigma$ swaps the summands and the group order is prime to $p$. Each symmetry lifts to $W$. All curve characters have three nonzero entries and cannot equal their negatives, since three copies of $d/2$ would have nonzero sum modulo $d$. The pair projection therefore retains exactly the chosen coefficient and its forced partner. Point and empty factors use the chosen section and the unit. The products now span all required word pairs, and §4.2 Step 4 reassembles them by leading Chern characters, with $d$ in place of three. This proves the reverse inclusion. $\square$

**Cubic consequence.** The quotient has log-index $2(n-1)\sum_{h>0} h\binom{2m+2}{m+1+3h}$. Equality with the ordinary filtered lattice holds also in dimension eight. In dimension ten at $p=17$ the log-index is $444(n-1)$ against $440(n-1)+2(n-2)_+$ for the ordinary filtration. On the extreme pair at $W_2$ the ordinary test permits the entire rank-two lattice, whereas the Chern image is $17^2$ times that lattice, of index $17^4$. At $n=1$ the theorem gives integral special generation. In particular an actual special Chern class can pass the ordinary test and fail to come from $W_2$. To see this last assertion without identifying arbitrary $p$-adic combinations with individual classes, choose an element in the extreme pair with unit high coordinate. Approximate its finite $\mathbb Z_p$-linear expression in special Chern characters by integral coefficients modulo $17^4$. The ordinary and weighted tests at $n=2$ are unchanged on the Tate lattice by this perturbation, by their explicit pair exponents. Integral linear combinations are represented by perfect complexes.

### 8.4 No fixed window of Hodge indices determines the obstruction

**Theorem.** For each $r\ge2$ there are two character orbits on the same Fermat sixfold of period $6r$ with identical cyclic histograms for every consecutive window of length at most $r$, the same slope and the same normalized return. Their ordinary thresholds are 2 and 1, and their weighted exponents $D_2$ are 2 and 1. This includes the one-letter question by taking $r=2$.

**Proof.** Set $L=3r$, $d=2^L+1$. Choose a prime $p\ge13$ with $p\equiv2\bmod d$ by Dirichlet's theorem, and work over $\mathbb F_{p^{2L}}$. Then $p^L=-1\bmod d$. In a half-period place three nonzero steps at positions $0,r,2r$, respectively $(2,-1,-1)$ or $(2,1,-1)$. Fill other positions by zero and append the negative half. Every cyclic window of length at most $r$ contains at most one spike. The distributions of spike values agree, and every offset within a window occurs once per spike. Thus all the stated histograms agree.

Here is the realization by residues. For $0\le i<L$ put $c_i=4-2s_i+s_{i+1}$. The spacing gives $0\le c_i\le8$. In column $i$ of an eight-row binary array put ones in the first $c_i$ rows and zeros elsewhere. Append the complementary columns. If the first half of a row is the $L$-bit integer $u$, the full repeating binary fraction represents
$$
 \frac{2^L u+(2^L-1-u)}{2^{2L}-1}=\frac{u+1}{d}.
$$
Use $a=u+1$ for that entry. Multiplication by $p$ modulo $d$ rotates this binary fraction one place. If $w_i$ is the sum of the eight fractions after $i$ rotations, then $w_{i+1}=2w_i-c_i$, where the appended column counts satisfy $c_{i+L}=8-c_i$. The periodic sequence $4-s_i$ solves the same recurrence. Their difference doubles each step and is periodic, hence zero. Thus $w_0=2$ is integral, all entries are nonzero, and the actual Hodge steps are $4-w_i=s_i$. The unique spike of value 2 forces the full period. Both returns are scalar by §2.3 and the slopes are 3.

Ignoring flat steps, the starting heights at the six spikes are $(2,4,3,2,0,1)$ and $(1,3,4,3,1,0)$. The two minima over descending starts give the stated thresholds, and taking the weighted maximum in §8.2 gives the stated $D_2$. For example at $r=3,d=513$ the tuples are $(256,256,255,183,37,37,1,1)$ and $(256,256,223,215,69,5,1,1)$. $\square$

**NO_FORCED_LINK.** This erasure argument concerns histograms of Hodge indices. Knowing the labeled successor map suffices for both calculations. The weighted test uses the specified lift through higher precisions in the comparison complex. It never deduces global algebraicity from a truncated filtration, and no integral Tate generation is asserted for these growing-period examples.

### 8.5 Arithmetic replay for version 2

[The third program](verify_hg_weighted.py) checks the two exponent formulas by propagating integer coordinates at the threshold and immediately below it. It recomputes the degree-13 joint census at level two and checks levels 1–5. It compares direct counts with inclusion–exclusion for ten degree, prime and dimension choices. The tensor tests expand the two retained coefficients in the elliptic model, checking the semilinear equations on both basis elements for all high or tied words through length ten. For each $2\le r\le32$ it constructs both tuples, rotates actual residues, and compares every shorter histogram as well. Only the prime residue is needed for this last computation. The proofs, including the use of Hu's preprint, carry the geometric conclusions. The [first seal](verification/v1/) is retained for audit.

## 9. Longer orbits and the exact cost of divisor products

**Scope.** Let $d$ be an odd prime, $p\ge5$, $p>2m$, and let $p$ have order $f=d-1$ modulo $d$. Work over $k=\mathbb F_{p^f}$ with the untwisted Fermat lifts. Write $Y$ for the Fermat curve. Since $p^{f/2}\equiv-1$, §2.3 gives the scalar return on even-dimensional hypersurfaces. The same count on $Y$ as in §8.3 gives $F^f=-p^{f/2}$ on $H^1$. On $2m$ copies of $H^1$ the return is therefore $p^{fm}$. All the character orbits below have length $f$, since each nonzero entry is a unit modulo $d$.

### 9.1 Exact integral matching formula on curve products

On $Y^{2m}$ choose an ordered list of $2m$ curve characters, each a triple of nonzero entries summing to zero modulo $d$. Let $T$ be the integral Tate lattice on their simultaneous orbit in $(H^1)^{\otimes 2m}$. It has rank $f$. Define $P(n)$ as the projection to this orbit of the $\mathbb Z_p$-span of products of $m$ special first Chern classes of line bundles extending over $W_n$. Divisors on the entire product are allowed. The orbit projector itself preserves the span since it is a $\mathbb Z_p$-combination of lifted diagonal symmetries, obtained by summing Fourier idempotents over the orbit.

Let $b_{j,i}=2-w(p^i A_j)$ be the high indicator of the $j$th triple at time $i$. For an edge $e=\{j,k\}$ put $s_{e,i}=b_{j,i}+b_{k,i}-1$. Write $v_{e,i}$ for its partial sums normalized to minimum zero as in §2.2. For a perfect matching $M$ set
$$
 \delta_M=\min_i\sum_{e\in M}v_{e,i},\qquad
 r_M=\#\{e\in M:s_e\ne0\},\qquad
 B_n=\min_M\{\delta_M+(n-1)r_M\}.
$$
Here $s_e\ne0$ means the sequence is not identically zero. Then
$$
 \boxed{P(n)=p^{B_n}T.}
$$

**Proof.** On two factors, the contraction, integral Tate theorem and Grothendieck–Messing argument of §8.3 apply unchanged to $F$ over $W(k)$. The high and low summands are complementary isotropic lattices by the inverse-character pairing. The low-low block measures exactly the failure to preserve the high summand modulo $p^n$. The full orbit projection commutes with the test. Each nonconstant edge walk has only unit descents, and one lands at zero, so §2.2 gives precisely the factor $p^{n-1}$. For a constant walk the factor is one. This uses no assumption that $F$ interchanges the two Hodge pieces at each step.

A divisor on the full product contributes to the all-$H^1$ part only by a cross component. That component is obtained from a divisor on the specified pair by fixing lifted origins on the other factors and removing the two fiber terms. Each term in the product contributing to the chosen word must use a perfect matching, since cohomological degrees add separately in each factor. The Koszul sign is a unit. For a matching, the sum of the normalized edge heights has increments $s_i=\sum_j b_{j,i}-m$ and minimum $\delta_M$. Hence it equals $v_i+\delta_M$ for the total normalized walk $v$. At any fixed time $i$ the matching coefficients fill
$$
 p^{v_i+\delta_M+(n-1)r_M}W.
$$
Indeed on each edge the orbit parameter runs over all $W$ by §2.2, since the period is $f$. Fix minimal valuation on the other edges and vary one parameter. Project the resulting product to the simultaneous orbit. The coefficient at $i$ is unchanged and determines the whole vector. Taking the sum over matchings proves the formula. $\square$

The difference between $\min_i\sum_e v_{e,i}$ and $\sum_e\min_i v_{e,i}$ measures an integral loss even before deformation. It vanishes exactly when the minima have a common time. Inverting $p$ always erases the difference here.

### 9.2 Shioda–Katsura and eventual equality

For a Fermat character $A$ with $2m+2$ entries, repeatedly choose two entries $x,y$ with $z=x+y\ne0\bmod d$. Record the triple $(x,y,-z)$ and replace the entries by $z$. Record the last triple as well. A choice exists at every step since three nonzero entries cannot all be pairwise opposite for odd $d$. The $2m$ recorded triples form a list $t$. Put
$$
 G_n(A)=\min_t B_n(t),\qquad g(A)=G_1(A).
$$
The total walk of each list is the walk of $A$. Each canceled opposite pair contributes one to the sum of fractional weights at every rotation.

**Integral transfer.** On the orbit of $A$, write $C_A(n)$ for the projection of the image in §1. Then
$$
 p^{G_n(A)}T_A\subseteq C_A(n)\subseteq p^{D_n(A)}T_A .
$$
The upper inclusion is §8. For the lower one we detail why no extra $p$ occurs in passing from a list to the hypersurface. At a step with remaining hypersurface dimension $q\ge2$, use the map of §4.2 with factors $Y,X_{q-1}$ and degree $d$. The independent scalings of the two selected coordinates and the remaining $q$ coordinates act on the two factors leaving their closing coordinates unchanged. They lift to the blow-up and act through the obvious coordinate scalings on the target. The target character restricts on the first factor to the unique completed triple $(x,y,-z)$ and on the second to the remaining entries completed by $z$. Indeed a character of the quotient by simultaneous scalars must have total exponent zero. The center term cannot contribute because simultaneous scaling of the first two coordinates is trivial on the center and acts by the nontrivial exponent $z$ on the target line. The exceptional summand has the same group action as the shifted center by equivariance of its Gysin map.

The product term thus has exactly one line with this restriction, by the Fermat decomposition (the same residue and freeness argument holds in odd dimension). Pullback followed by pushforward multiplies by $d$, so the map between these free rank-one lattices is an isomorphism. Iterating gives an integral isomorphism on simultaneous orbits, preserving $F$ and the indicated Hodge lines. The inverse uses blow-down pullbacks and degree-$d$ pushforwards divided by $d$. Apply §4.2 Step 4 to products of lifted divisor differences and their projected translates. This proves the lower inclusion. All projections used here are orbit sums, integral over $\mathbb Z_p$, and the ambient line is supplied by a hyperplane power.

**Theorem.** Assume in addition $p\ge 2m+6$. Whenever $D_n(A)\ge g(A)$,
$$
 C_A(n)=p^{D_n(A)}T_A.
$$
In particular on the entire hypersurface
$$
 \boxed{C_m(n)=T_m^{\rm wt}(n)\quad\text{for }n\ge 1+\lfloor mf/4\rfloor.}
$$

**Proof.** The diagonal orbit projector preserves all $C_m(n)$ and the weighted lattice. At level one the transfer puts $p^{g(A)}T_A$ in the special image. Intersect with the weighted lattice using Hu's sufficiency in §8.1. This proves the first assertion. For a nonconstant walk $D_n\ge n-1$ by a descent ending at zero. Each edge walk changes sign after half a period, so $v_{e,i}+v_{e,i+f/2}=\max v_e$. Its range is at most $f/2$ by the unit step bound on a cycle. The minimum of the sum of heights is at most its average, at most $mf/4$.

For a constant walk the weights are balanced at all units since $p$ generates the unit group. In prime degree such tuples consist of opposite pairs, by the prime-degree semigroup result recalled before [Theorem 2.6 in *Notes on the Hodge conjecture for Fermat varieties*](https://www.cambridge.org/core/journals/experimental-results/article/notes-on-the-hodge-conjecture-for-fermat-varieties/214625A5A650A760059F9C06D92A196D). Equivalently, pairing the balanced weight equations with each odd character $\chi$ gives $\sum_{a\in A}\chi(a)^{-1}=0$, since $\sum_{u=1}^{d-1}u\chi(u)=-dL(0,\chi)\ne0$ by primitivity, the functional equation and Dirichlet nonvanishing at one. Fourier inversion gives equal multiplicities at $a,-a$. Choose one entry from each pair, with signs successively chosen so that no partial sum vanishes. At each step at most one sign is forbidden. Merge these entries along the chain of partial sums, and use the negative chain on the other half, stopping with the last triple. This gives opposite triples in pairs, all edge walks zero. Thus $G_n=0$ for all $n$. This completes the proof. $\square$

### 9.3 Fourfold census and exact index

For $m=2$, $p\ge11$ and each row below, $C_2(n)=T_2^{\rm wt}(n)$ for **every $n\ge2$**. The table counts sorted tuples before dividing by the orbit action. Each column records $(g,D_2)$.

| $d$ | $p\bmod d$ | $(0,0)$ | $(0,1)$ | $(0,2)$ | $(1,1)$ | $(1,2)$ |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 2 | 4 | 12 | 0 | 0 | 0 |
| 7 | 3 | 10 | 56 | 0 | 0 | 0 |
| 11 | 2 | 35 | 420 | 0 | 0 | 0 |
| 13 | 2 | 56 | 884 | 0 | 12 | 0 |
| 13 | 6 | 56 | 776 | 120 | 0 | 0 |
| 13 | 7 | 56 | 836 | 48 | 0 | 12 |
| 13 | 11 | 56 | 800 | 96 | 0 | 0 |
| 17 | 3 | 120 | 2976 | 96 | 0 | 0 |

**Finite proof.** [The tree verifier](verify_hg_trees.py) takes all nondecreasing six-tuples from $1,\ldots,d-1$ of sum zero modulo $d$. It branches over every pair of positions with nonzero sum and recurses on the shortened sorted tuple. Sorting vertices and forgetting duplicate lists preserves the matching minimum, since all pairings remain available. For each list it pairs the first vertex with each of the other three, verifies the constant difference of heights at every rotation, and minimizes as in §9.1. The code independently computes the total walk from the six leaves and checks it against the triples. Ordered counts multiply by $6!/\prod_j m_j!$ for entry multiplicities $m_j$, with total $((d-1)^6+d-1)/d$ by character orthogonality. The table gives $g\le D_2\le D_n$ for $n\ge2$, proving the claim by §9.2. Where $g=0$ we also have the full special image, even without Hu's sufficiency.

For $d=13$, $p\equiv7$, put $j=n-1$. On a nonconstant orbit the exponent is $\max(j,2j-a)$, where $a$ is the least landing height of a step $-2$ or infinity if absent. This follows from §8.2 since a descent lands at zero and the unit descents contribute at most $j$. Ordered multiplicities are $19920$ constant, $200700$ nonconstant without a double descent, and $2592,5040,1440$ at $a=0,1,2$ respectively, where a double descent means one step of size $-2$. Each orbit accounts for $f$ ordered tuples and rank $f$. Therefore for $n\ge2$ in the indicated prime range,
$$
 \log_p[T_2:C_2(n)]=212364j+5040(j-1)_++1440(j-2)_+ .
$$
At $p=59$ the $W_2$ log-index is $212364$. At $p=7$ the same expression gives a lower bound for the log-index. The sufficiency input has not been applied there. The twelve tuples with $g=1$ are precisely the sorted permutations of $(x,x,x,x,x,-5x)$ for $x\ne0$. The tree calculation bounds the special image on those orbits between $pT_A$ and $T_A$. It does not determine whether additional cycles enlarge it.

### 9.4 Lifted divisor products miss lifted Chern classes

Take $d=13$, $p\equiv7\bmod13$, $p\ge11$. In $Y^4$ choose
$$
 (1,1,11),\quad(1,2,10),\quad(3,3,7),\quad(3,4,6).
$$
This list comes from the second tuple of §2.3 by joining $1,1$, then $1,2$, then $3,3$ using the two original threes. Its total steps and heights are the second row of that section. Pairing the first factor with factors $2,3,4$ gives $(\delta_M,r_M)=(2,2),(0,2),(0,2)$ respectively by §9.1. Thus $P(n)=p^{2(n-1)}T$ and $P(1)=T$.

Write $C_T(n)$ for the projected middle Chern image of this product. It equals $p^{D_n}T$. Indeed the orbit projector kills cohomology in every other degree, since each curve character is nontrivial and occurs only in degree one. Apply this $\mathbb Z_p$-linear projector to the special $K_0\otimes\mathbb Z_p$ classes giving $P(1)$ via products of line-bundle differences. Their other Chern components vanish. The Hodge groups are free and degenerate by Künneth, so §8.1 applies to the simultaneous obstruction, with flatness as there. The middle test alone remains on the projected classes. This proves sufficiency and necessity on this orbit. Its size-two descent lands at height one. Consequently
$$
 \boxed{C_T(n)/P(n)\simeq(\mathbb Z/p)^{12}\quad(n\ge2).}
$$
For example $C_T(2)=pT$ while $P(2)=p^2T$. An actual lifted perfect complex has projected class outside the product lattice, since containment for all such complexes would imply containment for their span. This is an integral generation gap even though the two rational spans agree. It concerns classes of products of **individually lifted** divisors. It gives no nonalgebraic classes.

**NO_FORCED_LINK.** The exact matching minimum applies to divisor products on the curve product. On the hypersurface the tree construction gives a lower inclusion. The opposite inclusion for the full image comes from a separate obstruction theorem. Failure of the tree construction to reach a primitive class alone cannot exclude that class. None of these results identifies a lift of a specified cycle representative. The [v2 seal](verification/v2/) records the previous scope.
