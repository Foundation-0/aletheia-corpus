# LPI-505 Ring N2 · Phase 1 mathematical discovery

**Scope.** This report covers Fourier circuits and Hilbert-space operators. The requested AES cryptanalysis, attack-specific verification and feasibility assessment are excluded. No conclusions about those claims follow from this report. No Lean drafts or Grok calls were made.

The checks use [independent Python](astra_n2_math_check.py) and [recorded results](astra_n2_math_check.json). **VERIFIED_EXACT** denotes an exact identity, deduction or finite certificate. **FATAL_BUG_CONFIRMED** applies only to a specific mathematical inference contradicted below. **NEW_THEOREM_CANDIDATE** marks an argument offered for independent review, with no priority or formal verification claim. **STRUCTURAL_OBSTRUCTION** states the class of constructions ruled out.

## Results to check first

| Question | Conclusion | Where |
|---|---|---|
| Can a fixed prime support the displayed Taylor recurrence? | No. A pass with maximum retained weight $u$ needs every prime through $u$ inverted. Its **matrix** has integral coefficients in the involutions. | §§1–2 |
| Must Walsh scalar width grow like $\sqrt{\log N}$? | Candidate transfer gives $O_\delta(N\sqrt{\log N})$ gates over every prime field with $p>\max(5,(\log_2 N)^\delta)$, for each fixed $\delta>0$. This permits $O(\log\log N)$ bits. | §3 |
| Can a fixed byte modulus give unbounded cyclic NTTs? | No. Over $\mathbb Z/p^e$ the invertible length must divide $p-1$. | §4 |
| Can the ordinary Kreiss logarithm be removed? | A constrained second variation gives strong sampling at $q=2D^2$ and a log-free bound for $\min(m,n+1)$. | §§5–7 |
| Does Strong Kreiss give a strict gap? | Yes by the candidate variance argument, even comparing a dimension limsup with the ordinary limit. A different calculation gives the sharp logarithmic order in time. | §§8–10 |
| What happens to the ordinary extremal shift? | Its normalized order-$k$ resolvent norm, maximized over radii, is $\Theta_b(k^{b/4})$ in infinite dimension. | §11 |

## 1. VERIFIED_EXACT · What actually needs division

Use $N=2^n$, $H_n[x,y]=(-1)^{x\cdot y}$. A cyclic Fourier transform of length $N$ is a different matrix. The [race result](https://bigospeedrun.com/exact-dft) concerns a uniform exact complex program. [Alman's paper, Theorems 1.1 and 1.2](https://hexagonmath.org/pdf/2612.12732v1) gives the nonuniform binary linear circuits used here. References to numbered lemmas, appendices and circuit sections in §§1–4 refer to that paper, also [cached locally](raw_t0/n2/exact_dft/Alman-Optimal-Size-Fourier-Circuits.pdf). The transfer below uses the paper's combinatorial lemmas and cost analysis. It does not certify the submitted program over a new field.

For $a$ commuting involutions define $A_i=E_i^+\otimes R_i$, $B_i=E_i^-\otimes R_i$, $U=\sum A_i$, $D_-=\sum B_i$, $V=\prod R_i$. Each family consists of commuting square-zero maps. Define
$$
 U^{[k]}=\sum_{|J|=k}\prod_{j\in J} A_j,\qquad
 {\cal E}_\pm(U)=\sum_k(\pm1)^k U^{[k]}=\prod_i(I\pm A_i)
$$
and likewise for deletion. Each ordering gives the same monomial, so $U^k=k!U^{[k]}$ integrally. Only the reverse computation requires inversion.

Let $Z$ denote parity on subset bits, $F$ complement, $P$ the projection to $|w-a/2|\le\sqrt a$. Multiplying the one-bit blocks gives
$$
 \begin{pmatrix}I&0\\R&I\end{pmatrix}
 \begin{pmatrix}I&0\\0&-I\end{pmatrix}
 \begin{pmatrix}I&R\\0&I\end{pmatrix}
 =\begin{pmatrix}0&R\\R&0\end{pmatrix}
  \begin{pmatrix}I&0\\R&I\end{pmatrix}.
$$
Tensoring with commuting coefficients gives ${\cal E}_+(U)Z{\cal E}_+(D_-)=FV{\cal E}_+(U)$. A rising path between retained endpoints stays in the interval. Hence $P{\cal E}_+(U)P{\cal E}_-(U)P=P$, and $FP=PF$ gives
$$
 \boxed{FP{\cal E}_+(U)Z{\cal E}_+(D_-)P{\cal E}_-(U)P=VP.}
$$
All three pass matrices have **empty denominator-prime support over the integral algebra of the $R_i$**. Entries of the supplied $R_i$ may of course have their own denominators. The unweighted Walsh factorization $H_n=Z_\subseteq\,\mathrm{diag}((-2)^{|S|})Z_\subseteq^T$ is also integral, by summing over subsets of $x\cap y$.

### Scalar inventory for a specified implementation

For a rational matrix or list of gates write $\mathcal B$ for primes in the denominators of its reduced entries. The following inventory distinguishes literal coefficients from possible cancellations.

| Location | Exact support or rule |
|---|---|
| §4.2 and Appendix A short-product construction | Signs, integer shears and partial permutations add no primes. Probabilities and square roots in cost estimates are absent from the circuit. |
| §4.3 cut continuation | $Z_\subseteq$ and its inverse are unimodular. Its conjugated threshold projections are integral. The sparse linear solver used to realize them has a separate cost below. |
| §5.1 Taylor/Horner calls | $u=\min(a,\lfloor a/2+\sqrt a\rfloor)$. The coefficients $1/k!$, $0\le k\le u$, have common denominator $u!$. For prime $p$, the exact exponent is $\sum_{h\ge1}\lfloor u/p^h\rfloor$. Both $P{\cal E}_+(U)$ and ${\cal E}_+(D_-)P$ can use degree $u$. Only the rise restricted at **both** ends can use just the band width. |
| §5.1 defect, Eq. (5.3) | If the strict triangular length is $H$, the defect also changes weight by one. Truncate at $v=\min(a,H-1)$. Literal Taylor scalars through $v$ have common denominator $v!$. If a smaller nilpotency index is used, substitute the actual last degree. |
| §5.2, Appendix E | Nonempty $f$-pair chirp entries are $\pm2^{-f}$. Walsh inverses, majority interpolation and anticommutators contribute only 2. Factor $I-P_3$ integrally using two columns and their negative sum for the third, then tensor. No odd denominator is needed for this factorization. |
| §6.4, Eq. (6.3) | The displayed product gives $A=\left(\begin{smallmatrix}8&0\\10&-6\end{smallmatrix}\right)$. One explicit normalization is $\mathrm{diag}(1/8,1/10) A\,\mathrm{diag}(1,-5/3)=\left(\begin{smallmatrix}1&0\\1&1\end{smallmatrix}\right)$. Its support is exactly $\{2,3,5\}$. The double commutator also uses $1/2$. |
| Appendix B.1–B.3 | The companion modification is integral. For an integral square system $R$ of order $k$, the dense step $R^{-k}$ has support **exactly** $\{p:p\mid\det R\}$. The adjugate proves containment, and $\det(R^{-k})=(\det R)^{-k}$ proves necessity. For rational systems, clear row denominators on both sides first and keep track of any separate input coefficients. |
| Appendix C.2 | On the grid $0,\ldots,J$, inverse Vandermonde support is exactly all primes $\le J$. The Lagrange denominators divide $J!$, and the zero-node polynomial has leading coefficient $(-1)^J/J!$. Other grids change the list. |

Appendix B.3 weights are powers $2^{2^i}$. Distinct powers in a determinant prevent rational cancellation to zero. They do not exclude odd prime factors. For instance $2^1 2^8-2^2 2^4=448=2^6\cdot7$. This illustrative minor need not occur in a particular chosen graph. An integer gate list has no denominators even if its inverse does. The paper leaves the graph, independent rows and columns, interpolation grids, rank factorizations and recursion thresholds free. **There is no single global list of denominator primes specified by Theorem 1.2.** For a fixed realization the table gives the rule for its explicit divisions. Over the unbounded family, even the literal factorial lists alone cover every prime.

## 2. STRUCTURAL_OBSTRUCTION · Fixed characteristic

In characteristic $p$, $D_-^p=0$, yet $D_-^{[p]}P\ne0$ when $u\ge p$. Start from a retained top set and remove any prescribed $p$ elements. The block is a product of involutions and is invertible. Every polynomial in $D_-$ has zero block there. Even arbitrary weight projections interspersed with this same ladder cannot help, since an input of one weight follows a deterministic sequence of weights. Reducing modulo $p$ also rules out such a formula over $\mathbb Z/p^e$. This proves failure of the **one summed ladder** implementation. Using all separate edges computes the integral product, but the original square-root cost argument no longer applies.

For a fixed $p$, the first obstruction occurs at
$$
 a_p=\left\lceil(\sqrt{1+2p}-1)^2\right\rceil .
$$
In particular $u(459)=250,\ u(460)=251$. All 54 byte primes are then obstructed. The integer $\operatorname{lcm}(1,\ldots,256)$ has base-two logarithm $362.82780504886506$ and bit length 363. If every modulus itself must fit in $1,\dots,255$, the largest attainable LCM is half as large because the last factor of 2 is lost. An 8-bit residue can still represent every class modulo 256. Its prime-power components inherit their residue-field obstruction. The 2-primary component also makes the Walsh transform singular for $n>0$.

### NEW_THEOREM_CANDIDATE · Rigidity of an exact full three-pass formula

A change of edge weights alone cannot generally cure this problem. Suppose $L,B,C$ are invertible inclusion-lower, inclusion-upper, inclusion-lower block matrices respectively, with invertible diagonal blocks. Suppose $LBC$ is a weighted complement with invertible blocks. Then $(LB)_{S,T}=0$ whenever $S\cap T\ne\varnothing$, by multiplying the weighted complement by $C^{-1}$. For $\varnothing\ne W\subseteq S$,
$$
 0=\sum_{J\subseteq W}L_{S,J} B_{J,W}.
$$
Set $G_\varnothing=I$ and $G_W=-(\sum_{J\subsetneq W}G_J B_{J,W})B_{W,W}^{-1}$. Induction gives $L_{S,W}=L_{S,\varnothing}G_W$ throughout the incidence pattern. Diagonal invertibility makes both factors invertible. If $L$ is unitriangular then $L_{S,W}=G_S^{-1}G_W$.

Consequently if $L=f(A)$ with a scalar polynomial, $f(0)=1$, and a single one-step rise $A$, its first off-diagonal forces $f'(0)\ne0$ and $f'(0)A$ is block-diagonally similar to the ordinary unweighted rise. Thus $A^p=0$ in characteristic $p$, contradicting the nonzero distance-$p$ block of $L$ for $a\ge p$. This also covers matrix-valued edge labels. The rigidity proof requires the full identity. It does not classify all projected identities, multiple ladders, or unrelated circuits.

Appendix B.3 has a second limitation if implemented directly in a small scalar field. A systematic relation $(x,Ax)$ determined by any half of the $2h$ coordinates requires every square minor of $A$ nonzero. For $h\ge2$ the ratios of corresponding entries of two rows are $h$ distinct nonzero scalars. Thus $h\le|\mathbb F|-1$. This condition concerns that interpolation device and allows extensions or redesigned copy spaces.

### NEW_THEOREM_CANDIDATE · Removing the interpolation obstruction alone

One can realize the matching construction of Appendix B over any fixed odd characteristic on an elementary number of copies, without paying for general field-extension arithmetic on each edge. For a graph with $E$ edges use $X^{2^i}$ on edge $0\le i<E$. Each surviving determinant is a nonzero polynomial of degree below $D_0=2^E$, since the matching monomials have distinct exponents and coefficients $\pm1$. Work over
$$
 A=\mathbb F_p[X]/(X^M+1),\qquad M\text{ a power of 2 with }M>D_0p^2.
$$
Every root has order $2M$. If its degree over $\mathbb F_p$ is $f$, then $2M\mid p^f-1$. For odd $f$ the 2-part equals that of $p-1$. For even $f$ its 2-adic valuation is $v_2(p^2-1)+v_2(f)-1$, by factoring successive differences of squares and using $p^2\equiv1\bmod8$. In either case $2M\le(p^2-1)f$. Thus $f>D_0$, and every surviving determinant is a unit in $A$.

Expand each scalar in the monomial basis. Multiplication by an edge weight is a signed permutation of $M$ copies, since $X^M=-1$. The number of nonzeros in the expanded linear system grows by a factor $M$, exactly the increase in copy count. Any required half of the scalar slots determines the rest as whole $M$-vectors. The chronological argument of Appendix B.3 therefore gives the desired identity on the $M$ copies on the diagonal. Apply B.2 to the expanded system over the base field. Its companion matrix has characteristic polynomial $(x-1)^k$ in every characteristic and triangularizes there. This preserves the per-entry triangular cost for fixed $p$. The checker illustrates the signed shift with $p=3,M=256$ and minor $X^9-X^6$. This addresses sorting only. The ladder obstruction survives.

## 3. NEW_THEOREM_CANDIDATE · Small growing primes suffice for Walsh circuits

**Claim.** Fix $\delta>0$. Uniformly over primes $p>\max(5,n^\delta)$, the unnormalized $2^n$-point Walsh transform has nonuniform binary linear circuits of size $O_\delta(2^n\sqrt n)$ over $\mathbb F_p$. The same argument works over $\mathbb Z/p^e$ for each $e\ge1$ with that residue prime, with cost measured in ring gates. For $e=1$, a prime between $n^\delta$ and $2\lceil n^\delta\rceil$ for large $n$ suffices by Bertrand's postulate.

Here is a transfer proof. The key is to move **all** uncontrolled rational eliminations to very small widths. A bound for rational gate counts alone would not justify this step.

**Bottom computation.** Use an elementary bound to mean a tower of twos of fixed height over a polynomial. In Proposition 3.1 at width $m$, leave every exact Walsh call in Lemma 4.1 as a named matrix. Realize the remaining proof with rational constants, and include rational bases and their inverses used to witness triangularity. The absolute numerators and denominators needed outside the named calls admit a common elementary bound $E(m)$, enlarged to include the batch size. Here are details of the height check.

* The cuts and Appendix A use integer entries made by adding at most exponentially many signed paths of polynomial description length. The shear sizes, sparsities and call counts are elementary in $m$, uniformly over the choice of $h\le m$.
* In Appendix B the number of edges of the defining sparse graph is linear in its input parameter. The numbers $2^{2^i}$ are elementary in that parameter. All eliminations can use minors. For order $s$ and integer height $B$, every minor is bounded by $s! \max(1,B)^s$. Clearing denominators by a product, taking inverse powers through $s$, or finding bases adapted to the kernels of powers of $U-I$ stays elementary. The same estimates apply to inverses of basis matrices.
* In §6 and Appendices C–E the address and grid permutations use no field divisions. Use the integer grid in C.2 and the integral rank factorization in §1 above. Other explicit transformations are signs, monomial maps, integral companion shifts, chirps, dyadic scales and sums. In Appendix D the triangularizing matrices are for the companion modifications, handled as in B.1. The recursive sparse calculation in §6.5 passes **order** only to the copy count in the reduction to the cube. The next cube dimension is the square of its new sparsity, bounded in terms of the previous sparsity alone. Thus orders, numbers of copies and local matrices at every node have elementary bounds of a common fixed height, as in §6.5. The recursion depth is $O(\log(2\log(2t)))$ for sparsity $t$, with bounded branching. Its only arbitrary input weights enter the diagonal in (C.1). There is no nested sequence of eliminations on the growing assembled batches.
* More explicitly, after fixing these local matrices one can keep a product basis on independent copy registers, permuting the factors as required by §3.1. Multiplication of an elementary number of bounded-height matrices of elementary order retains elementary height. Clear all entry denominators in each matrix at once and bound each product entry by the number of summands times a product of bounds. Thus growing depth here does not add a tower level per node. This argument also bounds witnesses for the inverse changes of basis. No bound on heights **inside** an exact recursive Walsh call is needed.

Consequently for $p>E(m)$ the bottom triangular computation and its witnesses reduce intact, also modulo $p^e$. All matrix identities survive, since the maps and inverse changes are defined over the localization at $p$. We may implement the named calls by any exact circuits over that ring. This avoids assuming that the rationally chosen matching determinants remain nonzero at arbitrary small primes.

**Record argument.** Write $W(j)$ for the supremum over the indicated rings with $p>\max(5,j^\delta)$ of the least gate count for $H_j$ divided by $2^j$. Set $G(n)=\max_{1\le j\le n}W(j)/\sqrt j$. The butterfly circuit gives $W(j)\le j$. A prime admissible at $n$ remains admissible at every smaller width. Suppose $G(n)\to\infty$.

At the bottom, use $h=\lfloor\sqrt{m/G(m)}\rfloor$ in Proposition 3.1. Then $k=\lceil m/h^2\rceil=\Theta(G(m))$ and $\lambda=h\log_2(2k)=o(\sqrt m)$. The sparse bound charges $O(\lambda G(\lceil C\lambda^2\rceil))$ and the cut continuation costs $O(m/h)$, both $o(\sqrt m\,G(m))$. The oracle widths are at most $m$ for large $m$. This estimate is needed only for the top ring and a bottom width with $p>E(m)$.

**Choice of widths.** Follow §5.4, Eq. (5.9), with two changes in the constants. At width $w$ first use $g=\lceil w^\epsilon\rceil$ for a fixed sufficiently small $0<\epsilon<\delta$, giving new width $\Theta(w^{1-\epsilon})$. Then use $g=\lceil w/(\log w)^A\rceil$ for a fixed sufficiently large $A$, giving width $\Theta((\log w)^A)$. Choose the number $L$ of these latter steps greater by at least three than the height of $E$. The final $m$ is at most a fixed power of $\log^{\circ L} n$, so $E(m)\le\log n$ eventually. The lower steps use at most $w^P$ extra bits for some constant $P$ at their entry width, by the polynomial size-in-bits bound in (5.9). Choose the number $J$ of initial steps so that
$$
 (1-\epsilon)^J < \min(\delta,1/P).
$$
Now all row counts $g<n^\delta$ eventually. All lower steps together use $o(n)$ extra bits, and each of the finitely many initial steps also uses $o(n)$. The bottom width tends to infinity.

**Remaining divisions.** Every ladder and every weight-changing correction has degree at most the active row count $a\le g<p$. This uses the weight truncation even when $H>a$. Thus Taylor coefficients required in (5.1)–(5.3) are units. Chirps, Appendix E, the anticommutator and Walsh inverses need only 2 inverted. For the exact sparse calls of the lower steps the sparsity is polynomial in $n$. The cube dimension is its square, so $d=O(\log n)$ in C.2 and $J_{\rm grid}=O(d^6)<p$. The consecutive grid works. At the initial steps use direct addition as in (5.9). Every sign, triangular-error and commutation identity used above the bottom is then valid in the ring. In particular the Walsh frequency basis is invertible because 2 is a unit. No field diagonalization theorem for arbitrary matrices over a ring is necessary.

**Closing the estimate.** At each step $v=\Theta(w/g)$. Lemma 5.2 costs $O(\sqrt g(1+A_v+S))$ per entry with $S=o(\sqrt v)$ and $A_v=o(\sqrt v\,G(v))$. This is $o(\sqrt w\,G(w))$. There are constantly many steps. The outer correction costs at most $(\log n)^{O(1)}\sqrt v\,G(n)=o(\sqrt n\,G(n))$ because $H\le \log n$ and the outer $g$ is polynomial in the width. Apply the construction to each of two nearly equal halves of the bits, using the other half for the $2^{o(n)}$ copies. Padding costs a bounded factor. This gives $W(n)/\sqrt n=o(G(n))$, impossible at the unbounded sequence of strict records. This proves the claim subject to the cited combinatorial circuit lemmas.

This is a circuit-existence argument. It gives neither a small practical crossover nor a uniform bounded-bit RAM implementation. In particular an address into $N$ entries needs $\Theta(\log N)$ bits. Taking $\delta$ arbitrarily small **after** fixing it does not cover a fixed prime. For comparison, [Ye's integer result](https://arxiv.org/abs/2612.27217) gives $O_\epsilon(N(\log N)^{1/2+\epsilon})$ with integer coefficients, reducible at a fixed prime. The exact $O(N\sqrt{\log N})$ bound at fixed odd characteristic remains unresolved by these arguments.

## 4. VERIFIED_EXACT · The cyclic NTT and the determinant test

Over $\mathbb F_p$ the length-$N$ character matrix $(\omega^{ij})$, with $\omega^N=1$, is invertible exactly when $\omega$ has order $N$. A smaller order repeats columns. For order $N$, geometric sums give the inverse $N^{-1}(\omega^{-ij})$. The multiplicative group is cyclic, hence existence is equivalent to $N\mid p-1$. Over $\mathbb Z/p^e$, reduction modulo $p$ is necessary for invertibility. Conversely a primitive root modulo $p$ lifts one digit at a time since $NX^{N-1}$ is a unit at the root, and its distinct powers still differ by units. **The same condition holds.** For example 4 has order 3 modulo 9 but $1+4+4^2=3\bmod9$. A field of size $p^e$ instead requires $N\mid p^e-1$. A product of residue rings requires the condition at every factor.

Thus cyclic NTTs over a prime field force $\log_2 p\ge\log_2(N+1)$ before any circuit analysis. A fixed byte prime permits at most length 250. Even a variable extension uses at least $\log_2(N+1)$ bits per field element. Walsh characters have order at most two and evade that restriction. None of this contradicts Morgenstern's complex theorem.

### NEW_THEOREM_CANDIDATE · Sufficient auxiliary roots for the cyclic transfer

The Walsh result by itself does not supply the roots used by §7. One sufficient prime-field hypothesis for the nonuniform §7 construction is
$$
 \operatorname{lcm}\big(2N,1,2,\ldots,4\lceil\log_2 N\rceil\big)\mid p-1
$$
for large $N$. Indeed, §7.2 uses a $2N$-th root in the initial chirp. Each auxiliary central binomial length has maximal prime powers at most $2\log_2 N$. Its root is available by combining the coprime parts. Later doubled factor orders and the last power-of-two reduction also fit the displayed list. Choose compatible roots from a generator. Inverses of all transform lengths used there exist. In §7.3–7.4 and Appendices F–G the remaining operations use the same integer controls, dyadic interpolation, inverse group orders, and the same small-width triangular and exact sparse devices. As in §3 one can increase the constant number of bottom reductions and the iterated-log cutoff in Proposition 7.2 to put all elementary-height eliminations below $p$. The Taylor degrees are smaller than $p$. Under these sufficient hypotheses the paper's size estimates transport as well. No necessity of the auxiliary-root condition or uniform construction from a primitive $N$-th root alone is claimed.

### FATAL_BUG_CONFIRMED · The bit-cost inference in the discovery map

For a binary gate with coefficients $a_i,b_i$, the maximum absolute determinant of $N$ available forms grows by at most $\max(1,|a_i|+|b_i|)$ by row multilinearity. If free readout scalings $d_j$ are allowed, include them. For the unnormalized Walsh or complex Fourier matrix this proves
$$
 \frac N2\log_2 N\le
 \sum_i\log_2\max(1,|a_i|+|b_i|)+\sum_j\log_2\max(1,|d_j|).
$$
If **all** coefficients are bounded by $M\ge1$, then $(G+N)\log_2(2M)\ge (N/2)\log_2N$. Without output rescaling one can use $G$ in place of $G+N$. The maximum must grow exponentially in $\sqrt{\log N}$ at the stated gate count. Multiplying the **maximum** coefficient width by the gate count is an invalid lower-bound argument. The sum above can bound a model charging explicitly for every coefficient occurrence. It does not by itself lower-bound bit operations with shared constants, shifts or compressed representations, or establish floating-point instability. Absolute determinant growth does not pass through modular reduction.

## 5. Hilbert-space setup and the two exponents

On a complex Hilbert space write $R_T(z)=(zI-T)^{-1}$. A missing exterior inverse makes the constants infinite. Define
$$
 K_1(T)=\sup_{|z|>1} (|z|-1)\|R_T(z)\|,\qquad
 K_s(T)=\sup_{k\ge1,\,|z|>1} (|z|-1)^k\|R_T(z)^k\|.
$$
For either condition $K_\star(T)\le K$, let $M_\star(N,K)$ be the supremum of all powers in dimension $N$, and $P_\star(n,K)$ the supremum at power $n$ over all Hilbert spaces. Throughout §§5–11 fix $1<K<\infty$ and put
$$
 d=\sqrt{1-K^{-2}},\quad D=K+\sqrt{K^2-1},\quad
 b=1-D^{-2}=\frac{2d}{1+d},\qquad q_*=2D^2 .
$$
The [local manuscript](raw_t0/n2/fmm_kreiss/results/PROOF.md) proves matching ordinary exponents, with a logarithmic loss on the upper side. Its balanced perturbation, circle lemma, reflected resolvent and critical-arc proof are the starting points below. Its §6 lower bound will also be checked. The [Lorist–Meyries–Veraar construction, Theorem 1.6](https://arxiv.org/pdf/2608.06272#page=6) concerns dimension, whereas [Cohen–Cuny–Eisner–Lin, Theorem 4.5](https://arxiv.org/pdf/1912.10507#page=14) proves a polylogarithmic bound in time. Large powers can occur at times vastly exceeding the dimension. Identifying their two exponents would change the question.

For $K=1$, the ordinary exterior inequality at large radius implies numerical radius at most one by expanding its square. Then $\Re(I-zT)^{-1}\ge0$ for $|z|<1$ by congruence. Its normalized circle average is $I$. Cauchy–Schwarz on Fourier coefficients gives $\|T^n\|\le2$ for $n\ge1$ after letting the radius increase to one. Both strong exponents are therefore zero. The endpoint estimates below use $b>0$.

### VERIFIED_EXACT · Three local tools

Let $u_j$ be angularly $s$-separated in an arc of length $\ell<1/4$, $0<s\le1$. Take arbitrary $\|y_j\|\le1$, set $v_j=sR_T((1+s)u_j)y_j$, and $Vc=\sum c_jv_j$. Thus $\|v_j\|\le K$. For $0<\gamma<1$, put $p=2/(1+\gamma)$, $q=2/(1-\gamma)$. A uniform local bound $\|Vc\|\le C\|c\|_p$ for $T^*$ and conjugate points gives
$$
 \left(\sum_j\|sR_T((1+s)u_j)x\|^q\right)^{1/q}\le C_K\|x\| \tag{S}
$$
by duality and a fixed finite arc cover. Both conditions pass to adjoints and rotations.

**Circle balance.** For any probability $\mu$ on the points with $\max\mu_j\le1/4$, minimize
$\sum\mu_j\log|u_j-c|^2-\log(1-|c|^2)$ in the disk. It diverges at the boundary since every atom has mass below $1/2$. Differentiation gives $\sum\mu_j(u_j-c)/(1-\bar c u_j)=0$. The short arc excludes $c=0$. Write $c=\zeta/(1+t)$, $|\zeta|=1$, $w_j=\bar\zeta u_j$, and
$$
 q_t(w)=\frac{(1+t)w-1}{1+t-w},\qquad
 \lambda_j=\overline{q_t(w_j)}.
$$
Then $|\lambda_j|=1,\ \sum\mu_j\lambda_j=0$, and $s/(4\pi)\le t\le3\ell$. For the upper bound use diameter at least one and Lipschitz constant $1+2/t$. For the lower bound at most one point lies within $s/2$ of $\zeta$, and elsewhere $|1+q_t(w)|\le 2\pi t/s$. Average and use $1\le\sum\mu_j|1+\lambda_j|$.

**Reflection.** Set $U=\bar\zeta T,\ F=I-U,\ P=t(tI+F)^{-1},\ Q=2P-I$. The ordinary condition gives
$\|Fx\|^2+2r\Re\langle Fx,x\rangle+d^2r^2\|x\|^2\ge0$ for every $r>0$. Optimizing yields $\Re\langle Fx,x\rangle\ge-d\|Fx\|\|x\|$. Comparing $tI-F$ with $tI+F$ gives
$$
 \|Q\|\le D,\qquad q_t(U)=Q+t(P-I),\qquad \|P\|\le K. \tag{R}
$$

**Approximate eigenvectors.** The resolvent identity gives
$$
 (U-w_j I)v_j=s(w_jv_j-\bar\zeta y_j),\qquad
 (q_t(U)-q_t(w_j)I)v_j
 =\frac{(2+t)P}{1+t-w_j}(U-w_j I)v_j .
$$
For any $|f_j|\le1$, Hölder therefore gives
$$
 \|q_t(U)V(cf)-V(cf\bar\lambda)\|
 \le C_K\|c\|_p(s/t)^{1/p}. \tag{E}
$$
Indeed $|1+t-w|\gtrsim t+|\arg w|$. Each angular interval of width $t$ has $O(1+t/s)=O(t/s)$ points by the lower bound on $t$. Summing the $q$-th powers over successive intervals gives $O((s/t)^{q-1})$. Retaining this small factor will matter.

## 6. NEW_THEOREM_CANDIDATE · Strong ordinary sampling at the critical exponent

**Claim.** (S) holds at $\gamma=b$, i.e. $q=q_*$, with a constant depending only on $K$. Here “strong” describes the sequence norm in (S). Only $K_1(T)\le K$ is assumed.

The unmodified perturbation loses all slack since $D\sqrt{1-b}=1$. Two penalties give separate curvature terms on the angular scale $t/\ell$ and the point scale $s/t$.

**Step 1. Change the extremization.** Write $\theta_j=\theta_0+\ell x_j$, $0\le x_j\le1$, $\rho_j=|c_j|^p$, $A_{ij}=1-|x_i-x_j|$, and $\epsilon=1/64$. Maximize $\|Vc\|=M$ under
$$
 \Phi(c)=\sum\rho_j-\epsilon\sum|c_j|^2-\epsilon\,\rho^TA\rho=1,\qquad \sum\rho_j\le2.
$$
On the outer boundary $\Phi\ge2-8\epsilon>1$. Every vector of $p$-norm one can be scaled up to the constraint, so this maximum bounds the desired norm. We may suppose $M>0$ and differentiate on the support. Put
$$
 m_j=\rho_j(1-2\epsilon(A\rho)_j)-\frac{2\epsilon}{p}|c_j|^2,\qquad
 H=\sum m_j,\qquad \mu_j=m_j/H .
$$
Here $7\rho_j/8\le m_j\le\rho_j$, $7/8\le H\le2$, since $1\le\sum\rho_j\le2$. The radial derivative of $\Phi$ is $pH$. First variation along $c_j\mapsto c_j(1+u h_j)$, $u$ real, gives
$$
 \Re\langle V(ch),Vc\rangle=M^2\Re\sum\mu_jh_j.
$$
If $\mu_j>1/4$ for some $j$, then $M\le4K|c_j|\le8K$. Otherwise apply circle balance to these $\mu_j$.

**Step 2. Exact averaged second variation.** Let $v=\lambda,i\lambda$ in turn, $h=v+b\bar v$. Both perturbations are tangent. If $\Phi(c(1+uh))=1+C_2u^2+O(u^3)$, rescale by $1-C_2u^2/(pH)+O(u^3)$ using the radial derivative. Maximality implies
$\|V(ch)\|^2\le 2M^2 C_2/(pH)$.
For general exponent $r$, the coefficient of $u^2$ in $|1+uh|^r$ is
$(r/2)((r-1)(\Re h)^2+(\Im h)^2)$.
Averaging the two choices replaces the parenthesis by
$$
 g_r=\tfrac12((r-1)(1+b)^2+(1-b)^2),\qquad
 g_p=1-b,\quad g_2-g_p=b(1+b).
$$
The product of the two first derivatives in $\rho^TA\rho$ contributes $p^2(1+b)^2 B/2$ to its averaged quadratic coefficient, where
$$
 B=\sum_{ij}A_{ij}\rho_i\rho_j\Re(\lambda_i\bar\lambda_j).
$$
The mixed terms on the norm side cancel. Collecting all terms gives
$$
 \frac{\|V(c\lambda)\|^2+b^2\|V(c\bar\lambda)\|^2}{M^2}
 \le 1-b-\frac{2\epsilon b(1+b)}{pH}\sum|c_j|^2
             -\frac{\epsilon p(1+b)^2}{H}B . \tag{V}
$$
Zero coordinates remain zero throughout. The calculation never differentiates a fractional power transversely at zero.

**Step 3. Lower-bound both penalties.** Set $L(x)=\sum_{x_j\le x}\rho_j\lambda_j$ and $R(x)=\sum_{x_j>x}\rho_j\lambda_j$. The Gram representation
$$
 B=\int_0^1(|L(x)|^2+|R(x)|^2)\,dx
$$
follows by integrating pairs of indicators. Let $f(x)=q_t(\bar\zeta e^{i(\theta_0+\ell x)})$. Then
$$
 1\le\sum\rho_j=f(0)(L+R)+\int_0^1 f'(x)R(x)\,dx
 \le(\sqrt2+\|f'\|_2)\sqrt B ,
$$
where the last inequality takes absolute values. The angular derivative has modulus $t(2+t)/|1+t-e^{i\theta}|^2$. Its squared integral over the full circle is $2\pi((1+t)^2+1)/((1+t)^2-1)$, by the geometric series for the Poisson kernel. Thus $\|f'\|_2^2\le 4\pi\ell/t$ for $t\le1$. Since $t\le3\ell$, we obtain $B\gtrsim t/\ell$. This argument uses the **unmodified** $\rho$ in the energy, avoiding any need to center $\rho\lambda$.

Also $1\le\sum\mu_j|1+\lambda_j|$. Outside angular distance $4\pi t$ from $\zeta$, the chord estimate gives $|1+\lambda_j|\le1/4$. Thus at least $3/8$ of the mass lies within this distance, on $O(t/s)$ points. The same set has $\rho$-mass bounded below. By convexity,
$$
 \sum|c_j|^2=\sum\rho_j^{2/p}\gtrsim_K (s/t)^{2/p-1}=(s/t)^b .
$$

**Step 4. Close the endpoint.** Drop the second norm on the left of (V) and use (R) and (E) with $f=\lambda$. For some $c_K>0$,
$$
 M\le (D+(1+K)t)
 \sqrt{D^{-2}-c_K(t/\ell+(s/t)^b)}\,M+C_K(s/t)^{1/p}.
$$
Take $c_K$ small enough to respect nonnegativity from (V). Concavity of the square root bounds the multiplier by $1+(1+K)t/D-(c_KD^2/2)(t/\ell+(s/t)^b)$. Fix $\ell>0$ small depending on $K$ so the $t/\ell$ term absorbs the positive term. It follows that $M\lesssim_K(s/t)^{1/p-b}\lesssim_K1$, since $1/p-b=(1-b)/2>0$ and $s/t\le4\pi$. Duality proves (S) at the endpoint.

## 7. NEW_THEOREM_CANDIDATE · Log-free powers, including finite dimension

Here is the transfer from (S) at **any** fixed $0<\gamma<1$, detailing why the endpoint suffices. For unit $x,y$ let $f(z)=\langle R_T(z)x,y\rangle$, with the inner product linear in its first argument. Apply (S) to $T,T^*$, use $R'_T=-R_T^2$, and apply Hölder on $J$ separated points. This gives
$$
 \sum_j s^2|f'((1+s)u_j)|\lesssim_K J^\gamma,\qquad
 \sum_j s|f((1+s)u_j)|\lesssim_K J^\gamma . \tag{A}
$$
For the second estimate integrate the first radially out to 2. At scale $r\ge s$ a greedy coloring gives at most $4r/s$ classes separated by $r$. Concavity incurs $(4r/s)^{1-\gamma}$, and $\int_s^1 sr^{-2}(4r/s)^{1-\gamma}\,dr\le4/\gamma$. The outer boundary costs at most $sJK\le2\pi K$.

Set $s=(n+1)^{-1}$, $g(\theta)=f((1+s)e^{i\theta})$. The Laurent coefficient and integration by parts give
$$
 |\langle T^n x,y\rangle|\le \frac{es}{2\pi}\int_0^{2\pi}|g'(\theta)|\,d\theta .
$$
Divide the circle into $\lfloor2\pi/s\rfloor$ equal arcs. For any selection of $J$ arcs, three-color adjacent arcs around the circle. Apply (A) at maxima on their closures in each color. This bounds the sum of $\int_I |g'|+2\max_{\bar I}|g|$ by $C_KJ^\gamma/s$. Taking every arc gives the power-index estimate.

If the minimal polynomial has degree $m<\infty$, $f$ is rational of degree at most $m$ by the polynomial difference quotient. Each real projection $\Re(e^{-i\alpha}g)$ is rational of degree at most $2m$ in $e^{i\theta}$. Unless constant, it has at most $4m$ critical points. Select just their arcs. For successive critical points within an arc charge the integral of $|g'|$ along the connecting segment. For segments crossing an arc boundary charge the two endpoint moduli, at most twice per selected arc. This bounds the real variation. Integrating these variations in $\alpha$ and dividing by four gives $\int|g'|$, since $\int_0^{2\pi}|\cos\alpha|\,d\alpha=4$. Consequently with $m=\infty$ allowed,
$$
 \boxed{\|T^n\|\le C_K\min(m,n+1)^b\quad(K_1(T)\le K).} \tag{O}
$$

**Matching lower side.** For the shift $S e_j=\sqrt{1+b/j}\,e_{j+1}$ write $w_j=\sqrt{1+b/j}$, $R=1+s$, $r+r^{-1}=2+d^2s^2/R$, $0<r<1$. The positive sequence $h_j=jr^{j-1}/\prod_{i<j}w_i$ gives, for $A=(RI-S)^*(RI-S)-s^2I/K^2$,
$$
 \frac{(Ah)_j}{h_j}\ge
 \frac{bs}{2j}\big(\sqrt{4(1+s)+d^2s^2}-2-d^2s\big)\ge0 .
$$
Indeed the two weighted neighboring ratios are $r(1+1/j)$ and $r^{-1}(1-(1-b)/j)$, with the absent term at 1 smaller. The last squared difference is $(1-d^2)(4s+d^2s^2)$. Expanding the sum of $Rw_j h_jh_{j+1}|x_j/h_j-x_{j+1}/h_{j+1}|^2$ plus $\sum (Ah)_j|x_j|^2/h_j$ proves positivity. The power products grow polynomially, so the exterior series converges. Phase modulation and positive-entry domination give the ordinary bound on all finite one-ended truncations as well.

Reflect the first $\lfloor N/4\rfloor$ weights at the other end of a length-$N$ shift, putting ones in the middle. Call it $W$. For the two one-ended versions $W_i$, set $E_1=\mathrm{diag}(\cos\phi_j)$, $E_2=\mathrm{diag}(\sin\phi_j)$ with $\phi_j=\pi\min(1/2,\max(0,j/N-1/4))$. Then $WE_i=W_iE_i$, $\sum E_i^2=I$, and $\sum\|[W,E_i]x\|^2\le (5/N)^2\|x\|^2$ by the angle increment and $w_j\le\sqrt2$. Apply the two exterior lower bounds to $E_ix$ and use the triangle inequality on their direct sum. With $\rho=(1+5K/N)^{-1}$ the error $5\rho/N=(1-\rho)/K$ cancels, so $K_1(\rho W)\le K$. Yet
$$
 \|(\rho W)^{N-1}\|
 =\rho^{N-1}\prod_{j\le\lfloor N/4\rfloor}(1+b/j)
 \ge e^{-5K}(N/4)^b.
$$
This also rules out (S) below $q_*$, by applying the same power transfer at any intermediate $2<q<q_*$. Thus the critical exponent is attained and $M_1(N,K)=\Theta_K(N^b)$, $P_1(n,K)=\Theta_K((n+1)^b)$ if the endpoint proof stands.

## 8. NEW_THEOREM_CANDIDATE · A strict Strong Kreiss dimension gap

Define
$$
 C=8[1+(2/d-1)K]^2K^2 d(1-d),\qquad
 \delta_K=\min\left\{\frac b2,\frac{1}{2D^2(4/b^2+CD^2)}\right\},\qquad
 \gamma=b-\delta_K .
$$
Then the proposed bound is
$$
 \boxed{K_s(T)\le K\ \Longrightarrow\
 \|T^n\|\lesssim_K \min(m,n+1)^{b-\delta_K}.} \tag{SK}
$$
In particular the dimension limsup is **strictly less** than the ordinary exponent for every fixed $K>1$. The constants are deliberately conservative.

### The variance inequality

Use $F,P,Q$ from (R) and $P_a=(I+F/a)^{-1}$. For any vector $w$, write $v=Pw$, $z=w-v=Fv/t$, $y=v+d z$, $R=P_{t/d}$, $B=P_{2t/d}$. Then $Ry=v$. Direct expansion gives
$$
 K^2\|y\|^2-\|v\|^2
 =\frac{K^2 d(1-d)}{2}\big(D^2\|w\|^2-\|Qw\|^2\big). \tag{1}
$$
Here $Qw=v-z$. Strong Kreiss gives $\|B^j\|\le K$ for $j\ge1$. Since $R=B(2I-B)^{-1}=\sum_{j\ge1}2^{-j} B^j$, the vector $v$ is the mean of $B^jy$. The point $By$ carries mass $1/2$. Grouping the remaining half at its mean gives
$$
 \|By-v\|^2\le \sum_{j\ge1}2^{-j}\|B^jy-v\|^2\le K^2\|y\|^2-\|v\|^2 .
$$
Moreover $By-v=(I-B)v$,
$I-P=[I+(2/d-1)P](I-B)$, and $(I-Q^2)w=4(I-P)v$. Hence
$$
 \boxed{\|(I-Q^2)w\|^2\le C(D^2\|w\|^2-\|Qw\|^2).} \tag{2}
$$
Thus near equality for the reflected resolvent forces $Q^2w$ close to $w$.

### Contradiction to unbounded local sampling

Use the **usual** $\ell^p$ sphere with $p=2/(1+\gamma)$. If no fixed small arc length admits a uniform synthesis bound, take arcs with $\ell\to0$ and maxima $M=\|Vc\|\to\infty$, $\|c\|_p=1$. A large atom of $\mu_j=|c_j|^p$ is excluded by the same first variation as in §6. Balance $\lambda$ and put
$$
 w=V(c\lambda)/M,\qquad y=Vc/M,\qquad z=V(c\bar\lambda)/M .
$$
The two tangent perturbations in §6 with $\epsilon=0$, $b$ replaced by $\gamma$, give
$$
 \|w\|^2+\gamma^2\|z\|^2\le1-\gamma=D^{-2}+\delta_K .
$$
By (E) and (R), $Qw=y+o(1)$, $Qy=z+o(1)$, since $t\le3\ell$ and $s/t\le4\pi$. In particular $Q^2w=z+o(1)$ and $\liminf\|w\|\ge1/D$. Passing to a subsequence let $a=\lim\|w\|^2-D^{-2}\ge0$ and $c_0=\lim\|z\|$. Then
$$
 a+\gamma^2c_0^2\le\delta_K,\qquad
 \frac1D\le c_0+\sqrt{CD^2a}
 \le \sqrt{\delta_K(\gamma^{-2}+CD^2)}
 \le\frac{1}{\sqrt2D},
$$
where the second inequality uses (2) and the third is Cauchy–Schwarz. This contradiction proves a uniform local bound on some fixed arc length. Duality and §7 prove (SK). The ordinary endpoint argument is independent of this proof.

**A qualitative strengthening.** In fact just the first two normalized resolvent powers bounded by $K$ already give some strict gap. Otherwise take $\gamma\uparrow b$, arcs shrinking and $M\to\infty$ as above. Then $\|w\|\to D^{-1}$, $z\to0$, and $w\perp y$ by first variation and balance, including the imaginary direction. For the isometry $J=[w/\|w\|,y]$ and $Q_0 e_1=D e_2,\ Q_0 e_2=0$, we get $\|QJ-JQ_0\|\to0$. For $0<c\le1$, set
$$
 P_c'=(I+cF/t)^{-1}=(I+Q)[(1+c)I+(1-c)Q]^{-1}.
$$
The bracket inverse equals $[I-(1-c)P_c']/(2c)$, bounded for fixed $c$. Subtracting the two inverse identities thus transfers the intertwining to $P_c'$ and its square. The limiting two-dimensional matrix is $P_{0,c}'=(I+c(I-2Q_0))^{-1}$, so $\|(P_{0,c}')^2\|\le K$ for every such $c$. It tends to 1 in norm as $c\downarrow0$. Yet
$$
 K=\|(I+Q_0)/2\|=\left\|\int_0^1(P_{0,c}')^2\,dc\right\|<K .
$$
The first equality uses $(D+D^{-1})/2=K$, and the integral follows by differentiating $cP_{0,c}'$. This proof gives no optimized gap.

## 9. NEW_THEOREM_CANDIDATE · A dimension lower bound with a square-root cusp

Write $\underline\beta_s,\overline\beta_s$ for the liminf and limsup of $\log M_s(N,K)/\log N$. The bounds here and in §8 are
$$
 \boxed{\frac{2}{\pi}\arccos(1/K)\ \le\ \underline\beta_s(K)
 \le\overline\beta_s(K)\ \le\ b-\delta_K<b.} \tag{3}
$$
For $K=5/3$ this gives $[0.59033447\ldots,0.88874897\ldots]$ with $\delta_K=8/57177$, compared with $b=8/9$. As $K\downarrow1$ both bounds have order $\sqrt{K-1}$. Existence of a single limiting strong dimension exponent and its exact value are left open.

**Semigroup equivalence used here and below.**
$$
 K_s(T)\le K\quad\Longleftrightarrow\quad
 \|\exp(zT-|z|I)\|\le K\quad(z\in\mathbb C). \tag{4}
$$
For $U=e^{i\theta}T$, take the Euler limit of $[I+r(I-U)/k]^{-k}$. Each is a normalized resolvent power. Conversely integrate $e^{t(U-I)}$ against the gamma density $s^k t^{k-1}e^{-st}/(k-1)!$. Integration by parts gives $s^k((1+s)I-U)^{-k}$, including existence of the inverse for $k=1$. This proves (4) with the same constant.

**Step 1. A conditional basis.** Fix $0<\alpha<(2/\pi)\arccos(1/K)$, $\phi=\pi\alpha/2$, $B=\sec\phi<K$. Use $x_j=z^j/\|1\|_w,\ 0\le j<n$, in their span in $L^2(w\,dt)$ on $z=e^{it}$, with $w(t)=|\cot(t/2)|^\alpha$. For a prefix polynomial $x$ and a disjoint later suffix $y$,
$$
 h(z)=((1+z)/(1-z))^\alpha,\quad
 \int h\,y\bar x\,dt=0,\quad |w-\cos\phi\,h|=\sin\phi\,w .
$$
Indeed the analytic branch in the disk has boundary phases $\pm\phi$ and modulus $w$. Radial limits pass under the integral by the integrable singularity $O(|t|^{-\alpha})$, and $y\bar x$ has strictly positive frequencies. Thus $|\langle x,y\rangle_w|\le\sin\phi\|x\|_w\|y\|_w$. Both complementary projections have norm at most $B$ by minimizing $\|x+y\|^2$ at fixed $\|x\|$ or $\|y\|$.

The alternating multiplier has norm $\gtrsim_\alpha n^\alpha$. For $D_n(z)=\sum_{j<n}z^j$, its action sends $D_n(-z)$ to $D_n(z)$. On $|t|\le1/n$ the squared norm of the latter integrates to at least $c_\alpha n^{1+\alpha}$. Near $\pi$, bound the former by $\min(n,\pi/\operatorname{dist}(t,\pi))$ and use $w\asymp\operatorname{dist}(t,\pi)^\alpha$. Away from $\pi$ the polynomial is bounded and $w$ integrable. Thus $\|D_n(-z)\|_w^2\lesssim_\alpha n^{1-\alpha}$.

**Step 2. Make single-coordinate projections almost orthogonal.** For each $j$ add its own orthogonal copy of the zero-sum subspace in $\mathbb C^r$ and replace $x_j$ by the $r$ successive vectors
$$
 f_{j,l}=r^{-1/2}x_j+e_{j,l}-r^{-1}\sum_{k=1}^r e_{j,k}.
$$
The last two terms together belong to the added subspace. Within a block these vectors are orthonormal and their normalized sum is $x_j$. The dimension is $nr$.

Here is a check that every cut still has projection norm at most $B$. For the old Gram matrix $G$, the angle inequality at a cut $L|R$ is equivalent to positivity of
$$
 \begin{pmatrix}\sigma G_{LL}&G_{LR}\\G_{RL}&\sigma G_{RR}\end{pmatrix},
 \qquad \sigma=\sin\phi .
$$
This follows by optimizing complex scalar multiples of the two vectors. Reduce all complete new blocks to their constant directions, since their zero-sum directions are orthogonal to everything outside. For a split block of fraction $\tau$ on the left, keep its two normalized constant directions. Their diagonal block is $\sigma I_2$ with no mutual coupling. Their couplings to the remaining directions are precisely $\sqrt\tau$ times the old column with $j$ on the left, and $\sqrt{1-\tau}$ times the old column with $j$ on the right. The Schur complement is the convex combination of the two old Schur complements, hence positive. This also explains why $r$ need not grow with $n$.

Let $E_i$ be the new coordinate projection and $F_i$ the orthogonal projection onto that unit vector. Replacing $x_j$ by its dual in the same formula gives the new dual. The old dual norm is at most $2B$ by differencing successive prefixes. Therefore $\|E_i-F_i\|\le2B/\sqrt r$. With $P_{\ge i},P_{>i}$ denoting suffix projections and $|a|,|c|\le1$,
$$
 \|cP_{>i}+aE_i\|
 =\|(cI+(a-c)E_i)P_{\ge i}\|
 \le (1+4B/\sqrt r)B.
$$
Indeed the corresponding factor with $F_i$ is a contraction. Fix $r$ so this bound is strictly below $K$.

**Step 3. Spectral placement.** For each fixed $M=nr$, number the new vectors $0,\ldots,M-1$, and let $\sigma_i$ be the parity of the old block. For integer $q\to\infty$ take
$$
 m=q^{3^M},\qquad \theta_i=2\pi q^{-3^i}+\pi\sigma_i/m,\qquad
 T_q f_i=e^{i\theta_i}f_i .
$$
Then $\theta_{i+1}=o(\theta_i^2)$, and $T_q^m$ acts by the alternating block signs, retaining the old lower bound on the span of the block sums.

To prove a uniform bound in (4), consider any sequence $z_q$ and $R_q=|z_q|$. Extract a subsequence on which all multipliers $a_j=\exp(z_q e^{i\theta_j}-R_q)$ converge and all $R_q\theta_j^2$ have limits in $[0,\infty]$. The case $R_q=0$ is immediate. Let $i$ be the first index with finite limiting $R_q\theta_i^2$, if any. A nonzero limit at any earlier $j$ forces all others to zero, since
$$
 |a_j|=\exp(-R_q|1-(z_q/R_q)e^{i\theta_j}|^2/2)
$$
and its angular separations times $\sqrt{R_q}$ tend to infinity. If $i$ does not exist this leaves at most a singleton. Otherwise, when the earlier limits vanish, for $k>i$ one has $R_q\theta_k\to0$. All later multipliers therefore have the same limit, since the exponential is 1-Lipschitz on the closed left half-plane. The limit operator has the form already bounded in Step 2, including singletons. Fixed dimension ensures norm convergence. Taking a sequence approaching the supremum proves $\limsup_q K_s(T_q)\le (1+4B/\sqrt r)B<K$.

Choose $q$ large for each $n$. Padding with a zero summand gives the lower bound in every sufficiently large dimension. Let $\alpha$ approach the threshold to prove (3). This construction adapts the separated-spectrum strategy of [Lorist–Meyries–Veraar](https://arxiv.org/pdf/2608.06272) with a different basis and a quantitative single-coordinate estimate. The very large power $m$ is essential to interpreting the result.

## 10. NEW_THEOREM_CANDIDATE · Sharp Strong Kreiss time growth

For fixed $K>1$ write $\alpha=\log_2K$. The proposed two-sided estimate is
$$
 \boxed{P_s(n,K)=\Theta_K((\log(n+2))^{2\alpha}).} \tag{T}
$$
In particular the polynomial exponent in time is zero. Logs without subscript in the analytic estimates are natural. The upper argument refines a Poisson-window estimate and the lower bound uses a two-ended logarithmic shift.

### Upper bound

Let $E_N(T)=\sup_{\|x\|=1}N^{-1}\sum_{k<N}\|T^kx\|^2$. Multiply $\sum_{j<m}e^{ij\theta}T^jx$ by $e^{t(e^{i\theta}T-I)}$. By (4) and Parseval, for $X_t$ Poisson of mean $t$,
$$
 \sum_{k\ge0}\Pr(k-m<X_t\le k)^2\|T^kx\|^2\le K^2m E_m(T)\qquad(\|x\|=1). \tag{5}
$$
Take $m=\lceil\sqrt N(\log N)^2\rceil$, $h=\lceil\sqrt N\log N\rceil$ for large $N$. Use $m E_m$ for the first $m$ terms. Divide the rest into blocks of length $m-2h$, the last possibly shorter. In a block starting at $a$ take $t=a-h$. The integer interval $[k-m+1,k]$ contains $[t-h,t+h]$, so Chebyshev gives probability at least $1-N/h^2$. Counting the blocks in (5) gives
$$
 E_N(T)\le K^2(1+O(1/\log N))E_m(T).
$$
Put $X=\log N$, $X'=\log m=X/2+O(\log X)$. On dividing by $X^{2\alpha}$, the recursion costs a factor $1+O_K(\log X/X)$ since $K^2 2^{-2\alpha}=1$. These errors have bounded sum along descent, since $X'\le3X/4$ above a fixed threshold and the reverse sequence grows geometrically. At bounded indices one can use $\|T\|\le eK$ by the first coefficient of (4) at radius one. Thus $E_N\lesssim_K(\log(N+1))^{2\alpha}$. For unit $x,y$, sum $\langle T^j x,(T^*)^{N-1-j}y\rangle$ over $0\le j<N$ and use Cauchy–Schwarz. This gives $\|T^{N-1}\|\le\sqrt{E_N(T)E_N(T^*)}$, proving the upper bound.

### Lower bound with one $K$-dependent choice of scale

For $N=n+1$ take $H(x)=L+x+\sqrt{L+x}$ with $L\ge1$, $A=8\alpha\log 2$, and use the finite forward shift with weights $f(j+1)/f(j)$, where
$$
 f(j)=e^{-Aj/N}\left(\frac{H(\log j)}{H(\log(N+1-j))}\right)^\alpha,\qquad 1\le j\le N .
$$
The full power has norm $f(N)/f(1)\asymp_{K,L}(\log(N+1))^{2\alpha}$. We show that one fixed sufficiently large $L=L(K)$ yields $K_s\le K$ in all dimensions.

By modulation and (4) it suffices to bound the matrix of $e^{r(T-I)}$ for every $r\ge0$. For $h=i-j\ge0,\ k=N+1-i$, its entry is
$$
 \pi_r(h)e^{-Ah/N}\,[R_h(j)R_h(k)]^\alpha,\quad
 \pi_r(h)=e^{-r}r^h/h!,\qquad
 R_h(u)=\frac{H(\log(u+h))}{H(\log u)}.
$$
By concavity of $\log(v+\sqrt v)$ for $v\ge1$, the ratio decreases with $u$ and $L$. It is bounded by
$1+\log(1+h/u)/(L+\log u)$, since $(v+\sqrt v)/v$ decreases. All estimates as $r\to\infty$ below are uniform in $L\ge1$ and $N$.

1. The entries with $h\notin[r/2,2r]$ have exponentially small operator norm by the convolution $\ell^1$ bound. Indeed the kernel is bounded by $\pi_r(h)(1+\log(1+h))^{2\alpha}$. Cauchy–Schwarz, polynomial Poisson moments and the exponential tail from $\mathbb E e^{tX_r}=\exp(r(e^t-1))$ suffice.
2. Put $X=\log r$, $a=\sqrt r/X^B$ with $B>4\alpha+3$. In the remaining range discard $j<a$ or $k<a$. Each discarded column or row has squared Euclidean norm at most $C_K X^{4\alpha}\max_h\pi_r(h)\le C_K X^{4\alpha}/\sqrt r$ by Stirling. Their total Hilbert–Schmidt norm is $O_K(X^{2\alpha-B/2})=o(X^{-1/2})$.
3. For the retained indices, monotonicity allows $L=1,\ u=a,\ h=2r$ in bounding either ratio. Hence
$$
 R_h(u)\le
 \frac{1+X+\log 3+\sqrt{1+X+\log 3}}
 {1+X/2-B\log X+\sqrt{1+X/2-B\log X}}
 =2-\frac{2(\sqrt2-1)}{\sqrt X}+O_B(\log X/X).
$$
If $h/N\ge1/4$ then the damping is at most $4^{-\alpha}$, so even the product of two ratios raised to $\alpha$ costs at most 1 after damping. Otherwise $j+k=N+1-h$ gives $\max(j,k)\ge3N/8$. The log of its ratio is at most $8h/(3N)$, absorbed by the damping since $8\log 2>8/3$. Thus the multiplier is at most $K-c_K/\sqrt X$ for sufficiently large $r$. Entrywise domination by this multiple of the positive Poisson convolution proves the same norm bound.

The slack in step 3 absorbs steps 1 and 2. For $0\le r\le r_0(K)$ bound the norm by $\mathbb E(1+\log(1+X_{r_0})/L)^{2\alpha}$ using Poisson stochastic ordering. This tends to one by dominated convergence, so a single large $L$ works. The square-root correction in $H$ supplies slack **at** $\alpha=\log_2 K$. This proves (T).

## 11. VERIFIED_EXACT · The extremal ordinary shift fails Strong Kreiss

For $0<b<1$ and $S$ in §7, put $P_j=\prod_{r<j}(1+b/r)$. Uniformly in $j\ge1$,
$$
 P_j\asymp_b j^b,\qquad
 \prod_{r=j}^{j+h-1}w_r=\sqrt{P_{j+h}/P_j}\asymp_b (1+h/j)^{b/2}.
$$
These follow by summing $\log(1+b/r)=b/r+O_b(r^{-2})$. In particular $\|S^n\|\asymp_b(n+1)^{b/2}$, and (T)'s upper side already rules out a finite strong constant. Here is a direct quantitative verification independent of (T).

### NEW_THEOREM_CANDIDATE · Exact order in the resolvent-power index

For $k\ge1$ let $L_k=\sup_{s>0}\|s^k((1+s)I-S)^{-k}\|$. Modulation handles all complex angles. The matrix entries on offset $h\ge0$ are
$$
 p_h\sqrt{P_{j+h}/P_j},\qquad
 p_h=\binom{k+h-1}{h}\left(\frac{s}{1+s}\right)^k(1+s)^{-h}.
$$
This negative-binomial probability has mean $\mu=k/s$ and variance $\sigma^2=\mu+\mu^2/k$. Write $v=1+\sigma$. We use $\max_h p_h\lesssim1/v$. For $k=1$ this follows directly from the geometric law. For $k\ge2$, Fourier inversion of the probability generating function bounds the maximum by
$$
 \frac{1}{2\pi}\int_{-\pi}^{\pi}
 \big(1+4(\sigma^2/k)\sin^2(\theta/2)\big)^{-k/2}\,d\theta
 \ \lesssim\ (1+\sigma)^{-1}.
$$
Use $\sin(|\theta|/2)\ge|\theta|/\pi$ and $(1+x/k)^{k/2}\ge1+x/2$ for $k\ge2$.

For $j>v$, convolution domination and concavity bound the norm by $C_b(1+\mu/v)^{b/2}$. For $j\le v$, the squared Hilbert–Schmidt norm is bounded by
$$
 C_b \max p_h \sum_{1\le j\le v}(1+\mu/j)^b
 \ \lesssim_b\ 1+(\mu/v)^b ,
$$
using Jensen and $b<1$. Since $\mu/v\le\sqrt k$, this proves $L_k\lesssim_b k^{b/4}$.

For the lower bound take $s=1$. The law now has mean $k$ and variance $2k$. Use a constant unit vector on $1\le j\le\lceil12\sqrt k\rceil$. For $\asymp\sqrt k$ output indices near $k+6\sqrt k$, their allowed offsets contain all integers within $3\sqrt k$ of $k$ for large $k$. This interval has probability at least $1-2/9$. The weight ratio is at least $c_b k^{b/4}$ there. Summing the squared outputs gives
$$
 \boxed{L_k=\Theta_b(k^{b/4}).}
$$
The lower witness also fits finite truncations of size $k+O(\sqrt k)$. In the joined shift $\rho W$ of §7, taking $k=\lfloor N/8\rfloor$ puts the witness entirely in the first quarter for sufficiently large $N$. Its extra factor $\rho^h\ge e^{-5K}$ leaves divergence intact. A finite shift has bounded powers, so for fixed dimension $L_k$ is bounded uniformly in $k$ by the largest power norm through the probability representation.

### FATAL_BUG_CONFIRMED · Two grid values fall below explicit witnesses

The cached [lab code, lines 19–106](raw_t0/n2/probe_n2_lab.py#L19) uses $N=128$, a finite grid and power iteration. The [discovery map](DISCOVERY_MAP_N2_KREISS_EXACTDFT_PI.md#L40) reports a separate $N=512$ experiment. Taking its displayed $k=40,120$ numbers as maxima over **all** $s>0$ is contradicted by explicit inputs. The failure of Strong Kreiss survives the correction.

Take $b=8/9$, $s=1/d_0$, and $x_j=P_j^{-1/2}$ for $j\le m$, zero otherwise. In coordinates $x_j=\sqrt{P_j}\,c_j$, the norm squared is $\sum P_j|c_j|^2$ and each normalized resolvent solve is $y_j=(c_j+d_0 y_{j-1})/(1+d_0)$. All squared ratios are rational. The checker clears denominators and rounds the resulting norm ratios **down** to six decimals by integer square root.

| $N$ | $k$ | $s$ | $m$ | Certified lower bound | Map value if given |
|---:|---:|---:|---:|---:|---:|
| 128 | 10 | $1/7$ | 64 | 1.683390 | — |
| 512 | 10 | $1/26$ | 200 | 1.875181 | 1.8760 |
| 512 | 40 | $1/8$ | 128 | 2.389338 | 2.3710 |
| 512 | 120 | $1/3$ | 100 | 2.839401 | 2.8154 |

Each witness satisfies $9\|s^k R_S(1+s)^kx\|^2>25\|x\|^2$ in the stated truncation. No continuous maximizer or monotonicity in $k$ is inferred. The complex derivative formula also uses $(k-1)!$ in $R^{(k-1)}=(-1)^{k-1}(k-1)!R^k$.

## 12. Reproduction and limits

Run from the directory containing this report.

~~~bash
python3 -I -B astra_n2_math_check.py > /tmp/n2-math-recheck.json
cmp astra_n2_math_check.json /tmp/n2-math-recheck.json
~~~

* The projected identity is checked on every retained input and output for $1\le a\le8$, totaling **77,604** pairs. A path from $S$ to $T$ before complement has the unique involution monomial $R_{S\triangle T}$, so the signed integer count checks the group-ring coefficient. For $a=4$ the paper's band is $0,\ldots,4$. The lab used the narrower $1,\ldots,3$, which also works by symmetry and the interval property. At $a=8$ the actual band retains 238 of 256 states.
* Direct characters, integral subset factorization and butterfly evaluation agree on **49,140** Walsh entries, in lengths 2 through 64 over moduli $2,3,5,7,9,25,251,256,257$. The checker runs 220 additional modular Taylor/Horner trials with unit factorials, rejects failed factorial inversions, counts ladder paths, tests the shear, a signed polynomial shift inverse and small minor obstructions, and runs cyclic inverse checks at $(m,N,\omega)=(17,8,2),(25,4,7),(9,2,8),(257,16,2)$ with a negative control modulo 9.
* The operator tests cover the Gram identity, coefficients of the constrained Hessian and variance identity, strict gap arithmetic at four rational parameter choices and the four integer shift certificates. Displayed logarithms are floating-point descriptions. No floating-point threshold decides a certificate.
* These tests cover the specified identities and examples. They do not instantiate the enormous asymptotic construction, certify a uniform modular algorithm, prove the analytic limit estimates by sampling, or establish research priority.

## Executive receipt

1. **VERIFIED_EXACT** · The projected passes are integral in the commuting involutions.
2. **STRUCTURAL_OBSTRUCTION** · The stated Taylor ladder loses degree $p$ in characteristic $p$. Every byte prime fails by $a=460$.
3. **NEW_THEOREM_CANDIDATE** · The Walsh gate bound transfers with growing $O(\log\log N)$-bit primes. Fixed odd characteristic remains open here.
4. **VERIFIED_EXACT** · Cyclic invertibility over $\mathbb Z/p^e$ requires $N\mid p-1$.
5. **NEW_THEOREM_CANDIDATE** · Critical ordinary sampling holds at $2D^2$, removing the logarithm in dimension and time.
6. **NEW_THEOREM_CANDIDATE** · The strong dimension exponents lie between $2\arccos(1/K)/\pi$ and $b-\delta_K<b$ for $K>1$.
7. **NEW_THEOREM_CANDIDATE** · Strong time growth is $\Theta_K((\log(n+2))^{2\log_2 K})$.
8. **FATAL_BUG_CONFIRMED** · Two reported shift maxima are too small. Exact vectors still certify failure of Strong Kreiss.
9. **VERIFIED_EXACT** · Independent checks pass on 77,604 projected pairs, 49,140 Walsh entries and four shift witnesses.
10. AES attack analysis and feasibility claims were outside the work performed.

