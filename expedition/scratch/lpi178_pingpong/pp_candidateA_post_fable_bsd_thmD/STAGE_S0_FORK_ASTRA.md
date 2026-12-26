# Leading terms, descent and the determinant comparison

## 1. Results and conventions

Write $c_r=L^{(r)}(E,1)/r!$, $R=\operatorname{Reg}_\infty$, $\Omega=\int_{E(\mathbb R)}|\omega_{\min}|$, $t=|E(\mathbb Q)_{\rm tors}|$, $C=\prod_\ell c_\ell$, $X=\mathrm{Ш}(E/\mathbb Q)$ and
\[
 Q=c_r/(\Omega R),\qquad A=|X|C/t^2,\qquad B_p=v_p(C)-2v_p(t).
\]
The prior reports sometimes call $\Omega R A$ the quotient. Here **$Q$ means the analytic ratio in the question**. The full expression $\Omega R A$ is isogeny invariant under the prior inputs. $Q$ and $A$ generally vary in the same proportion. $v_p(Q)$ has no canonical meaning before rational descent or a specified algebraic realization. Rank equality and finiteness alone supply no such descent.

* **Arithmetic result.** With finite $X$, the target exponent is $B_p+2\sum e_i$, with the $e_i$ recoverable from successive corrected Selmer dimensions. One plateau suffices. Before a plateau there is no upper bound from those dimensions alone. A known exponent bound gives a sharp interval. The result includes $p=2$.
* **Actual curves.** Exact descent gives rank $2,2,2,2,3$ and $X[2^\infty]=0$ for 389a1, 433a1, the two models of conductor 2454 in the order below, and 5077a1. Thus the **arithmetic** exponents at 2 are $0,0,0,-1,0$ without assuming finiteness at other primes. No rounded analytic orders enter. In particular the second 2454 model would have a genuine denominator 2 under strong BSD.
* **Independent tests.** At 7 the normalized ordinary height determinants are units. The primitive plus modular symbols give first nonzero coefficients modulo 7 at exactly the indicated ranks, assuming central vanishing. There are separate supersingular finite-level tests. These computations neither identify a complex derivative with a height nor prove an equality of leading terms.
* **Scope.** The arguments below use standard arithmetic theorems as indicated. The finite calculations are reproducible in [the verifier](work/bsd_valuation_exact.py). The [scratch Lean module](work/formal/Valuation.lean) checks a subset of the algebra, with its precise scope in §9. No staging or publication. The source restriction was observed. References to the two local manuscripts describe their claimed arguments, without independent verification of their global theorems.

## 2. The function-field comparison, including the characteristic prime

Source map within the supplied raw copies. In the function-field challenge statement lines 712–749, the formula uses $q^\chi$, both torsion orders and a limit in $s-1$. That file contains a placeholder at the challenge. The separate algebraic-geometry comparator lines 18–56 projects the leading-term field from an imported theorem. Neither interface exposes the slope comparison. For that see the Tate-for-divisors manuscript lines 5273–5324, 5358–5398, 5444–5516, 5769–5786 and especially **6058–6095**. The weak-BSD manuscript lines 269, 2923–2925 and 3407 specify the loss of scale. I used both supplied reports for the earlier results, without re-proving A–E.

Let $q=p_0^f$, let $\gamma$ be arithmetic Frobenius and $\Phi=\gamma^{-1}$. Write $T$ for the trace, $b=\dim T$, $D$ for the divisible part of geometric degree-one cohomology, $d$ for the unipotent dimension, $M$ for the geometric sections modulo trace, and $R_F$ for the absolute determinant of $1-\gamma$ on the free quotient of $M/M^\gamma$. Set $u=q^{-s}$. The comparison uses
\[
 L=\frac{\det(1-qu\Phi\mid M_{\mathbb Q})\,N(u)}{P_0(u)P_0(qu)},
 \quad N(u)=\prod_\alpha(1-\alpha u)\in\mathbb Z[u].
\]
Finite action on $M_{\mathbb Q}$ makes the fixed summand semisimple. The vanishing factor is **$1-q^{1-s}$**, not $1-q^{-s}$ at 1. It has derivative $\log q$ there. Removing $r$ copies gives
\[
 \frac{L^*(1)}{(\log q)^r}
 =q^b R_F N(1/q)/|T(\mathbb F_q)|^2.
\]
Here $L^*(1)$ is the coefficient, so no extra factorial occurs.

**Why the integral computation works.** For $H^i=H^i_{\rm et}(\bar B,\mathcal A)$ the cyclic resolution gives the short exact sequence with terms $(H^{i-1})_\gamma,W^i,(H^i)^\gamma$. Cupping with $e(\gamma)=1$ projects to invariants, applies $c_i:(H^i)^\gamma\to(H^i)_\gamma$, then includes into the next group. Taking cycles modulo boundaries gives
\[
 0\to\operatorname{coker}c_{i-1}\to H^i(W,e)\to\ker c_i\to0,\quad
 v_\ell(\chi_{\rm inv})=\sum_i(-1)^i
 \big(\operatorname{len}_\ell\operatorname{coker}c_i-\operatorname{len}_\ell\ker c_i\big).
\]
Length here is the valuation of finite order. One cannot take sizes of infinite invariants and coinvariants. On $M$ the kernel and cokernel agree with those of $1-\gamma$ on $M/M^\gamma$ via $[x]\mapsto(1-\gamma)x$ for the kernel and the common quotient for the cokernel. Finite endomorphism kernels and cokernels have equal size. The free determinant survives. For example when $\gamma$ swaps two basis vectors, the diagonal maps to twice a coinvariant generator. Ignoring the index of the diagonal plus anti-diagonal would lose a factor 2.

The degree pairing is integral on sections paired with **connected dual sections**. Passing to the full dual lattice can introduce denominators. The free discriminant there is $\operatorname{Reg}/(\log q)^r$. The index on restriction occurs once because only one argument is restricted. The manuscript's arithmetic calculation gives
\[
 q^\chi\chi_{\rm inv}=q^{\chi+d}R_F\,|D^\gamma|/|T(\mathbb F_q)|^2.
\]
$R_F$ by itself need not equal the full height discriminant. Degree zero contributes $R_F/|T(\mathbb F_q)|$, degree one $q^d|D^\gamma|$ after inversion, degree two the other reciprocal trace order.

**The nonformal prime.** Put $v_q=v_{p_0}/f$, $\lambda_\alpha=v_q(\alpha)$ and $h=\sum_{\lambda_\alpha<1}(1-\lambda_\alpha)$. For each $\ell$, taking the kernel of $1-\gamma$ on $V_\ell D/T_\ell D$ identifies the fixed group with the cokernel on the Tate lattice, since the rational operator is invertible. Smith reduction gives the determinant valuation. Replacing $\gamma$ by its inverse changes a unit. For $\ell\ne p_0$ this computes all of $N(1/q)$. At $p_0$ the manuscript's crystalline identification supplies just the **slope-one** factors from $V_{p_0}D$. For all others the two summands in $1-\alpha/q$ have unequal valuation, giving $\min(0,\lambda_\alpha-1)$. Thus
\[
 v_\ell N(1/q)=v_\ell |D^\gamma|-\mathbf1_{\ell=p_0} f h.
\]
An additional geometric theorem via deformation of torsors gives $\chi+d=b-h$. Purity pairs nonreal factors and leaves only positive nonzero real factors at $1/q$. Rationality and these valuations force $N(1/q)=q^{-h}|D^\gamma|$. For a test polynomial $1-u+q^2u^2$ the two slopes are 0 and 2 and the value $(2q-1)/q$ has valuation $-f$ at $p_0$. This shows why an argument using just the characteristic-prime Tate lattice misses a term.

## 3. What the archimedean comparison must supply

Over $\mathbb Q$ there is no constant-field cyclic construction with all prime norms powers of one base. A finite rational expression in $a^{-s}$ for $a>1$ would be periodic with imaginary period $2\pi/\log a$. In the absolute convergence half-plane uniqueness of Dirichlet series forces $n^{2\pi i/\log a}=1$ whenever $a_n\ne0$. For every good prime $\ell$, either $a_\ell\ne0$ or $a_{\ell^2}=a_\ell^2-\ell\ne0$. Two distinct good primes would have rational log ratio, an impossibility by unique factorization. This excludes the particular finite Frobenius method. It says nothing against reconstructing a modular form from finitely many coefficients at a known level.

A precise determinant-line model takes $M=E(\mathbb Q)/{\rm tors}$ and the real isomorphism $M_{\mathbb R}\to M_{\mathbb R}^\vee$ induced by height. Its determinant in the integral bases is $R$. Tensor with the period comparison and use positive orientation. In the resulting one-dimensional real coordinate the rational lattice line is $\Omega R\mathbb Q$ and the proposed integral lattice is $\Omega R\,A\mathbb Z$ (fractional before real comparison). The finite factors give the latter lattice prime by prime. The missing assertion is that the analytic vector $c_r$ descends to that rational line and is primitive at each prime in that lattice. Writing down the lattice does not construct a zeta element. This is the relevant Weil–étale or Arakelov comparison in miniature. It avoids assuming an integral cohomology theory over $\operatorname{Spec}\mathbb Z$ with that property.

**Exact limitation of real data.** Real approximation alone cannot certify even one valuation. Positive rationals with any prescribed finite list of valuations are dense in the positive reals. Multiply by the prescribed prime powers and approximate the remaining positive target by $a/b$ with $a,b\equiv1\bmod\prod p$ using a growing denominator and nearest allowed numerator. Irrationals are dense as well. This is an obstruction to inference from enclosures, not a transcendence theorem for heights.

**A stronger finite criterion once integrality is supplied.** Let $Y=t^2 Q/C$. If $Y$ is known to be a positive integral square, finite descent gives $D_0=\prod_{p\in S}p^{b_{p,n_p}/2}$ dividing $\sqrt{|X|}$, with $b$ defined below. Suppose also $D_0^2\mid Y$. If the two numbers $Y$ and $|X|$ are both enclosed in $[D_0^2m^2,D_0^2(m+1)^2)$, they coincide by discreteness of squares. Alternatively given one-sided divisibility $|X|\mid Y$ and $0<Y<4|X|$, the square quotient forces equality. These are conditional finite tests. The integrality, divisibility and required bounds on the arithmetic order cannot be inferred from central vanishing.

## 4. Exact Selmer and valuation laws

Use the classical Kummer descent sequence and Cassels–Tate duality for elliptic curves with their canonical principal polarization. The alternating assertion matters even at 2. A skew-symmetric form alone does not imply alternation there. Without finiteness the duality statement is modulo the divisible radical. For a fixed prime only finiteness of $X[p^\infty]$ is needed below.

**Paired elementary divisors.** A perfect alternating finite $p$-pairing into $\mathbb Q/\mathbb Z$ decomposes as orthogonal hyperbolic planes. Pick $x$ of largest order $p^e$. Its character has that order by perfection, so choose $y$ pairing to $1/p^e$. Pairing a relation with $x,y$ forces both coefficients divisible by $p^e$. The plane is perfect. Subtract from every element the unique plane element inducing its restriction to the plane. This splits off an orthogonal complement with zero radical. Induct on order. Consequently
\[
 X[p^\infty]\simeq\bigoplus_i(\mathbb Z/p^{e_i})^2,\qquad
 x_p=2\sum_i e_i,\qquad v_p(A)=B_p+x_p.
\]
This does not require the restriction of the original form to $X[p]$ to be perfect. For a plane of exponent $p^2$ that restriction vanishes.

**Readout at every level.** Let the torsion $p$-exponents be $a_j$. Set $s_n=\log_p|\mathrm{Sel}_{p^n}|$, $\tau_n=\sum_j\min(a_j,n)$ and $b_n=s_n-nr-\tau_n$ for $n\ge1$, $b_0=0$. Exactness
\[
 0\to E(\mathbb Q)/p^n E(\mathbb Q)\to \mathrm{Sel}_{p^n}
 \to X[p^n]\to0
\]
gives
\[
 b_n=2\sum_i\min(e_i,n),\quad
 d_n=b_n-b_{n-1}=2\#\{i:e_i\ge n\},\quad
 \#\{i:e_i=n\}=(d_n-d_{n+1})/2.
\]
Thus $d_n$ are even, nonnegative and nonincreasing. The exact arithmetic target is $B_p+\lim b_n$. In particular $b_1=\dim\mathrm{Sel}_p-r-\dim E(\mathbb Q)[p]$ and $b_1=0$ excludes all $p$-power Sha. A plateau $b_{n+1}=b_n$ is equivalent to $b_n=x_p$. If $d_n>0$, extending any surviving plane to arbitrary exponent preserves every observation through level $n$. If every $e_i\le N$ and $N\ge n\ge1$ then
\[
 B_p+b_n\le v_p(A)\le B_p+b_n+(N-n)d_n.
\]
Both extremes occur for abstract paired groups by terminating all surviving planes at $n$ or $N$ respectively. This is sharp for the inputs, with no assertion of realization by elliptic curves.

**Unsaturated generators.** Let $\Gamma$ include all torsion and project to a full sublattice of Smith exponents $f_j$ at $p$. For $I_n$ its image in Selmer, the quotient of the Kummer image by $I_n$ is $(E(\mathbb Q)/\Gamma)/p^n$. Hence
\[
 \log_p[\mathrm{Sel}_{p^n}:I_n]=b_n+\sum_j\min(n,f_j).
\]
The second summand is also the length of the kernel of $\Gamma/p^n\Gamma\to E(\mathbb Q)/p^n E(\mathbb Q)$ since the torsion agrees. If torsion is omitted, use the actual quotient for the image formula. Equality of the kernel length then needs adjustment. In particular an odd gap may signal a missing generator. Only the corrected gap has the square constraint. For a real determinant on this sublattice the arithmetic exponent for $c_r/(\Omega\det H_\Gamma)$ is $B_p+x_p-2\sum f_j$ under BSD.

**Isogeny jumps.** For $\varphi:E\to E'$ write $D=v_p(\deg\varphi)$, $j=v_p(i)$ for its free index, $w=v_p(\Omega'/\Omega)$, $\Delta C_p=v_p(C'/C)$, $\Delta t_p=v_p(t'/t)$. The ratio of periods is rational by pullback of the minimal differential and the real kernel and cokernel. Applying the previous regulator and Cassels identities, without assuming strong BSD, yields
\[
 v_p(Q'/Q)=2j-rD-w=v_p(A'/A),\qquad
 x'_p-x_p=2j-rD-w-\Delta C_p+2\Delta t_p .
\]
The first ratio uses a common first nonzero coefficient. It is rational even without rationality of either factor. The second equality with $A$ uses the finiteness inputs of the previous isogeny theorem. In particular
\[
 w+\Delta C_p+rD\equiv0\pmod2,\qquad 0\le j\le rD.
\]
The interval for $x'_p-x_p$ has endpoints $-rD-w-\Delta C_p+2\Delta t_p$ and $rD-w-\Delta C_p+2\Delta t_p$, in steps of two. Known Selmer lower bounds at either end propagate by the exact jump. A separate kernel formula is $x_p-x'_p=v_p|X[\varphi]|-v_p|X'[\hat\varphi]|$ by adjointness and finite duality, with the two kernels obtained by dividing the respective isogeny Selmer orders by the rational cokernel orders. For $p\nmid\deg\varphi$ the maps on primary parts are inverse up to a unit, so the jump in Sha is zero. For 2454 A to B the inputs $r=2,D=1,j=0,w=-1,\Delta C_2=-1,\Delta t_2=0$ give $v_2(Q'/Q)=-1$ and equal Sha exponents. This is why one cannot state invariance of the bare analytic ratio.

**Quadratic twists.** For quadratic $K/\mathbb Q$ and twist $E^d$, restriction plus the twist identification gives a map
\[
 F:X(E/\mathbb Q)\oplus X(E^d/\mathbb Q)\longrightarrow X(E/K).
\]
Use corestriction and corestriction after inverse twist as the reverse map. The two composites are multiplication by 2. Indeed over $K$ they sum $1+\sigma$ and $1-\sigma$, and on the source the cross terms vanish by the trace of the anti-invariant twist map (equivalently the two isogenies through Weil restriction). These maps preserve local triviality. The same construction works on $p^n$-Selmer groups because restriction and norm preserve local Kummer images. Thus for odd $p$ the primary groups split exactly, including each finite layer. At 2 let $k,h$ be the dimensions of kernel and cokernel of $F$ for finite Sha. They are elementary 2-groups by the composites. Counting gives
\[
 x_p(E/K)=x_p(E)+x_p(E^d)+\mathbf1_{p=2}(h-k),\qquad h-k\in2\mathbb Z.
\]
The identical length identity at finite Selmer level uses its **own** kernel and cokernel and need not have even correction before removing Mordell–Weil. For arithmetic quotients add $B_p(E/K)-B_p(E)-B_p(E^d)$ to the Sha correction, with local factors over the indicated fields. There is no universal identity comparing the two individual Sha orders over $\mathbb Q$. Artin factorization multiplies the complex leading coefficients when orders add. It does not by itself factor periods and regulators. At an odd good prime $\ell\mid d$ of a squarefree twist the new fiber is $I_0^*$ with $c_\ell(E^d)=1+\#\{\text{roots of the good 2-division cubic mod }\ell\}$. Completing the square and twisting scales the roots by a uniformizer times a unit and Tate's residual cubic is the original separable one up to unit scaling. This rule excludes $\ell=2$ and already bad primes, where the local type must be recomputed.

## 5. Exact local support and denominator bounds

Use the Kodaira–Néron geometric component classification and Tate's algorithm as arithmetic inputs. $c_\ell$ counts Frobenius-fixed components in the component group. The table is over the actual residue field, including wild places once the type and component action have been determined.

| fiber | geometric group or action | $c_\ell$ | possible nonzero $v_p(c_\ell)$ |
|---|---|---|---|
| good, II, II* | trivial | 1 | none |
| III, III* | cyclic 2 | 2 | $v_2=1$ |
| IV, IV* | cyclic 3, inversion or identity | 1 or 3 | $v_3=1$ |
| $I_n$, split | cyclic $n$, identity | $n$ | $v_p(n)$ |
| $I_n$, nonsplit | cyclic $n$, inversion | $\gcd(n,2)$ | $v_2=1$ for even $n$ |
| $I_0^*$ | Klein four, permutes three nonzero elements | 1, 2 or 4 | $v_2=1,2$ |
| $I_n^*$, $n>0$ odd | cyclic 4 | 2 or 4 | $v_2=1,2$ |
| $I_n^*$, $n>0$ even | Klein four, distinguished nonzero element fixed | 2 or 4 | $v_2=1,2$ |

Inversion fixes precisely the elements killed by 2. On the three nonzero elements of the Klein group the identity, a transposition and a 3-cycle fix 3, 1 and 0 respectively. For the positive even star the distinguished arm excludes the 3-cycle. This proves the table from the stated classification. Do not infer $n$ from the minimal discriminant by a tame additive formula at 2 or 3.

For a compact bound let $M_p$ sum the two multiplicative rows exactly. Let $a,b,c,d$ count respectively III/III*, IV/IV*, zero star, positive star. Then
\[
 M_2+a+d\le v_2(C)\le M_2+a+2c+2d,\quad
 M_3\le v_3(C)\le M_3+b,\quad v_p(C)=M_p\ (p\ge5).
\]
For the exact value add the exponents from the actual fixed groups. The split row has no bound from the number of fibers alone.

Mazur's list gives the following orders and **positive** denominator costs $2v_p(t)$, to be subtracted. $C_n$ denotes a cyclic group.

| torsion | $t$ | costs at $2,3,5,7$ |
|---|---:|---|
| trivial | 1 | 0,0,0,0 |
| $C_2$ | 2 | 2,0,0,0 |
| $C_3$ | 3 | 0,2,0,0 |
| $C_4$, $C_2\times C_2$ | 4 | 4,0,0,0 |
| $C_5$ | 5 | 0,0,2,0 |
| $C_6$ | 6 | 2,2,0,0 |
| $C_7$ | 7 | 0,0,0,2 |
| $C_8$, $C_2\times C_4$ | 8 | 6,0,0,0 |
| $C_9$ | 9 | 0,4,0,0 |
| $C_{10}$ | 10 | 2,0,2,0 |
| $C_{12}$, $C_2\times C_6$ | 12 | 4,2,0,0 |
| $C_2\times C_8$ | 16 | 8,0,0,0 |

The table contains 15 groups. Same-order groups can have different $\tau_n$. Factoring the orders yields the componentwise maxima $(8,4,2,2)$, zero elsewhere, and $t\mid5040$. Thus the denominator of $A$ divides $t^2/\gcd(t^2,C)$, in particular $5040^2$. Its actual $p$-cost is $\max(0,-B_p-x_p)$. Moreover $v_p(A)\equiv v_p(C)\pmod2$. These bounds are sharp as table constraints. No independence of global torsion, local reduction and rank is presumed. All absolute conclusions for $Q$ require the comparison with $A$.

## 6. Reproducible 2-descent on the five models

All models use $[a_1,a_2,a_3,a_4,a_6]$. The labels refer to the equations displayed. Their exact ranks follow internally from the following certificates using the classical descent inputs. Curve-name lookup is unnecessary.

| curve | coefficients | independent points modulo torsion | $\Delta$ | bad primes with type and splitting | $C,t$ | arithmetic $v_2$ |
|---|---|---|---:|---|---|---:|
| 389a1 | 0,1,1,−2,0 | (−1,1), (0,0) | 389 | 389 split $I_1$ | 1,1 | 0 |
| 433a1 | 1,0,0,0,1 | (−1,0), (0,1) | −433 | 433 split $I_1$ | 1,1 | 0 |
| 2454 A | 1,1,0,−6,0 | (−3,3), (−2,4) | 14724 | 2,3 nonsplit $I_2$, 409 split $I_1$ | 4,2 | 0 |
| 2454 B | 1,1,0,24,30 | (−1,3), (1,7) | −1003686 | 2,3 nonsplit $I_1$, 409 split $I_2$ | 2,2 | −1 |
| 5077a1 | 0,0,1,−7,6 | (−2,3), (−1,3), (0,2) | 5077 | 5077 nonsplit $I_1$ | 1,1 | 0 |

For each, $\gcd(c_4,\Delta)=1$ proves minimality and semistability. At a node of abscissa $x_0$ the two slopes solve $s^2+a_1s-3x_0-a_2=0$, valid also at 2. The conductor is the radical. Reduction at good odd primes injects rational torsion since the formal group over $p\mathbb Z_p$ is torsion-free there. Taking the gcd of point counts for the good primes among $3,5,7,11,13$ gives the stated upper orders, attained by the identity and, for A and B, respectively $(0,0)$ and $(-5/4,5/8)$.

**Lower bounds.** Write $F(x)=4x^3+b_2x^2+2b_4x+b_6=(2y+a_1x+a_3)^2$. For a simple root $z$ modulo a good odd prime $q$, the Kummer character is the square class of $x-z$, using $F'(z)/4$ at the corresponding 2-torsion point. This follows from the divisor $2(z,0)-2(O)$ in completed-square coordinates, or the elementary chord product law. The factor 4 is a square. For each row below bit $j$ is 1 for nonsquare on point $j$, starting at bit 0 and appending the torsion point last when present. Independent rows force independence modulo 2, and dividing any free relation by its common power of 2 modulo torsion then proves independence over $\mathbb Z$.

| curve | triples $(q,z,\text{mask})$ | dimension |
|---|---|---:|
| 389 | (3,2,1), (11,3,3) | 2 |
| 433 | (3,1,2), (5,2,3) | 2 |
| A | (5,0,3), (5,1,2), (13,0,6) | 3 |
| B | (5,1,3), (7,2,2), (7,4,4) | 3 |
| 5077 | (5,0,5), (7,3,2), (7,5,1) | 3 |

**Upper bounds at prime conductor.** Let $K=\mathbb Q(z)$ be the cubic 2-division algebra, here a field. Use $z=2x$ on the 2-division roots for 389 and 5077 and $z=2/x$ for 433. The polynomials, Minkowski bounds rounded down with $\pi>3$, and relation counts are as follows.

| conductor | monic cubic | $r_1+r_2$ | primes above 2 | bound | odd degree-one generators | relation rank mod 2 | Selmer upper dimension |
|---|---|---:|---:|---:|---:|---:|---:|
| 389 | $z^3+2z^2-8z+2$ | 3 | 1 | 8 | 1 | 1 | 2 |
| 433 | $z^3+z+8$ | 2 | 2 | 12 | 3 | 3 | 2 |
| 5077 | $z^3-28z+50$ | 3 | 1 | 31 | 10 | 9 | 3 |

Rational-root tests and discriminants $4\Delta$ show irreducibility and maximality at odd primes. At 2 the repeated linear factor lifts to a residue $i$ with $4\nmid f(i)$, so Dedekind's criterion gives maximality there too. The number of primes above 2 is the number of distinct factors modulo 2, all linear here.

The standard 2-descent identification comes from $E[2]=\ker(\operatorname{Res}_{K/\mathbb Q}\mu_2\to\mu_2)$, split by the diagonal since the degree is odd. Thus Selmer injects into norm-square classes in $K^\times/K^{\times2}$. Their valuations above every odd prime are even. For good primes this follows from unramified Kummer or directly from the local representative $x-\theta$ for a root $\theta$ of the monic $F/4$. Negative $x$-valuation is even, and for integral $x$ only the matching simple linear prime can occur, with parity fixed by the norm. At the bad odd prime the discriminant has valuation one, so the algebra consists of a simple linear factor and a ramified quadratic factor with distinct residual roots between factors. Both residue degrees are one. Again at most one can contribute for integral $x$, and the norm gives even valuation. Local 2-torsion cases follow by continuity of Kummer on the local group, approximating by nontorsion points. This argument uses the original abscissa for local descent even when the field generator is reciprocal.

Invert 2 and put $g=\#\{\mathfrak p\mid2\}$. The classes of even outside valuations map onto the 2-torsion of the localized class group by halving their principal divisors, with kernel the localized units modulo squares. Dirichlet's unit theorem gives kernel dimension $r_1+r_2+g$. The norm image is exactly the two dimensions generated by $-1,2$ since both are rational units after localization and have odd extension degree. Consequently
\[
 \dim\mathrm{Sel}_2\le r_1+r_2+g-2+
       \dim_{\mathbb F_2}\mathrm{Cl}(\mathcal O_K[1/2])/2.
\]
Here equality of dimensions of the class group's 2-kernel and mod-2 quotient follows by counting.

Minkowski gives representatives of norm at most $(6/27)(4/\pi)^{r_2}\sqrt{|4\Delta|}$. Odd primes in range are unramified. It suffices to use degree-one primes, since inert ideals are principal and a degree-two prime is inverse to its degree-one companion. Enumerate roots $u$ mod $q$ and columns $(q,z-u)$. For $a+bz+cz^2$ with $-5\le a,b\le5$, $0\le c\le2$, compute its norm by the multiplication determinant. When the odd norm part is squarefree and equals the product of the primes for the vanishing columns, their incidence vector is a principal relation after localization. Gaussian elimination gives the ranks in the table, requiring no claim that all relations have been found. For example at 5077 a set of nine witnesses $(a,b,c)$ is
\[
 (-1,-1,0),(1,-1,0),(-1,-2,1),(3,-2,0),(3,-1,0),
 (-3,-3,1),(-1,-3,1),(4,-3,0),(5,-4,0).
\]
The computed upper bounds match every lower bound.

**Upper bounds for 2454.** Put $Y=4(2y+x)$ and $X=4x$ on A, $X=4x+5$ on B. The equations become
\[
 Y^2=X(X^2+5X-96),\quad
 Y^2=X(X^2-10X+409).
\]
These are the two standard 2-isogeny models, since $5^2-4(-96)=409$. In each descent the possible $X$ square classes are supported on the sign and primes dividing the constant inside parentheses. Indeed for negative valuation the cubic leading term dominates, and for positive valuation outside that support the quadratic factor is a unit. The special kernel point uses the constant itself. On the second model the quadratic is strictly positive and 409 is prime. Thus the two isogeny Selmer dimensions sum to at most $3+1=4$. For either orientation $\varphi$ the exact sequence
\[
 0\to E'(\mathbb Q)[\hat\varphi]/\varphi E(\mathbb Q)[2]
 \to\mathrm{Sel}_\varphi(E)\to\mathrm{Sel}_2(E)
 \to\mathrm{Sel}_{\hat\varphi}(E')
\]
has first term of dimension 1 by the torsion check. Exactness through the middle follows by the isogeny Kummer diagram, with no surjectivity assumption at the right. Hence both 2-Selmer dimensions are at most 3.

The Kummer lower bounds exhaust the Selmer upper bounds. Therefore the listed free ranks are exact, the displayed generators are saturated at 2, and $X[2]=0$. Any nonzero 2-primary torsion would have an element of order 2, proving the asserted vanishing. **This is an arithmetic certificate independent of a formula for $c_r$.**

For completeness the *inputs* for the jump in §4 can be certified without recognizing a real number numerically. The normalized map between these two scaled models has
\[
 X'=X+5-96/X,\qquad Y'=Y(1+96/X^2).
\]
It takes the displayed A points to the displayed B points, in order, and preserves $dX/(2Y)$, the same constant multiple of the original minimal differential on each side. Since B has negative discriminant its real locus is connected, so the real map is onto with kernel of size 2. Integration gives $2\Omega_B=\Omega_A$. The image contains a 2-saturated free sublattice by the certificates above. The free cokernel is killed by 2 by the dual isogeny, hence trivial. This supplies the exact $j$ and $w$ used in §4.

## 7. Modular symbols and heights at the tested primes

### 7.1 Two different derivatives

Let $f$ be the normalized weight-two newform. Mellin inversion gives
\[
 (2\pi)^{-s}\Gamma(s)L(f,s)=\int_0^\infty f(iy)y^{s-1}dy.
\]
Cusp decay at both ends allows differentiation. At order $r$ with all lower derivatives zero,
\[
 c_r=\frac{2\pi}{r!}\int_0^\infty f(iy)(\log y)^r\,dy.
\]
The unweighted integral is a cusp path. Manin–Drinfeld, modular parametrization and period comparison give its plus part in a rational period line with controlled denominators. The log-weighted integral has an extra varying factor. Under a fractional linear change the logarithm of imaginary part acquires $-2\log|cz+d|$. It therefore does not satisfy the same constant-coefficient path relations by that argument. Descriptions using iterated integrals would still need a comparison with $\det H_\infty$. Nothing here proves that these periods are independent or transcendental.

The cyclotomic derivative instead inserts powers of a **$p$-adic logarithm of residue classes** in a measure built from twisted central values. Even full integrality of the modular symbols does not identify these two derivatives. A rational leading-term class with compatible real and $p$-adic realizations would explain the cancellation. Giving its $p$-adic component alone leaves the real comparison missing.

### 7.2 Exact ordinary height test

Use the good ordinary cyclotomic sigma-height convention
\[
 H(P)=-\frac{2}{m^2}\log_p\!\left(\frac{\sigma_p(mP)}{D(mP)}\right),
 \quad x(mP)=A/D^2,\quad D>0,\quad
 H(P,Q)=(H(P+Q)-H(P)-H(Q))/2 .
\]
Here $m$ kills the component images at bad primes and reduces the point to the identity at $p$. The Mazur–Tate sigma-height construction, integrality of the ordinary sigma function, and quadraticity are inputs. Changing conventions for the sign or the factor 2 changes unit residues at 7. All valuation statements here use $p=7$. The test uses the minimal equations above, $m=\operatorname{lcm}(\#E(\mathbb F_7),c_\ell:\ell\mid N)$, prime to 7 in every case.

For $t_0=-x/y$ at $mP$, the integral odd sigma under formal inversion has expansion $\sigma_p(t_0)=t_0+(a_1/2)t_0^2+O(t_0^3)$, since inversion is $-t_0-a_1t_0^2+O(t_0^3)$ and the leading coefficient is 1. Also $v_p(t_0)=v_p(D)\ge1$. Hence the rational unit
\[
 u=(t_0/D)(1+a_1t_0/2)
\]
suffices modulo $p^2$. For a unit $\log_p(u)/p\equiv(u^{p-1}-1)/(p(p-1))\bmod p$ by the log series, using the representative modulo $p^2$ before division. This proves the precision claimed without evaluating a transcendental function by floating point. Addition, multiplication and denominators in the verifier are exact. It also checks doubling separately.

| curve | $a_7$ | $m$ | $H/7\bmod7$ on displayed points | determinant mod 7 |
|---|---:|---:|---|---:|
| 389 | −5 | 13 | $((0,6),(6,5))$ | 6 |
| 433 | −3 | 11 | $((4,2),(2,6))$ | 6 |
| A | −4 | 12 | $((5,6),(6,0))$ | 6 |
| B | −4 | 12 | $((3,5),(5,0))$ | 3 |
| 5077 | −4 | 12 | $((4,0,5),(0,5,6),(5,6,3))$ | 1 |

All global entries on the full lattice lie in $7\mathbb Z_7$ by the same $m$ and polarization. A change-of-lattice determinant multiplies by the square of the index, so the unit residues force saturation at 7 as well as $v_7(\operatorname{Reg}_7)=r$ in this convention. For the 2454 pair $3\equiv4\cdot6\bmod7$ agrees with the independent regulator ratio. No real height was converted into a $p$-adic one.

### 7.3 Independent finite modular-symbol calculation

Assume the complex central value is zero, as follows from the rank-equality input for these examples. The finite calculation imposes this relation explicitly. It uses no leading-term approximation. Here are the other classical inputs in the interpretation of the residue computation.

1. Modularity, Manin's presentation of cusp paths and the Hecke eigenrelations for the form. The plus symbol is the real part of $2\pi i\int f(z)dz$ divided by the real period, up to an irrelevant sign or factor of 2.
2. To transfer **primitive** residues to Néron normalization use the good-prime unit assertion for the Manin constant of the optimal quotient ($p>2$, $p\nmid N$, the classical Manin-constant bound), connected kernel of that quotient, and Manin–Drinfeld. These are inputs, not results of the matrix calculation. One can keep the primitive result independently if one declines this comparison.

Here is the unit argument in detail. At every test prime a good $q\ne p$ in the table below has $a_q^2-4q$ nonsquare mod $p$. Thus the residual representation has no rational invariant line, by the Frobenius characteristic polynomial. This holds throughout the isogeny class since the good traces are common. A minimal-degree map from the optimal curve to the model then has degree prime to $p$. Otherwise the kernel meets the $p$-torsion nontrivially, contains all of it by irreducibility and allows factoring out $[p]$. Such a prime-to-$p$ isogeny changes the integral differential and real period by $p$-units by the dual map and real component formula. At squarefree level every cusp is rational, hence cusp differences map to rational torsion, of order prime to $p$ by irreducibility. Cusp path periods therefore have no $p$ denominator after the stated Manin-constant comparison. Conversely the map on integral homology onto the optimal elliptic curve is surjective by connected kernel. A real cycle lifts, giving a plus period which is a unit after normalization (the possible component factor divides 2). Decomposing that cycle into Manin paths proves primitivity. Thus the reduction is nonzero, and determining its line suffices to test vanishing and valuations, though it does not determine the unit scalar.

**Algorithm.** Represent the oriented edge $\{b/d,a/c\}$ with $ad-bc=1$ by $[c:d]\in\mathbb P^1(\mathbb Z/N)$. Use Chinese remaindering at squarefree $N$. Impose over $\mathbb F_p$
\[
 v(c,d)+v(d,-c)=0,\quad
 v(c,d)+v(d,-c-d)+v(-c-d,c)=0,\quad
 v(c,d)=v(-c,d),\quad v(0,1)=0.
\]
The first two relations are reversal and the triangle, the third is plus symmetry and the fourth central vanishing. To impose Hecke eigenvalues sum the paths transformed by $z\mapsto(z+j)/\ell$ for $0\le j<\ell$, adding $z\mapsto\ell z$ only for $\ell\nmid N$. Decompose endpoints by continued fractions; the difference of the two paths from infinity is the desired edge. At bad multiplicative $\ell$ the eigenvalue is $+1$ split, $-1$ nonsplit. At 2 the code counts the affine points of the given cubic directly, including the node for a bad fiber. Partial eigenrelations suffice as soon as the solution space is a line, since the genuine primitive symbol belongs to it. The initial dimensions are 32, 35, 413, 422. At levels 389, 433 and 5077 the operator at 2 suffices. At 2454 the dimensions after the operators at 2, 3 and 5 are 68, 16, 1. This holds at both tested primes for each level. After solving, the verifier checks the Manin and selected Hecke relations on every edge, including those skipped in elimination.

Write $\phi(a/m)$ for the resulting symbol from infinity with the one free coordinate set to 1. For $a$ a unit mod $p^2$ put
\[
 z(a)=\frac{a^{p-1}-1}{p(p-1)}\bmod p,\qquad
 W_k=\sum_{a\in(\mathbb Z/p^2)^\times}\binom{z(a)}k\,\mu(a).
\]
Use integer representatives $0\le z(a)<p$. This is the discrete cyclotomic coordinate for generator $1+p$ by the binomial theorem. At ordinary $p$ let $\alpha$ be the unit root of $X^2-a_pX+p$, so $\bar\alpha=a_p\bmod p$. Use
\[
 \mu(a)=\bar\alpha^{-2}\phi(a/p^2)-\bar\alpha^{-3}\phi(a/p).
\]
The Hecke distribution relation gives the unit-root measure. The verifier also checks the relation at every $a/p$ with $1\le a<p$. Since $(1+T)^p=1+T^p\bmod p$, the level $p^2$ values give the ordinary trivial-character branch modulo $(p,T^p)$, with $T=(1+p)^{s-1}-1$. At supersingular $p$ use **only** $\mu(a)=\phi(a/p^2)$, the raw finite Mazur–Tate sum. It is not the ordinary distribution or a signed leading coefficient.

| level | ordinary $p=7$ witness $q$ | $W_0,\ldots,W_6$ mod 7 | supersingular $p$ | witness $q$ | first seven raw residues mod $p$ |
|---|---:|---|---:|---:|---|
| 389 | 3 | 0,0,2,4,1,6,3 | 107 | 5 | 0,0,64,30,33,59,92 |
| 433 | 3 | 0,0,1,2,2,1,3 | 89 | 7 | 0,0,36,41,44,35,68 |
| 2454 | 5 | 0,0,2,2,2,0,6 | 13 | 11 | 0,0,12,11,12,0,7 |
| 5077 | 5 | 0,0,0,6,5,5,6 | 37 | 11 | 0,0,0,2,6,18,26 |

The primitive scale varies between rows. In the ordinary cases $[T^r]\mathcal L_p$ is a unit under the inputs above. Reduction of lower coefficients to zero alone gives divisibility by 7, **not** their exact vanishing. The order in characteristic zero is at most $r$. If an independent lower bound $r$ is supplied, the order is exactly $r$.

### 7.4 What the $p$-adic conjecture would predict

With the ordinary normalization interpolating $(1-\alpha^{-1})^2L(E,1)/\Omega$ at the trivial character, use the corresponding height convention for Schneider's ordinary formula. Up to convention units at 7 the prediction in the $T$ coordinate is
\[
 [T^r]\mathcal L_p \ \sim_{\mathbb Z_p^\times}\
 (1-\alpha^{-1})^2\,\frac{\operatorname{Reg}_p}{\log_p(1+p)^r}\,A
\]
with order $r$ for nondegenerate heights and finite primary Sha. The factorial has already been divided out. For odd good ordinary $p$, $v_p(1-\alpha^{-1})=v_p(\#E(\mathbb F_p))$ since the other root has positive valuation. At 7 this is zero in all rows, $B_7=0$ and the normalized regulator is a unit. Thus the ordinary valuation formula **would force $X[7^\infty]=0$** in these cases. This implication is a test of the conjectural formula. Neither the 2-descent nor the mod-7 symbol calculation alone proves that conclusion.

At the chosen supersingular primes $a_p=0$ by direct point count. In the convention $F$ has characteristic polynomial $X^2+1/p$, hence a basis model $\left(\begin{smallmatrix}0&-1/p\\1&0\end{smallmatrix}\right)$. Both slopes are $-1/2$ and $\det((1-F)^2)=(1+1/p)^2$ has valuation $-2$. The Perrin-Riou formulation involves a crystalline vector and a vector regulator (or a compatible signed formulation with logarithmic conversion). The determinant is a check on the two-dimensional Euler operator. Assigning $-2$ to either vector coordinate would be erroneous. The raw finite sums above do not evaluate that regulator. Split multiplicative exceptional zeros are outside these good-prime tests.

## 8. The remaining comparison stated as a local obstruction

Suppose rationality gives $Q\in\mathbb Q^\times$ and an ordinary nondegenerate leading term gives a scalar
\[
 U_p=\frac{[T^r]\mathcal L_p\,\log_p(1+p)^r}
 {(1-\alpha^{-1})^2\operatorname{Reg}_p}.
\]
Then, wherever defined,
\[
 v_p(Q)-B_p-x_p
   = v_p(Q/U_p)+\big(v_p(U_p)-B_p-x_p\big).
\]
The second summand is the ordinary arithmetic leading-term problem. The first is a **mixed comparison of realizations**. Even exact control of the second for every ordinary prime leaves the first, the other reduction types and rational descent. Realizations known only up to independent units suffice for valuation comparisons once descent is proved. In contrast, the function-field cofactor is already rational and appears in both calculations, with the one characteristic correction explicitly measured in §2.

A useful diagnostic for a proposed bridge is to ask where it supplies an integral generator rather than a real isomorphism of lines. Rescaling the real vector by a positive factor leaves the abstract finite Selmer data, real height map and $p$-adic symbol computations unchanged. This is a statement about the listed data in isolation. It is not a construction of another normalized elliptic $L$-function. No claim of impossibility of a higher-rank Gross–Zagier type identity follows from it.

## 9. Verification and handoff

The independent verifier uses integers and rational arithmetic only, explicit failing checks that survive optimization, and no database, network or imports from the earlier verifier. Besides the actual curves it tests fixed-group calculations through $I_{512}$, additive types, all 15 torsion groups, six alternating planes and 3,528 synthetic Selmer layers. Simulated jumps, correction terms and polynomial examples are algebra tests, not extra observed elliptic curves. The proof for arbitrary $n$ and arbitrary towers is in §§4–5.

Run from the stage directory as follows.

~~~sh
cd work
for i in 1 2 3
do
  PYTHONHASHSEED=$i python3 -OO bsd_valuation_exact.py > "check-$i.txt" || exit 1
done
cmp check-1.txt check-2.txt && cmp check-1.txt check-3.txt
sha256sum check-*.txt
cd formal
lake build --wfail
lake env leanchecker -v Valuation
lake env leanchecker --fresh Valuation
~~~

Three optimized runs with distinct hash seeds passed both byte comparisons. Each output had SHA-256
~~~text
cc346496264e28c17412fdbf8e83b0e667fdc34d65452877850fc6d27379a311
~~~
The verifier source had SHA-256
~~~text
d091e310dc84a53091c4f6d638deadcec4d17bf2ec28682341a82d9d48c2441c
~~~
One output is retained as [the validation record](work/check-1.txt).

The scratch module builds with Lean 4.36.0, only Init and warning-as-error. Both named kernel replays passed. It formalizes the paired-list square order, step and plateau, monotone widths, bounded tail and unbounded example, index and valuation identities, isogeny and twist parity, the three-degree Euler sum, slope balance, finite table envelopes and the elementary square interval. These are theorems of lists and integer arithmetic. It **does not** formalize elliptic curves, construct the Cassels–Tate pairing, prove the classification inputs, check the cubic ideal computations in Lean, or construct a comparison of cohomology theories. The arithmetic arguments use the named classical inputs and the finite checks above. No final-stage files were written or committed.

**Bottom line.** The arithmetic side at 2 is determined on all five models. The ordinary tests give two independent unit computations at 7 and a precise conditional consequence. Missing are the descent of the complex normalized derivative, its compatibility with integral local realizations and, at supersingular primes, an actual vector leading-term comparison. No new case of strong BSD is asserted.

