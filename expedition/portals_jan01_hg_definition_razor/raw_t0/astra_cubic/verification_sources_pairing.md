# Signed Cassels–Tate duality and divisors of degree one

**Source and application record, 29 December 2026.** This checks §§10.1–10.3 and 11.4 of the family manuscript where they concern duality, the two marked classes and passage to divisors, including the use of §9.5. The text checked has SHA-256 `5672E13C59FD780BC06238E4318F7569722B5DD6B033812744301E53720DFA54`. The conclusion of this check is the implication from the common final twist with (39) and the stated local conditions to the cycle used in input B.

| Entry | Claim and use |
| --- | --- |
| [CT-01](#ct-01) | Versions, corrections and internal dependencies |
| [CT-02](#ct-02) | Jacobian autoduality, norm and pullback in §10.1 |
| [CT-03](#ct-03) | Connected kernel, restricted polarization and skew adjoints in (31) |
| [CT-04](#ct-04) | Branch modules, marks and norm fibre in (32) |
| [CT-05](#ct-05) | Finite coefficient signs and local annihilators in (33)–(35) |
| [CT-06](#ct-06) | Isogeny Selmer comparison from (39) |
| [CT-07](#ct-07) | Global duality, finiteness and arithmetic action in §11.4 |
| [CT-08](#ct-08) | Finite group argument and vanishing in §11.4 |
| [CT-09](#ct-09) | From a rational Picard class to a divisor over the field |
| [CT-10](#ct-10) | Moving divisors, evaluation and trace in (30) and §11.4 |

## CT-01

**Hypotheses used from the manuscript.** The final pair of twists descends to a number field $K$, with $k=K(\mu_3)$ quadratic over it and involution $c$. The covers are smooth projective geometrically integral curves, cyclic of degree three over $k$, with quotient a projective line for $C$ and quotient $D$ for $Y$. Both covers ramify. The branch weights within each cover are uniform as in §§7 and 9. The second quotient has the point $p$ over $K$. All maps and branch divisors used below descend as in those sections, with $c$ inverting the chosen deck rotations. The twist parameters lie in $K^\times$.

The following inputs enter at distinct steps.

* §§10.2 and 11.3 give local points on both final curves at **every** place of $k$ and local degree-one classes on $Y$ of norm $p$. The latter condition puts the norm fibre in the Tate–Shafarevich group. The points will also eliminate the divisor descent obstructions.
* The [switching argument in §§10–11](selmer.md) must give (39) on these **same** twists. Its prime choices, parity changes and termination are upstream of this implication. [CT-05](#ct-05) treats the duality and signs used in those calculations.
* [SHA-05](sha.md#sha-05) supplies finiteness for the individual three-primary groups used in [CT-07](#ct-07). The proof below assumes that input. It supplies no separate proof of finiteness.
* §9.5 supplies the descended incidence (30) of degree $N$ and $3\nmid N[k:F]$. [CT-10](#ct-10) passes the resulting cycle to [CP-02](closed-point.md#cp-02).

**Published texts checked.** Page references below use the printed pagination.

* **ADT** is J. S. Milne, [*Arithmetic Duality Theorems*, second edition](https://www.jmilne.org/math/Books/ADTnot.pdf), BookSurge, 2006. The [edition history](https://www.jmilne.org/math/Books/adt.html) identifies the 1 July 2006 text with the one supplied for the paperback except for the copyright page. The [author's addendum and errata](https://www.jmilne.org/math/Books/add/ADT2006.pdf), revised 26 October 2025, discuss a correction at p. 46 concerning unramified points, the withdrawn general alternation claim at p. 82, and the unit condition at p. 91. Our local argument uses I.3.2 in characteristic zero. We take all places in I.§6 so the unit condition holds. [CT-07](#ct-07) uses odd-primary alternation and fixes the cochain sign in p. 79, footnote 14.
* **PS** is Bjorn Poonen and Michael Stoll, [*The Cassels–Tate pairing on polarized abelian varieties*](https://annals.math.princeton.edu/1999/150-3/p10), *Annals of Mathematics* (2) **150** (1999), no. 3, 1109–1149, [journal text read](https://www.emis.de/journals/Annals/150_3/poonen.pdf). [Poonen's remarks and errata](https://math.mit.edu/~poonen/papers/errata.pdf#page=3) correct the discussion of maximal divisible subgroups in §2. For a finite three-group both the divisible subgroup and the intersection of all multiples are zero, by taking its exponent. The [separate update on §11](https://math.mit.edu/~poonen/papers/errata.pdf#page=6) concerns surfaces over finite fields.
* **JV** is J. S. Milne, [*Jacobian Varieties*, Chapter VII of *Arithmetic Geometry*](https://www.jmilne.org/math/articles/1986c.pdf), G. Cornell and J. H. Silverman, eds., Springer, New York, 1986, pp. 167–212. The original printed statements were checked against the [author's errata](https://www.jmilne.org/math/articles/1986c.html) and [revision of 12 June 2021](https://www.jmilne.org/math/xnotes/JVs.pdf#page=21). The revisions leave Theorem 6.6 and the sign at the end of Summary 6.11 unchanged.

## CT-02

**Jacobian convention in §10.1.** Use [PS §2, pp. 1113–1114](https://www.emis.de/journals/Annals/150_3/poonen.pdf#page=5) for the Picard scheme, its components and the convention $\phi_L(x)=t_x^*L\otimes L^{-1}$. Here $t_x$ adds $x$. For a curve $Z$ write $J_Z=\operatorname{Pic}^0_{Z/k}$ and $\delta_Z:J_Z\to J_Z^\vee$ for the theta polarization. [PS §4, Corollary 4 and its proof, p. 1120](https://www.emis.de/journals/Annals/150_3/poonen.pdf#page=12) use the canonical theta divisor on $\operatorname{Pic}^{g-1}_{Z/k}$. It supplies the polarization without a rational choice of origin on this component.

Choose a geometric point $z$ and put $i_z(P)=[P-z]$. [JV Theorem 6.6, p. 186](https://www.jmilne.org/math/articles/1986c.pdf#page=20) and [Summary 6.11, p. 188](https://www.jmilne.org/math/articles/1986c.pdf#page=22) give the principal polarization and the precise sign
$$
                       i_z^*\delta_Z=-1.
$$
Here pullback is on degree-zero line bundles. These statements apply geometrically to each smooth projective connected curve. The identity is independent of $z$ since translation acts trivially on degree-zero line bundle classes on an abelian variety, also seen by restricting the Poincaré biextension in [CT-03](#ct-03). Thus the identification is Galois equivariant. No choice of a rational point on $Z$ is required.

For a finite map of our curves $f:Z\to Z_0$, the norm on classes $N_f$ is pushforward on divisors. Locally the map is finite flat, since a finite torsion-free module over a discrete valuation ring is free. The norm of a transition function is the determinant of multiplication by that function. Its valuation at a base point is the sum of the valuations upstairs times the residue degrees, by taking the length of the quotient for an integral function and using ratios in general. This gives the asserted divisor formula, including on principal divisors. In particular $N_f i_z=i_{f(z)} f$. Pulling back degree-zero line bundles in this identity gives
$$
            N_f^\vee\delta_{Z_0}=\delta_Z f^* .
$$
This proves the adjunction used for $\pi$. For an automorphism of a curve the adjoint of its action on the Jacobian is therefore its inverse. The statements descend since the polarizations and maps are canonical.

## CT-03

**Duality and the endomorphisms in (31).** [ADT I.§0, pp. 11–12](https://www.jmilne.org/math/Books/ADTnot.pdf#page=19) specifies Ext for commutative algebraic group schemes. [ADT I.3.1, pp. 40–41](https://www.jmilne.org/math/Books/ADTnot.pdf#page=48) identifies $\operatorname{Ext}^{r+1}(P,\mathbf G_m)$ with $H^r(P^\vee)$ over a perfect field for $r\geq0$ and $P$ an abelian variety. Here the cohomology is that of the field. In particular over $\bar k$ the first Ext is the geometric dual and the second vanishes. [ADT III, Appendix C, Example C.1, p. 317](https://www.jmilne.org/math/Books/ADTnot.pdf#page=325) gives the Poincaré sheaf, its symmetry between the dual factors and the two compatible extension structures. We use the corresponding bidual identification. A line bundle homomorphism $\phi_L$ is symmetric under it, as the bundle representing it on the square is $m^*L\otimes p_1^*L^{-1}\otimes p_2^*L^{-1}$ up to a constant line, with $m$ addition and $p_i$ the projections.

Write $J=J_Y$, $J_0=J_D$, $N_\pi=\pi_*$, $i:B\hookrightarrow J$ and $q:J\to A$. The identity $N_\pi\pi^*=[3]$ follows on divisors and implies surjectivity of $N_\pi$. Multiplication by three on an abelian variety in characteristic zero has invertible differential, hence finite kernel and full-dimensional closed image. If a nontrivial degree-zero class pulls back to zero, it has order three. Trivialize its cube over $\bar k$ and take the cyclic cover of its cube trivializations. This is étale and connected. A disconnected torsor of prime order over a connected curve would have a degree-one component and hence trivialize the line. On $Y$ the trivialization of the line can be rescaled by a constant to respect the chosen cube, so $\pi$ factors through that cover. The residual map would have degree one between smooth projective curves and be an isomorphism, contrary to ramification. Thus $\pi^*$ is injective, also as a group scheme since its kernel lies in the étale three-torsion.

Apply $\operatorname{Hom}(-,\mathbf G_m)$ over $\bar k$ to $0\to B\to J\to J_0\to0$. There are no nonzero characters of a connected proper abelian variety. Hence $\operatorname{Hom}(B,\mathbf G_m)$ injects into the kernel of $N_\pi^\vee$, which is zero by [CT-02](#ct-02). A nontrivial finite geometric component group would have a nonzero character. Thus $B$ is connected, and smooth since $N_\pi$ has surjective differential by $N_\pi\pi^*=[3]$. The next part of the same exact sequence gives
$$
 0\longrightarrow J_0^\vee\xrightarrow{N_\pi^\vee}J^\vee
 \xrightarrow{i^\vee} B^\vee\longrightarrow 0 .
$$
The maps descend. Consequently $A=J/\pi^*J_0$ identifies with $B^\vee$ by $q=i^\vee\delta_Y$. In particular $\psi=qi=i^\vee\delta_Y i$ is a symmetric polarization, since the ample theta bundle restricts to an ample bundle on $B$ geometrically. Its kernel is $\pi^*J_0[3]$. No principality of this restriction is used.

The divisor identity $1+\rho+\rho^2=\pi^*N_\pi$ includes ramification multiplicities. The right side vanishes on $B$ and induces zero on $A$. For $C$ it vanishes on $J_C$ because the quotient has zero Jacobian. Thus $\lambda=\rho-\rho^{-1}$ squares to $-3$ on these three varieties. On $J$ it kills $\pi^*J_0$ and lands in $B$, giving $i\varphi q=\lambda$. Now $\varphi\psi=\lambda_B$ and $\psi\varphi=\lambda_A$ are isogenies, as are both factors. The identity $\lambda^\vee\delta_Y=-\delta_Y\lambda$ from [CT-02](#ct-02) and $q^\vee=\delta_Y i$ give
$$
 \delta_Y i\varphi^\vee q=-\delta_Y i\varphi q .
$$
Therefore $\varphi^\vee=-\varphi$ and $\lambda_B^\vee=-\lambda_A$. On $J_C$ the same skew relation uses $\delta_C$. Conjugation fixes $i,q,\psi$ and inverts $\rho$, so it negates $\lambda$ and $\varphi$.

## CT-04

**Branch classes and norm fibre in §10.1.** Here is a direct proof of (32), avoiding an order comparison. Work geometrically with either cover and denote its ramification points by $P_i$, their images by $Q_i$, and their number by $j$. For the first cover take $J_0=0$. A class of $J$ maps into $\ker\varphi$ exactly when it is fixed by $\rho$. Indeed $\lambda x=0$ is equivalent to $\rho^2x=x$, hence to $\rho x=x$.

Every fixed geometric divisor class has an invariant divisor. If $\rho E-E=\operatorname{div}f$, the cyclic product of $f$ is a constant and can be made one by constant rescaling. Then $f=h/\rho h$ and $E+\operatorname{div}h$ is invariant. For this and the later use of Hilbert 90 the elementary argument is as follows. For a finite group of distinct field automorphisms and a multiplicative cocycle $f_\sigma$, take $h=\sum_\tau f_\tau\tau(u)\neq0$. Such $u$ exists by independence of the automorphisms. A shortest linear dependence would shorten by evaluating on $vu$ and subtracting one automorphism's value on $v$ times the relation on $u$, with $v$ separating two automorphisms. Then $\sigma h=h/f_\sigma$.

Outside the branch points the invariant orbits are pullbacks. An invariant divisor of degree zero can therefore be represented modulo degree-zero pullbacks by a degree-zero sum of the $P_i$, using $3P_1=\pi^*Q_1$ to adjust degrees. Multiples of three of differences vanish in the quotient. If a sum is a pullback plus a principal divisor, the function has invariant divisor and so is a deck eigenfunction. In a local eigenparameter at $P_i$ its leading term has character given by its valuation modulo three times the common nonzero branch weight. Thus its valuations agree modulo three. Conversely a nontrivial deck eigenfunction exists by diagonalizing the order-three action on the function field over the invariant field. Its divisor gives a nonzero constant residue relation after subtracting pullbacks and adjusting degrees. Since $3\mid j$, this proves exactly
$$
  M_j=\ker\!\left(\mathbf F_3^j\xrightarrow{\sum}\mathbf F_3\right)/
                   \mathbf F_3\mathbf1 .
$$
All maps use the actual branch labels. Deck transformations act trivially on these quotients, so twisting leaves the identifications unchanged.

A torsor with geometric base point $R$ has displacement cocycle $\sigma\mapsto \sigma R-R$, with a change of base point giving a coboundary. On $C$ take $R=P_1$ in $\operatorname{Pic}^1$. The resulting cocycle lies in $V=J_C[\lambda]$, and its image in $H^1(k,J_C)$ is the degree-one torsor, killed by $\lambda$ and hence by three. For $Y$ choose $q_1$ with $3q_1=[Q_1-p]$ and put
$$
 R=[P_1]-\pi^*q_1\in\operatorname{Pic}^1_{Y/k}(\bar k).
$$
Its norm is $[p]$. The fibre over $[p]$ is a torsor for $B$ since differences are exactly $\ker N_\pi$. Its class $\xi_p$ has cocycle $\sigma R-R$ in $B$. Applying $\psi$ removes the correction and gives the inclusion in $A$ of $\eta_Y(\sigma)=[\sigma P_1-P_1]\in T$. In $B$ the correction is essential. Moreover $3R-[\pi^*p]\in B(\bar k)$ has coboundary three times the displacement, so $3\xi_p=0$. The subgroup action of $c$ on each branch cohomology group fixes the marked class since replacing $P_1$ by $cP_1$ changes the cocycle by the coboundary of $[cP_1-P_1]$ in that branch module. This proves the plus assertion without requiring that $P_1$ be fixed.

## CT-05

**Coefficient and local signs in §§10.2–10.3.** Let $f:P\to Q$ be any of the isogenies used here, including $\lambda_B$, with kernel killed by three. Write Weil pairings additively. By the Ext description in [CT-03](#ct-03), the connecting map identifies characters of $\ker f$ with $\ker f^\vee$, giving the perfect evaluation $e_f$. For $g f=[3]$ and $f g=[3]$, it satisfies
$$
 e_f(x,g^\vee z)=e_{3,P}(x,z),\qquad x\in\ker f,\quad z\in P^\vee[3].
$$
Indeed compose the extension with $g$ by pullback, or apply naturality to the kernel inclusion in $P[3]$. Every element of $\ker f^\vee$ has this form by lifting it along $g^\vee$. Such $g$ exists because $[3]$ kills $\ker f$ and so factors through $f$. The multiplication pairing satisfies
$$
 e_{3,P^\vee}(z,x)=-e_{3,P}(x,z).
$$
In the Poincaré biextension, cubing a nonzero element over $(x,z)$ in the two group laws gives elements over $(0,z)$ and $(x,0)$. Using the identity sections gives two scalars. Their ratio is the character evaluation up to a common inversion. Indeed the pullback by $[3]$ of the extension at $z$ splits by cubing in the first law after normalizing the second cube to one. The choices of cube root give the same first cube. Evaluating this splitting on the kernel gives that ratio, and interchanging the factors reverses it. This also exhibits the usual Weil pairing used in [PS §12.2, pp. 1143–1144](https://www.emis.de/journals/Annals/150_3/poonen.pdf#page=35), where footnote 21 records a possible convention change.

Consequently $e_{f^\vee}(y,x)=-e_f(x,y)$ by writing $x=g u$, $y=g^\vee z$ with $u,z$ killed by three and using adjunction for the multiplication pairing. Also $e_{-f}=-e_f$ on the same kernels. With [CT-03](#ct-03), these identities give the following signs. The column for $c$ on coefficients uses $\mu_3\simeq\mathbf F_3$ by a fixed primitive root. In the last column one first takes the cup product into $\mu_3$, then the local invariant, and sums over places exchanged by $c$.

| Kernel | Coefficient form | Multiplier of $c$ on coefficients | Local form in degree one | Multiplier of $c$ after local invariant |
| --- | --- | --- | --- | --- |
| $U=\ker\psi$ | alternating | $-1$ | symmetric | $+1$ |
| $V=J_C[\lambda]$, $T=\ker\varphi$ | symmetric | $+1$ | alternating | $-1$ |

The minus on transposing a cup of two degree-one classes follows by taking the coboundary of their pointwise tensor. On $\mu_3$ the involution inverts values, and for $V,T$ it also negates the defining isogeny. The local invariant itself is fixed, as proved in [CT-07](#ct-07). For example on $T$ the two signs cancel on coefficients, while the local invariant retains the minus from the isogeny. The permutation dot product gives the same identification up to scalar. It is perfect on the augmentation quotient, and its endomorphism commutant for the full symmetric group is scalar since the minus line of each transposition is spanned by its two-label difference and these conjugate lines span. The full branch images are inputs of §§7 and 9.4. Deck transformations preserve the pairings by adjunction and commute with the isogenies.

For (33), $W$ and $W'$ are the kernels of $\lambda_B$ and its dual up to sign. Surjectivity of $\psi,\varphi$ gives both sequences by lifting kernel elements. Naturality for $e_{\varphi\psi}$ gives, for $u\in U$, $t\in T$ and $w\in W$, $w'\in W'$,
$$
 e_{\lambda_B}(u,w')=-e_\psi(u,\varphi w'),\qquad
 e_{\lambda_B}(w,t)=e_\varphi(\psi w,t).
$$
Thus if $G$ is upper Frobenius then $D_G$ and $E_G$ are transposes up to sign. Indeed one transfers $G-1$ to $G^{-1}-1$ on the opposite lift and then passes to coinvariants. The dual of the coinvariants is the invariant space by elementary linear algebra. At an inert prime $G=F^2$. Now $D_G$ preserves lower $F$ signs, $E_G$ reverses them because $\varphi$ changes sign, and $e_\psi$ pairs opposite signs. So the rank of $D_G$ on sign $\epsilon$ equals that of $E_G$ on sign $-\epsilon$. This uses the sign decomposition on invariants and coinvariants for $G$, where $F^2=1$, and requires no semisimplicity on the full module.

**Local annihilators.** At every finite completion $L=k_v$ use [ADT I.2.1, pp. 26–27](https://www.jmilne.org/math/Books/ADTnot.pdf#page=34) for $M=(\ker f)(\bar L)$ and [ADT I.3.2 and I.3.4, pp. 41–43](https://www.jmilne.org/math/Books/ADTnot.pdf#page=49) for $P/L$. The field is nonarchimedean local of characteristic zero, including at places over three. The finite module $M$ is killed by three. Thus the pairing of $H^1(L,M)$ and $H^1(L,M^D)$ is perfect, as is the pairing of $H^1(L,P)$ and $P^\vee(L)$ in the sense of Pontryagin duality. Here $M^D$ means its geometric characters with Galois action. For the first statement use [ADT I.0.16–0.18, pp. 11–12](https://www.jmilne.org/math/Books/ADTnot.pdf#page=19). An extension of $M$ by $\bar L^\times$ splits over $\bar L$ since roots of all orders exist there. The Galois differences of a splitting give the representing class in $H^1(L,M^D)$, and the connecting operation on a cocycle in $M$ is cup with that class.

More explicitly, restrict the extension representing $a\in P^\vee(L)$ to $M$. Its class is the Kummer of $a$ for $f^\vee$, up to the common sign of the connecting convention. Indeed a geometric splitting over $M$ lets one quotient by its image and obtain an extension of $Q$. Conversely a lift of $a$ to $Q^\vee$ supplies a splitting by pulling back that extension. The possible splittings differ by exactly the characters of $M$. Hence the annihilator of the dual Kummer image consists of the classes mapping to zero in $H^1(L,P)$, which by exactness is the Kummer image for $f$. In the three cases of the table $f^\vee$ identifies with $f$ or $-f$ and the two conditions agree. At complex places $H^1$ is zero and $k$ has no real places. All assertions survive scalar twisting since the dual maps and the isogeny pairings are compatible with the deck action.

## CT-06

**Exact use of (39).** For an isogeny $f:P\to Q$ over $k$, write $\operatorname{Sha}(P)=\ker(H^1(k,P)\to\prod_v H^1(k_v,P))$. The group $\operatorname{Sha}(P)[f]$ denotes the kernel of the induced map to $\operatorname{Sha}(Q)$. With local Kummer conditions the sequence
$$
 0\longrightarrow Q(k)/fP(k)\longrightarrow
 \operatorname{Sel}_f(P/k)\longrightarrow\operatorname{Sha}(P)[f]\longrightarrow0
$$
is exact. In fact the sequence on geometric points has kernel $P[f]$ and is surjective. Its cohomology sequence identifies the image of $H^1(k,P[f])$ with the kernel of $f$ in $H^1(k,P)$, and a lift lies locally in the Kummer image precisely when the local image in $H^1(k_v,P)$ is zero. This also proves the Selmer assertion for the marks in [CT-04](#ct-04), using the local points and the norm condition. In particular the class tested by $\operatorname{Sel}_\varphi(A/k)$ is $\psi_*\xi_p$.

Write $X(P)=\operatorname{Sha}(P)[3^\infty]$. By (39) we get
$$
 \dim_{\mathbf F_3}X(J_C)[\lambda]\leq1,\qquad
 \dim_{\mathbf F_3}X(A)[\varphi]\leq1,\qquad
 \ker(\psi_*:X(B)\to X(A))=0 .
$$
This requires only upper bounds on the first two Selmer dimensions. The pushforward is written with a subscript when needed to distinguish it from the isogeny.

## CT-07

**Cassels–Tate pairing in §11.4.** The precise duality input is [ADT I.6.13(a), p. 82](https://www.jmilne.org/math/Books/ADTnot.pdf#page=90), equivalently [I.6.26(a), p. 92](https://www.jmilne.org/math/Books/ADTnot.pdf#page=100) here. Take Milne's field to be $k$, his $S$ to consist of all places, and $m=3$. The conditions at [I.§6, pp. 72–73](https://www.jmilne.org/math/Books/ADTnot.pdf#page=80) hold for every abelian variety in use, including at places of bad reduction. In particular $m$ is a unit in the ring of $S$-integers, which is $k$. The notation $(m)$ here gives the full primary component, as distinct from the elements killed by $m$. The two kernels of
$$
 \langle\ ,\ \rangle_P:X(P)\times X(P^\vee)
       \longrightarrow (\mathbf Q/\mathbf Z)[3^\infty]
       \simeq\mathbf Q_3/\mathbf Z_3
$$
are the respective maximal divisible subgroups. [ADT I.6.10(a), p. 79](https://www.jmilne.org/math/Books/ADTnot.pdf#page=87) gives isogeny adjunction $\langle f x,y\rangle_Q=\langle x,f^\vee y\rangle_P$.

**Finiteness consumers.** Use [SHA-05](sha.md#sha-05) only on $J_C,B,A$ over $k$ for the single final twist. It makes both kernels zero. A finite abelian three-group and its character dual into $\mathbf Q_3/\mathbf Z_3$ have the same order, as seen on cyclic summands. The two injections into duals are therefore bijections. In particular $X(A)$ and $X(B)$ have equal size. Thus the injection $\psi_*$ in [CT-06](#ct-06) is an isomorphism. The finite groups themselves will be used again in [CT-08](#ct-08). No bound on the exponent, uniform finiteness over twists or finiteness at other primes is needed.

**Alternation.** For $(P,\delta)=(J_C,\delta_C)$ and $(B,\psi)$ form
$$
                      b_P(x,y)=\langle x,\delta_*y\rangle_P .
$$
Both are perfect by the preceding paragraph. Both $\delta$ arise from Galois-invariant geometric Néron–Severi classes by [CT-02](#ct-02) and [CT-03](#ct-03). Thus [PS Theorem 5 and Corollary 6, pp. 1120–1122](https://www.emis.de/journals/Annals/150_3/poonen.pdf#page=12) give antisymmetry. The hypotheses allow any invariant geometric Néron–Severi class on an abelian variety over a global field, including this restricted polarization. Hence $2b_P(x,x)=0$. Its values have three-power order, so $b_P(x,x)=0$. This use avoids any requirement for a rational theta divisor on the abelian variety itself.

There is also a direct check using only ADT. The Poincaré line on $P\times P^\vee$ pulled back by $(1,\delta)$ is a line bundle over $k$. Translating by $z$ and dividing by the original bundle yields the two cross terms of the biextension, with class $\delta z+\delta^\vee z=2\delta z$. A rational section at the generic point supplies a divisor over $k$. [ADT I.6.10(b), p. 79](https://www.jmilne.org/math/Books/ADTnot.pdf#page=87) applied to this divisor gives $2b_P(x,x)=0$. The divisor translation convention there negates the homomorphism of PS, with unchanged vanishing.

**Sign and field action.** [ADT I.6.9, pp. 78–79](https://www.jmilne.org/math/Books/ADTnot.pdf#page=86) uses a Weil-pairing construction at finite level. For the precise cochain sign use [PS §12.2, pp. 1143–1144](https://www.emis.de/journals/Annals/150_3/poonen.pdf#page=35). [PS §12.3, Propositions 31–34, pp. 1144–1147](https://www.emis.de/journals/Annals/150_3/poonen.pdf#page=36) identify it with the homogeneous-space pairing in Theorem 5. The orders here are prime to the characteristic and one may use a Poincaré divisor on $P\times P^\vee$ by taking a rational section of the Poincaré line. To check the convention, take $n=3^r$ killing both entries, represent their lifts by cocycles $\tau,\tau'$ in the respective $n$-torsion groups and take a global $n^2$-torsion cochain $\sigma$ with $n\sigma=\tau$. A local Kummer lift $\rho_v$ is a cocycle with $n\rho_v=\tau_v$. With $d\varepsilon=d\sigma\cup\tau'$ using the Weil pairing, the local expression is
$$
             (\sigma_v-\rho_v)\cup\tau'_v-\varepsilon_v .
$$
Such an $\varepsilon$ exists by [ADT I.4.21, p. 66](https://www.jmilne.org/math/Books/ADTnot.pdf#page=74) with all places, for $\mathbf G_m$ in degree three. Taking the coboundary verifies the relative sign. This resolves the lift order in ADT p. 79, footnote 14 and its adjacent display. Inverting the Weil pairing changes the whole bilinear form by one sign and leaves all identities used here valid.

For varieties over $K$, transport this construction by an extension of $c$ to the algebraic closure. This permutes the places and carries each cocycle, lift and primitive to a valid choice for the transported arguments. The Weil pairing is equivariant **with its values in roots of unity**. The transported Brauer invariant is unchanged. Indeed [ADT I.1.6(a)–(b), p. 19](https://www.jmilne.org/math/Books/ADTnot.pdf#page=27) constructs it using inflation from the unramified extension, the normalized valuation, the connecting isomorphism and evaluation on residue Frobenius. Each commutes with the isomorphism $k_v\simeq k_{cv}$. Complex places contribute zero. Therefore $\langle cx,cy\rangle_P=\langle x,y\rangle_P$, and $b_P$ is preserved because $\delta$ descends. The involution on cohomology is well-defined since changing the chosen extension by an element of the absolute Galois group acts trivially on its cohomology. In degree one this follows by substituting the cocycle identity into conjugation, which changes a cocycle by a coboundary.

Finally $\lambda^\vee\delta_C=-\delta_C\lambda$ and $\lambda_B^\vee\psi=-\lambda_A\psi=-\psi\lambda_B$ by [CT-03](#ct-03). Isogeny adjunction now gives $b_P(lx,y)=-b_P(x,ly)$ for $l=\lambda$ or $\lambda_B$, respectively. The change of sign of the local cup forms for $V,T$ in [CT-05](#ct-05) comes from the skew isogeny used there. The global forms here use the $K$-defined polarizations.

## CT-08

**Vanishing in §11.4.** We give a proof needing only finite group arithmetic. On $H=X(J_C)$ take $l=\lambda$. On $H=X(B)$ take $l=\lambda_B$. Since $\psi_*$ identifies $X(B)$ with $X(A)$ and $\varphi\psi=\lambda_B$, it identifies $X(B)[\lambda_B]$ with $X(A)[\varphi]$. In both cases [CT-06](#ct-06) yields $\dim_{\mathbf F_3}H[l]\leq1$, [CT-03](#ct-03) gives $l^2=-3$ and $cl=-lc$, and [CT-07](#ct-07) supplies the required perfect alternating form.

Suppose $H\ne0$. Then $l$ is nilpotent since $H$ is a finite three-group. The kernel and cokernel of $l$ have the same size. Thus $H/lH$ has order three. Take a generator there and lift to $x\in H$ of the same $c$-sign $\epsilon$ by applying $(1+\epsilon c)/2$ to any lift. Division by two is defined on $H$. Since $H=\mathbf Zx+lH$, iteration shows that $H$ is generated by the $l^i x$. Choose $h$ minimal with $l^h x=0$ and set $z=l^{h-1}x\ne0$. Skew adjunction makes $z$ orthogonal to $lH$. If $h$ is even, $z$ and $x$ have opposite signs, so invariance gives $b_P(z,x)=-b_P(z,x)$ and the value is zero. If $h$ is odd, $l^{h-1}$ is self-adjoint, so $b_P(z,x)=b_P(x,z)$ and antisymmetry again gives zero. Thus $z$ lies in the radical, a contradiction. This proves the finite-module conclusion without a structure theorem for modules over a ramified discrete valuation ring.

We obtain $X(J_C)=X(B)=X(A)=0$. The two locally trivial torsors of [CT-04](#ct-04) are killed by three, so both are trivial. Equivalently a base point can be corrected by a geometric point of the acting abelian variety to make it Galois fixed. We have $k$-rational points of $\operatorname{Pic}^1_{C/k}$ and $\operatorname{Pic}^1_{Y/k}$, with the latter of norm $[p]$.

## CT-09

**Actual degree-one divisors in §11.4.** For $Z=C$ or $Y$, [PS §2, pp. 1113–1114](https://www.emis.de/journals/Annals/150_3/poonen.pdf#page=5) distinguishes a $k$-point of the degree-one Picard scheme from a divisor class represented over $k$. [PS §7, equation (7), p. 1124](https://www.emis.de/journals/Annals/150_3/poonen.pdf#page=16) gives the obstruction in $H^2(k,\bar k^\times)$. The relevant injectivity
$$
 H^2(k,\bar k^\times)\ \longrightarrow\
                  \prod_v H^2(k_v,\bar k_v^\times)
$$
follows directly from [ADT I.4.20(a), p. 65](https://www.jmilne.org/math/Books/ADTnot.pdf#page=73). Use all places and the trivial module $\mathbf Z$, finitely generated with torsion of order one and geometric dual $\bar k^\times$. The kernel is dual to the everywhere locally trivial subgroup of $H^1(k,\mathbf Z)$, itself zero because a continuous homomorphism from a profinite group to discrete $\mathbf Z$ has finite image.

For an explicit check, represent the fixed class by a geometric divisor $E$. Choose rational functions $f_\sigma$ with $\operatorname{div}(f_\sigma)=\sigma E-E$. The choices can be made continuous by working over a finite Galois extension containing the support and functions for the finitely many conjugates. The factors
$$
              f_\sigma\,\sigma(f_\tau)/f_{\sigma\tau}
$$
are constants because $Z$ is geometrically integral and projective. They are the descent obstruction, computed by composing the isomorphisms $\mathcal O(\sigma E)\to\mathcal O(E)$ given by multiplication by $f_\sigma$. At a local point of $Z$ these isomorphisms restrict to the fibres of a single geometric line and its conjugates. Choosing a basis turns the factors into a scalar coboundary. This argument works even if the point lies in the support of $E$. As local points exist everywhere, injectivity above shows the factors form a global coboundary.

Rescale the functions by constants so that they form a cocycle, enlarging the finite Galois extension as needed. The argument of [CT-04](#ct-04) gives $f_\sigma=h/\sigma h$ in the function field, so $E+\operatorname{div}h$ is Galois invariant. In characteristic zero each geometric orbit is the base change of a closed point with multiplicity one. Hence this is the base change of an actual divisor on $Z$ over $k$, still of degree one. Coefficients may be negative.

## CT-10

**Using the divisors in (30) and §11.4.** Move the divisor on $Y$ away from the finite complement of the evaluation open. An affine neighbourhood of these points is obtained using a hyperplane missing them in a projective embedding, possible since $k$ is infinite. For each excluded closed point choose a function with order one there and order zero at the others. In the affine coordinate ring use the Chinese remainder theorem with a nonzero class in $\mathfrak m/\mathfrak m^2$ at that point and value one at the others. Smoothness of the curve identifies this condition with order one. Multiply the functions to the powers opposite to the unwanted coefficients and add the resulting principal divisor. This preserves degree, since the zeros and poles of a nonconstant function are fibres of the same finite map to the line and have equal total degree.

For closed points of degrees $d,e$ the exterior product has total degree $de$, by dimension of the tensor product of the residue fields. On the permitted open the finite étale incidence in (30) multiplies each degree by $N$. Evaluation to $X_k$ preserves total degree when each image point is weighted by the degree of the residue field extension. Extending linearly gives a zero-cycle of degree $N$ on $X_k$. Pushing it to $X$ over $F$ multiplies that degree by $[k:F]$. Since $3\nmid N[k:F]$, some closed point in the support has degree prime to three. The final implication to $X(F)\ne\varnothing$ is [CP-02](closed-point.md#cp-02).

This proves the stated implication for the audited text, subject to the upstream hypotheses in [CT-01](#ct-01). No source-access question remains for the duality or divisor-descent statements used here.
