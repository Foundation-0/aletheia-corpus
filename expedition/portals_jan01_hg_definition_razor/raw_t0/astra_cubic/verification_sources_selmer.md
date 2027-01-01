# Selmer groups and simultaneous scalar changes

**Source and application record, 29 December 2026.** This checks §§10.1–10.3 and §§11.1–11.3 of *family-proof.md*, SHA-256 `5672E13C59FD780BC06238E4318F7569722B5DD6B033812744301E53720DFA54`. It also gives the order formula used in §10.4 and the Kummer implications used in §11.4. See [the exceptional fibre calculation](cusp.md) and [the signed Cassels–Tate argument](pairing.md) for the other source checks. This record follows [Protocol A, edition 2, December amendment](https://github.com/elliotglazer/protocols/blob/ed51f74964c5fcddeb6ce0c517c1c1c4937b332a/Protocol_A.md).

The inputs from the manuscript are the two smooth geometrically connected cyclic covers with uniform branching, their compatible twists and local starting points (§§7–9), the branch divisor and root (27), the full arithmetic action (29) with its normalized thirds, and, for the final changes of dimension, (36). See [the monodromy record](monodromy.md) and [the specialization record](specialization.md) for the geometric hypotheses. Write $k=K(\mu_3)$ with $[k:K]=2$, $\delta$ for its character and $c$ for its involution. All finite coefficient spaces in (29)–(39) are over $\mathbf F_3$. Here $d=3(r+e)$ with $r,e$ positive even by §§4.1–4.2. Section 9.1 gives $s\ge9$ odd, and $3\mid s$ by (27). All Frobenius elements are arithmetic. When the sign of an upper cohomology class is specified, it refers to Galois transport, including the action on the coefficient. In particular the Kummer map of an anti-equivariant isogeny reverses signs.

| Entry | Claim | Manuscript use |
| --- | --- | --- |
| [SL-01](#sl-01) | Jacobians, norm, genus and source editions | §§10.1–10.2 |
| [SL-02](#sl-02) | Connected Prym and the two isogenies | (31) |
| [SL-03](#sl-03) | Literal kernels, Picard classes and third divisions | (32)–(33) |
| [SL-04](#sl-04) | Isogeny pairings and the two signs | (33)–(35) |
| [SL-05](#sl-05) | Local Kummer annihilators | §§10.1–10.4 |
| [SL-06](#sl-06) | Uniform good places, unramified scalars, points and norms | §§10.2, 11.1–11.3 |
| [SL-07](#sl-07) | A ramified change at one good place | §10.2 |
| [SL-08](#sl-08) | Signed dimensions and the opposite rank | §10.3 |
| [SL-09](#sl-09) | Poitou–Tate, the order formula and quadratic descent | §§10.3–10.4 |
| [SL-10](#sl-10) | Relaxing and changing local conditions | §§10.3, 11.2–11.3 |
| [SL-11](#sl-11) | Cohomology of the actual joint image | (38) |
| [SL-12](#sl-12) | Simultaneous readings, ray generators and Chebotarev | §11.1 |
| [SL-13](#sl-13) | The prime changes and their termination | (39) |
| [SL-14](#sl-14) | Interface with the vanishing argument | §11.4 |

## SL-01

**Jacobians, norm, genus and source editions.**

**Uses.** §§10.1–10.2, (31)–(33), and the torsors of §11.4.

The following shorthand refers to the printed articles in G. Cornell and J. H. Silverman, eds., *Arithmetic Geometry* (Storrs, 1984), Springer, New York, 1986. The printed pages were compared with the author’s corrections.

* **AV** is J. S. Milne, [*Abelian Varieties*, Chapter V, pp. 103–150](https://www.jmilne.org/math/articles/1986b.pdf). See the [errata](https://www.jmilne.org/math/articles/1986b.html) and [corrected text, 2 January 2022](https://www.jmilne.org/math/xnotes/AVs.pdf). In the definition of the dual morphism at p. 119, the Poincaré bundle of the target is on the target times **its own** dual. The correction there is incorporated below. The issues with §12 and the point estimate on p. 143 are outside the applications.
* **JV** is J. S. Milne, [*Jacobian Varieties*, Chapter VII, pp. 167–212](https://www.jmilne.org/math/articles/1986c.pdf). See the [errata](https://www.jmilne.org/math/articles/1986c.html) and [corrected text, 12 June 2021](https://www.jmilne.org/math/xnotes/JVs.pdf). The changes concerning attribution, omitted arrows, §10 and a resolution on p. 200 leave the applications below unchanged.
* References to **Stacks** are to the Stacks Project Authors, *The Stacks Project*, published online, tag texts consulted on 29 December 2026. The [revision listed for 24 December](https://github.com/stacks/stacks-project/commit/586f51c093142ccaf24ed4c9f1e85a2cf532451e) identifies the edition shown on the project landing page. Tag links give the individual statements.

[JV, Theorem 1.1, Proposition 1.8 and Proposition 2.1, pp. 168–171](https://www.jmilne.org/math/articles/1986c.pdf#page=2) give the Jacobian, its description by line bundles in the presence of a point, Galois descent, and its dimension. Apply over an algebraic closure to a smooth projective geometrically connected curve $R$. Divisors of degree one modulo linear equivalence there form a simply transitive $J(R)$-set, with the field action on divisors. The class of this torsor is represented by $g\mapsto gZ-Z$ for a geometric degree-one class $Z$. A rational point of this set means an invariant *class*. Descent of an actual divisor is a further step in §11.4.

For a finite map $\pi:Y\to D$ the induced maps on Jacobians are pullback and pushforward (norm) of divisors. Pullback is induced on the Picard functor. Pushforward agrees with the homomorphism induced by composing $\pi$ with the Abel map, by [JV, Proposition 6.1](https://www.jmilne.org/math/articles/1986c.pdf#page=19) applied over the algebraic closure with compatible base points. These maps descend since their descriptions on differences do. By [JV, Theorem 6.6 and Summary 6.11, pp. 186, 188](https://www.jmilne.org/math/articles/1986c.pdf#page=20), pullback by the Abel map identifies the dual Jacobian with the Jacobian by the **negative** inverse canonical principal polarization. Dualizing the Abel-map square cancels these two minus signs. Thus $\pi_*$ and $\pi^*$ are adjoint. A curve automorphism is adjoint to its inverse.

Over the algebraic closure the degree is three, the maps are separable, and each branch point is totally ramified and tame. The contributions to the different are two each. [Stacks, §53.12, Tag 0C1B](https://stacks.math.columbia.edu/tag/0C1B) and [Lemma 53.12.4, Tag 0C1F](https://stacks.math.columbia.edu/tag/0C1F) yield $g(Y)=3g(D)-2+s$ and $g(C)=d-2$. The corrected genus subscript in the section agrees with this use.

## SL-02

**Connected Prym and the two isogenies.**

**Uses.** §10.1, (31), and adjoints in §11.4. Depends on SL-01.

Use [AV, Proposition 8.1 and Theorem 8.2, pp. 113–114](https://www.jmilne.org/math/articles/1986b.pdf#page=11) for isogenies and for $[n]$ of degree $n^{2g}$ on a $g$-dimensional abelian variety. It is étale for $n$ prime to the characteristic. [AV, §10 and Theorem 11.1, pp. 118–120](https://www.jmilne.org/math/articles/1986b.pdf#page=16) give biduality and the Cartier-dual kernel of the dual isogeny. In particular the perfect pairing on three-torsion is natural for homomorphisms by [AV, §16 and Lemma 16.2(a), pp. 129–130](https://www.jmilne.org/math/articles/1986b.pdf#page=27).

Work geometrically in characteristic zero. Put $i=\pi^*$, $f=\pi_*$ and $J=J(Y)$. On divisors one has
$$
fi=3,\qquad if=1+\rho+\rho^2,\qquad \lambda^2=if-3.
$$
At a branch point the repeated orbit counts the ramification index. Thus $f$ is onto. If a nontrivial line bundle $M$ in $\ker i$ existed, it would have order three. The algebra $\mathcal O_D\oplus M\oplus M^2$ with multiplication from a trivialization of $M^3$ defines an étale cover of degree three. Its global functions are constants since a nontrivial degree-zero bundle has no section, so it is connected. On $Y$ a trivialization of $iM$ may be rescaled by a cube root of a constant to respect the multiplication. This gives a lift of $Y$ to that cover. Degree one between smooth projective curves is an isomorphism (the target is normal), contradicting ramification. The kernel lies in the étale $J_0[3]$, proving injectivity as group schemes.

Here is a direct connectedness check. Since $i$ is injective on three-torsion, $f:J[3]\to J_0[3]$ is onto by adjunction. If $x\in\ker f$, take $3y=x$ and subtract from $y$ a three-torsion point mapping to $fy$. Now $fy=0$, so $x=-\lambda^2y$. As $f\lambda=0$, this proves $\ker f=\lambda J$ on geometric points. The map $f$ is smooth since its differential has a right inverse from $fi=3$ and translations identify all differentials. Hence $B=\ker f$ is connected and smooth, of dimension $2g(D)+s-2$.

Let $j:B\hookrightarrow J$ and $\alpha=j^\vee\theta_J:J\to B^\vee$, where $\theta_J$ is the principal polarization. The map $\alpha$ is onto on three-torsion by naturality, and onto as a morphism since $\alpha j$ is the polarization of the restricted ample line bundle. For this last fact use [AV, Proposition 9.1 and §9, pp. 115–116](https://www.jmilne.org/math/articles/1986b.pdf#page=13) and $\phi_{j^*L}=j^\vee\phi_L j$, which follows by translating the line bundle and pulling back. To meet Proposition 9.1’s section hypothesis take a very ample positive power first. Its associated map is the corresponding positive multiple of the original map, so finiteness of its kernel suffices. We have $\alpha i=0$ by $fj=0$. Writing $\lambda=j\lambda'$ and taking adjoints shows $\ker\alpha\subset\ker\lambda$. For $x\in\ker\alpha$, choose $3y=x$ with $\alpha y=0$ by the three-torsion argument just used. Then $x=ify$. The kernel is smooth since $\alpha j$ is an isogeny in characteristic zero. Thus $\ker\alpha=iJ_0$ and $\alpha$ realizes the quotient $A=B^\vee$.

The isogeny $\psi=\alpha j$ is symmetric because $\theta_J$ is. For a line bundle the symmetry also follows by interchanging factors in the bundle on the product formed from pullback by addition divided by the two projection pullbacks. The map $\lambda$ factors as $j\varphi\alpha$, since it kills $iJ_0$. Dualizing this equality and using $\lambda^\dagger=-\lambda$ gives $\varphi^\vee=-\varphi$ under biduality. Restriction and quotient give $\varphi\psi=\lambda_B$ and $\psi\varphi=\lambda_A$. Both $\lambda_B$ and $\lambda_A$ square to $-3$, so these compositions are isogenies. Also $\ker\psi=iJ_0[3]$ by $fi=3$. The maps $i,f,j,\alpha,\psi$ descend to $K$ and $c$ inverts the deck generator. This gives the stated sign of $\varphi$.


## SL-03

**Literal kernels, Picard classes and third divisions.**

**Uses.** §§10.1–10.2, §§11.1–11.3. Depends on (27), (29), SL-01 and SL-02.

Write $P_i$ for the fully ramified points above the $Q_i$. An integral sum-zero vector $a$ gives the class of $\sum a_iP_i$ in $A$. It is killed by $\varphi$ and by three, since $3P_i=\pi^*Q_i$. If its divisor is a pullback modulo a principal divisor, the function in that divisor has invariant divisor. The ratio of its translate to itself is a constant cube root of unity. At each ramification point a local parameter is multiplied to first order by the same primitive cube root (replace the generator by its inverse throughout if needed). The leading term of the function therefore gives the same valuation modulo three at every such point. Conversely $\sum P_i\sim\pi^*(L|_D)$ by the tautological root in the cyclic cover construction (27). Thus the integral all-ones vector corrected by $-s$ at one entry also vanishes. This proves injectivity from $M_s$.

Since $\deg\lambda_B=3^{\dim B}$ and $\deg\psi=3^{2g(D)}$, the order of $\ker\varphi$ is $3^{s-2}$. The injection is an isomorphism. The same argument on the rational base of $C$ gives $V=M_d$. The difference descriptions commute with label permutations. Since $\lambda=\rho(1-\rho)$ on a triple cover, its kernel is exactly the deck invariants. Thus the identifications, including the two $\lambda$-kernels in (33), are constant under changing the twisting scalar. The statement concerns these finite modules, without an identification of the whole twisted Jacobians over the ground field.

The map $\psi$ from $W=B[\lambda_B]$ onto $T=\ker\varphi$ is surjective because a $\psi$-lift of any $t\in T$ lies in $W$. The argument for $\varphi:W'=A[\lambda_A]\to U$ is identical. We identify $U$ with $iJ_0[3]$. Use the actual $q_i$ of §9.4. A geometric splitting of the first row of (33) is
$$
w(a)=\left[\sum_i a_iP_i\right]-\pi^*\left(\sum_i a_iq_i\right).
$$
It has norm zero by $3q_i=Q_i-p$ and $\sum a_i=0$. It is deck-invariant. Adding $3(e_i-e_j)$ gives no change. For the constant residue vector use $\mathbf1-se_j$. Its branch part equals the pullback of $L|_D-(s/3)Q_j$, which is exactly the class being subtracted by the sum normalization of the thirds. No arbitrary marked point or arbitrary lifting cocycle is substituted here. In the convention of (29),
$$
g w(a)-w(ga)=-\pi^*\sum_r(ga)_r b_r(g).
$$
The scalar product on the right is well defined because $\sum b_r(g)=0$. In particular if $Fa=\epsilon a$ in $T$ for $\epsilon=\pm1$, then
$$
D_{F^2}(a)=-\left[(1+\epsilon F)\sum_r a_r b_r(F)\right]\in U_{F^2}.
$$
Indeed $b(F^2)=b(F)+F b(F)$, where the second term includes the label permutation, and $F^{-1}a=\epsilon a$ modulo constants. This checks the sign and the factor of two used in §11.2.

For $C$ a geometric base class $P_1$ gives the first Picard torsor cocycle $[gP_1-P_1]$. For $Y$ the geometric base class $P_1-\pi^*q_1$ has norm $p$, so its difference cocycle takes values in $B$. In $A$ the correction disappears and the cocycle is the image of the literal branch mark in $T$. Both marks extend as cocycles to $K$, hence have plus sign. A point or a degree-one class of the required norm over a completion trivializes the corresponding torsor there. By the isogeny exact sequence this places its mark in the local Kummer condition. This uses the corrected class on $Y$ prior to mapping to $A$.

## SL-04

**Isogeny pairings and the two signs.**

**Uses.** §§10.2–10.3, (33)–(35). Depends on SL-02 and SL-03.

Let $f:P\to Q$ be any of the isogenies here and let $g:Q\to P$ satisfy $gf=fg=[3]$. Such $g$ exists by the displayed compositions in (31) and $\lambda^2=-3$. In multiplicative notation the kernel pairing is
$$
e_f(x,y)=e_{3,P}(x,z),\quad
x\in P[f],\quad y\in Q^\vee[f^\vee],\quad
z\in P^\vee[3],\quad g^\vee z=y .
$$
Take a geometric preimage and use $f^\vee g^\vee=[3]$ to see it has order dividing three. The ambiguity is $f^\vee Q^\vee[3]$, the exact annihilator of $\ker f$ by naturality and size, so the pairing is perfect. This is the Cartier pairing of [AV, Theorem 11.1 and the extension description following Proposition 11.3](https://www.jmilne.org/math/articles/1986b.pdf#page=18). In the character description, a trivialization after pullback along $f$ restricts to a character on the kernel. Pulling a line bundle back along $g$ and then $f$ computes precisely the character for $[3]$ restricted to that kernel.

For clarity about the transpose sign, [AV, Lemmas 16.1–16.2 and Proposition 16.6, pp. 129–132](https://www.jmilne.org/math/articles/1986b.pdf#page=27) give naturality and skew symmetry for the Tate-module form of a line bundle in characteristic zero. Apply this with $\ell=3$ to the Poincaré bundle on $P\times P^\vee$. By the definition of biduality its associated map exchanges the two factors (restrict the translated bundle to each axis). Reducing the Tate pairing to level three by Lemma 16.1 gives $e_{3,P^\vee}(z,x)=e_{3,P}(x,z)^{-1}$. Writing $x=gx'$ as well gives
$$
e_{f^\vee}(y,x)=e_{3,Q^\vee}(g^\vee z,x')=e_f(x,y)^{-1}.
$$
Replacing $f$ by $-f$ inverts the pairing. Consequently $\psi^\vee=\psi$ gives an alternating pairing on $U$ and $\varphi^\vee=-\varphi$ and $\lambda^\vee=-\lambda$ on $J(C)$ give symmetric pairings on $T$ and $V$. Here alternating follows from skew symmetry at the odd prime. The polarization is preserved by deck automorphisms, so the formulas are the same for all twists.

Write $\mu_3$ additively via one primitive root over $k$. Transport by $c$ negates values. For $\psi$ this gives multiplier $-1$ on $U$. For each anti-equivariant isogeny the additional minus from replacing the isogeny cancels it. Hence $T,V$ are ordinary self-dual modules over $K$, and $W,W'$ are in ordinary perfect duality over $K$ via $\lambda_B$ since $\lambda_B^\vee=-\lambda_A$. The permutation dot product on $M_j$ is perfect because the annihilator of the augmentation hyperplane is exactly the diagonal. Its comparison with the symmetric kernel pairing is scalar by SL-11. More explicitly, for $L=\varphi\psi$ one has
$$
e_L(x,t)=e_\varphi(\psi x,t),\qquad
e_L(u,y)=e_\psi(u,\varphi^\vee y)
\quad (x\in W,\ y\in W',\ u\in U,\ t\in T).
$$
Use $g_\varphi=\psi g_L$, $g_\psi=g_L\varphi$ in the preceding formula. This identifies the annihilator of $U$ with $T$ and identifies $W'/T$ with $U\otimes\delta$ over $K$. It explains why the extra sign in the second row of (33) must be kept.


## SL-05

**Local Kummer annihilators.**

**Uses.** §§10.1–10.4, including places above three. Depends on SL-04.

**ADT** denotes J. S. Milne, [*Arithmetic Duality Theorems*, second edition, BookSurge, 2006](https://www.jmilne.org/math/Books/ADTnot.pdf). The [edition page](https://www.jmilne.org/math/Books/adt.html) identifies the 1 July 2006 text as the publisher file apart from the copyright page. I checked the [second-edition addendum and erratum, revised 26 October 2025](https://www.jmilne.org/math/Books/add/ADT2006.pdf#page=2). Only positive-degree cup products enter the interchange of two degree-one classes. The issue at Exercise 2.21 is unused. The good-prime argument in SL-06 avoids the proof of I.3.8 corrected at p. 46. For the global use in SL-09 the modules are finite of order invertible outside the chosen set, the precise case protected in the correction to p. 48. All local sums used there are finite. The note on p. 57 names the exact sequence. No assertion concerning the 2-primary Cassels–Tate pairing enters this check.

Let $L$ be a completion of a number field. For a finite module $M$ killed by three, put $M^D=\operatorname{Hom}(M,\mu_3)$. At a nonarchimedean place, [ADT I, Example 1.6(b), p. 19](https://www.jmilne.org/math/Books/ADTnot.pdf#page=27) and [Corollary 2.3, p. 28](https://www.jmilne.org/math/Books/ADTnot.pdf#page=36) give the perfect cup pairing on the two finite $H^1$ groups followed by the local invariant. Their characteristic hypothesis concerns $L$, so includes residue characteristic three. The invariant is unchanged by transport of local fields. Under finite extension it scales by the degree, since normalized valuation scales by ramification index and the residue Frobenius is replaced by its residue-degree power in the description in I.1.6(b). At an archimedean place the finite coefficient groups in positive degree vanish by averaging over a group of order dividing two.

For an isogeny $f:P\to Q$ as in SL-04 with $M=P[f]$, the local exact sequence is
$$
0\longrightarrow Q(L)/fP(L)
 \xrightarrow{\partial_f} H^1(L,M)
 \longrightarrow H^1(L,P)[f]\longrightarrow0.
$$
This follows by taking a geometric preimage of a local point and using its Galois differences. A cocycle becoming a coboundary in $P$ arises in just this way. Conversely a class in $H^1(L,P)$ killed by $f$ may be adjusted by a coboundary lifting its coboundary in $Q$.

Here is the compatibility needed to pass from duality of abelian varieties to the isogeny condition. [ADT I, Lemma 3.1, Theorem 3.2, the diagram on p. 42 and Corollary 3.4, pp. 40–43](https://www.jmilne.org/math/Books/ADTnot.pdf#page=48) pair $H^1(L,P)$ with $P^\vee(L)=\operatorname{Ext}^1_L(P,\mathbf G_m)$ by evaluation of an extension followed by the invariant. This pairing separates $H^1(L,P)$. For the convention see [ADT I, Proposition 0.16(b), pp. 11–12](https://www.jmilne.org/math/Books/ADTnot.pdf#page=19). The base is perfect. Use the stated target $H^{r+s}(L,B)$ for coefficients $B=\mathbf G_m$, as also specified by the bottom row of the defining diagram. The top row of that diagram misprints $A$ for $B$ at the right. The restriction of an extension representing $a\in P^\vee(L)$ to $M$ is geometrically split. Indeed choose $b\in Q^\vee(\bar L)$ with $f^\vee b=a$. Pulling the extension for $b$ back along $f$ supplies a splitting over $M$. Its conjugate differs by the character corresponding to $\sigma b-b\in Q^\vee[f^\vee]$, by the character description in SL-04. For a cocycle $z$ on $M$, lift $z(\sigma)$ by that splitting. The boundary on $(\sigma,\tau)$ is the difference of the two splittings evaluated on $\sigma z(\tau)$, exactly the cup with $\partial_{f^\vee}a$ up to the overall choice of inverse character. Thus $z$ annihilates every such dual Kummer class if and only if its class maps to zero in $H^1(L,P)$. The sequence proves the exact annihilator assertion. This argument covers arbitrary $f$ here even though the diagram in ADT is displayed for multiplication by an integer.

For $\psi$ the two Kummer images coincide under the polarization description. For $\varphi,\lambda$ the dual map is the negative of the original and its Kummer image is the same subspace. Swapping two degree-one cochains introduces a minus sign in cohomology. For a bilinear coefficient pairing $b$ this also follows by expanding the coboundary of $\sigma\mapsto b(z(\sigma),w(\sigma))$. Hence the $U$ form is symmetric and the $V,T$ forms alternating. By SL-04 and invariance of the local invariant, $c$ preserves the $U$ form and negates each of the other two. For a pair of conjugate places this statement concerns the sum of the two local forms. Because two is invertible, the two signs on $U$ are orthogonal and separately nondegenerate. For $V,T$ each sign pairs perfectly with the other. The local Kummer conditions are stable even when their boundary maps reverse signs.

## SL-06

**Uniform good places, unramified scalars, points and norms.**

**Uses.** §10.2, good places in §10.4 and each stage of §11. Depends on SL-01 through SL-05.

All exclusions can be made for the original finite list of curves, group varieties, maps, kernels and deck actions over $k$. Use projective models by clearing homogeneous equations. For the maps, identities and fibre products use [Stacks, Lemma 32.10.1, Tag 01ZM](https://stacks.math.columbia.edu/tag/01ZM). For finite, smooth and étale maps use [Lemmas 32.8.3, 32.8.9 and 32.8.10 in Tag 081C](https://stacks.math.columbia.edu/tag/081C). The bases are affine localizations of the ring of integers with affine transitions, generic limit $\operatorname{Spec} k$. The models are of finite presentation over Noetherian bases. In particular include the smooth norm $J\to J_0$ with kernel $B$, the now finite étale isogenies, and multiplication by three. For surjectivity of the norm on geometric fibres use $fi=3$. By [Lemma 37.28.4 in Tag 055C](https://stacks.math.columbia.edu/tag/055C) the geometrically connected generic fibres over this integral base stay geometrically connected after further shrinking. Apply this to the curves, group varieties and $B$. Smoothness gives flatness. [Lemma 36.32.2, Tag 0B9T](https://stacks.math.columbia.edu/tag/0B9T) applied to the structure sheaves of the proper curves keeps their Euler characteristics, hence their genera, fixed. Include every place over three, all excluded places and their conjugates in the old list.

Let the residue field be $\mathbf F_q$ of characteristic $p_0\ne3$. A scalar of valuation divisible by three becomes a unit after division by a cube. A cube root is then obtained over an unramified extension of degree dividing three, by lifting a simple root over the residue extension. Over $k$ the roots of unity are present. Work on the original models over this extension with twisted Frobenius $\Phi=\rho^a\operatorname{Frob}_q$ (the exponent may depend on the cover). Finite étale schemes over the complete local ring are read on the residue field by [Stacks, Lemma 10.153.7, Tag 04GK](https://stacks.math.columbia.edu/tag/04GK). Completeness gives the henselian property by successive simple-root lifting. Thus kernels and division fibres of integral points are unramified. Projectivity extends local points to integral points by scaling homogeneous coordinates. All $3^n$-torsion is unramified on the original models since $[3^n]$ is an iterate of a finite étale map.

Here are details of lifting, also for the norm. Over the finite residue extension one may descend the curves by [JV, Proposition 1.8, p. 171](https://www.jmilne.org/math/articles/1986c.pdf#page=5). The twists have the same geometric genus and connectedness. By [JV, Theorem 11.1, p. 199](https://www.jmilne.org/math/articles/1986c.pdf#page=33) their point counts differ from $q+1$ by at most $2g\sqrt q$. Exclude the finitely many primes below a bound making the lower estimate positive for both genera. For the norm, a special fibre over a rational point of $J_0$ is a torsor under $B$. On $B$ the endomorphism $\Phi-1$ has differential $-1$ since the Frobenius differential is zero. It has finite kernel and is onto by AV, Proposition 8.1. Given a geometric point of the torsor, translate it by a solution of the corresponding difference equation to obtain a $\Phi$-fixed point. This proves the needed finite-field assertion directly.

A fixed residue point lifts to a fixed point in the smooth model, or in the smooth norm fibre over the prescribed integral point. Indeed use [Stacks, Definition 37.11.1 and Lemma 37.11.7 in Tag 02GZ](https://stacks.math.columbia.edu/tag/02GZ) on successive square-zero thickenings. Lifts form an affine space under the tangent space tensored with the square-zero ideal (differences of lifts are derivations). Average the conjugate lifts in this affine space since the unramified degree divides three and $p_0\ne3$. Take the inverse limit on an affine neighbourhood, using completeness. The result descends by the fixed-point condition. This proves both local point existence and norm surjectivity. A degree-one point of $Y$ can now be translated by a degree-zero class to give norm $p$.

Finally the Kummer image for an unramified twist lies in the unramified subspace by the finite étale division-fibre argument. To see equality, [ADT I, Lemma 3.3, p. 41](https://www.jmilne.org/math/Books/ADTnot.pdf#page=49) gives for each local abelian group an open finite-index subgroup on which three acts bijectively. Its rational three-primary torsion is finite and the quotient by that torsion is uniquely three-divisible. Indeed a three-primary element in the finite quotient has a unique torsion lift by subtracting its multiple divided inside the open subgroup. The maps $f,g$ of SL-04 therefore induce isomorphisms on the quotients by three-primary torsion, so the local cokernel is computed on that torsion. For good unramified twists the reduction on this torsion identifies it with the three-primary part of the finite group of fixed points of $\Phi$ by finite étaleness of every $[3^n]$. Equivalently, given an unramified class represented by $m\in M$ at Frobenius, solve $(\Phi-1)y=m$ on the source special fibre by the same differential argument. The point $y$ is torsion over the algebraic closure of a finite field. Take its three-primary part and lift it using finite étaleness. Its isogeny image is rational, with Kummer class $m$ modulo Frobenius differences. This proves the reverse inclusion.


## SL-07

**A ramified change at one good place.**

**Uses.** §§10.2–10.3 and every new prime of §§11.2–11.3. Depends on SL-03, SL-05 and SL-06.

Write $G$ for arithmetic Frobenius over $k$ at the place. For the unramified modules, $H^1_{\mathrm{ur}}(M)=M_G=M/(G-1)M$ by evaluation. A continuous cocycle on a procyclic group is determined by the value on the generator. Every value extends since the action has finite order and the norm over three times that order vanishes. The two connecting maps in (33) are therefore ordinary invariants-to-coinvariants maps $D_G,E_G$. The perfect $W,W'$ pairing gives equal invariant dimensions by rank-nullity on a matrix and its transpose inverse. Thus the ranks of $D_G$ and $E_G$ coincide, say $e$.

A scalar of valuation prime to three has a cubic root of nonintegral valuation so gives totally ramified degree three over the upper local field. On the old three-primary torsion the new inertia acts by a deck generator. By SL-03 the fixed torsion is $W,W'$ or $V$, and the twist in the Frobenius action is trivial there. The new rational three-primary groups are exactly their $G$-invariants. This remains true with any unit factor in the scalar. The finite-index argument of SL-06 applies even though the new variety can have bad reduction.

For $\psi$, lift $x\in(W')^G$ geometrically to $y$ with $\psi y=x$. Then $\lambda_B y=\varphi x\in U$, so $3y=0$. For a tame generator the inertia value of the Kummer cocycle is $\pm\lambda_B y$, since $\rho-1=-\rho^{-1}\lambda_B$ and $\rho$ fixes $U$. The image is therefore $\varphi((W')^G)=\ker E_G$. Its zero-inertia classes come from $x\in T^G$ and the preimage can be taken in $W$. Frobenius on such a lift computes exactly $\operatorname{im}D_G$. For $\varphi$ take $x\in W^G$ and use $\lambda_A y=\psi x$ instead. For $C$ the lift of a point of $V^G$ has inertia value equal to the point up to sign, and the unramified intersection is zero. The results are

| Kernel | New dimension | Image on inertia | Intersection with old unramified condition |
|---|---:|---|---|
| $U$ | $\dim U^G$ | $\ker E_G$ | $\operatorname{im}D_G$ |
| $T$ | $\dim T^G$ | $\ker D_G$ | $\operatorname{im}E_G$ |
| $V$ | $\dim V^G$ | $V^G$ | $0$ |

A fixed upper label supplies an actual local branch point even after twisting. On $Y$, if its third $q_i$ is fixed, then $P_i-\pi^*q_i$ has norm $p$. More generally the Kummer class of $Q_i-p$ is unramified at these primes, so $U^G=0$ suffices because $U_G=0$. One may include the finite fields of all labels and thirds among the fields required to be unramified at new primes. At a fixed label, $b_i(G)=0$ gives a fixed third directly.

## SL-08

**Signed dimensions and the opposite rank.**

**Uses.** §10.3, (34)–(35), §§11.2–11.3. Depends on SL-04, SL-05 and SL-07.

At an inert prime of $K$ let $F$ denote lower Frobenius, $G=F^2$. On $G$-invariants and $G$-coinvariants the action of $F$ is involutive, including for a nonsemisimple original module. Write $M^G_\epsilon$ for its $\epsilon$-space. On the original module, the quotient $M_G$ in sign $\epsilon$ has the dimension of $\ker(F-\epsilon)$ since $F^2-1=(F-1)(F+1)$ has coprime factors. The multiplier-minus form on $U$ pairs $(U_G)_\epsilon$ perfectly with $U^G_{-\epsilon}$. Thus both $U$ dimensions equal $d_*$. In the same notation the dimensions for $T,V$ are $t_\epsilon,v_\epsilon$.

Put $e_\epsilon=\operatorname{rank}D_G|_{T^G_\epsilon}$ and $e'_\epsilon=\operatorname{rank}E_G|_{U^G_\epsilon}$ using the ordinary $U$ action. By (33),
$$
\dim W^G_\epsilon=d_*+t_\epsilon-e_\epsilon,\qquad
\dim(W')^G_\epsilon=t_\epsilon+d_*-e'_{-\epsilon}.
$$
The second formula uses the quotient $U\otimes\delta$ from SL-04. The left sides agree by ordinary duality and the equality of signed invariant and coinvariant dimensions. Hence $e'_\epsilon=e_{-\epsilon}$. In particular $\operatorname{im}E_G$ has sign-$\epsilon$ dimension $e_\epsilon$ since $E_G$ itself reverses signs.

The unramified reading has the sign of its value. On inertia the sign is reversed. Indeed $F$ acts by the residue cardinality $q_0$ on cubic tame inertia. For example, over the maximal unramified field the units have cube roots by simple-root lifting, so cubic Kummer inertia is generated by the action on a third root of a uniformizer. Conjugation raises its root of unity to the $q_0$-th power. Since the prime is inert in $K(\mu_3)$, $q_0\equiv-1\bmod 3$. This computation suffices for the inertia values of SL-07, all of which factor through that cubic inertia. For each sign the old dimension, common dimension and new dimension are consequently

| Module | Old | Common | New |
|---|---:|---:|---:|
| $U$ | $d_*$ | $e_\epsilon$ | $d_*$ |
| $T$ | $t_\epsilon$ | $e_\epsilon$ | $e_\epsilon+t_{-\epsilon}-e_{-\epsilon}$ |
| $V$ | $v_\epsilon$ | $0$ | $v_{-\epsilon}$ |

This gives (34) by subtraction in the first row. The other two rows give (35) after SL-09. The calculation keeps the intersection and the inertia quotient separate, so it imposes no condition on a Frobenius entry of a ramified Kummer lift.


## SL-09

**Poitou–Tate, the order formula and quadratic descent.**

**Uses.** §§10.3–10.4, (35)–(37), §§11.1–11.3. Depends on SL-05 and SL-06, with the signed local values from SL-08.

Let $L$ be either number field and $S$ a finite set containing all archimedean places, all places above three, all ramification of the finite modules, and all places where the conditions may differ from the unramified ones. Enlarge $S$ to cover both sides of a proposed change. Take $M$ killed by three and local subspaces $L_v\subset H^1(L_v^{\mathrm{fld}},M)$, where $L_v^{\mathrm{fld}}$ denotes the completion. Write $L_v^\perp$ for the local annihilator in the dual problem. Outside $S$ unramified conditions are exact annihilators by [ADT I, Theorem 2.6, p. 30](https://www.jmilne.org/math/Books/ADTnot.pdf#page=38), since inertia acts trivially and the residue characteristic is prime to $|M|$. A class unramified outside $S$ factors through the Galois group $G_S$ of the maximal extension unramified there. Indeed its cocycle vanishes on each such inertia subgroup and hence on their closed normal closure because they act trivially on the module.

Use [ADT I, Theorem 4.10(a)–(c), pp. 56–57](https://www.jmilne.org/math/Books/ADTnot.pdf#page=64) and [Corollary 4.15, p. 62](https://www.jmilne.org/math/Books/ADTnot.pdf#page=70). The orders of both $M$ and $M^D$ are units in the ring of $S$-integers. All groups in these applications are finite. The local degree-zero terms in the Poitou–Tate sequence at archimedean places use Tate modification, and vanish here. In the Euler formula below $H^0$ always means **ordinary invariants**, including at infinity.

Let $A_1=H^1(G_S,M)$, $B_1=H^1(G_S,M^D)$, $H=\bigoplus_{v\in S} H^1(L_v^{\mathrm{fld}},M)$, $R=\operatorname{loc} A_1$ and $D=\bigoplus_{v\in S} L_v$. The localization image for $B_1$ is $R^\perp$ by Theorem 4.10(b). Put $b=|\ker\operatorname{loc}_{B_1}|$. The two Selmer orders are $|\ker\operatorname{loc}_{A_1}|\cdot|R\cap D|$ and $b\cdot |H|/|R+D|$. Therefore
$$
\frac{|\operatorname{Sel}(M)|}{|\operatorname{Sel}(M^D)|}
=\frac{|A_1|\,|D|}{b\,|H|}.
$$
By Theorem 4.10(a) and the degree-two end of its exact sequence,
$$
|H^2(G_S,M)|= b\,
 \frac{\prod_{v\in S,\,v\ \mathrm{finite}}|H^2(L_v^{\mathrm{fld}},M)|}{|H^0(L,M^D)|}.
$$
Write $m=|M|$. [ADT I, Theorem 2.8, p. 31](https://www.jmilne.org/math/Books/ADTnot.pdf#page=39) gives the local ratio $|H^0||H^2|/|H^1|=|m|_v$ at finite places, and [Theorem 5.1, pp. 66–67](https://www.jmilne.org/math/Books/ADTnot.pdf#page=75) gives the global ratio $\prod_{v\mid\infty}\bigl(|H^0(L_v^{\mathrm{fld}},M)|/|m|_v\bigr)$. The introductory sentence before 2.8 in the printed text incorrectly includes degree two in a vanishing range. Degree two is retained here, as required both by the definition immediately below that sentence and by Corollary 2.3. For example $H^2(L_v^{\mathrm{fld}},\mu_3)$ has order three. Theorem 2.8 concerns exactly the three-term ratio.

Substitution and $\prod_{v\in S}|m|_v=1$ give
$$
\frac{|\operatorname{Sel}(M)|}{|\operatorname{Sel}(M^D)|}
=\frac{|H^0(L,M)|}{|H^0(L,M^D)|}
 \prod_{v\in S}\frac{|L_v|}{|H^0(L_v^{\mathrm{fld}},M)|}.
\tag{SL9}
$$
The product identity here follows already for $m$ a power of three from $\prod_{v\mid3}|\mathcal O_v/m\mathcal O_v|=m^{[L:\mathbf Q]}$, by reducing the free ring of integers modulo $m$ and using the Chinese remainder theorem. Complex absolute values in the product are squared.

For clarity, the degree-two restriction argument in these applications can be proved on cocycles. Let $H_0\triangleleft G_0$ be of index two, $s\notin H_0$ and $z$ a cocycle on $H_0$ of invariant class with values in a $G_0$-module $M$ killed by three. Choose $a$ satisfying
$$
z(shs^{-1})=s z(h)+(1-shs^{-1})a .
$$
Applying this twice shows $d=a+sa-z(s^2)\in M^{H_0}$. Substitution of $h=s^2$ gives $sd=d$. Replacing $a$ by $a-d/2$ therefore preserves conjugation and imposes the relation $s^2$. Defining the cocycle at $s$ by the new $a$ extends it to $G_0$. Conversely any cocycle trivial on $H_0$ factors through the group of order two with values in $M^{H_0}$ and is a coboundary by averaging. Applying this also to $M\otimes\delta$ gives plus and minus respectively. At a split place restriction is the diagonal identification with the two summands transported by $c$, with a minus on the second summand in the twisted case.

For $M=V,T$ over $K$ one has $M^D=M\otimes\delta$ by SL-04. Pull the upper plus condition back to $K$ by restriction and do likewise for the minus on the twisted module. Upper local pairing of these restrictions is twice the lower pairing by SL-05, also at split places by summing the two copies. Hence the conditions downstairs are exact annihilators. Taking $\log_3$ of (SL9), the change of the difference of the two dimensions is the change of the lower local dimension alone when only one place changes. SL-08 now gives precisely (35).

For the quadratic base change of §10.4, the full symmetric branch image gives zero global invariants for both $V$ and $V^D$ by SL-11 below. Each old exceptional place forced to split contributes twice its former local term. New good places have zero contribution because unramified classes have the same dimension as the invariants. Thus the single exceptional contribution (37) implies (36). This deduction is conditional on the separate verification of (37) and the field-disjointness requirements there.

## SL-10

**Relaxing and changing local conditions.**

**Uses.** §10.3 and the dimension decreases in §§11.2–11.3. Depends on SL-05 and SL-09.

Over $k$ each module is self-dual under its specified form. Split the local space over $S$ as $H_1\oplus H_2$ for the changing and unchanged places. The localization image $R$ of SL-09 is self-annihilating by Poitou–Tate. Let $D_2=D_2^\perp$ be the unchanged condition. The relaxed image $P=\operatorname{pr}_1(R\cap(H_1\oplus D_2))$ is self-annihilating. In fact $(x,0)$ annihilates that intersection exactly when $(x,0)\in R+(0\oplus D_2)$, equivalent to $x\in P$. This reasoning also works for each sign of $U$ separately by orthogonality and the sign projections.

Let $D_0,D_1'$ be the old and new conditions in $H_1$, and $I=D_0\cap D_1'$. Both are self-annihilating. The reduced space $I^\perp/I$ has dimension $2(\dim D_0-\dim I)$. In it $\bar P=((P\cap I^\perp)+I)/I$ is self-annihilating by the same orthogonal identity. Furthermore
$$
\bar P\cap(D_i/I)=((P\cap D_i)+I)/I
$$
for either condition $D_i$. The global dimension with condition $D_i$ is the dimension of the common strict kernel plus $\dim(P\cap D_i)$. Thus the strict kernel and the common $P\cap I$ cancel when computing differences. If the reduced space has dimension two, $\bar P$ is a line. An actual old reading outside $I$ makes this the old line. The distinct new line then drops the dimension by one.

At a split prime with a one-dimensional unramified condition at each of its two places, the two old readings in opposite signs have the forms $(a,ca)$ and $(b,-cb)$ with $a,b\ne0$ in the first line. They span the old two-dimensional condition since two is invertible. This is already half the full local dimension, so $P$ equals the old condition. A new condition transverse at both places removes both readings, one in each sign. This argument uses no independence assumption about the unit part of a local scalar.


## SL-11

**Cohomology of the actual joint image.**

**Uses.** (29), §10.4, (38) and all repeated uses of §11.1. Depends on the image assertion of §9.4 and the identifications in SL-03. The following proofs work directly in characteristic three.

For $j=d,s$, $3\mid j$ and $j\ge 6$. A nonzero element of $M_j$ over any extension of $\mathbf F_3$ is represented by a nonconstant sum-zero vector. Subtract a translate by a transposition of unequal entries to obtain a nonzero root difference. The orbit spans the augmentation quotient. Thus the module is absolutely irreducible. Its commuting endomorphisms are scalar, since after extension to an algebraic closure an eigenspace must be the whole space. For $U$ the same conclusion follows by applying transvections to a nonzero vector. Some rational vector has nonzero symplectic pairing with it, so a difference gives that rational line. All nonzero rational vectors are in one orbit, by extending to symplectic bases. The three modules are inequivalent because they have different nontrivially acting factors.

Here is a direct computation that also identifies the generators in (38). For the adjacent transposition $s_i$ a cocycle $z$ on $S_j$ has $z(s_i)$ in the minus line $\mathbf F_3(e_i-e_{i+1})$, since $s_i^2=1$. Indeed the minus part in the full permutation module is this line, and taking the minus part commutes with the augmentation subspace and quotient by constants by averaging. Choose $w$ in the **full** permutation module with consecutive differences realizing the prescribed values $(s_i-1)w=z(s_i)$ in $M_j$. Then $g\mapsto[(g-1)w]$ is a cocycle agreeing on generators. It is a coboundary precisely when $\sum w_i=0$. In one direction use $[w]\in M_j$. Conversely subtract a representing augmentation vector of the purported coboundary. The remainder is invariant modulo constants. A transposition has untouched coordinates, so displacement by a constant is zero and the remainder is constant, of sum zero. The class for $w=e_1$ generates and is the literal branch mark.

For the symplectic factor the central element $-1$ forces $H^1(\operatorname{Sp}(U),U)=0$. Subtract a coboundary to make the value there zero and compare the two orders of multiplication by it. The other direct factors add no classes because their cocycle values would be invariant under the nontrivially acting factor. In (29) the normal translation group
$$
N=\operatorname{Hom}(\mathbf F_3^s/\langle\mathbf1\rangle,U)
$$
acts trivially on all three modules. Restriction of a cocycle to $N$ is an equivariant homomorphism. It vanishes for $V,T$ by the central symplectic minus in the linear group, acting as minus on $N$. For $U$ the scalar commutant identifies the space of symplectic-equivariant maps $N\to U$ with $\mathbf F_3^s/\langle\mathbf1\rangle$. This has no $S_s$-invariants by the untouched-coordinate calculation. Thus all cocycles descend to the product and inflation is injective, proving (38).

For the perfectness assertion, write $t_{x,a}(v)=v+a\langle v,x\rangle x$ for $a\ne0$. Transvections generate the full symplectic group. Nonorthogonal $v,w$ are related by the transvection along $w-v$ with parameter $1/\langle v,w\rangle$. For orthogonal nonzero vectors pass through a vector outside the two orthogonal hyperplanes. After fixing a first vector $e$, the same argument works for any two partners in the affine space $\langle e,v\rangle=1$. Their differences lie in $e^\perp$ and an intermediate partner can avoid both orthogonality tests since each removes at most one third of the affine space. Now induct on the perpendicular complement of this pair. For a fixed parameter all transvections with nonzero direction are conjugate. For independent orthogonal $x,y$ one has
$$
t_{x+y,a}t_{x-y,a}=t_{x,a}^2 t_{y,a}^2
$$
by expansion. Such a pair exists since $\dim U\ge4$. In the abelianization twice the common class equals four times it, and it has order dividing three, so it vanishes. This also supplies the generation assertion used at the linear-algebra step in §9.3.

## SL-12

**Simultaneous readings, ray generators and Chebotarev.**

**Uses.** §11.1 at every step of §§11.2–11.3. Depends on SL-03, SL-09 and SL-11.

Choose fresh signed bases of the three finite current Selmer groups, including the two nonzero marks. Extend the unmarked basis cocycles to $K$ on the ordinary or quadratic-twisted modules as in SL-09. Let $H$ be the kernel in the absolute Galois group of $k$ of all the data (29). This is normal also over $K$, being the kernel of the full lower action including the cyclotomic character. Restricted to $H$, the recorded cocycles give a homomorphism to the sum of copies of $V,T,U$, equivariant under $\mathcal G$. If its image is proper, the quotient admits a simple quotient. Some direct summand maps nontrivially to that simple quotient and hence isomorphically. Thus the resulting functional is a nonzero scalar linear combination within a single type by SL-11. It defines a cocycle vanishing on $H$, hence inflated from $\mathcal G$. By (38) it is zero or a multiple of the corresponding mark in cohomology, contrary to the basis choice. This proves simultaneous surjectivity without any semisimplicity assumption on the full group algebra.

Consequently multiplying a chosen lower lift by an element of $H$ prescribes every unmarked value independently while keeping its action on the **actual** thirds and labels. At an inert prime the value at $F^2$ is $(1+\epsilon F)z(F)$ on the upper module for a sign-$\epsilon$ extension. In the quotient by $F^2-1$ this operator is twice the sign projection. At a split prime the value at the chosen upper Frobenius can be prescribed modulo $F-1$. At all primes used below the upper branch permutation has a fixed label, so changing the origin of the mark to that label makes the local mark zero.

Let $E/K$ be the finite Galois field for the joint action and the cocycles. It is finite since the target affine groups are finite. Its group has no quotient of order three. The kernel contributed by the unmarked readings is a sum of the nontrivial simple modules just considered, with zero coinvariants, and $N$ has zero coinvariants by the symplectic minus. The symmetric factors are generated by involutions. The symplectic factor is perfect by SL-11. An outer quotient of order two adds no character to $\mathbf F_3$.

For the ray step use Gene S. Kopp and Jeffrey C. Lagarias, [*Ray class groups and ray class fields for orders of number fields*, **Essential Number Theory** 4 (2025), no. 1, 1–65](https://doi.org/10.2140/ent.2025.4.1), [final journal PDF, Theorems 1.1 and 1.3, pp. 4–6](https://msp.org/ent/2025/4-1/ent-v4-n1-p01-p.pdf#page=5) and [Definitions 5.2–5.4, p. 33](https://msp.org/ent/2025/4-1/ent-v4-n1-p01-p.pdf#page=34). Take the maximal order $\mathcal O_K$ and a nonzero integral modulus $\mathfrak m$ supported on the old finite list, including the primes above three. The conductor of this order is the unit ideal. The cited correspondence supplies a finite abelian ray field $R/K$ in which the prime class off $\mathfrak m$ acts by arithmetic Frobenius. The identity ray class consists of principal ideals with generator congruent to one at the prescribed powers, with no real sign conditions needed.

The intersection $E\cap R$ is abelian over $K$ of degree prime to three, since otherwise its finite group would have a quotient of order three. The prime-to-three part of $\operatorname{Gal}(R/K)$ surjects onto it. Choose an element there of order $m$ inducing the required action on the intersection. It and the specified element of $\operatorname{Gal}(E/K)$ define an element of $\operatorname{Gal}(ER/K)$ by the fibre-product description for finite Galois extensions. For example the possible differences of extensions fixing $E$ on $R$ are all of $\operatorname{Gal}(R/E\cap R)$ by Galois correspondence.

Apply J.-P. Serre, [*Quelques applications du théorème de densité de Chebotarev*, **Publications Mathématiques de l'IHÉS** 54 (1981), 123–201, §2.1, Théorème 1, p. 131, journal scan](https://www.numdam.org/item/PMIHES_1981__54__123_0.pdf#page=10). The extension is finite Galois over a number field, and a single conjugacy class is a nonempty conjugation-stable subset. Its unramified primes have positive density. Omit the finite excluded list, then choose a prime upstairs to represent the chosen element of the class. This is the qualitative theorem, with arithmetic Frobenius as defined immediately above it. No bound or unproved analytic assumption is needed. I found no applicable correction to this statement or to the maximal-order statements of Kopp–Lagarias in the journal records and correction searches checked on 29 December 2026.

The selected prime $\mathfrak q$ has $\mathfrak q^m=(u)$ with the indicated ray congruence. For a normalized finite valuation $v$ on the old list require $v(u-1)>2v(3)$. Starting with $x=1$, the Newton correction for $x^3=u$ has valuation $v(x^3-u)-v(3)>v(3)$. The new error has valuation at least twice that correction valuation, and the iterates converge to a unit root. At infinity cubing is onto. The new valuation $m$ is prime to three and remains so in either upper completion since the new prime is unramified in $k$. All other valuations are zero. This is the scalar required in SL-07.

An alternative derivation of the scalar *class* uses only the same density theorem and SL-09. Initially choose the prime to split in the elementary cubic extension cut out by $H^1(G_S,\mathbf Z/3)$ of the old lower list. This group is finite by ADT I.4.15 and the intersection with $E$ is trivial. Now apply Poitou–Tate to $\mu_3$ with $\mathfrak q$ added to $S$. Prescribe zero on $S$ and at $\mathfrak q$ the class of a uniformizer **modulo the unramified subspace**. The annihilator of the allowed variation among dual global classes consists of those unramified at $\mathfrak q$ by ADT I.2.6. These are precisely the old characters, all zero at $\mathfrak q$. The prescription is therefore in the sum of the localization image and the allowed variation by the double-annihilator identity. To identify Kummer classes of $\mu_3$ with scalars modulo cubes, for a cocycle $z$ on a finite splitting group choose $b$ with $a=\sum_g z(g)^{-1}g(b)\ne0$. Such $b$ exists since distinct field automorphisms are linearly independent (subtract a shortest relation evaluated on $xb$ from one evaluated on $b$ times one chosen image of $x$). Then $g(a)=z(g)a$, and $a^3$ is the scalar. Its Kummer class vanishes exactly when a cube root belongs to the ground field. A local class away from three is unramified exactly for valuation divisible by three by SL-06 and SL-07. This variant gives the same local changes without the assertion about the ideal $\mathfrak q^m$.


## SL-13

**The prime changes and their termination.**

**Uses.** §§11.2–11.3, through (39). Depends on (29), (36) and SL-03, SL-07–SL-12.

Write $o,h$ for the numbers of odd and even cycles of the lower permutation on $j$ labels. In all inert choices at least one cycle length is prime to three. Hence a putative constant displacement of a plus representative is zero by summing on that cycle. The invariant vectors are constant on cycles, and the augmentation equation has rank one. Quotient by the diagonal (of sum zero) leaves $o+h-2$. For a minus representative adjust by a constant to obtain actual sign minus, using invertibility of two. The alternating vectors on even cycles give $h$ independent classes, with sum zero. This includes the length-two case even when another cycle length is divisible by three. In particular
$$
\begin{array}{c|rr|r}
\text{type on }d\text{ labels}&v_+&v_-&v_--v_+\\ \hline
(2,d-2)&0&2&2\\
(1,d-1)&0&0&0\\
(1,1,1,d-3)&2&0&-2
\end{array}
\qquad
\begin{array}{c|rr|r}
\text{type on }s\text{ labels}&t_+&t_-&t_--t_+\\ \hline
(1,s-1)&0&1&1\\
(1,1,s-2)&1&0&-1
\end{array}
$$
Here $d$ is even and $s$ odd. Every squared permutation has a fixed label, even in the first row on $d$ labels.

For the initial reduction of $S_U$ choose $(1,d-1)$ on $V$. On $U$ take a symplectic pair with diagonal entries $1,-1$ and on every complementary symplectic plane use a companion matrix with characteristic polynomial $x^2+x-1$. It has determinant $-1$, hence multiplier $-1$ on that plane, and neither $1$ nor $-1$ as root. This gives $d_*=1$ and the designated eigenvectors also give nonzero coinvariants.

* To remove a plus class of $U$ choose $(1,s-1)$ on $T$. Set the translation of the fixed label to zero. Put a nonzero minus eigenvector and its negative on two entries of opposite parity of the even cycle, zero elsewhere. Its contraction with the alternating vector is twice that eigenvector. The formula of SL-03 doubles the resulting matching-sign component up to the overall minus, so $e_-=1$.
* To remove a minus class of $U$ choose $(1,1,s-2)$ and label the two fixed points 1 and 2. Use $a=e_2-e_1$ as invariant representative. Put a plus eigenvector at 2, its negative at one position of the long cycle, and zero elsewhere. The contraction is the plus eigenvector, giving $e_+=1$.

Both tuples have sum zero and $b_1(F)=0$. They are available in the specified lower coset by (29). In each case $e=t_++t_-=1$, so the $T$ condition is unchanged by SL-07. Exactly the desired $U$ sign has transverse dimension one by SL-08. Its common dimension is zero. SL-12 gives a nonzero reading of a chosen nonzero class there, and SL-10 removes one dimension, preserving the other sign. The fixed third gives the local norm and both curves have local points. This procedure ends after the initial $\dim S_U$ steps.

For the adjustment of differences use the companion blocks on **all** planes and zero translations. Then $U^{F^2}=0$, so $S_U$ stays zero, the norm condition holds, and $e_\pm=0$. Let $a,b$ be one minus the current signed differences for $C,T$, respectively, written as integers. The integer $a$ is even by (36). Choose $n\ge\max(|a|/2,|b|)$ with $n\equiv b\bmod2$. Realize $a$ by $|a|/2$ copies of the corresponding nonzero first change and fill remaining positions with zeros. Realize $b$ by $(n+b)/2$ copies of $+1$ and $(n-b)/2$ copies of $-1$ in the second table. The two permutations can be chosen independently at each of the $n$ primes. By (35) both signed differences are then one.

For either remaining excess use split primes, with upper permutation $(1,1,j-2)$ on the group being reduced and $(1,j'-1)$ on the other. Now only ordinary Frobenius invariants are relevant, of dimensions one and zero by the constant-on-cycles calculation. Take upper action $-1$ on $U$ and zero translations. Both new local conditions for the selected group are transverse by SL-07. Since its signed difference is one and the mark spans a nonzero plus line, any excess entails both a plus class independent of that mark and a nonzero minus class. Prescribe nonzero readings of these at one upper place as in SL-12. The split comparison in SL-10 removes one dimension of each sign and keeps the mark. The other two groups are unchanged. The sum of the two minus dimensions therefore decreases to zero.

The field and sign bases in SL-12 are formed **again** after each scalar change. All primes are fresh and scalar classes are cubes at the previous exceptional and ramified places. Elsewhere unit twists preserve the unramified conditions, points and norm assertion by SL-06. Multiplication of the finitely many scalars gives one scalar in $K^\times$ for both curves. This proves (39) under the indicated inputs.

## SL-14

**Interface with the vanishing argument.**

**Uses.** §11.4 up to the application of Cassels–Tate duality. Depends on SL-02, SL-03, SL-05 and SL-13.

Over the number field the same cocycle proof as in SL-05 gives
$$
0\to Q(k)/fP(k)\to\operatorname{Sel}_f(P/k)
 \to\ker\bigl(\operatorname{Sha}(P/k)\xrightarrow{f}\operatorname{Sha}(Q/k)\bigr)\to0 .
$$
Indeed a class in that kernel admits a global lift, and every such lift is locally Kummer because the original class is locally trivial. Conversely local Kummer images imply local triviality of the image. In particular (39) gives zero kernel on $\operatorname{Sha}(B)$ for $\psi$, and kernel dimensions at most one for $\varphi$ on $\operatorname{Sha}(A)$ and for $\lambda$ on $\operatorname{Sha}(J(C))$. The injection by $\psi$ carries $\operatorname{Sha}(B)[\lambda_B]$ into $\operatorname{Sha}(A)[\varphi]$ by (31).

For the finite algebra in §11.4, let $H$ denote either finite three-primary group there **after** supplying the stipulated perfect alternating form, sign involution and skew-adjoint $l$ with $l^2=-3$. Multiplication by $l$ is nilpotent and $|H/lH|=|H[l]|$. If $H$ is nonzero with the stated one-dimensional bound, lift a generator of $H/lH$ to a sign eigenvector $x$ by averaging. Iteration gives $H=\langle x,lx,l^2x,\ldots\rangle$. Until the first zero power $l^h H$, each successive quotient is a nonzero quotient of $H/lH$, of order three. A finite perfect alternating group has square order. Indeed take a point of maximal order, pair it primitively with a second point by perfectness, split off their perfect two-generator subgroup by orthogonal projection, and induct. Thus $h$ is even. The nonzero $l^{h-1}x$ pairs trivially with $x$ by opposite signs and with $lH$ by skew adjunction, impossible. This proves the needed vanishing once the duality inputs hold. It avoids any structure theorem over a ramified discrete valuation ring.

Finally the two locally trivial torsor classes are killed by three. For $C$ pull back a rational degree-one divisor of the base line. For $Y$ use $\pi^*p$ of norm $3p$. The resulting degree-one invariant classes still require [the Brauer descent step of §11.4](pairing.md#ct-09).

