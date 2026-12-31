# Exact arithmetic on cubic surfaces and quadratic-field elliptic torsion

**Verification status — PASS.** I executed the standalone Python 3 verifier twice in the read-only cloud container. Both executions completed successfully. A separate source audit found zero floating-point literals, zero `ast.Pow` nodes and zero calls to `pow`.

The main result is a complete local-global classification for the specified cube-free coefficient box of height 15. It contains exactly two everywhere locally soluble surfaces without rational points.

There is one important qualification concerning machine verification. The script verifies the finite arithmetic certificates, polynomial identities, residue-class exhaustions, group operations and point counts. The passage from those certificates to theorems uses established results including Hensel's lemma, purity for the Brauer group, global reciprocity, the geometric Picard lattice of a cubic surface and Tate's algorithm. Those background theorems have not themselves been formally proved inside Python.

I use the requested labels throughout.

- **N0** denotes established mathematics.
- **N1** denotes an explicit proved calculation, classification or certificate supplied here. This label makes no claim of priority in the research literature.
- **N2** denotes a false hypothesis or an invalid generalization.

---

# 1. Executive verdict

| Problem | Exact verdict | Status |
|---|---|---|
| Cube-free ordered coefficient tuples through 15 | 2,380 | N1 |
| Everywhere locally soluble tuples | 2,292 | N1 |
| Locally insoluble tuples | 88 | N1 |
| ELS tuples with a rational point of height at most 100 | 2,290 | N1 |
| ELS tuples with a Brauer–Manin obstruction | **Exactly 2** | N1 |
| Cassels–Guy \((5,9,10,12)\) | Constant invariant sum \(1/3\) | N0, N1 |
| Second exception \((3,4,10,15)\) | Constant invariant sum \(1/3\) | N1 |
| Smallest coefficient bound exhibiting a failure | 12 | N1 |
| Smallest obstructed Picard Artin conductor in the box | \(7,873,200\) | N1 |
| Single noncube-ratio criterion for Brauer group of order 3 | False | N2 |
| Nontrivial pure cubic extensions of \(\mathbb Q\) are cyclic | False | N2 |
| Cassels–Guy coefficient switch \(12\mapsto36\) | Everywhere-zero sum and an explicit rational point | N1 |
| Quadratic-field torsion \(C_{13}\) | Exact full group over \(\mathbb Q(\sqrt{17})\) | N1 |
| Quadratic-field torsion \(C_{16}\) | Exact full group over \(\mathbb Q(\sqrt{-15})\) | N1 |
| Quadratic-field torsion \(C_{18}\) | Exact full group over \(\mathbb Q(\sqrt{33})\) | N1 |
| Quadratic-field torsion \(C_3^2\) | Exact full group over \(\mathbb Q(\sqrt{-3})\) | N1 |
| Quadratic-field torsion \(C_4^2\) | Exact full group over \(\mathbb Q(i)\) | N1 |
| Forced fields for full level 3 and level 4 | Both established by the Weil pairing | N0 |
| Bad-prime Kodaira symbols and Tamagawa numbers | Computed at every bad prime of all five models | N1 |

Here \(C_n=\mathbb Z/n\mathbb Z\).

The two exceptional surfaces are

\[
\boxed{3x^3+4y^3+10z^3+15t^3=0}
\]

and

\[
\boxed{5x^3+9y^3+10z^3+12t^3=0.}
\]

The classification is unconditional. It does not assume that the Brauer–Manin obstruction explains every failure of the Hasse principle on cubic surfaces.

---

# 2. Local solubility and the exhaustive census

## 2.1. Exact local criterion — N0

Write

\[
S_{\mathbf a}\colon
F_{\mathbf a}(\mathbf x)=\sum_{i=0}^3 a_ix_i^3=0.
\]

All coefficients considered are positive, nonzero and cube-free.

Smoothness over \(\mathbb Q\) follows immediately from the four partial derivatives \(3a_ix_i^2\).

Real solubility follows, for example, from the real point

\[
(\sqrt[3]{a_1},-\sqrt[3]{a_0},0,0).
\]

### Good primes

Suppose \(p\nmid 3a_0a_1a_2a_3\).

Chevalley–Warning gives a nonzero solution of the cubic equation in four variables over \(\mathbb F_p\). Every nonzero solution is smooth because the coefficients and 3 are units.

Hensel's lemma therefore gives a \(\mathbb Q_p\)-point.

Only primes dividing \(3a_0a_1a_2a_3\) require computation.

### Bad primes and valuation normalization

Let \(e_i=v_p(a_i)\in\{0,1,2\}\).

For each \(k\in\{0,1,2\}\), put \(s=p^k\) and define

\[
b_i=
\begin{cases}
a_i/s,&e_i\geq k,\\
p^3a_i/s,&e_i<k.
\end{cases}
\]

This corresponds to dividing the original equation by \(p^k\) and replacing the coordinates associated with \(e_i<k\) by \(pX_i\).

**Lemma.** The original equation has a nonzero \(p\)-adic solution exactly when one of these three normalized equations has a solution with \(b_jX_j\) a unit for some \(j\).

**Proof.** Scale a local solution to primitive integral coordinates. Its least term valuation is at most 2, since some coordinate is a unit. Choose that valuation as \(k\). Every coefficient of smaller valuation must have its associated coordinate divisible by \(p\). The transformation above produces the desired normalized equation. The inverse transformation proves sufficiency. \(\square\)

Consequently:

- For \(p\ne3\), it suffices to find a normalized solution modulo \(p\) with \(b_jX_j\) a unit.
- For \(p=3\), it suffices to find one modulo 9 with \(b_jX_j\) a unit.

For the second assertion, cube residues of units modulo 9 are precisely \(1,-1\). A solution modulo 9 has a nonzero derivative of valuation 1 in the selected variable. Changing that variable by a multiple of 3 permits a lift modulo 27. Strong Hensel lifting then applies because

\[
v_3(F)\geq3>2v_3(F')=2.
\]

The verifier explicitly performs the lifts through \(p^3\), including the ramified case \(p=3\).

## 2.2. Explicit local certificates for both exceptional surfaces — N1

The following coordinates are in the **original sorted coefficient order**. All use \(s=1\).

| Surface | Modulo 8 | Modulo 27 | Modulo 125 |
|---|---|---|---|
| \((3,4,10,15)\) | \((1,1,1,1)\) | \((2,1,2,0)\) | \((29,3,4,4)\) |
| \((5,9,10,12)\) | \((5,1,1,1)\) | \((8,2,2,2)\) | \((4,49,4,3)\) |

For example, Cassels–Guy at 3 gives

\[
5(8)^3+9(2)^3+10(2)^3+12(2)^3
=2808=104\cdot27.
\]

The derivative in the first coordinate has valuation 1.

At 2, the same surface gives

\[
5(5)^3+9+10+12=656=82\cdot8.
\]

Its first derivative is odd.

These certificates, together with the good-prime argument, prove everywhere-local solubility.

## 2.3. Complete bounded census — N1

Define coefficient height by \(H_c=\max_i a_i\), and rational-point height by the maximum absolute value of primitive integral coordinates.

I used the entire ordered coefficient box

\[
1\leq a_0\leq a_1\leq a_2\leq a_3\leq15
\]

with every coefficient cube-free. There are 14 possible individual coefficients, giving

\[
\binom{17}{4}=2380
\]

ordered tuples.

The rational search uses the identity

\[
a_0x^3+a_1y^3=-a_2z^3-a_3t^3.
\]

A dictionary of left-hand sums gives a complete search with quadratic dependence on the coordinate bound.

### Executed census

| Search bound | ELS tuples with a point found | ELS tuples remaining |
|---:|---:|---:|
| 3 | 2,165 | 127 |
| 10 | 2,254 | 38 |
| 30 | 2,284 | 8 |
| 100 | 2,290 | 2 |

The remaining two tuples are exactly the exceptional surfaces displayed above.

The Brauer calculations below prove their insolubility at **every** rational-point height.

### Structured families

I also examined the primes

\[
\mathcal P=\{2,3,5,7,11,13\}.
\]

| Family | Parameter range | Total | ELS | ELS with points |
|---|---|---:|---:|---:|
| \((1,p,q,pq^2)\) | Ordered distinct \(p,q\in\mathcal P\) | 30 | 14 | 14 |
| \((1,2,p,2p)\) | \(p\in\mathcal P\setminus\{2\}\) | 5 | 3 | 3 |

All 14 soluble members of the first family have witnesses of height at most 10. All three soluble members of the second have witnesses of height at most 3.

There are no Brauer–Manin-obstructed ELS members in these two finite parameter ranges.

---

# 3. Brauer groups and explicit obstruction classes

## 3.1. Two corrections to the proposed hypotheses — N2

### Pure cubic extensions

For a rational noncube \(\theta\),

\[
\mathbb Q(\sqrt[3]{\theta})/\mathbb Q
\]

is a non-Galois cubic extension. Its other roots require a primitive cube root of unity.

The appropriate cyclic Kummer extension is

\[
k=\mathbb Q(\zeta),\qquad
\zeta^2+\zeta+1=0,\qquad
M=k(\sqrt[3]{\theta}).
\]

The resulting class over \(k\) can be corestricted to \(\mathbb Q\).

### The single-ratio criterion

The condition

\[
\frac{a_0a_1}{a_2a_3}\notin\mathbb Q^{\times3}
\]

does not imply that the algebraic Brauer quotient has order 3.

A counterexample is

\[
x^3+y^3+2z^3+2t^3=0.
\]

The specified ratio is \(1/4\), a noncube, but the algebraic Brauer quotient is trivial.

A Picard-lattice argument establishing this counterexample and the correct Brauer group for our two exceptional surfaces follows.

## 3.2. The geometric Picard calculation — N0, N1

Let \(P=\operatorname{Pic}(\overline S)\). Over an algebraic closure, a smooth cubic surface is the blow-up of the plane at six points. Consequently \(P\) is a unimodular lattice of rank 7.

In Fermat coordinates, write nine of its lines as

\[
L_{ij}\colon
X_0+\zeta^iX_1=X_2+\zeta^jX_3=0,
\qquad i,j\in\mathbb Z/3.
\]

Their intersection rules are

\[
L_{ij}^2=-1,
\]

and two distinct grid lines meet exactly when they share a row or column. Every row and column sums to the hyperplane class \(H\).

Let \(U\) multiply the last two Fermat coordinates by \(\zeta\). It fixes the nine grid lines. The lattice generated by

\[
H,L_{00},L_{01},L_{10},L_{11}
\]

has Gram determinant of absolute value 3. Hence it is primitive.

A line \(T\) from a transverse grid has three pairwise skew translates under \(U\). The differences

\[
T-UT,\quad UT-U^2T
\]

have Gram matrix

\[
\begin{pmatrix}-2&1\\1&-2\end{pmatrix}
\]

of determinant 3. They span a primitive rank-two lattice.

These two complementary rank calculations imply

\[
P^U=B=\langle H,L_{00},L_{01},L_{10},L_{11}\rangle,
\qquad H^1(U,P)=0.
\]

For the counterexample \((1,1,2,2)\), the remaining action is complex conjugation. In the alternate basis

\[
H,L_{11},L_{12},L_{21},L_{22},
\]

it is a permutation action. Its first cohomology vanishes. Inflation–restriction gives the asserted trivial Brauer quotient.

### The two exceptional surfaces

For each of the exceptional surfaces, the three coefficient ratios relative to the first coefficient are independent modulo rational cubes.

The verifier checks this by taking the determinant modulo 3 of their valuation matrix at \(2,3,5\).

Over \(k\), the splitting group is therefore \(C_3^3\).

After removing \(U\), the remaining group shifts rows and columns independently. Let \(W\) shift both simultaneously and let \(\sigma\) shift columns.

The \(W\)-invariant lattice has basis

\[
H,\qquad R=L_{00}-L_{12},\qquad
S=L_{01}-L_{10}.
\]

Indeed, the row and column relations give these generators, and their coordinate matrix in \(B\) has a unit minor. The differences of three skew diagonal lines give the same primitive determinant-3 argument as above, establishing \(H^1(W,B)=0\).

The remaining action is

\[
\sigma R=S,\qquad \sigma S=-R-S.
\]

The norm vanishes on the span of \(R,S\). On that span the determinant of \(\sigma-1\) is 3. Hence

\[
H^1(C_3^3,P)\cong C_3.
\]

Over \(\mathbb Q\), restriction is injective because the full \(C_3^3\)-invariant lattice is \(\mathbb ZH\), with trivial conjugation action.

The Hochschild–Serre sequence therefore bounds the Brauer quotient by order 3.

The nonzero adelic sums constructed below prove that this bound is attained.

Thus, for both exceptional surfaces,

\[
\boxed{\operatorname{Br}(S)/\operatorname{Br}(\mathbb Q)
\cong C_3.}
\]

Here the quotient by \(\operatorname{Br}(\mathbb Q)\) means the quotient by its image.

---

## 3.3. An explicit cyclic-algebra construction — N1

I use a common construction for the two exceptional surfaces and the coefficient-switch family.

Write the equation in the form

\[
ax^3+by^3+cz^3+dt^3=0,
\]

and put

\[
A=\frac ba,\qquad B=\frac ca,\qquad
\theta=\frac{ad}{bc}.
\]

Then

\[
x^3+Ay^3+Bz^3+AB\theta t^3=0.
\]

Choose a positive integer \(n\), replace \(\theta\) by its cube-equivalent representative \(\Theta=n^3\theta\), and let

\[
u^3=A,\qquad w^3=\Theta.
\]

We need three rational linear forms \(r,s,h\) satisfying

\[
r^3+As^3+A^2h^3-3Arsh
=\frac{n^3}{B}(x^3+Ay^3).
\]

The left side is the norm of \(r+su+hu^2\).

The following data work exactly.

| Equation in working coordinate order | \(A\) | \(n\) | \(\Theta\) | \((r,s,h)\) |
|---|---:|---:|---:|---|
| \((5,10,9,d)\) | 2 | 3 | \(3d/2\) | \((-x,2x-y,2y)\) |
| \((3,15,4,10)\) | 5 | 2 | 4 | \((x,x+y,y)\) |

For the first row the norm identity reduces to

\[
N(-1+2u)=15,\qquad u^3=2.
\]

For the second row it reduces to

\[
N(1+u)=6,\qquad u^3=5.
\]

Both identities are independently checked by the verifier.

Define \(Z=nz\) and the following cubic form with coefficients in \(k\).

\[
\boxed{
f=(r-Z)^3-Z^3+3AZsh
+\zeta A(s^3+\Theta t^3)
+\zeta^2 A^2h^3.
}
\]

For the corresponding cyclic extension \(M=k(w)\), use the class

\[
\mathcal B=(M/k,f/\ell^3),
\]

where \(\ell\) is any nonzero rational linear form.

The factor \(\ell^3\) makes the expression homogeneous of degree zero and has trivial cubic symbol.

The desired rational class is

\[
\mathcal A=\operatorname{Cor}_{k/\mathbb Q}\mathcal B.
\]

### Proof that the class extends over the surface

Put

\[
U_i=r+\zeta^isu+\zeta^{2i}hu^2,\qquad
V_i=Z+\zeta^iuwt.
\]

On the surface,

\[
\prod_i U_i=-\prod_i V_i.
\]

Set

\[
q_i=-V_i/U_i,\qquad
G=1+q_0+q_0q_1.
\]

Then \(\prod q_i=1\).

Let \(\tau\) send \(u\) to \(\zeta u\), and \(\sigma\) send \(w\) to \(\zeta w\), initially treating the two cubic algebras as tensor factors. Thus \(\tau\) rotates both triples, and \(\sigma\) rotates only the \(V_i\).

One obtains

\[
\frac{\tau G}{G}=\frac1{q_0}
\]

and, by direct algebraic expansion,

\[
\boxed{3f=U_0^2U_1\prod_{j=0}^2\sigma^jG.}
\]

The script verifies this polynomial identity by exact interpolation. After clearing denominators, it is homogeneous of degree 6 in \(r,su,hu^2,Z\). Setting \(Z=1\) and testing the full \(7^3\) grid proves the identity coefficientwise.

For the divisor calculation, let \(L_{ij}\) denote \(U_i=V_j=0\). Define

\[
D=\operatorname{div}(G)+L_{01}+L_{02}+L_{12}.
\]

The formula for \(\tau G/G\) and the row-column divisor relations imply \(\tau D=D\).

Taking the norm in the \(w\)-factor gives

\[
N_{M/k}D=\operatorname{div}(f)
\]

when the latter is interpreted as the divisor of the cubic section. In homogeneous degree zero,

\[
\operatorname{div}(f/\ell^3)
=N_{M/k}(D-H_\ell).
\]

The cyclic-algebra residue criterion and purity therefore extend the class to the smooth surface.

The tensor-factor formulation also covers the specialization where the two cubic extensions coincide. Alternatively, the \(d=36\) specialization can be handled directly using \(w\in k(u)\) and the three possible values of \(w/u\).

---

# 4. Exact cubic Hilbert symbols

## 4.1. Normalization — N0

I encode cubic roots of unity by

\[
1\longleftrightarrow0,\qquad
\zeta\longleftrightarrow1,\qquad
\zeta^2\longleftrightarrow2.
\]

Write

\[
[x,y]_v\in\mathbb F_3
\]

for the exponent obtained by applying arithmetic local reciprocity to \(x\) and evaluating its action on a cube root of \(y\).

Thus the corresponding rational invariant is \([x,y]_v/3\).

Changing the reciprocity convention negates all exponents. The obstruction remains unchanged.

## 4.2. Tame places — N0

At a finite place of \(k\) away from 3 with residue cardinality \(q\), write

\[
x=\varpi^iu,\qquad y=\varpi^jv
\]

with \(u,v\) units. The tame formula is

\[
\boxed{
\zeta^{[x,y]_v}
=\left(\frac{\overline v^{\,i}}{\overline u^{\,j}}\right)^{(q-1)/3}.
}
\]

The possible sign factor is harmless because \(-1\) is a cube.

The script implements this formula over both split and inert primes. It uses integer-pair multiplication and binary multiplication loops.

## 4.3. The wild place above 3 — N0, N1

Let

\[
F=\mathbb Q_3(\zeta),\qquad \pi=1-\zeta.
\]

Then

\[
\pi^2=3\pi-3.
\]

Represent \(a+b\pi\) by the pair \((a,b)\). Exact multiplication is

\[
(a,b)(c,d)=(ac-3bd,\ ad+bc+3bd).
\]

Choose the unit classes

\[
V=1+\pi^2,\qquad W=1+\pi^3.
\]

The four elements

\[
\pi,\zeta,V,W
\]

form a basis of \(F^\times/F^{\times3}\).

Indeed, the 3-adic logarithm gives

\[
(1+\pi^2\mathcal O_F)^3=1+\pi^4\mathcal O_F.
\]

Since \((\pi^4)=(9)\), each unit class is uniquely represented modulo 9 by

\[
\pm\zeta^aV^bW^c,\qquad a,b,c\in\{0,1,2\}.
\]

The verifier checks all 54 distinct unit residues.

Write

\[
x\sim\pi^i\zeta^aV^bW^c,\qquad
y\sim\pi^j\zeta^dV^eW^f.
\]

The exact symbol is

\[
\boxed{
[x,y]_3=2(if-cj)+ae-bd\pmod3.
}
\]

### Derivation

The extension obtained by adjoining a cube root of \(W\) is unramified. Substituting \(1+\pi z\) for that cube root produces the residue equation

\[
z^3-z=1.
\]

Arithmetic Frobenius sends \(z\) to \(z+1\), yielding

\[
[\pi,W]=2.
\]

Units pair trivially with the unramified class \(W\).

The Steinberg relation applied to \(1-\zeta=\pi\) gives

\[
[\pi,\zeta]=0.
\]

The exact cube classes computed in the script are

\[
\begin{array}{c|c}
x&(i,a,b,c)\\ \hline
1+\pi&(0,2,2,0)\\
-\pi&(1,0,0,0)\\
1+2\pi&(0,1,0,2)\\
-2\pi&(1,0,1,1).
\end{array}
\]

Applying the Steinberg relation to \(1+\pi\) and \(1+2\pi\) gives

\[
[\pi,V]=0,\qquad [\zeta,V]=1.
\]

Alternation and bilinearity finish the proof.

The code additionally checks the Steinberg relation on a deterministic grid at the wild place, two inert tame places and both places above 7.

---

# 5. Complete Brauer–Manin evaluations

## 5.1. Vanishing outside \(2,3,5\) — N0, N1

For all certificates considered here, the only rational primes dividing the coefficients, the Kummer parameters or the norm construction are \(2,3,5\).

At every other finite prime:

1. The diagonal surface has a smooth proper integral model.
2. The constant cubic algebras in the construction are étale.
3. The divisor-norm calculation extends over the integral model. No extra vertical component occurs, since the relevant linear forms and the numerator of \(G\) remain nonzero at the generic point of the special fiber.
4. The resulting evaluation belongs to the Brauer group of the local integer ring, which is zero.

At the real place, a 3-torsion class evaluates to zero because \(\operatorname{Br}(\mathbb R)\) has order 2.

At 5 all our \(\Theta\) are rational units. The cube map is bijective on \(\mathbb F_5^\times\) and on the principal units of \(\mathbb Q_5\). Hence \(\Theta\) is a local cube.

Therefore only 2 and 3 can contribute.

Corestriction has the local invariant compatibility

\[
\operatorname{inv}_p\operatorname{Cor}(\mathcal B)
=\sum_{v\mid p}\operatorname{inv}_v(\mathcal B).
\]

There is one place of \(k\) above 2 and one above 3.

## 5.2. Cassels–Guy — N0, N1

Use the coordinate order

\[
5x^3+10y^3+9z^3+12t^3=0.
\]

Here

\[
A=2,\quad \Theta=18,\quad
(r,s,h,Z)=(-x,2x-y,2y,3z).
\]

### At 2

Primitive solutions modulo 8 force both \(x,z\) odd.

The cubic form satisfies

\[
f\equiv1\pmod2.
\]

The tame formula gives

\[
[f,18]_2=0.
\]

### At 3

Primitive solutions modulo 27 force \(t\) to be a unit. Scale to \(t=1\).

Enumerate triples modulo 81 satisfying the cubic equation modulo 243.

The higher equation modulus ensures that every retained triple lifts while preserving its coordinates modulo 81. In fact at least one partial derivative has valuation 1, and the strong Hensel correction is divisible by 81.

The computation gives

| \(v_\pi(f)\) | \([f,18]_3\) | Number of lifting residue classes |
|---:|---:|---:|
| 3 | 1 | 2,187 |

This enumeration is exhaustive. The value of \(f\) modulo \(81=\pi^8\) determines its cube class because

\[
v_\pi(f)+4=7\leq8.
\]

Thus

\[
\boxed{
\sum_v\operatorname{inv}_v\mathcal A(P_v)=\frac13
}
\]

for every adelic point.

Global reciprocity excludes a rational point.

## 5.3. The second exceptional surface — N1

Use the order

\[
3x^3+15y^3+4z^3+10t^3=0.
\]

Here

\[
A=5,\quad\Theta=4,\quad
(r,s,h,Z)=(x,x+y,y,2z).
\]

### At 2

Primitive solutions modulo 8 force \(x,y\) odd. The cubic form reduces to

\[
f\equiv1+\zeta^2=\zeta\pmod2.
\]

Since \(v_2(4)=2\), the tame formula gives

\[
[f,4]_2=1.
\]

### At 3

The same exhaustive lifting calculation yields

| \(v_\pi(f)\) | \([f,4]_3\) | Number of lifting residue classes |
|---:|---:|---:|
| 1 | 0 | 2,187 |

Consequently

\[
\boxed{
\sum_v\operatorname{inv}_v\mathcal A(P_v)=\frac13
}
\]

on the entire adelic space.

This proves the second Hasse-principle failure.

## 5.4. Exhaustive classification theorem — N1

**Theorem.** Among all 2,380 ordered positive cube-free coefficient tuples of height at most 15, the complete list of Brauer–Manin-obstructed everywhere locally soluble diagonal cubic surfaces is

\[
\boxed{\{(3,4,10,15),(5,9,10,12)\}.}
\]

**Proof.** The exact local test excludes 88 tuples. Of the remaining 2,292 tuples, the complete bounded search supplies rational points on 2,290. For each of the other two surfaces the explicitly constructed class has constant nonzero adelic invariant sum. This exhausts the box. \(\square\)

---

# 6. Exact coefficient-switching law

## 6.1. A finite switching classification — N1

Consider the family

\[
S_d\colon5x^3+10y^3+9z^3+dt^3=0
\]

with

\[
d\in\{4,6,12,36\}.
\]

The same cubic-algebra construction applies to each member. Its Kummer parameter is

\[
\Theta_d=\frac{3d}{2}.
\]

The exact computation gives the following law for the constructed class. All entries are invariant exponents modulo 3.

| \(d\) | \(\Theta_d\) | Image at 2 | Image at 3 | Possible total sums | Rational witness |
|---:|---:|---|---|---|---|
| 4 | 6 | \(\{0\}\) | \(\{0,1,2\}\) | \(\{0,1,2\}\) | \((1,0,-1,1)\) |
| 6 | 9 | \(\{0\}\) | \(\{0,1,2\}\) | \(\{0,1,2\}\) | \((1,1,-1,-1)\) |
| 12 | 18 | \(\{0\}\) | \(\{1\}\) | \(\{1\}\) | Impossible |
| 36 | 54 | \(\{0\}\) | \(\{0\}\) | \(\{0\}\) | \((-3,-6,-1,4)\) |

In particular,

\[
\boxed{
12\longmapsto36
\quad\Longrightarrow\quad
1\longmapsto0\pmod3.
}
\]

Returning to the original coefficient order, the switched surface is

\[
5x_0^3+9x_1^3+10x_2^3+36x_3^3=0.
\]

Its rational witness is

\[
\boxed{(-3,-1,-6,4)}.
\]

Direct substitution gives

\[
-135-9-2160+2304=0.
\]

### The wild calculation at \(d=36\)

Primitive solutions force \(3\mid x,y\) and \(t\) a unit. Writing \(x=3X,\ y=3Y\) and setting \(t=1\) yields

\[
15X^3+30Y^3+z^3+4=0.
\]

The original evaluation cubic is divisible by 27, a cube, which can be removed.

The complete lifting residue census is

| \(d\) | \(v_\pi\) after normalization | Counts for symbols \(0,1,2\) |
|---:|---:|---|
| 4 | 1 | 1,458, 1,458, 1,458 |
| 6 | 3 | 729, 729, 729 |
| 12 | 3 | 0, 2,187, 0 |
| 36 | 1 | 2,187, 0, 0 |

This proves the switching law by exhaustive calculation with the derived local reciprocity formula.

### A limitation of proposed universal switching laws — N2

The perturbations \(12\mapsto4\) and \(12\mapsto6\) both produce rational points, although the constructed local invariant at 3 takes every value.

A rational point guarantees the existence of an adelic point orthogonal to the Brauer group. It does not force the invariant sum to vanish on every adelic point.

The table also disproves a rule depending only on the new coefficient modulo 3. In particular, \(6,12,36\) are all congruent to zero modulo 3 and exhibit three different invariant images.

---

# 7. Conductors, finite-field counts and zeta functions

## 7.1. The conductor convention — N0, N1

The question does not specify which conductor is intended. I use the Artin conductor of the rational geometric Picard representation, equivalently the finite-image representation on the Tate-twisted second cohomology.

For the three unordered partitions of the four coefficients into pairs, form

\[
r_1=\frac{a_0a_1}{a_2a_3},\quad
r_2=\frac{a_0a_2}{a_1a_3},\quad
r_3=\frac{a_0a_3}{a_1a_2}.
\]

Write each ratio modulo cubes as \(uv^2\), with \(u,v\) coprime positive square-free integers.

The associated two-dimensional Artin factor has conductor

\[
D(u,v)=
\begin{cases}
3u^2v^2,&u^2\equiv v^2\pmod9,\\
27u^2v^2,&\text{otherwise}.
\end{cases}
\]

This is the absolute pure cubic discriminant formula, with the split cube-class case interpreted as the quadratic cyclotomic factor of conductor 3.

The Picard representation consists of a trivial line and the three corresponding two-dimensional representations. This follows from the diagonal Frobenius trace formula below, or from the character decomposition of the Fermat cubic.

Thus

\[
N_{\rm Pic}=\prod_{i=1}^3D(u_i,v_i).
\]

### Executed conductor census

| Surface or class | \(N_{\rm Pic}\) |
|---|---:|
| Minimum over the entire box | 27 |
| Number attaining 27 | 14 |
| \((3,4,10,15)\) | 7,873,200 |
| \((5,9,10,12)\) | 70,858,800 |

The smallest conductor among the obstructed members of this box is therefore \(7,873,200\).

This is a bounded minimality statement.

## 7.2. Diagonal finite-field point-count formula — N0

Suppose \(p\nmid3a_0a_1a_2a_3\).

When \(p\equiv2\pmod3\), cubing is a permutation of \(\mathbb F_p\). It follows that

\[
\#S(\mathbb F_p)=1+p+p^2.
\]

When \(p\equiv1\pmod3\), let \(k_p\) count the cube ratios among \(r_1,r_2,r_3\).

Then

\[
\boxed{\#S(\mathbb F_p)=1+p^2+p(3k_p-2).}
\]

To obtain this formula, introduce a nontrivial cubic character and expand the four cubic exponential sums by Gauss sums. Summation over the nonzero additive-character parameter kills every term except those containing two copies of the character and two copies of its inverse.

The surviving terms use the identity

\[
G(\chi)G(\bar\chi)=p.
\]

Each of the three complementary partitions contributes 2 when its ratio is a cube and \(-1\) otherwise. Adding the hyperplane contribution gives

\[
1+2k_p-(3-k_p)=3k_p-2.
\]

### Exact counts checked by direct enumeration — N1

| Prime | Cassels–Guy | \((3,4,10,15)\) |
|---:|---:|---:|
| 7 | 36 | 36 |
| 11 | 133 | 133 |
| 13 | 183 | 144 |
| 17 | 307 | 307 |
| 19 | 381 | 324 |
| 23 | 553 | 553 |
| 31 | 900 | 993 |
| 37 | 1,407 | 1,407 |

In every entry, the script independently computes the affine convolution count and verifies the predicted projective count.

## 7.3. Exact diagonal zeta functions — N0

Write

\[
Z(S/\mathbb F_p,T)=
\exp\left(\sum_{m\ge1}\frac{\#S(\mathbb F_{p^m})}{m}T^m\right).
\]

For \(p\equiv1\pmod3\),

\[
\boxed{
Z(S/\mathbb F_p,T)=
\frac1{
(1-T)(1-p^2T)
(1-pT)^{1+2k_p}
(1+pT+p^2T^2)^{3-k_p}
}.
}
\]

For \(p\equiv2\pmod3\),

\[
\boxed{
Z(S/\mathbb F_p,T)=
\frac1{
(1-T)(1-p^2T)
(1-pT)^4(1+pT)^3
}.
}
\]

In the second formula the Frobenius traces on the Picard lattice alternate between 1 and 7. In the first formula the eigenvalues on the primitive Tate-twisted representation are determined by the three cubic-character pairs.

## 7.4. A non-diagonal cubic and its exact zeta defect — N1

For a genuinely non-diagonal example, consider over \(\mathbb F_2\)

\[
C\colon X_0^2X_1+X_1^2X_2+X_2^2X_3+X_3^2X_0=0.
\]

Its gradient is a permutation of the four coordinate squares, proving smoothness.

The script constructs the six finite fields of orders \(2^m\), \(1\le m\le6\), using explicit binary polynomial representations. It checks that multiplication by every nonzero element permutes the field.

The point counts are

| \(m\) | \(2^m\) | \(\#C(\mathbb F_{2^m})\) | Primitive normalized Frobenius trace |
|---:|---:|---:|---:|
| 1 | 2 | 11 | 2 |
| 2 | 4 | 29 | 2 |
| 3 | 8 | 89 | 2 |
| 4 | 16 | 369 | 6 |
| 5 | 32 | 1,121 | 2 |
| 6 | 64 | 4,289 | 2 |

The primitive trace is

\[
s_m=\frac{\#C(\mathbb F_{2^m})-1-2^{2m}}{2^m}-1.
\]

For a smooth cubic surface, the primitive geometric Picard representation has dimension 6. Hence its normalized characteristic polynomial is determined by the first six traces.

Newton's identities give

\[
P_{\rm prim}(U)
=1-2U+U^2-U^4+2U^5-U^6
=(1-U)^2(1-U^4).
\]

Consequently

\[
\boxed{
Z(C/\mathbb F_2,T)=
\frac1{(1-T)(1-4T)(1-2T)^3(1-16T^4)}.
}
\]

---

# 8. Quadratic-field elliptic torsion

## 8.1. Background and conventions — N0

Mazur's theorem gives the 15 rational torsion groups. The quadratic-field classification of Kamienny and Kenku–Momose gives the 26 possibilities described in the question.

Use the generalized Weierstrass model

\[
E\colon y^2+a_1xy+a_3y
=x^3+a_2x^2+a_4x+a_6.
\]

A model is recorded by the five-tuple

\[
[a_1,a_2,a_3,a_4,a_6].
\]

For each row below, \(t=\sqrt D\) in the indicated field.

## 8.2. Explicit curves and generators — N1

| Desired group | \(D\) | Weierstrass coefficients | Generators |
|---|---:|---|---|
| \(C_{13}\) | 17 | \([-9+2t,-74+18t,-74+18t,0,0]\) | \((0,0)\) |
| \(C_{16}\) | −15 | \([16+t,-60+4t,-60+4t,0,0]\) | \((0,0)\) |
| \(C_{18}\) | 33 | \([-7-2t,-27-5t,1-t,0,0]\) | \((-14-2t,-136-24t)\) |
| \(C_3^2\) | −3 | \([0,0,1,0,0]\) | \((0,0),\,(-1,(t-1)/2)\) |
| \(C_4^2\) | −1 | \([1,-2,0,-9,0]\) | \((3t,-6+3t),\,(9,18)\) |

Every coordinate is an exact quadratic number.

---

## 8.3. Modular construction of the cyclic examples — N1

Start with Tate normal form

\[
E(b,c)\colon y^2+(1-c)xy-by=x^3-bx^2,
\qquad P=(0,0).
\]

Set

\[
c=s(r-1),\qquad b=rc.
\]

The duplication formula gives

\[
2P=(b,bc).
\]

For a multiple \(nP=(x_n,y_n)\) away from the exceptional denominators, the chord through \(P\) has slope \(\lambda_n=y_n/x_n\), giving

\[
x_{n+1}=\frac{b\lambda_n}{x_n},
\]

\[
y_{n+1}=b-(\lambda_n+1-c)x_{n+1}.
\]

These recurrences yield affine modular equations.

### Order 13

The equality \(x_7=x_6\) gives

\[
r(s-1)^3(rs-2r+1)-(r-s)^3=0.
\]

Restricting to \(r=3+2s\) gives a factor \(s^2-s-4\).

Choose

\[
s=\frac{1-\sqrt{17}}2,\qquad r=3+2s.
\]

Then

\[
c=10-2\sqrt{17},\qquad
b=74-18\sqrt{17}.
\]

This provides an explicit quadratic point of the nonsingular Tate-normal-form locus of \(X_1(13)\).

Direct scalar multiplication verifies exact order 13.

### Order 16

The equation \(x_9=x_7\) gives

\[
(r-s)^2(rs^2-3rs+r+s^2)
-r(s-1)(r-s^2+s-1)^2=0.
\]

On the slice \(r=s-6\), there is a factor

\[
s^2-5s+10.
\]

Take

\[
s=\frac{5+\sqrt{-15}}2,\qquad r=s-6.
\]

Then

\[
c=-15-\sqrt{-15},\qquad
b=60-4\sqrt{-15}.
\]

The point \(P=(0,0)\) satisfies

\[
[16]P=\mathcal O,\qquad [8]P\ne\mathcal O.
\]

It gives the desired quadratic point of \(X_1(16)\).

### Order 18

Put

\[
t=\sqrt{33},\qquad
s=\frac{7+t}{2},\qquad r=s^2-s+1.
\]

The order-9 relation \(x_4=x_5\) gives the Tate-normal-form precursor.

After scaling by \(6+t\) in Weierstrass weights \(1,2,3\), the model becomes

\[
y^2+(-7-2t)xy+(1-t)y
=x^3+(-27-5t)x^2.
\]

The point \(P=(0,0)\) has order 9 and

\[
T=\left(\frac{t-17}{8},-\frac{61+19t}{16}\right)
\]

has order 2.

Their sum is

\[
G=P+T=(-14-2t,-136-24t).
\]

The verifier checks

\[
[18]G=\mathcal O,\qquad
[9]G\ne\mathcal O,\qquad
[6]G\ne\mathcal O.
\]

Therefore \(G\) has exact order 18, giving a quadratic point of \(X_1(18)\).

In each construction the final exact group computation excludes cuspidal or lower-order specializations.

---

# 9. Rank-two torsion and the Weil pairing

## 9.1. Full level 3 — N0, N1

Let \(t=\sqrt{-3}\) and consider

\[
E_3\colon y^2+y=x^3.
\]

Choose

\[
P=(0,0),\qquad Q=\left(-1,\frac{t-1}{2}\right).
\]

Both points have exact order 3.

For a point \(R\), write \(L_R\) for its normalized tangent line. At a flex,

\[
\operatorname{div}(L_R)=3[R]-3[\mathcal O].
\]

Thus the Weil-pairing formula gives

\[
e_3(P,Q)=-\frac{L_P(Q)}{L_Q(P)}
=\frac{-1-t}{2}.
\]

This is a primitive cube root of unity.

The verifier checks both the exact pairing and the nine distinct sums

\[
iP+jQ,\qquad 0\le i,j<3.
\]

Hence \(E_3[3]\subset E_3(K)\).

### Why the field is forced

The Weil pairing is Galois equivariant and nondegenerate.

Full rational 3-torsion implies that a primitive third root of unity belongs to \(K\). Since \(K\) is quadratic,

\[
\boxed{K=\mathbb Q(\sqrt{-3}).}
\]

## 9.2. Full level 4 — N0, N1

Take \(t=i\) and

\[
E_4\colon y^2+xy=x^3-2x^2-9x.
\]

Use

\[
P=(3i,-6+3i),\qquad Q=(9,18).
\]

Their doubles are

\[
2P=(0,0),\qquad 2Q=(4,-2).
\]

Both points have exact order 4.

For a point \(R\) of exact order 4, put

\[
f_R=\frac{L_R^2}{x-x(2R)}.
\]

The tangent and vertical-line divisors give

\[
\operatorname{div}(f_R)=4[R]-4[\mathcal O].
\]

The pairing calculation gives

\[
f_P(Q)=-27-36i,\qquad
f_Q(P)=-36+27i,
\]

and therefore

\[
\boxed{e_4(P,Q)=i.}
\]

The script also enumerates 16 distinct sums.

The same Galois-equivariance argument implies

\[
\boxed{K=\mathbb Q(i)}
\]

whenever a quadratic field contains the full 4-torsion of an elliptic curve.

---

# 10. Exact full-torsion upper bounds

## 10.1. Reduction theorem — N0

At a prime of good reduction with residue characteristic \(p\), reduction injects the prime-to-\(p\) torsion into the finite reduced elliptic curve.

For the primes used here, the completions are \(\mathbb Q_p\) with \(p>2\). The formal logarithm identifies the reduction kernel with a torsion-free additive subgroup. Hence reduction is injective on all torsion.

It follows that

\[
\#E(K)_{\mathrm{tors}}
\mid
\gcd_{\mathfrak p\in S}
\#\widetilde E(\mathbb F_{\mathfrak p}).
\]

## 10.2. Executed reduction certificates — N1

In this table \((p,r,N)\) means that \(t=\sqrt D\) reduces to \(r\pmod p\), with exactly \(N\) points on the reduced curve.

| Group | First good prime | Second good prime | GCD | Constructed subgroup size |
|---|---|---|---:|---:|
| \(C_{13}\) | \((19,6,13)\) | \((43,19,52)\) | 13 | 13 |
| \(C_{16}\) | \((17,6,16)\) | \((19,2,16)\) | 16 | 16 |
| \(C_{18}\) | \((17,4,18)\) | \((29,2,36)\) | 18 | 18 |
| \(C_3^2\) | \((7,2,9)\) | \((13,6,9)\) | 9 | 9 |
| \(C_4^2\) | \((13,5,16)\) | \((17,4,16)\) | 16 | 16 |

The verifier checks splitting, nonvanishing of the discriminant and the complete finite-field equation at each listed prime.

The upper bounds coincide with the independently established subgroup orders.

**Thus all five displayed groups are the exact full torsion groups.**

## 10.3. Additional isogeny-graph exclusions — N1

A \(K\)-rational cyclic isogeny of prime degree \(\ell\) requires an invariant line in \(E[\ell]\).

At any good prime away from \(\ell\), the corresponding Frobenius characteristic polynomial

\[
X^2-a_pX+p,\qquad
a_p=p+1-\#E(\mathbb F_p),
\]

must therefore have a root modulo \(\ell\).

The first good prime in each row supplies the following exclusions, checked by testing every element of \(\mathbb F_\ell\).

| Curve | Good prime | Excluded rational cyclic isogeny degree |
|---|---:|---:|
| \(E_{13}\) | 19 | 5 |
| \(E_{16}\) | 17 | 7 |
| \(E_{18}\) | 17 | 5 |
| \(E_3\) | 7 | 5 |
| \(E_4\) | 13 | 5 |

These are individual graph-edge exclusions. They make no assertion that the complete isogeny graphs have been classified.

---

# 11. Exact bad reduction, Kodaira symbols and Tamagawa numbers

## 11.1. Invariants — N0

Use the standard quantities

\[
\begin{aligned}
b_2&=a_1^2+4a_2,\\
b_4&=a_1a_3+2a_4,\\
b_6&=a_3^2+4a_6,\\
b_8&=(b_2b_6-b_4^2)/4,
\end{aligned}
\]

and

\[
\begin{aligned}
c_4&=b_2^2-24b_4,\\
c_6&=-b_2^3+36b_2b_4-216b_6,\\
\Delta&=-b_2^2b_8-8b_4^3-27b_6^2+9b_2b_4b_6.
\end{aligned}
\]

The verifier checks

\[
c_4^3-c_6^2=1728\Delta.
\]

For the three cyclic examples and the full-level-4 example,

\[
\gcd\left(\left|N(c_4)\right|,\left|N(\Delta)\right|\right)=1.
\]

Hence all their bad reduction is multiplicative, their displayed models are locally minimal, and

\[
\text{Kodaira type}=I_{v_{\mathfrak p}(\Delta)}.
\]

For split multiplicative reduction the Tamagawa number is \(n\) at a type \(I_n\) place. For nonsplit multiplicative reduction it is 1 when \(n\) is odd and 2 when \(n\) is even.

## 11.2. Complete bad-prime table — N1

At the split primes above 2, the labels \(0,1\) refer to the two residues of

\[
\omega=\frac{1+\sqrt D}{2}.
\]

At odd split primes, the label refers to the residue of \(\sqrt D\).

| Curve | Prime ideal description | Kodaira type | Splitting | Tamagawa number |
|---|---|---|---|---:|
| \(E_{13}\) | \(2,\omega=0\) | \(I_{13}\) | Split | 13 |
| | \(2,\omega=1\) | \(I_{13}\) | Split | 13 |
| | 5 inert | \(I_1\) | Nonsplit | 1 |
| \(E_{16}\) | \(2,\omega=0\) | \(I_{16}\) | Split | 16 |
| | \(2,\omega=1\) | \(I_{16}\) | Split | 16 |
| | 3 ramified | \(I_8\) | Split | 8 |
| | 5 ramified | \(I_4\) | Split | 4 |
| | 7 inert | \(I_1\) | Split | 1 |
| \(E_{18}\) | \(2,\omega=0\) | \(I_9\) | Split | 9 |
| | \(2,\omega=1\) | \(I_{18}\) | Split | 18 |
| \(E_3\) | 3 ramified | IV | Additive, split components | 3 |
| \(E_4\) | 3 inert | \(I_4\) | Split | 4 |
| | \(5,t=2\) | \(I_4\) | Split | 4 |
| | \(5,t=3\) | \(I_4\) | Split | 4 |

The multiplicative split test at odd residue characteristic is the square criterion for \(-c_6\). At inert primes this is equivalent to the norm being a square in the prime field.

At residue characteristic 2, the script counts the singular reduced cubic, including its nodal point. The count distinguishes the split and nonsplit nodal cases.

### The additive exception over \(\mathbb Q(\sqrt{-3})\)

The curve \(E_3\) has

\[
\Delta=-27.
\]

Put \(t=\sqrt{-3}\), a uniformizer above 3, and translate

\[
x=X-1,\qquad y=Y+\frac{t-1}{2}.
\]

The equation becomes

\[
Y^2+tY=X^3-3X^2+3X.
\]

Here \(v_t(\Delta)=6<12\), proving minimality.

In Tate's algorithm,

\[
a_6=0,\qquad b_8=0,\qquad b_6=-3,
\]

so \(v_t(b_6)=2\). This gives Kodaira type IV.

The component polynomial is

\[
T^2+\frac{a_3}{t}T-\frac{a_6}{t^2}=T^2+T.
\]

It has two distinct roots over \(\mathbb F_3\), giving Tamagawa number 3.

This completes the bad-place calculation.

---

# 12. Computational summary

The verifier performs the following exact tasks in one execution.

| Verification | Result |
|---|---|
| Full coefficient-box enumeration | Passed |
| All relevant bad-prime local tests | Passed |
| Explicit Hensel lifts | Passed |
| Complete coordinate searches through height 100 | Passed |
| Both structured prime-product surveys | Passed |
| Picard-lattice determinant checks | Passed |
| Cubic norm identities | Passed |
| Cubic-algebra numerator identity by interpolation | Passed |
| All 54 wild unit classes | Passed |
| Local Steinberg identity tests | Passed |
| Five exhaustive Brauer evaluation calculations | Passed |
| Exact coefficient switches | Passed |
| Sixteen diagonal finite-field counts | Passed |
| Six extension-field counts for the non-diagonal cubic | Passed |
| Five quadratic-field elliptic group calculations | Passed |
| Two exact Weil pairings | Passed |
| Ten good-reduction counts | Passed |
| All fourteen bad prime ideals | Passed |
| Five Frobenius isogeny exclusions | Passed |
| Source audit for floats, `ast.Pow` and `pow` | Passed |

The final standard output line was `PASS`.

---

# 13. Complete standalone verifier

**Filename:** `verify_cloud12_cubic_surface_brauer_and_quadratic_torsion.py`

The script uses only Python's built-in integer arithmetic and `Fraction` for numerical values. It requires no external arithmetic package, random choices, network access or filesystem writes.

```python
# verify_cloud12_cubic_surface_brauer_and_quadratic_torsion.py
if not __debug__:
    raise RuntimeError("Use Python without -O")

from fractions import Fraction as F

def cube(x):
    return x*x*x

def gcd(a,b):
    while b:
        a,b=b,a%b
    return abs(a)

def primes(n):
    n=abs(n)
    p=2
    while p*p<=n:
        if n%p==0:
            yield p
            while n%p==0:
                n//=p
        p+=1
    if n>1:
        yield n

def val(n,p):
    assert n
    v=0
    while n%p==0:
        n//=p
        v+=1
    return v

def local(a,p):
    m=9 if p==3 else p
    for s in (1,p,p*p):
        b=[(c if c%s==0 else cube(p)*c)//s for c in a]
        options={(0,False):()}
        for c in b:
            options={((v+c*cube(i))%m,t or (c*i)%p!=0):r+(i,)
                     for (v,t),r in options.items() for i in range(p)}
        if (0,True) in options:
            r=list(options[0,True])
            j=next(i for i in range(4) if b[i]*r[i]%p)
            def form():
                return sum(c*cube(x) for c,x in zip(b,r))
            for modulus in ([27] if p==3 else [p*p,cube(p)]):
                step=modulus//m
                for _ in range(p):
                    if form()%modulus==0:
                        break
                    r[j]+=step
                assert form()%modulus==0
            return s,tuple(r)
    return None

def els(a):
    return all([local(a,p) for p in primes(3*a[0]*a[1]*a[2]*a[3])])

def point(a,H):
    b,c,d,e=a
    r=range(-H,H+1)
    table={b*cube(x)+c*cube(y):(x,y) for x in r for y in r if x or y}
    for z in r:
        for w in r:
            k=-d*cube(z)-e*cube(w)
            if k in table:
                return table[k]+(z,w)
            if k==0 and (z or w):
                return 0,0,z,w

def box(B):
    C=[n for n in range(1,B+1) if all(val(n,p)<3 for p in primes(n))]
    return [(a,b,c,d) for a in C for b in C if a<=b
            for c in C if b<=c for d in C if c<=d]

def conductor(a):
    b,c,d,e=a
    N=1
    for i,j in [(b*c,d*e),(b*d,c*e),(b*e,c*d)]:
        u=v=1
        for p in primes(i*j):
            r=(val(i,p)-val(j,p))%3
            if r==1:
                u*=p
            if r==2:
                v*=p
        N*=u*u*v*v*(3 if (u*u-v*v)%9==0 else 27)
    return N

def zero(a,P):
    return any(P) and sum(c*cube(x) for c,x in zip(a,P))==0

def census(S):
    L=list(filter(els,S))
    counts=[len(S),len(L)]
    rem=L
    for H in [3,10,30,100]:
        left=[]
        for a in rem:
            P=point(a,H)
            if P is None:
                left.append(a)
            else:
                assert zero(a,P) and max(map(abs,P))<=H
        rem=left
        counts.append(len(L)-len(rem))
    print("N1 census",counts,rem)
    return rem

def surveys():
    S=box(15)
    bad=census(S)
    assert bad==[(3,4,10,15),(5,9,10,12)]
    values=list(map(conductor,S))
    assert min(values)==27 and values.count(27)==14
    assert [conductor(a) for a in bad]==[7873200,70858800]
    print("N1 conductors",min(values),[conductor(a) for a in bad])
    for a in bad:
        print("N1 local",a,[local(a,p) for p in (2,3,5)])
    P=[2,3,5,7,11,13]
    assert not census([(1,p,q,p*q*q) for p in P for q in P if p!=q])
    assert not census([(1,2,p,2*p) for p in P[1:]])

# Cyclotomic arithmetic in the basis 1, pi, with pi=1-zeta.
def mul(x,y):
    a,b=x
    c,d=y
    return a*c-3*b*d,a*d+b*c+3*b*d

def units():
    D={}
    for a in range(3):
        for b in range(3):
            for c in range(3):
                x=(1,0)
                for y,n in [((1,-1),a),((-2,3),b),((-8,6),c)]:
                    for i in range(n):
                        x=mul(x,y)
                for s in [-1,1]:
                    D[tuple(s*t%9 for t in x)]=(a,b,c)
    assert len(D)==54
    return D

U=units()

def cls(x):
    a,b=x
    assert a or b
    v=0
    while a%3==0:
        a,b=a+b,-(a//3)
        v+=1
    return (v,)+U[a%9,b%9]

def wild(x,y):
    i,a,b,c=cls(x)
    j,d,e,f=cls(y)
    return (2*(i*f-c*j)+a*e-b*d)%3

def tame(x,y,p,r=None):
    # r is the chosen reduction of pi when p splits.
    split=p%3==1
    assert p!=3 and split==(r is not None)
    if split:
        assert (r*r-3*r+3)%p==0
    def red(u):
        a,b=u
        return ((a+b*r)%p,0) if split else (a%p,b%p)
    def lead(u):
        a,b=u
        assert a or b
        i=0
        if not split:
            while a%p==b%p==0:
                a,b,i=a//p,b//p,i+1
            return i,red((a,b))
        t,m=r,p
        while (a+b*t)%m==0:
            t=next(s for s in range(t,t+p*m,m)
                   if (s*s-3*s+3)%(m*p)==0)
            m*=p
            i+=1
        return i,((a+b*t)//(m//p)%p,0)
    i,u=lead(x)
    j,v=lead(y)
    def exp(z,n):
        a=(1,0)
        while n:
            if n%2:
                a=red(mul(a,z))
            z=red(mul(z,z))
            n//=2
        return a
    q=p if split else p*p
    t=red(mul(exp(v,i%3),exp(u,(-j)%3)))
    return [exp((1,-1),k) for k in range(3)].index(exp(t,(q-1)//3))

def surface(d):
    return (3,15,4,d) if d==10 else (5,10,9,d)

def theta(d):
    return 4 if d==10 else 3*d//2

def polynomial(d,x,y,z,t):
    if d==10:
        A,r,s,h,u=5,x,x+y,y,2*z
    else:
        A,r,s,h,u=2,-x,2*x-y,2*y,3*z
    a=cube(r-u)-cube(u)+3*A*u*s*h
    b=A*(cube(s)+theta(d)*cube(t))
    c=A*A*cube(h)
    return a+b-2*c,c-b

def residue_points(a,m):
    b,c,d,e=a
    Z={}
    for z in range(m):
        Z.setdefault((-d*cube(z)-e)%(3*m),[]).append(z)
    for x in range(m):
        for y in range(m):
            for z in Z.get((b*cube(x)+c*cube(y))%(3*m),[]):
                assert any(i%3 for i in (b*x,c*y,d*z))
                yield x,y,z

def brauer(d):
    a=surface(d)
    assert els(a)
    Y=(theta(d),0)
    if d in (4,12,36,10):
        # Mod 8 forces first two odd at d=10, x,z odd otherwise.
        b,c,e,f=a
        vals=set()
        for x in range(8):
            for y in range(8):
                for z in range(8):
                    for t in range(8):
                        if ((x|y|z|t)%2
                            and not (b*cube(x)+c*cube(y)
                                     +e*cube(z)+f*cube(t))%8):
                            assert x%2 and (y if d==10 else z)%2
                            R=polynomial(d,x,y,z,t)
                            assert R[0]%2 or R[1]%2
                            vals.add(tame(R,Y,2))
        assert vals=={int(d==10)}
    else:
        assert Y[0]%2
        vals={0}
    assert Y[0]%5

    # Prove t is a unit and check the rescaling at 36.
    b,c,e,f=a
    for x in range(9):
        for y in range(9):
            for z in range(9):
                for t in range(9):
                    if (any(i%3 for i in (x,y,z,t))
                        and not (b*cube(x)+c*cube(y)
                                 +e*cube(z)+f*cube(t))%27):
                        assert t%3
                        if d==36:
                            assert x%3==y%3==0
    counts={}
    for x,y,z in residue_points((15,30,1,4) if d==36 else a,81):
        h=3 if d==36 else 1
        R=polynomial(d,h*x,h*y,z,1)
        assert all(i%cube(h)==0 for i in R)
        R=tuple(i//cube(h) for i in R)
        v=cls(R)[0]
        assert v+4<=8
        key=v,wild(R,Y)
        counts[key]=counts.get(key,0)+1
    sums=sorted({(i+j)%3 for i in vals for v,j in counts})
    assert sums=={4:[0,1,2],6:[0,1,2],10:[1],12:[1],36:[0]}[d]
    print("N1 BM",a,sorted(vals),sorted(counts.items()),sums)

def symbols():
    assert cls((1,1))==(0,2,2,0) and cls((0,-1))==(1,0,0,0)
    assert cls((1,2))==(0,1,0,2) and cls((0,-2))==(1,0,1,1)
    for a in range(-9,10):
        for b in range(-9,10):
            if b or a not in [0,1]:
                assert not wild((a,b),(1-a,-b))
                for p,r in [(2,None),(5,None),(7,4),(7,6)]:
                    assert not tame((a,b),(1-a,-b),p,r)
    for d in [4,6,12,36,10]:
        brauer(d)
    for d,P in [(4,(1,0,-1,1)),
                (6,(1,1,-1,-1)),
                (36,(-3,-6,-1,4))]:
        assert zero(surface(d),P)
        R=polynomial(d,*P)
        assert not wild(R,(theta(d),0))

# Exact quadratic-field pairs. The current square-free radicand is D.
class Q(tuple):
    def __new__(cls,a=0,b=0):
        if isinstance(a,Q):
            return a
        return tuple.__new__(cls,(F(a),F(b)))

    def __add__(x,y):
        a,b=x
        c,d=Q(y)
        return Q(a+c,b+d)

    __radd__=__add__

    def __neg__(x):
        return Q(-x[0],-x[1])

    def __sub__(x,y):
        return x+-Q(y)

    def __rsub__(x,y):
        return -x+y

    def __mul__(x,y):
        a,b=x
        c,d=Q(y)
        return Q(a*c+D*b*d,a*d+b*c)

    __rmul__=__mul__

    def norm(x):
        a,b=x
        return a*a-D*b*b

    def __truediv__(x,y):
        y=Q(y)
        z=x*Q(y[0],-y[1])
        return Q(z[0]/y.norm(),z[1]/y.norm())

    def at(x,r):
        z=x[0]+r*x[1]
        assert z.denominator==1
        return int(z)

def inv(E):
    a,b,c,d,e=E
    u,v,w=a*a+4*b,a*c+2*d,c*c+4*e
    h=(u*w-v*v)/4
    return (u*u-24*v,-cube(u)+36*u*v-216*w,
            -u*u*h-8*cube(v)-27*w*w+9*u*v*w,w,h)

def equation(E,x,y):
    a,b,c,d,e=E
    return y*y+(a*x+c)*y-cube(x)-b*x*x-d*x-e

def slope(E,P,R):
    a,b,c,d,e=E
    x,y=P
    u,v=R
    if x==u:
        return (3*x*x+2*b*x+d-a*y)/(2*y+a*x+c)
    return (v-y)/(u-x)

def add(E,P,R):
    if P is None:
        return R
    if R is None:
        return P
    a,b,c,d,e=E
    x,y=P
    u,v=R
    if x==u and y+v+a*x+c==Q():
        return None
    m=slope(E,P,R)
    z=m*m+a*m-b-x-u
    W=z,-y-m*(z-x)-a*z-c
    assert equation(E,*W)==Q()
    return W

def times(E,k,P):
    T=None
    while k:
        if k%2:
            T=add(E,T,P)
        k//=2
        if k:
            P=add(E,P,P)
    return T

def pairing(E,P,R,n):
    def f(A,B):
        x,y=A
        u,v=B
        L=v-y-slope(E,A,A)*(u-x)
        return L if n==3 else L*L/(u-add(E,A,A)[0])
    return (-1 if n==3 else 1)*f(P,R)/f(R,P)

def size(E,p,r):
    e=[z.at(r)%p for z in E]
    return 1+sum(equation(e,x,y)%p==0
                 for x in range(p) for y in range(p))

def bad_places(E):
    c4,c6,delta,_,_=inv(E)
    assert cube(c4)-c6*c6==1728*delta
    N=abs(delta.norm())
    assert N.denominator==1 and N
    N=int(N)
    if D==-3:
        t=Q(0,1)
        L=[Q(),Q(-3),t,Q(3),Q()]
        assert delta==Q(-27) and N==729 and inv(L)[:3]==inv(E)[:3]
        for x in range(4):
            for y in range(3):
                assert (equation(E,Q(x-1),Q(y)+(t-1)/2)
                        ==equation(L,Q(x),Q(y)))
        w,h=inv(L)[3:]
        assert h==Q() and w==Q(-3)
        assert sum((i*i+i)%3==0 for i in range(3))==2
        return [(3,0,"IV",3)]
    assert gcd(int(c4.norm()),N)==1
    out=[]
    for p in primes(N):
        V=val(N,p)
        assert p!=2 or D%8==1
        def g(r):
            return r*r-r+(1-D)//4 if p==2 else r*r-D
        roots=[r for r in range(p) if g(r)%p==0]
        if not roots:
            assert V%2==0
            split=any((i*i-c6.norm())%p==0 for i in range(1,p))
            out.append((p,None,V//2,split))
        for r in roots:
            s=r
            n=V
            if len(roots)==2:
                m=p
                for _ in range(V):
                    s=next(i for i in range(s,s+m*p,m)
                           if g(i)%(m*p)==0)
                    m*=p
                n=val(delta.at(2*s-1 if p==2 else s)%m,p)
            if not n:
                continue
            split=(size(E,2,1)==2 if p==2 else
                   any((i*i+c6.at(r))%p==0 for i in range(1,p)))
            out.append((p,r,n,split))
    return [(p,r,("I"+str(n) if s else "nsI"+str(n)),
             n if s else 2-n%2) for p,r,n,s in out]

def curves():
    global D
    for D,n,good in [
        (17,13,[(19,6),(43,19)]),
        (-15,16,[(17,6),(19,2)]),
        (33,18,[(17,4),(29,2)]),
        (-3,3,[(7,2),(13,6)]),
        (-1,4,[(13,5),(17,4)])]:
        t=Q(0,1)
        assert t*t==Q(D) and all(val(D,p)==1 for p in primes(D))
        if n in [13,16,18]:
            if n==13:
                s=(1-t)/2
                r=3+2*s
            if n==16:
                s=(5+t)/2
                r=s-6
            if n==18:
                s=(7+t)/2
                r=s*s-s+1
            c=s*(r-1)
            b=r*c
            h=6+t if n==18 else Q(1)
            E=[(1-c)/h,-b/(h*h),-b/cube(h),Q(),Q()]
            P=Q(),Q()
            if n==18:
                assert E==[-7-2*t,-27-5*t,1-t,Q(),Q()]
                T=(t-17)/8,-(61+19*t)/16
                assert equation(E,*T)==Q() and times(E,2,T) is None
                assert times(E,9,P) is None
                P=add(E,P,T)
                assert P==(-14-2*t,-136-24*t)
            G=[P]
        if n==3:
            E=list(map(Q,[0,0,1,0,0]))
            G=[(Q(),Q()),(Q(-1),(t-1)/2)]
        if n==4:
            E=list(map(Q,[1,-2,0,-9,0]))
            G=[(3*t,-6+3*t),(Q(9),Q(18))]
        places=bad_places(E)
        for P in G:
            assert equation(E,*P)==Q() and times(E,n,P) is None
            assert all(times(E,n//p,P) is not None for p in primes(n))
        order=n
        if len(G)==2:
            z=pairing(E,*G,n)
            assert z==((-1-t)/2 if n==3 else t)
            assert (z*z+z+1 if n==3 else z*z+1)==Q()
            subgroup={add(E,times(E,i,G[0]),times(E,j,G[1]))
                      for i in range(n) for j in range(n)}
            order=n*n
            assert len(subgroup)==order
        bounds=[]
        for p,r in good:
            assert list(primes(p))==[p] and (r*r-D)%p==0 and 2*r%p
            assert inv(E)[2].at(r)%p
            bounds.append(size(E,p,r))
        assert gcd(*bounds)==order
        p=good[0][0]
        ell=7 if n==16 else 5
        a=p+1-bounds[0]
        assert all((i*i-a*i+p)%ell for i in range(ell))
        print("N1 torsion",D,n,len(G),bounds,places,"no edge",ell)

def identities():
    global D
    D=-3
    w=(Q(-1,1))/2
    v=w*w

    # Homogeneous degree-six identity, dehomogenized at Z=1.
    # The variables s,h here represent su and hu^2.
    for r in range(7):
        for s in range(7):
            for h in range(7):
                a=Q(r+s+h)
                b=r+w*s+v*h
                c=r+v*s+w*h
                m=-a*b*c-1
                l=a*b-b+1
                j=1+w-b
                N=cube(l)+m*cube(j)+m*m*cube(w)-3*m*l*j*w
                f=cube(r-1)-1+3*s*h+w*(cube(s)+m)+v*cube(h)
                assert N==3*a*b*b*f

    # Homogeneous degree-three norm identities at y=1.
    for d in [4,6,12,36,10]:
        a,b,c,e=surface(d)
        A=b//a
        n=2 if d==10 else 3
        assert cube(n)*a*d==theta(d)*b*c
        for x in range(4):
            r,s,h=(x,x+1,1) if d==10 else (-x,2*x-1,2)
            N=cube(r)+A*cube(s)+A*A*cube(h)-3*A*r*s*h
            assert N*c==cube(n)*(a*cube(x)+b)

def det(M):
    if not M:
        return 1
    return sum((1-2*(j%2))*x*det([r[:j]+r[j+1:] for r in M[1:]])
               for j,x in enumerate(M[0]))

def lattice():
    def gram(I):
        return [[3]+[1]*4]+[
            [1]+[-1 if i==j else int(i[0]==j[0] or i[1]==j[1])
                 for j in I] for i in I]
    for b in [0,1]:
        assert abs(det(gram([(i,j) for i in (b,b+1)
                             for j in (b,b+1)])))==3
    assert det([[-2,1],[1,-2]])==3
    assert det([[-1,-1],[1,-2]])==3
    for a in [(5,10,9,12),(3,15,4,10)]:
        M=[[val(t,p)-val(a[0],p) for t in a[1:]] for p in (2,3,5)]
        assert det(M)%3

def zeta():
    for a in [(5,9,10,12),(3,4,10,15)]:
        out=[]
        b,c,d,e=a
        for p in (7,11,13,17,19,23,31,37):
            R=range(p)
            C={cube(i)%p for i in R}
            k=sum(any((u-v*s)%p==0 for s in C)
                  for u,v in [(b*c,d*e),(b*d,c*e),(b*e,c*d)])
            t=1 if p%3==2 else 3*k-2
            L=[0]*p
            for i in R:
                for j in R:
                    L[(b*cube(i)+c*cube(j))%p]+=1
            aff=sum(L[(-d*cube(i)-e*cube(j))%p] for i in R for j in R)
            assert aff==1+(p-1)*(1+p*p+p*t)
            out.append((p,t,1+p*p+p*t))
        print("N1 diagonal",out)

    # Non-diagonal cyclic cubic over binary extension fields.
    coeff=[1]
    traces=[]
    counts=[]
    for n,M in enumerate([3,7,11,19,37,67],1):
        q=1<<n
        R=range(q)
        def product(x,y):
            a=0
            while y:
                if y&1:
                    a^=x
                x<<=1
                if x&q:
                    x^=M
                y>>=1
            return a
        assert all(len({product(i,j) for j in R})==q
                   for i in range(1,q))
        L=[[product(product(i,i),j) for j in R] for i in R]
        N=1
        for x in R:
            N+=int(L[1][x]==0)
            for y in R:
                N+=int(L[1][x]==L[x][y])
                for z in R:
                    N+=int(L[1][x]^L[x][y]^L[y][z]^L[z][1]==0)
        counts.append(N)
        assert (N-1-q*q)%q==0
        traces.append((N-1-q*q)//q-1)
        h=-sum(coeff[n-1-j]*traces[j] for j in range(n))
        assert h%n==0
        coeff.append(h//n)
    print("N1 cyclic cubic",counts,traces,coeff)

surveys()
identities()
lattice()
symbols()
zeta()
curves()
print("PASS")
```

---

# 14. Mathematical references and final assessment

The established ingredients used in the proofs can be located in the following literature.

1. **Cassels and Guy**, *On the Hasse principle for cubic surfaces*, Mathematika, 1966.
2. **Colliot-Thélène, Kanevsky and Sansuc**, *Arithmétique des surfaces cubiques diagonales*, Lecture Notes in Mathematics 1290, 1987.
3. **Manin**, *Cubic Forms. Algebra, Geometry, Arithmetic*.
4. **Serre**, *Local Fields*, for local reciprocity, Kummer theory and ramified unit filtrations.
5. **Mazur**, *Modular curves and the Eisenstein ideal*, Publications Mathématiques de l'IHÉS, 1977.
6. **Kenku and Momose**, *Torsion points on elliptic curves defined over quadratic fields*, Nagoya Mathematical Journal, 1988.
7. **Kamienny**, *Torsion points on elliptic curves and \(q\)-coefficients of modular forms*, Inventiones Mathematicae, 1992.
8. **Tate**, *Algorithm for determining the type of a singular fiber in an elliptic pencil*, Lecture Notes in Mathematics 476, 1975.
9. **Silverman**, *The Arithmetic of Elliptic Curves* and *Advanced Topics in the Arithmetic of Elliptic Curves*.

**Final mathematical verdict.** The height-15 diagonal census is exhaustive, with exactly two Brauer–Manin-obstructed ELS tuples. The coefficient-switch calculation distinguishes constant nonzero, constant zero and surjective invariant images. All five requested quadratic-field torsion groups have explicit generators, exact full-group upper bounds, and complete bad-prime certificates.

The computational results are reproducible using the single embedded verifier. The general mathematical foundations remain the established theorems identified above.