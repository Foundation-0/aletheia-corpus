# Adapted bases and regularity at every valuation

[Uniform Bombieri–Lang](../UniformBombieriLang.md) · [Short deductions](../UniformBombieriLang.md#the-short-deductions-worth-reading-first)

## From unit polynomial evaluations to adapted bases

The valuation condition used in the height argument is obtained by [P.M68881 13–47](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M68881.lean#L13-L47) (original `w982965`, reading `adapted_of_unit_polynomial_evaluations`) and [67–73](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M68881.lean#L67-L73) (original `w331963`). Let $K/k$ be a field extension with a transcendence basis $z$ of size $`n`$, and let $O$ be a valuation subring of $K$ with multiplicative valuation $v$. Suppose $w$ is a tuple of length $r$ with $n\le r+1$, and that

$$
v(P(w))=1\qquad(0\ne P\in k[X_1,\ldots,X_r]).
$$

The first lemma takes a nonzero $\pi\in K$ with $v(\pi)<1$. It proves that the tuple $(\pi,w)$ is a transcendence basis adapted to $O$, with distinguished index `none`. The definition [P.M32657 22–23](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L22-L23) (original `w220459`) requires valuation strictly less than one at that index and valuation one for every nonzero polynomial not involving it. It does not require $\pi$ to be a uniformizer.

First, $w$ is algebraically independent. A nonzero polynomial relation would force $v(P(w))=0$, contradicting the hypothesis $v(P(w))=1$ (lines 16–20). Every element of the algebra $A=k[w]$ is a polynomial evaluation. Thus $A\subseteq O$ and each nonzero element of $`A`$ has valuation one. Suppose $\pi$ were algebraic over $`A`$. The lemma used in lines 22–23 supplies $`c\in A\setminus\{0\}`$ and $t\in A[\pi]$ with $c=\pi t$ in $K$. The proof verifies $A[\pi]\subseteq O$ by induction over the adjoining operations, using $v(\pi)<1$ and the polynomial representation of elements of $`A`$ (lines 24–35). Consequently

$$
1=v(c)=v(\pi)v(t)\le v(\pi)<1,
$$

a contradiction. Therefore $\pi$ is transcendental over $`A`$. The algebraicity witness in line 22 need not be an integrality witness. The option-indexed tuple is now algebraically independent and, since $n\le r+1$, is a transcendence basis. To verify the remaining adaptedness condition, a polynomial avoiding `none` is renamed from the variables indexed by $\operatorname{Fin}(r)$. The polynomial before renaming is nonzero, and renaming preserves its evaluation (lines 40–47).

For the second lemma assume in addition characteristic zero, finite generation of $K/k$, and $O\ne K$. Choose $a\notin O$. It is nonzero and $v(a)>1$, so $\pi=a^{-1}$ has $v(\pi)<1$. Apply the preceding lemma and then the earlier adapted-basis input [P.M32657 44–47](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L44-L47) (original `w866873`). Its first conclusion, `IsDiscreteValuationRingOver k O`, says that $O$ is a discrete valuation ring containing the image of $k$. This is how P.M29257 obtains the valuation condition before using the unit-coordinate regular quotient. The earlier theorem thus supplies discreteness even though the initial valuation subring was arbitrary.

## Packaging the dual derivations as a basis

The other auxiliary step is [P.M68881 74–86](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M68881.lean#L74-L86) (original `w257994`, reading `exists_basis_eq_derivations`). Assume characteristic zero. The frame hypothesis [P.M32657 11–14](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L11-L14) supplies finite generation, the transcendence basis $z$ and dual derivations $D_i(z_j)=\delta_{ij}$. To prove linear independence over $K$, evaluate a relation $\sum_i c_iD_i=0$ at $z_j$, giving $c_j=0$. To prove spanning, apply the earlier derivation expansion (`v113546`) with the identity algebra map. For any $k$-derivation $\delta:K\to K$ and every $a\in K$,

$$
\delta(a)=\sum_i\delta(z_i)D_i(a).
$$

The source first checks evaluation of a finite sum of scaled derivations by induction on the finite set (lines 76–79), then uses the expansion and extensionality of derivations to identify $\delta$ with $\sum_i\delta(z_i)D_i$. The basis constructed from independence and spanning has $D_i$ as its $`i`$th basis vector. These equalities are needed when the projective height estimate uses the determinant in its chosen derivation basis. See [the reading lemmas](../../Edition/P/UniformPoints/R/RegularRatiosAndEffectiveHeightTools.lean#L18-L91).

## Finite logarithmic Jacobian witnesses and homogeneous derivative estimates

The local derivative argument supplies a finite family of tuples that works for every relevant valuation subring.
The choice from that family can depend on the valuation and on the nonzero element whose logarithmic derivatives are being estimated.
It is not necessary to choose one tuple of local coordinates valid at every place.
The two consecutive modules are P.M43443 and P.M55993.
The first proves a derivative-control statement on a subfield stable under the given derivations.
The second applies that statement to affine charts of a cone and compares the resulting determinants.
These estimates do not yet give an arithmetic bound for the size of the finite family.

### Recursive control of iterated derivatives

In [P.M43443 13–83](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M43443.lean#L13-L83), let $D_i$ be derivations of a field $\Omega$ over $k$, $O$ a valuation subring of $\Omega$, and $v$ its multiplicative valuation.
For $r,\lambda$ in the value group with zero, the predicate w488775, reading Control, is defined recursively:

$$
\begin{aligned}
C_0(\lambda,x)&\Longleftrightarrow v(x)\le\lambda,\\
C_{m+1}(\lambda,x)&\Longleftrightarrow v(x)\le\lambda
\ \land\ \forall i,\ C_m(r\lambda,D_i x).
\end{aligned}
$$

The parameter $r$ is fixed in this notation.
In particular $C_m$ always includes the estimate on the element itself.
The lemma w488775.mono increases the bound $\lambda$ by induction on $`m`$, using monotonicity of multiplication by $r$ in the value group.
The lemma w488775.v771214 decreases the depth $m+1$ to $`m`$, by induction at every derivative branch.
The zero element satisfies every such bound, because its valuation is zero and all its derivatives are zero.

For two elements with the same bound $\lambda$, the ultrametric inequality gives that bound for their sum.
At positive depth the derivatives of the sum satisfy the recursive hypothesis by additivity.
The same induction proves preservation by negation, using $v(-x)=v(x)$.
Finite sums therefore retain the common bound, not a bound multiplied by the number of summands.
The proof uses the zero-element lemma for the empty sum.

For multiplication, if $C_m(\lambda,x)$ and $C_m(\mu,y)$ then $C_m(\lambda\mu,xy)$.
At depth zero this is the valuation product rule.
At depth $m+1$ apply Leibniz:

$$
D_i(xy)=xD_i y+yD_i x.
$$

The undifferentiated factors have depth-$`m`$ bounds $\lambda,\mu$ by the preceding weakening lemma.
The differentiated factors have bounds $r\lambda,r\mu$ at depth $`m`$.
Both products on the right therefore satisfy the bound $r\lambda\mu$ by the induction hypothesis.
Additivity of the recursive bound proves the successor step.
No binomial coefficients have to be estimated.

If $x\in O$ and every $D_i x=0$, then $C_m(1,x)$ for every $`m`$.
If instead every $D_i x$ is zero or one, the same result holds provided $r\ge1$.
Indeed the first derivatives are constants satisfying the bound one at every remaining depth.
Increasing that bound to $r$ verifies the recursive condition.
This is the coordinate version w488775.v724479.

Write $D_\ell x$ for w107538, where $\ell$ is a finite list of derivation indices.
The identity for appending a final index is $D_{\ell+[i]}x=D_\ell(D_i x)$.
Thus the rightmost derivative acts first.
The equivalence w507898 is

$$
C_m(\lambda,x)
\quad\Longleftrightarrow\quad
v(D_\ell x)\le r^{|\ell|}\lambda
\quad\text{for every list }\ell\text{ with }|\ell|\le m.
$$

At depth zero the only list is empty.
For the forward successor implication, decompose a nonempty list by its final index and apply the depth-$`m`$ bound for that derivative.
The factor $r$ in its bound combines with the power from the shorter list.
For the reverse implication, the empty list gives $v(x)\le\lambda$; append each index to all lists of length at most $`m`$ to obtain the recursive derivative conditions.
The proof does not interchange derivations or assume they commute.
See [reading Control](../../Edition/P/AdditionalResults/F/FiniteLogJacobianDerivativeBounds.lean#L18-L88).
The next lemma w456248 in [P.M43443 84–85](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M43443.lean#L84-L85) uses the nonvanishing of $y$ to identify $v(x)\le v(y)$ with $x/y\in O$.
It is this comparison, not division by arbitrary elements of the valuation subring, that will allow determinant ratios into a ring.

### Extending derivative membership through algebraic extensions

Let $R$ be a field of characteristic zero, let $E/R$ be an intermediate field of $\Omega/R$, and let $S\subseteq E$.
For an $R$-derivation $D$ of $\Omega$ and an $`E`$-linear subspace $V\subseteq\Omega$, assume $D(s)\in V$ for all $s\in S$.
The theorem w088531 in [P.M43443 93–133](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M43443.lean#L93-L133) proves $D(a)\in V$ for any $a\in E$ algebraic over $R(S)$.
First extend membership of the derivatives from $S$ to every element of $R(S)$ by induction on field generation.
The derivative of a base scalar is zero.
The additive and multiplicative cases use that $V$ is closed under sums and multiplication by members of $`E`$.
For an inverse the formula is $D(x^{-1})=-x^{-2}D(x)$.
All scalar factors here belong to $`E`$.

For a polynomial $p(T)$ over $R(S)$, its evaluation $p(a)$ belongs to $`E`$.
The induction on polynomials proves

$$
D(p(a))-p'(a)D(a)\in V.
$$

For a monomial $cT^j$, subtracting the ordinary formal-derivative term leaves $a^jD(c)$.
That belongs to $V$ by the field-generation step.
For a sum, both differences add.
Take $p$ to be the minimal polynomial of $`a`$ over $R(S)$.
Its evaluation is zero, and characteristic zero makes the irreducible polynomial separable.
Hence $p'(a)\ne0$.
The inverse of $p'(a)$ belongs to $`E`$, so multiplying the preceding relation by it, with the appropriate sign, gives $D(a)\in V$.
In particular the argument works for $V=E\cdot1$ and for $V=0$.
It requires algebraicity of the individual element over the generated field; it does not assume $D(E)\subseteq E$ in advance.
See [reading derivation_mem_supported](../../Edition/P/AdditionalResults/F/FiniteLogJacobianDerivativeBounds.lean#L98-L138).

### Logarithmic determinants and the Cramer identity

For derivations $D_1,\ldots,D_n$ and an $`n`$-tuple $u$, define

$$
J_D(u)=\det M,\qquad M_{ai}=\frac{D_a u_i}{u_i}.
$$

This is w527511 in [P.M43443 91–92](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M43443.lean#L91-L92).
Fix coordinates $y_b$ with $D_a y_b=\delta_{ab}$ and suppose $J_D(u)\ne0$.
Let $B$ be a subring of $\Omega$ and $S$ a set containing all the $y_b$, with each $y_b$ also in $B$.
The hypothesis of w790112 in [P.M43443 135–177](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M43443.lean#L135-L177) is that

$$
q_i(g):=\frac{J_D(u[i\leftarrow g])}{J_D(u)}\in B
\qquad(g\in S).
$$

Here the tuple is changed in just its $`i`$th coordinate, so the logarithmic derivative matrix has its $`i`$th column replaced by $(D_a g/g)_a$.
Cramer's rule gives

$$
\sum_i M_{ai}q_i(g)=D_a g/g.
$$

The proof identifies the Cramer determinants with the updated-tuple determinants column by column, and cancels the nonzero determinant of $M$.
The coordinates $y_b$ are nonzero, since otherwise $D_b y_b=1$ would be impossible.
Form the matrix $N$ over $B$ with entries $N_{ib}=q_i(y_b)y_b$.
These entries lie in $B$ by hypothesis and multiplication.
After including $N$ into $\Omega$, the Cramer identity gives

$$
(MN)_{ab}=(D_a y_b/y_b)y_b=\delta_{ab}.
$$

Taking determinants yields $\det N=J_D(u)^{-1}$ in $\Omega$.
Since $N$ is a matrix over $B$, this proves $J_D(u)^{-1}\in B$.
Multiplying $MN=1$ by the adjugate of $N$ gives $M\det N=\operatorname{adj}(N)$.
Every entry of the adjugate belongs to $B$, so $J_D(u)^{-1}M_{ai}\in B$.
Multiplying the original Cramer identity by $J_D(u)^{-1}$ and using $q_i(g)\in B$ now gives

$$
J_D(u)^{-1}\frac{D_a g}{g}\in B.
$$

The conclusion is valid for the full specified set $S$; $g\ne0$ is not an additional hypothesis in this matrix lemma, since the field's division operation is defined at zero.
The later estimate for a relative derivative bound will separately require its distinguished element to be nonzero.
See [reading log_jacobian_inv_and_deriv_mem](../../Edition/P/AdditionalResults/F/FiniteLogJacobianDerivativeBounds.lean#L140-L182).

### Controlling derivatives along an increasing sequence of subrings

The input of w393119 in [P.M43443 179–213](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M43443.lean#L179-L213) consists of monotone subrings $B_a\subseteq O$, a family $J_a$, a value-group element $\rho\ge1$, a natural number $N$, and a nonzero $\beta\in\Omega$.
For $a<N$, assume $J_a\ne0$, $J_a^{-1}\in B_{a+1}$, $v(J_a)\le\rho$, and

$$
J_a^{-1}D_i g\in B_{a+1}\quad(g\in B_a),\qquad
J_a^{-1}(D_i\beta/\beta)\in B_{a+1}.
$$

The claimed estimates for $|\ell|\le N$ are

$$
v(D_\ell g)\le \rho^{2|\ell|}\quad(g\in B_0),
\qquad
v(D_\ell\beta)\le\rho^{2|\ell|}v(\beta).
$$

The induction uses the recursive predicate with $r=\rho^2$.
More precisely, for $a+m\le N$, it simultaneously establishes depth-$`m`$ bounds

$$
\begin{array}{ll}
C_m(1,g)&(g\in B_a),\\
C_m(\rho,J_j)&(j<a),\\
C_m(v(\beta),\beta).&
\end{array}
$$

At $m=0$ these are the hypotheses $B_a\subseteq O$, $v(J_j)\le\rho$, and reflexivity for $\beta$.
For the successor step use the induction statement at $a+1$.
If $g\in B_a$, write $D_i g=J_a(J_a^{-1}D_i g)$.
The two factors have depth-$`m`$ bounds $\rho$ and one, respectively.
Their product has bound $\rho$, which is at most $\rho^2$.
For $j<a$, the inverse $J_j^{-1}$ lies in $B_{j+1}\subseteq B_a$.
Its derivative thus has the depth-$`m`$ bound $\rho$ just proved.
The identity

$$
D_i J_j=-J_j^2 D_i(J_j^{-1})
$$

and the induction bounds for the two factors $J_j$ give the bound $\rho^3$.
This is exactly $r\rho$.
Finally write $D_i\beta=J_a(J_a^{-1}D_i\beta/\beta)\beta$.
The three depth-$`m`$ bounds multiply to $\rho v(\beta)\le\rho^2v(\beta)$.
Together with the respective depth-zero bounds these prove all three successor statements.
The second family of bounds for the earlier determinants is essential to control their derivatives.
Take $a=0,m=N$ and convert the recursive bounds to list bounds using w507898.
The equality $(\rho^2)^{|\ell|}=\rho^{2|\ell|}$ yields the two stated estimates.
See [reading iterated_deriv_bounds_of_subrings](../../Edition/P/AdditionalResults/F/FiniteLogJacobianDerivativeBounds.lean#L184-L218).

### Constructing a finite family before choosing the valuation

For a set $T$, put $`[T]=T\cup\{x+1:x\in T\}`$.
The recursion w499190 in [P.M43443 215–255](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M43443.lean#L215-L255) starts with $L_0=[T]$ and puts

```math
L_{a+1}=L_a\cup
\left[\left\{\frac{J_D(u')}{J_D(u)}:
u',u\in L_a^n\right\}\right].
```

This is a sequence of sets of elements, not the sequence of subrings used in the preceding induction.
If $T$ is finite and contained in a subfield $`E`$ stable under all $D_i$, then every $L_a$ is finite and contained in $`E`$.
Adding one preserves finiteness and membership in a subfield.
There are only finitely many tuples in $L_a^n$, and the determinants lie in $`E`$ by the determinant expansion and stability under derivatives.
The ratios and their shifts by one therefore also lie in $`E`$.
The recursion contains $L_a$ at each successor, so it is monotone.

If $x\in T\cap O$, there exists $x'\in[T]$ of valuation one with $x'=x$ or $x'=x+1$.
When $v(x)=1$, keep $x$.
When $v(x)<1$, the strict ultrametric rule gives $v(1+x)=1$.
In both cases $D_i x'=D_i x$.
This is the unit-shift lemma w320796.
For dual coordinates $y$, the matrix of logarithmic derivatives is diagonal with entries $y_i^{-1}$, hence $J_D(y)\ne0$.
This also holds after replacing each coordinate by its chosen unit shift, because duality is unchanged.

The final theorem w490615 in [P.M43443 257–336](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M43443.lean#L257-L336) assumes that $k$ has characteristic zero, that the subfield $E\subseteq\Omega$ is stable under each $D_i$, and that all dual coordinates $y_b$ lie in $`E`$.
Fix a finite subset $S_0\subseteq E$ and $N\in\mathbb N$.
Use the preceding recursion with $T=S_0\cup\operatorname{range}y$.
Before choosing a valuation, take the finite family

```math
\mathcal U=\{u\in L_N^n:J_D(u)\ne0\}.
```

Every entry of every tuple in $\mathcal U$ is in $`E`$.
Fix a valuation ring $O$ containing every $y_b$. Independently choose $\beta\in S_0$ with $\beta\ne 0$.
At each level restrict the candidates to tuples with entries in

```math
T_a=\{x\in L_a:v(x)=1\text{ or }x=\beta\}.
```

These sets contain the shifted dual coordinates $y'_b$ chosen in $L_0$.
Among the finitely many tuples with coordinates in $T_a$, select $u_a$ maximizing $v(J_D(u_a))$.
The existence of $y'$ with nonzero determinant ensures $J_D(u_a)\ne0$.
Thus $u_N\in\mathcal U$.
No compactness argument or maximum over an infinite set is used.

Define $B_a$ to be the subring generated by the elements of $L_a$ of valuation one.
It is monotone and lies in $O$.
If $[S']\subseteq L_a$, then $S'\cap O\subseteq B_a$: either a given element is itself a unit generator or it is its unit shift minus one.
This observation converts membership in the finite sets into membership in the subrings.
For $g\in T_a$, every coordinate replacement $u_a[i\leftarrow g]$ is still a candidate.
The maximizing property and w456248 imply $J_D(u_a[i\leftarrow g])/J_D(u_a)\in O$.
This ratio and its shift by one belong to $L_{a+1}$ by construction.
Hence the ratio belongs to $B_{a+1}$.
Apply the Cramer lemma with $B=B_{a+1}$ and the dual coordinates $y'$.
It gives

$$
J_D(u_a)^{-1}\in B_{a+1},\qquad
J_D(u_a)^{-1}D_i g/g\in B_{a+1}\quad(g\in T_a).
$$

For a generator $g$ of $B_a$ we have $v(g)=1$, so $g\ne0$.
Multiplying by $g\in B_{a+1}$ gives $J_D(u_a)^{-1}D_i g\in B_{a+1}$.
Subring induction extends this from generators to all of $B_a$.
The constant cases use $D_i0=D_i1=0$, the sum and negation cases use linearity, and the product case uses Leibniz and the inclusion $B_a\subseteq B_{a+1}$.
Since $\beta\in T_a$, the relative derivative condition also holds.
Put $\rho=v(J_D(u_N))$.
The membership of its inverse in $B_{N+1}\subseteq O$ gives $1\le\rho$.
Monotonicity of $T_a$ and maximality at $N$ give $v(J_D(u_a))\le\rho$ for $a<N$.
We can now apply w393119 with these data.
Every $g\in S_0\cap O$ lies in $B_0$ by the unit-shift observation.
The two conclusions are exactly

$$
v(D_\ell g)\le v(J_D(u_N))^{2|\ell|},
\qquad
v(D_\ell\beta)\le v(J_D(u_N))^{2|\ell|}v(\beta)
$$

for all $|\ell|\le N$.
The selected tuple has each coordinate of valuation one or equal to $\beta$, and $v(J_D(u_N))\ge1$.
The second option allows $\beta$ itself to be outside $O$.
The family $\mathcal U$ was fixed before either $O$ or $\beta$ was chosen.
See [reading the finite family construction](../../Edition/P/AdditionalResults/F/FiniteLogJacobianDerivativeBounds.lean#L220-L341).

### Cone coordinates, quotient derivatives and the Euler derivation

In [P.M55993 12–22](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M55993.lean#L12-L22), the quotient rule is written

$$
D(x/y)=D(x)/y-(x/y)(D(y)/y)
$$

for $y\ne0$.
For an integer $`m`$ this implies

$$
\frac{Dg}{y^{m-1}}
=yD(g/y^m)+mD(y)(g/y^m).
$$

The proof uses the derivative of an integer power and nonvanishing of $y^m$.
It therefore includes negative exponents, not just natural homogeneous degrees.

For the chart results assume $k$ has characteristic zero. The structure Cone in [P.M55993 87–97](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M55993.lean#L87-L97) contains $t+1$ elements $s_a$ of $\Omega$, dual derivations $D_a$ with $D_a s_b=\delta_{ab}$, and an intermediate field $E/k$.
All ratios $s_a/s_b$ belong to $`E`$, and each element of $`E`$ is algebraic over the field generated over $k$ by those ratios.
Each $s_a$ is nonzero by duality.
For a fixed index $`a`$ use the other indices, identified by the injection $\operatorname{succAbove}_a:\operatorname{Fin}(t)\to\operatorname{Fin}(t+1)$.
The chart derivations are

$$
\partial_{a,i}=s_aD_{\operatorname{succAbove}_a(i)}.
$$

The quotient rule gives $`\partial_{a,i}(s_{\operatorname{succAbove}_a(j)}/s_a)=\delta_{ij}`$.
This is w906997.
The Euler derivation $\mathcal E=\sum_b s_bD_b$ is constructed as a finite sum of scaled derivations.
It satisfies $\mathcal E(s_a)=s_a$ by duality.
For a ratio $s_i/s_j$, the quotient rule then gives $\mathcal E(s_i/s_j)=0$.
For each $a,b$, the derivative $s_aD_b(s_i/s_j)$ belongs to $`E`$, since its expression involves only ratios and values of the dual derivations on the coordinates, which are zero or one.
Apply w088531 with the generating set of ratios and the algebraicity hypothesis in Cone.
With $V=E\cdot1$ this proves $s_aD_b x\in E$ for all $x\in E$.
With $V=0$ and the Euler derivation it proves $\mathcal E(x)=0$ for all $x\in E$.
In particular each chart family preserves $`E`$, so the finite-family theorem can be applied there.
See [P.M55993 98–140](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M55993.lean#L98-L140) and [reading chart derivations](../../Edition/P/AdditionalResults/C/ConeDerivationsAndValuationBounds.lean#L103-L145).

If $g/s_a^m$ belongs to $`E`$, then so does $g/s_b^m$, because multiplying by $(s_a/s_b)^m$ gives that expression.
This uses closure of the field under integer powers.
For a list $\ell$ of cone indices, apply the integer-power derivative formula to $D_\ell g$.
It gives

$$
\frac{D_{b::\ell}g}{s_a^{m-|\ell|-1}}
=s_aD_b\left(\frac{D_\ell g}{s_a^{m-|\ell|}}\right)
+(m-|\ell|)D_b(s_a)\frac{D_\ell g}{s_a^{m-|\ell|}}.
$$

Every term on the right belongs to $`E`$ when the preceding normalized derivative does.
The first belongs by the derivative-preservation property and the second by duality and closure under multiplication and integer scalars.
Starting with $g/s_0^m\in E$ and changing to chart $`a`$ gives the list induction w520808:

$$
D_\ell g/s_a^{m-|\ell|}\in E
$$

for every list and every chart.
The exponent drops by one per derivative even if $m-|\ell|$ becomes negative.
See [reading normalized derivatives](../../Edition/P/AdditionalResults/C/ConeDerivationsAndValuationBounds.lean#L119-L153).

### Comparing the logarithmic Jacobians in different charts

For $u\in E^t$, w143093 in [P.M55993 149–174](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M55993.lean#L149-L174) proves

$$
J_{\partial_a}(u)=(-1)^a J_{\partial_0}(u)
\left(\frac{s_a}{s_0}\right)^{t+1}.
$$

Construct a square $`(t+1)`$-by-$`(t+1)`$ matrix $`A`$ with first column $s_a e_0-s_0 e_a$.
Its other columns have entries $D_b u_i/u_i$.
The row vector $`(s_b)_b`$ annihilates its first column because $`s_0s_a-s_as_0=0`$.
It annihilates the other columns by the Euler identity on $`E`$.
The row vector is nonzero since $`s_0\ne0`$.
Hence $`\det A=0`$.
For any chart $`b`$, delete row $`b`$ and the first column.
Multiplying each of the remaining $`t`$ rows by $`s_b`$ gives the logarithmic derivative matrix for $`\partial_b`$.
Therefore $`J_{\partial_b}(u)=s_b^t\det A_{b,0}`$, with $A_{b,0}$ the minor matrix.
Expansion of $`\det A=0`$ along the first column gives

$$
s_a\det A_{0,0}=(-1)^a s_0\det A_{a,0}.
$$

Substitute the expressions for the two chart determinants and cancel the nonzero powers of $s_0$.
The resulting factor has exponent $t+1$, not $`t`$; the extra factor comes from the relation between the minors.
The sign has valuation one.
This calculation also covers $a=0$, with the identity sign and ratio one.
It uses no choice of a root of a determinant.
See [reading logJacobian_change_chart](../../Edition/P/AdditionalResults/C/ConeDerivationsAndValuationBounds.lean#L154-L179).

### Integrality on a normalized chart

The monic-lifting lemma w912447 in [P.M55993 23–40](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M55993.lean#L23-L40) identifies integrality of $z$ over $k[y]$ with existence of a monic polynomial $p(T)$ over $k[Y]$ such that evaluation of its coefficients at $y$ gives a relation at $z$.
Evaluation onto $k[y]$ is surjective because this subalgebra is its range.
A monic polynomial over $k[y]$ lifts along this surjection to a monic polynomial over $k[Y]$, by the monic polynomial lifting theorem.
Evaluation commutes with the coefficient map.
Conversely, mapping the coefficients of a monic relation preserves monicity and yields the required integral relation.
In w298752, [P.M55993 41–55](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M55993.lean#L41-L55), if $O$ contains $k$ and each $y_i$, then it contains $k[y]$ by subalgebra induction.
An integral relation over $k[y]$ gives integrality over $O$ by the inclusion.
A valuation subring is integrally closed, hence $z\in O$.
This does not hold with mere algebraicity in place of integrality.

The same module also gives w351639: any element of the field generated by the ratios of a tuple $w$ has a representation as $P(w)/Q(w)$ where $P,Q$ are homogeneous of the same degree and $Q(w)\ne0$.
For a generating ratio use two variables of degree one, and for constants use degree zero.
For sums and products use common denominators and add the homogeneous degrees.
For inverses exchange numerator and denominator.
If the proposed denominator evaluates to zero, the source's field division gives zero; replace the expression by the degree-zero pair $(0,1)$.
This handles the zero cases of field generation without losing the nonvanishing denominator condition.
See [P.M55993 56–83](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M55993.lean#L56-L83) and [reading homogeneous fractions](../../Edition/P/AdditionalResults/C/ConeDerivationsAndValuationBounds.lean#L61-L88).

Now suppose $g/s_0^m\in E$ and $g$ is integral over $k[s_b:b]$.
The normalized integrality assertion w566179 is in [P.M55993 176–208](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M55993.lean#L176-L208).
For every $`a`$ it proves

$$
g/s_a^m\text{ is integral over }k[s_b/s_a:b].
$$

First $s_a$ is transcendental over $`E`$.
If it were algebraic over $`E`$, the Euler derivation, which is zero on $`E`$, would be zero on $s_a$ by w088531.
But it takes $s_a$ to $s_a\ne0$.
Next let $m_+=\max(m,0)$ as a natural number.
The element $(g/s_a^m)s_a^{m_+}$ equals $g s_a^{\max(-m,0)}$.
It is integral over $k[s_b]$ because both factors are integral there.
Lift its monic relation to a polynomial $p(T)$ over the polynomial ring in the $`s_b`$ by w912447.
Introduce an indeterminate $W$ over $`E`$.
Substitute $(s_b/s_a)W$ for each coefficient variable and $(g/s_a^m)W^{m_+}$ for the root variable.
This constructs a polynomial $q(W)\in E[W]$; every coefficient lies in $`E`$ by normalization and ratio membership.
At $W=s_a$, the substituted relation is exactly the original monic relation, so $q(s_a)=0$.
Transcendence forces $q=0$.
Evaluate at $W=1$.
The result is the same monic polynomial $p$, with coefficient variables evaluated at the ratios $s_b/s_a$, vanishing at $g/s_a^m$.
Apply the reverse direction of w912447 to obtain normalized integrality.
The proof uses a polynomial identity in a transcendental coordinate; it does not presume the original monic relation is homogeneous.
See [reading is_integral_div_coord_pow](../../Edition/P/AdditionalResults/C/ConeDerivationsAndValuationBounds.lean#L181-L213).

### Transferring chart bounds back to cone derivatives

In w514945, [P.M55993 210–246](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M55993.lean#L210-L246), fix a chart $`a`$ and a valuation subring $O$ containing all $s_b/s_a$.
Assume $g/s_0^m\in E$, $\rho\ge1$, and

$$
v(\partial_{a,\ell}(g/s_a^m))\le\rho^{|\ell|}\lambda
\quad (|\ell|\le N).
$$

The conclusion is the same bound for the normalized cone derivative $D_\ell g/s_a^{m-|\ell|}$, for cone-index lists of length at most $N$.
The induction proves the stronger recursive-control statement: when $|\ell|+n\le N$, the normalized derivative has depth-$`n`$ control for the chart derivations at bound $\rho^{|\ell|}\lambda$.
The empty-list case is w507898 applied to the given chart bounds.
For the successor, use depth $n+1$ control for the preceding normalized derivative $z\in E$.
If the next index $`b`$ is not $`a`$, then $s_aD_bz$ is one of the chart derivatives and the required control follows immediately.
If $b=a$, use the Euler identity on $z$ to write

```math
s_aD_a z=-\sum_{i<t}
(s_{\operatorname{succAbove}_a(i)}/s_a)\partial_{a,i}z.
```

Each ratio is in $O$ and has chart derivatives equal to zero or one.
The coordinate-control lemma supplies bound one at every required depth.
The product, finite-sum and negation lemmas therefore control this expression at the same bound as the other chart derivatives.
In the recurrence for the normalized cone derivative the other summand is $(m-|\ell|)D_b(s_a)z$.
Its scalar multiplier is an integer or zero by duality; it belongs to $O$ and all its chart derivatives vanish.
Thus that summand has the preceding bound, which can be increased by a factor $\rho$ because $\rho\ge1$.
The sum has the desired successor bound.
Take $n=0$ to obtain the assertion for the normalized cone derivative itself.
See [reading valuation_bound_of_chart_derivatives](../../Edition/P/AdditionalResults/C/ConeDerivationsAndValuationBounds.lean#L215-L251).

Finally define the chart factor

$$
B(u,a)=J_{\partial_0}(u)(s_a/s_0)^{t+1}.
$$

The final result w570589 in [P.M55993 248–284](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M55993.lean#L248-L284) fixes a finite family $g_i$, integer exponents $m_i$ with $g_i/s_0^{m_i}\in E$, and a derivative cutoff $N$.
For each chart $`a`$, use w490615 with the dual chart coordinates and the finite set containing one and all $g_i/s_a^{m_i}$.
The chart derivations preserve $`E`$, and all these elements belong to $`E`$.
The union of the finite families over the $t+1$ charts is a finite family $\mathcal U$ independent of the valuation.
Every member has entries in $`E`$ and nonzero $J_{\partial_0}$, by the chart determinant identity.
For a member of the chart-$`a`$ family, $v(B(u,a))=v(J_{\partial_a}(u))$ since the two determinants differ by a sign.

Fix $O$ containing $k$ and all the ratios with denominator $s_a$.
Apply w490615 first to the distinguished element $\beta=1$.
The selected $u$ has all entries of valuation one, including those equal to $\beta$, and $v(B(u,a))\ge1$.
If $g_i$ is integral over the cone coordinate algebra, the normalized integrality theorem and integral closedness imply $g_i/s_a^{m_i}\in O$.
The absolute branch of w490615 therefore controls every chart derivative of this normalized element at
$v(J_{\partial_a}(u))^{2|\ell|}$.
Apply w514945 with $\rho=v(J_{\partial_a}(u))^2$ and $\lambda=1$.
Using the determinant comparison and multiplicativity yields, simultaneously for all such integral $g_i$ and $|\ell|\le N$,

$$
v(D_\ell g_i/s_a^{m_i-|\ell|})\le v(B(u,a)^{2|\ell|}).
$$

For the separate relative branch, fix $`i`$ with $g_i\ne0$.
Then $\beta=g_i/s_a^{m_i}$ is nonzero, so w490615 gives a possibly different $u$ in the same finite family.
Use its relative chart bound and w514945 with $\lambda=v(\beta)$.
This gives

$$
v(D_\ell g_i/s_a^{m_i-|\ell|})
\le v(B(u,a)^{2|\ell|}g_i/s_a^{m_i}).
$$

No integrality hypothesis on $g_i$ is needed for this second branch.
The source keeps the two choices of $u$ separate.
It does not assert valuation one for all coordinates of the relative-branch tuple.
These are the simultaneous absolute and individual relative estimates of the reading theorem
[radius2](../../Edition/P/AdditionalResults/C/ConeDerivationsAndValuationBounds.lean#L254-L289).

## Extending unweighted regularity to all valuations and constructing a homogeneous determinant certificate

For a dual frame $D=(D_i)$, put $J_D(u)=\det(D_i(u_j))$.
The local predicate w588642 at degree $`m`$ and weight $\gamma$ asserts the existence of an integral tuple $u$ with

$$
v_O(g)\le\gamma v_O(J_D(u))^m.
$$

See [P.M32657, lines 15–19](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L15-L19) and [the corresponding reading proof](../../Edition/P/AdditionalResults/V/ValuationsDerivationsAndGeneralType.lean#L21-L25).
The global predicate w161820 only quantifies over discrete valuation rings containing the coefficient field.
Its unweighted version uses the constant weight one.
The proposition w762566 asserts the same unweighted local bound at every valuation ring containing the coefficient field, for positive $`m`$.
See [P.M32657, lines 108–108](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L108) and [the corresponding reading proof](../../Edition/P/AdditionalResults/V/ValuationsDerivationsAndGeneralType.lean#L114).
This enlargement of the valuation quantifier is needed for the subsequent finite homogeneous certificate.

### Ordered approximation along a transcendence basis

In P.M07270, let $L$ be algebraically closed and $y=(y_0,\ldots,y_{r-1})$ algebraically independent over $k$.
Set

$$
E_j=\operatorname{acl}_L(k(y_i:i<j)).
$$

See [P.M07270, lines 10–29](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M07270.lean#L10-L29) and [the corresponding reading proof](../../Edition/P/AdditionalResults/V/ValuationReductionAlongFieldTowers.lean#L15-L34).
Membership in $E_j$ is algebraicity over the indicated intermediate field, by w166664.
The lemma w532189 ascends algebraicity along inclusion of intermediate fields.
Hence $E_i\subseteq E_j$ for $i\le j$.
For $i<j$ one has $y_i\in E_j$.
If $y_i-z_i\in E_i$, subtraction in $E_j$ gives $z_i\in E_j$.
The original independence of $y$ makes $y_i$ transcendental over the field generated by its predecessors.
It remains transcendental after passing to $E_i$ by w222017.
In particular every such difference $z_i$ is nonzero.
An element of $E_{i+1}$ is algebraic over $E_i(y_i)$ by w972882.
Indeed the latter intermediate field contains each of the generators at indices at most $`i`$.
Ascend algebraicity from their generated field.

The evaluation lemma w713358 puts an evaluated polynomial over a smaller intermediate field in a larger intermediate field containing the evaluation point.
See [P.M07270, lines 30–34](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M07270.lean#L30-L34) and [the corresponding reading proof](../../Edition/P/AdditionalResults/V/ValuationReductionAlongFieldTowers.lean#L35-L39).
It uses the finite sum of products of coefficients and powers of the argument.
If the field $`E`$ lies in a valuation ring $O$, every nonzero $c\in E$ has value one.
Both $c$ and $c^{-1}$ are in $O$, giving the two opposite inequalities.
The lemma first treats an algebraically closed intermediate field $E\subseteq O$.
See [P.M07270, lines 35–50](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M07270.lean#L35-L50) and [the corresponding reading proof](../../Edition/P/AdditionalResults/V/ValuationReductionAlongFieldTowers.lean#L40-L55).
Suppose $v_O(x-c)=1$ for every $c\in E$.
Factorization over $`E`$ implies $v_O(P(x))=1$ for each nonzero polynomial $P\in E[X]$.
The constant factor has value one by the preceding field-membership property.
Each linear factor has value one by the hypothesis on $x-c$.
Every element of $E(x)$ is a quotient of polynomial evaluations.
The source separates the zero numerator and denominator cases, using totalized division.
Otherwise the quotient has value one.
In every case the element belongs to $O$.
Let $`a`$ be algebraic over $E(x)$.
If $a\notin O$, its inverse is nonzero and has value below one.
Apply the polynomial valuation lemma option to the minimal polynomial of $a^{-1}$ over $E(x)$ after mapping its coefficients into $L$.
The coefficient selected by that lemma is nonzero.
The constant coefficient is nonzero because the root $a^{-1}$ is nonzero.
The relevant coefficient ratio has value at least one, since its inverse is an element of $E(x)$.
The polynomial lemma bounds it above by a positive power of $v_O(a^{-1})$.
That power is strictly below one.
The contradiction proves $a\in O$.
This is used for the entire next algebraic stage, not just for $x$.

For an admissible difference tuple $z$, put $p_j(z)=\prod_{i<j}z_i$.
See [P.M07270, lines 51–55](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M07270.lean#L51-L55) and [the corresponding reading proof](../../Edition/P/AdditionalResults/V/ValuationReductionAlongFieldTowers.lean#L56-L60).
The update identity w123595 is

$$
p_{i+1}(z[i\mapsto w])=w p_i(z).
$$

It separates the last index from the prefix, which is unaffected by the update.

The approximation theorem w719260 assumes that $k$ has characteristic zero,
$j\le r$, a valuation ring $O$ over $k$ with a member of $E_j$ outside $O$,
and a finite tuple $H_l\in E_j$.
See [P.M07270, lines 56–65](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M07270.lean#L56-L65) and [the corresponding reading proof](../../Edition/P/AdditionalResults/V/ValuationReductionAlongFieldTowers.lean#L61-L70).
Its comparison hypothesis is

$$
v_O(H_l)\le v_O(p_j(z))
$$

for all $l$ and every tuple with $y_i-z_i\in E_i$.
The output consists of a valuation ring $W$ over $k$, a difference tuple $z$, nonzero scales $a_i\in E_i$, and a distinguished index $i_0<j$.
The two values $v_W(z_{i_0})$ and $v_W(a_{i_0})$ are unequal.
For every other index below $j$, the quotient $z_i/a_i$ satisfies the coefficient comparison w413139 over $E_i$.
The inequalities for every $H_l$ hold with $W$ in place of $O$.
The output valuation is not asserted to be the original valuation.
All the differences $y_i-z_i$ are still in the original prefix fields.

In preparation for induction, each $E_i$ is algebraically closed.
See [P.M07270, lines 66–79](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M07270.lean#L66-L79) and [the corresponding reading proof](../../Edition/P/AdditionalResults/V/ValuationReductionAlongFieldTowers.lean#L71-L84).
The transcendence of $y_i$ over $E_i$ proves that an admissible $z_i$ cannot be zero.
Replacing one coordinate $z_i$ by $y_i-c$ for $c\in E_i$ preserves admissibility.
At stage zero every element of $E_0$ is algebraic over $k$.
It is integral over the coefficient field contained in $O$, hence integral over $O$.
The integrally closed valuation ring contains it.
This contradicts the assumed member outside $O$ and disposes of the zero stage.

At the successor stage first suppose $E_j\subseteq O$.
See [P.M07270, lines 80–93](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M07270.lean#L80-L93) and [the corresponding reading proof](../../Edition/P/AdditionalResults/V/ValuationReductionAlongFieldTowers.lean#L85-L98).
The assumption on $E_{j+1}$ and the lemma first give $c\in E_j$ with $v_O(y_j-c)\ne1$.
Otherwise every element algebraic over $E_j(y_j)$ would lie in $O$, including the member of $E_{j+1}$ outside it.
Set the distinguished index to $j$ and the difference there to $y_j-c$.
Take the unchanged differences $y_i$ at all other indices, and choose all scales equal to one.
The inequality of the distinguished values is precisely the choice of $c$.
At each earlier index $`i`$, $y_i\in E_j\subseteq O$, so $v_O(y_i)\le 1$.
A nonzero polynomial over $E_i$ has nonzero evaluation at $y_i$ by transcendence.
Its evaluation and coefficients lie in $E_j$.
Thus the evaluation has value one and bounds the coefficient values, as required by w413139.
The zero polynomial case gives zero on both sides of the comparison.
Use the input hypothesis for the updated difference tuple to obtain all the comparisons with $H_l$.

Now suppose some member of $E_j$ already lies outside $O$.
See [P.M07270, lines 94–111](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M07270.lean#L94-L111) and [the corresponding reading proof](../../Edition/P/AdditionalResults/V/ValuationReductionAlongFieldTowers.lean#L99-L116).
For every admissible difference tuple its prefix product $p_j(z)$ belongs to $E_j$ by w689524 applied to each factor.
It is nonzero because all its factors are nonzero.
The set of these products in $E_j$ is nonempty, as the tuple $y$ itself is admissible.
Apply the published valuation-extension result v791119 to this set, the transcendental element $y_j$ over $E_j$, and the tuple $H$ algebraic over $E_j(y_j)$.
The hypothesis about the products with the extra factor $y_j-c$ is supplied by w123595 and the original comparisons for $p_{j+1}$.
The output is a finite tuple $H'$ in $E_j$ and two implications.
The first compares $H'$ with every eligible prefix product in the original valuation.
The second extends a valuation on the earlier field satisfying these comparisons, producing a new last difference and scale with the required comparisons on $H$.
Apply the induction hypothesis to $H'$.
It yields a valuation $O'$, the difference and scaling tuples, and $i_0<j$.
The prefix product just produced is still a nonzero member of the set of products used in v791119.
Use its extension implication to obtain $W$, a last shift $c\in E_j$ and a nonzero last scale $a'$ in $E_j$.
The valuation $W$ has the same comparisons as $O'$ on elements of $E_j$.
Update $z_j$ to $y_j-c$ and $a_j$ to $a'$.
The distinguished index remains $i_0$, not the index just updated.

The concluding checks use this comparison equivalence.
See [P.M07270, lines 112–119](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M07270.lean#L112-L119) and [the corresponding reading proof](../../Edition/P/AdditionalResults/V/ValuationReductionAlongFieldTowers.lean#L117-L124).
The image of $k$ belongs to $W$ because the membership comparison with one takes place in $E_j$.
The new last difference is admissible and the earlier differences are unchanged.
The new scale is nonzero and in the required field, while earlier scales are unchanged.
The two distinguished values remain unequal because both compared elements belong to $E_j$.
The polynomial criterion at the last index comes from the extension theorem.
At earlier nondistinguished indices the quotient belongs to $E_j$, as do the coefficients of its polynomials.
Their evaluations lie in $E_j$ by w713358.
The comparison equivalence transfers both parts of w413139 to $W$.
It gives the integrality bound $v_W(z_i/a_i)\le 1$ and the bounds on the coefficients.
The last prefix update formula identifies the new $p_{j+1}$ with the product in the extension theorem.
The resulting inequalities for $H$ complete the successor step.

The other approximation input v255836 concerns a tuple $u_i$ with coefficient fields $F_i$.
See [P.M07270, lines 121–139](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M07270.lean#L121-L139) and [the corresponding reading proof](../../Edition/P/AdditionalResults/V/ValuationReductionAlongFieldTowers.lean#L126-L144).
Each $u_i$ satisfies w413139 over $F_i$, and $u_j\in F_i$ whenever $i<j$.
It concludes that every nonzero multivariate polynomial $P$ over $k$ has $1\le v_O(P(u))$.
At zero variables use the nonzero constant in $k$.
At a successor regard $P$ as a polynomial in the first variable with multivariate coefficients in the remaining variables.
Its leading coefficient is nonzero before evaluation, by injectivity of the polynomial equivalence.
Evaluate the coefficient polynomials at the tail tuple, obtaining elements of $F_0$ by the triangular field-membership assumption.
The coefficient comparison for $u_0$ bounds the entire polynomial value below by the evaluated leading coefficient.
Apply the induction hypothesis to that nonzero leading coefficient polynomial in the tail.
It gives the lower bound one.
The identification of the iterated evaluation with the original multivariate evaluation is proved on constants, sums and multiplication by variables.
The conclusion follows from the two comparisons.

### The strict logarithmic determinant inequality

Use the dual transcendence frame of length $n+1$ over a characteristic-zero field $k$ in an algebraically closed field $L$.
For a tuple of nonzero coordinates let

$$
\Lambda_D(u)=\det(D_i(u_j)/u_j).
$$

The source uses the two transposed orientations w527511 and w526082.
The special tuple condition w307492 requires a nonzero first coordinate of value below one, a valuation ring over $k$, and value one for every nonzero polynomial in the tail.
See [P.M72022, lines 15–28](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M72022.lean#L15-L28) and [the corresponding reading proof](../../Edition/P/AdditionalResults/P/ProjectiveDynamicsUniformityReduction.lean#L20-L33).
For $A>0$, the hypothesis in w632331 is the strict inequality at every such pair $(O,u)$:

$$
v_O(g)^A<v_O(\Lambda_D(u))^A\sup_i v_O(s_i).
$$

The asserted conclusion at every nontrivial $O$ over $k$ is an admissible nonzero difference tuple $z$ with

$$
v_O(g\prod_i z_i)^A<\sup_i v_O(s_i).
$$

The right side here is the supremum for the actual tuple $s$; there is no extra maximum with one.

The proof w723203 negates this strict conclusion.
See [P.M70858, lines 9–22](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M70858.lean#L9-L22) and [the corresponding reading proof](../../Edition/P/AdditionalResults/L/LogJacobianApproximationProof.lean#L15-L28).
The transcendence basis implies $E_{n+1}=L$.
Every admissible difference tuple has nonzero entries.
For every such tuple the negation bounds each $v_O(s_i)$ above by $v_O(g\prod_j z_j)^A$.
Choose roots $H_i^A=s_i$ in the algebraically closed field.
The identity $g(H_i/g)=H_i$ needs the zero case: if $g=0$, the negated inequality at $z=y$ forces every $s_i$ to vanish.
Then every $H_i=0$ because $A>0$.
For $g\ne0$ the identity is ordinary field cancellation.
It allows division by $g$ in the approximation argument without adding a nonvanishing hypothesis.

Apply w719260 to the full prefix and the tuple $H_i/g$.
See [P.M70858, lines 23–29](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M70858.lean#L23-L29) and [the corresponding reading proof](../../Edition/P/AdditionalResults/L/LogJacobianApproximationProof.lean#L29-L35).
The nontrivial ring $O$ omits a member of $E_{n+1}$ because that field is all of $L$.
The comparisons for the roots follow by taking the positive $`A`$th power comparison backwards, using multiplicativity.
The conclusion gives a valuation $W$, admissible $z_i$, scales $a_i$ and a distinguished index $i_0$.
Each quotient $z_i/a_i$ is nonzero.
The comparisons for the roots in the new valuation are

$$
v_W(H_i/g)\le v_W(\prod_j z_j).
$$

At $i_0$, the values of $z_{i_0}$ and $a_{i_0}$ are unequal.
See [P.M70858, lines 30–35](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M70858.lean#L30-L35) and [the corresponding reading proof](../../Edition/P/AdditionalResults/L/LogJacobianApproximationProof.lean#L36-L41).
Choose exponents $`\epsilon_i\in\{1,-1\}`$ equal to one away from the distinguished index.
If the distinguished quotient has value above one, invert it by choosing exponent minus one.
If it already has value below one, keep exponent one.
In both cases $v_W((z_{i_0}/a_{i_0})^{\epsilon_{i_0}})<1$.
Nonvanishing legitimizes the inverse.

Each derivation $D_i$ kills $E_i$.
See [P.M70858, lines 36–42](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M70858.lean#L36-L42) and [the corresponding reading proof](../../Edition/P/AdditionalResults/L/LogJacobianApproximationProof.lean#L42-L48).
It kills the earlier $y_j$ by duality.
The published lemma w088531 extends this vanishing from the generators to their generated field and its algebraic closure.
For $i<j$, both $z_i$ and $a_i$ belong to $E_j$, so their quotient does also.
Choose the permutation $\pi$ placing the distinguished index first.
The remaining indices are listed in reverse order $i_0.\mathrm{succAbove}(i.\mathrm{rev})$.
This order is used for the polynomial lower bound on the tail.

Form the matrix in the original index order

$$
M_{ri}=\frac{D_r((z_i/a_i)^{\epsilon_i})}{(z_i/a_i)^{\epsilon_i}}.
$$

See [P.M70858, lines 43–61](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M70858.lean#L43-L61) and [the corresponding reading proof](../../Edition/P/AdditionalResults/L/LogJacobianApproximationProof.lean#L49-L67).
If $i<r$, the argument belongs to $E_r$, hence the derivative and the entry vanish.
The matrix is upper triangular.
At the diagonal index $`i`$ the difference $y_i-z_i$ lies in $E_i$.
Applying $D_i$ gives $D_i(z_i)=D_i(y_i)=1$.
The scale $a_i$ is killed by the same derivation.
By the integer-power Leibniz rule and the quotient rule, cancellation of the nonzero factors gives

$$
M_{ii}z_i=\epsilon_i.
$$

Each $\epsilon_i$ has valuation one.
The triangular determinant is the product of the diagonal entries.
Consequently its value times the value of $\prod_i z_i$ is one.
Permuting the columns by $\pi$ only contributes the sign of a permutation, also of value one.
For $u_i=(z_{\pi(i)}/a_{\pi(i)})^{\epsilon_{\pi(i)}}$, this gives

$$
v_W(\Lambda_D(u))v_W(\prod_i z_i)=1.
$$

The first coordinate of $u$ is nonzero and has value below one.
See [P.M70858, lines 62–71](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M70858.lean#L62-L71) and [the corresponding reading proof](../../Edition/P/AdditionalResults/L/LogJacobianApproximationProof.lean#L68-L77).
All tail exponents are one, since the distinguished index was removed.
Every tail coordinate is integral by the coefficient criterion.
Hence every polynomial over $k$ evaluated at the tail has value at most one.
For a nonzero polynomial apply v255836 to the same tail with the corresponding earlier fields.
The reversed ordering ensures that each subsequent quotient lies in the coefficient field used for the preceding coordinate.
The opposite inequality is thus at least one, so the value is exactly one.
The tuple satisfies the special-tuple predicate.
The strict inequality of the hypothesis now applies to it at $W$.
But the root comparisons together with $s_i=H_i^A$ give

$$
\sup_i v_W(s_i)\le (v_W(g)v_W(\prod_i z_i))^A.
$$

Multiply this by $v_W(\Lambda_D(u))^A$.
The determinant identity cancels the product of the differences, leaving the upper bound $v_W(g)^A$.
This contradicts the strict hypothesis and proves w723203.

The triangular difference formula w026797 in P.M76586 gives the exact determinant for the original differences.
See [P.M76586, lines 9–17](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M76586.lean#L9-L17) and [the corresponding reading proof](../../Edition/P/AdditionalResults/L/LogJacobianTriangularFormula.lean#L15-L23).
For $j\le i$ the difference $y_j-z_j$ is algebraic over the earlier coordinates and is killed by $D_i$.
Thus $D_i(z_j)=\delta_{ij}$ for those indices.
The logarithmic matrix is upper triangular, with diagonal entries $1/z_j$.
Taking its determinant and using the equality of the transposed conventions w557998 gives

$$
\Lambda_D(z)=(\prod_j z_j)^{-1}.
$$

The determinant is nonzero by nonvanishing of every difference.

### Valuation recognition and descent

The elementary lemmas in P.M72359 are used for the passage from strict logarithmic estimates to ordinary Jacobian bounds.
See [P.M72359, lines 9–23](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M72359.lean#L9-L23) and [the corresponding reading proof](../../Edition/P/AdditionalResults/L/LogJacobianValuationDescent.lean#L14-L28).
If every nonzero element of a valuation ring has value a power of the value of a nonzero nonunit $\pi$, then every such element is associated to a power of $\pi$.
Every nonzero nonunit is divisible by $\pi$ because exponent zero would give a unit.
A factorization of $\pi$ into two nonunits would make it divisible by $\pi^2$, contradicting nonunitness after cancellation.
The resulting irreducible factorization property gives a DVR by w630540.
For a field map and a valuation ring, w690420 identifies the valuation of the inverse-image ring with the restricted valuation up to equivalence.
The proof compares their conditions for value at most one.
No identification of the two value groups is assumed.
The lemma v784864 puts any element algebraic over $k$ in a valuation ring over $k$: the element is integral over the contained coefficient field, and the valuation ring is integrally closed.
See [P.M72359, lines 23–26](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M72359.lean#L23-L26) and [the corresponding reading proof](../../Edition/P/AdditionalResults/L/LogJacobianValuationDescent.lean#L28-L31).

If a nonzero $\pi$ has maximal value strictly below one, w857491 shows that for $x\in O$ with $v_O(\pi)^M\le v_O(x)$, the value of $x$ is a nonnegative integral power of $v_O(\pi)$.
See [P.M72359, lines 27–36](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M72359.lean#L27-L36) and [the corresponding reading proof](../../Edition/P/AdditionalResults/L/LogJacobianValuationDescent.lean#L32-L41).
Induct on $M$.
For $M=0$, integrality gives the opposite inequality, so the value is one.
For a successor, the case of value one again has exponent zero.
Otherwise maximality gives $v_O(x)\le v_O(\pi)$.
The quotient $x/\pi$ is integral and its value is bounded below by the preceding power.
Apply induction to this quotient and multiply back by $\pi$.

When no maximal nonzero value below one exists, v279909 gives for each $`m`$ and $G\ne0$ of value below one an $a\ne0$ with

$$
v_O(a)<1,\qquad v_O(G)\le v_O(a)^m.
$$

See [P.M72359, lines 37–51](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M72359.lean#L37-L51) and [the corresponding reading proof](../../Edition/P/AdditionalResults/L/LogJacobianValuationDescent.lean#L42-L56).
For exponents zero and one choose $G$.
In the positive successor step choose $`a`$ for exponent $`m`$, then choose $`b`$ of strictly larger value still below one.
Both $`b`$ and $a/b$ are nonzero and have value below one.
Let $c$ be the one with larger value.
Since $v_O(a)=v_O(b)v_O(a/b)\le v_O(c)^2$, the old estimate gives $v_O(G)\le v_O(c)^{2m}$.
For positive $`m`$, $2m\ge m+1$; because the base is below one, this implies the required upper bound by $v_O(c)^{m+1}$.
This proof is in the ordered value group and does not require a real-valued valuation.

The lemma v777704 takes a nonzero first coordinate of value below one and the unit polynomial condition for the tail.
See [P.M72359, lines 52–66](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M72359.lean#L52-L66) and [the corresponding reading proof](../../Edition/P/AdditionalResults/L/LogJacobianValuationDescent.lean#L57-L71).
The tail is independent because a polynomial of value one cannot vanish.
Every rational function in the tail has value at most one, with zero cases of numerator and denominator separated.
The generated intermediate field lies in the valuation ring.
If the first coordinate were algebraic over it, its inverse would be integral by v784864.
But its inverse has value above one.
Thus the first coordinate is transcendental over the tail field.
The option-index independence criterion gives the independence of the entire tuple.
A nonzero polynomial not involving the first coordinate is obtained by renaming a nonzero polynomial in the tail, and its evaluation has value one.
This supplies the adapted polynomial property as well as independence.

For nonzero coordinates w560522 gives the determinant identity

$$
J_D(u)=(\prod_j u_j)\Lambda_D(u).
$$

See [P.M72359, lines 67–70](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M72359.lean#L67-L70) and [the corresponding reading proof](../../Edition/P/AdditionalResults/L/LogJacobianValuationDescent.lean#L72-L75).
It is obtained by multiplying the columns of the logarithmic matrix by the corresponding coordinates and taking determinants.
A nonzero ordinary determinant forces every coordinate to be nonzero, since otherwise a column vanishes.

For w253013, let $O_1$ be such that every nonzero element of value below one at $O_1$ is Top at $O$.
See [P.M72359, lines 71–87](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M72359.lean#L71-L87) and [the corresponding reading proof](../../Edition/P/AdditionalResults/L/LogJacobianValuationDescent.lean#L76-L92).
The predicate Top means that the element is nonzero, its value at $O$ is below one, and powers of that value bound below the values of all nonzero elements.
Suppose $m>0$, $g\ne0$, $v_{O_1}(a)<1$ and

$$
v_{O_1}(g)\le v_{O_1}(a\Lambda_D(h))^m.
$$

The comparison forces $a\Lambda_D(h)\ne0$.
Put $r=g/(a\Lambda_D(h))^m$; it is nonzero and belongs to $O_1$.
If $r\in O$, choose $c=a$.
The same quotient identity gives the desired comparison at $O$.
Otherwise choose $c=ar$.
It is nonzero and still has value below one at $O_1$, because $r$ has value at most one there.
At $O$ the value of $r$ is above one.
Therefore $v_O(r)\le v_O(r)^m$.
Using the identity defining $r$ now gives in either case

$$
v_O(g)\le (v_O(c)v_O(\Lambda_D(h)))^m.
$$

The element $c$ is Top at $O$ by the hypothesis on $O_1$.
Apply the logarithmic rescaling lemma Top.v241572 in P.M21288 with the full intermediate field.
It gives $u$ whose entries all have value one and whose logarithmic determinant has value at least $v_O(c)v_O(\Lambda_D(h))$.
All its entries are integral and nonzero.
By w560522 the ordinary and logarithmic determinants have equal value for this tuple.
Raising the determinant comparison to $`m`$ proves the ordinary local inequality at $O$.

For v105279, let $L/K$ be algebraic with $L$ algebraically closed and with compatible derivations $D'$ extending $D$.
See [P.M72359, lines 88–100](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M72359.lean#L88-L100) and [the corresponding reading proof](../../Edition/P/AdditionalResults/L/LogJacobianValuationDescent.lean#L93-L105).
Assume the strict logarithmic estimate at every nontrivial valuation ring on $L$ over $k$.
Given a nontrivial valuation ring $O$ of $K$, extend its valuation to $U$ on $L$ by w451013 of P.M38759.
Restriction gives an equivalent valuation on $K$.
The inverse-image condition ensures that $U$ contains $k$.
It also rules out $U=L$, since this would imply $O=K$.
The strict estimate gives a tuple $\zeta$ in $L$ with nonzero logarithmic determinant.
The published logarithmic-derivative lemma w050328 of P.M21288 puts each logarithmic derivative vector of $\zeta_i$ in the $U$-span of the vectors of images of elements of $K$.
Here the elements are algebraic over $K$ and inverses of natural-number scalars lie in the coefficient field of characteristic zero.
Apply the determinant span estimate v202846 of P.M21288 to these vectors.
It chooses a tuple $h$ in $K$ whose logarithmic determinant after mapping to $L$ has value at least that of $\zeta$.
The extended determinant on the images equals the image of the original determinant by compatibility of derivations, division and determinants with the map.
The strict inequality passes through the weak determinant comparison after taking the power $`m`$.
Reflect it back along the equivalence of restricted valuations.
The result is $v_O(g)<v_O(\Lambda_D(h)^m)$, still a strict logarithmic estimate.

### Proof of the global-to-local unweighted bound

The special-tuple estimate v675756 in P.M15410 starts from the unweighted bound on $g\ne0$ at every relative DVR of $K$, with $m>0$.
See [P.M15410, lines 10–23](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M15410.lean#L10-L23) and [the corresponding reading proof](../../Edition/P/AdditionalResults/J/JacobianBoundsAtAllValuations.lean#L16-L29).
The original field has a dual frame of size $n+1$ and the algebraic extension $L$ has compatible extended derivations $D'$.
In $L$ let $U$ and $u$ satisfy the special first-coordinate and tail polynomial conditions.
The field $R=K(u_i)$ is finite over $K$, because the tuple is finite and algebraic.
Lift $u$ to this intermediate field.
The finite-generation property over $k$ passes to $R$ by the finite extension.
The valuation restricted from $U$ is equivalent to the valuation of the inverse-image ring.
Consequently the special-tuple conditions hold there.
Apply v777704 to obtain independence and the adapted polynomial property in $R$.

The algebraic extension preserves transcendence degree over $k$.
See [P.M15410, lines 24–33](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M15410.lean#L24-L33) and [the corresponding reading proof](../../Edition/P/AdditionalResults/J/JacobianBoundsAtAllValuations.lean#L30-L39).
The tuple in $R$ has the full cardinality of a transcendence basis, hence is such a basis.
The adapted-basis theorem w102785 now makes the inverse-image ring of $R$ a relative DVR.
The restriction to $K$ is again a DVR by w630540 of P.M68494 for algebraic extensions.
Its coefficient-field containment follows through the maps.
The original regularity bound gives a tuple $w$ integral in that restriction and $v_U(g)\le v_U(J_D(w)^m)$ after transport of the valuation comparison.
Choose the dual frame $`E`$ to the special tuple by w676138.
The adapted-basis estimate for the integral tuple $w$ in $R$ gives

$$
v_U(J_E(w)u_0)<1
$$

with the images in $L$ understood.
The unit polynomial condition implies $v_U(u_i)=1$ for every tail coordinate by choosing the corresponding variable polynomial.

Now use compatibility of derivations to transport $J_D(w)$ into $L$.
See [P.M15410, lines 34–42](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M15410.lean#L34-L42) and [the corresponding reading proof](../../Edition/P/AdditionalResults/J/JacobianBoundsAtAllValuations.lean#L40-L48).
The determinant change identity w375084 of P.M38759 factors it into $J_{D'}(u)$ and the image of $J_E(w)$.
Apply w560522 to $u$, whose coordinates are nonzero.
The tail factors have valuation one.
Thus

$$
v_U(J_D(w))=v_U(\Lambda_{D'}(u))v_U(J_E(w)u_0).
$$

The second factor is below one, and positivity of the left side follows from the original bound on $g\ne0$.
This forces positivity of the first factor.
The product is strictly below it.
Raise to the positive $`m`$ and use the original weak bound to obtain $v_U(g)<v_U(\Lambda_{D'}(u))^m$.
This proves the strict estimate needed for the algebraically closed approximation.

The theorem fin of P.M15410 assumes the strict logarithmic estimate at every nontrivial valuation ring of $K$ over $k$ for nonzero $g$.
See [P.M15410, lines 44–55](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M15410.lean#L44-L55) and [the corresponding reading proof](../../Edition/P/AdditionalResults/J/JacobianBoundsAtAllValuations.lean#L50-L61).
It proves the ordinary inequality at any valuation ring $O$ over $k$.
For $g=0$ choose the zero tuple.
For $O=K$ choose the original basis tuple, whose determinant is one by duality.
In the remaining case v305056 of P.M21288 gives a Top element for $O$.
The coarsening lemma Top.w387122 gives a nontrivial $V\supseteq O$ whose every nonzero element of value below one is Top at $O$.
The coefficient field lies in $V$.
The lemma w253013 reduces the proof to finding $a,h$ with

$$
v_V(a)<1,\qquad v_V(g)\le v_V(a\Lambda_D(h))^m.
$$

Suppose first there is a nonzero $\pi$ of maximal value strictly below one at $V$.
See [P.M15410, lines 56–62](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M15410.lean#L56-L62) and [the corresponding reading proof](../../Edition/P/AdditionalResults/J/JacobianBoundsAtAllValuations.lean#L62-L68).
It is Top at $O$, so every nonzero element of $V$ has value bounded below by a power of $v_V(\pi)$, transporting the comparison from $O$ through inclusion.
Apply w857491 to express the value of each integral element as a power.
The recognition lemma w630540 makes $V$ a relative DVR.
The dichotomy w824676 now applies.
Its first branch states that every element has a degree-one unweighted local bound.
Its second branch provides an adapted basis containing a uniformizer.

In the first branch choose $`b`$ with $v_V(b)=\max(1,v_V(g))$ by surjectivity onto the value group.
See [P.M15410, lines 63–69](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M15410.lean#L63-L69) and [the corresponding reading proof](../../Edition/P/AdditionalResults/J/JacobianBoundsAtAllValuations.lean#L69-L75).
Apply the degree-one bound to $b/\pi$, obtaining an integral tuple $u$.
Its ordinary determinant has positive value since $v_V(b/\pi)>0$.
Therefore the coordinates are nonzero.
The value of their product is at most one.
Factoring the Jacobian via w560522 and multiplying the comparison by $v_V(\pi)$ gives

$$
\max(1,v_V(g))\le v_V(\pi\Lambda_D(u)).
$$

The right side is at least one and at least $v_V(g)$, hence so is its positive $`m`$th power.
Take $a=\pi$ and $h=u$.

In the adapted-basis branch the local theorem w840570 turns the original discrete regularity hypothesis into the bound $v_V(g)\le v_V(J_D(u))^m$ for that adapted basis.
See [P.M15410, lines 70–74](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M15410.lean#L70-L74) and [the corresponding reading proof](../../Edition/P/AdditionalResults/J/JacobianBoundsAtAllValuations.lean#L76-L80).
All coordinates are nonzero by independence.
Set $a=\prod_i u_i$.
Every coordinate is integral and the distinguished one has value below one.
Separate it from the product to get $v_V(a)<1$.
The identity w560522 gives $J_D(u)=a\Lambda_D(u)$.
Thus the same target comparison follows in this branch.

If there is no maximal nonzero value below one in $V$, the strict hypothesis gives $h$ with $v_V(g)<v_V(\Lambda_D(h)^m)$.
See [P.M15410, lines 75–79](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M15410.lean#L75-L79) and [the corresponding reading proof](../../Edition/P/AdditionalResults/J/JacobianBoundsAtAllValuations.lean#L81-L85).
The determinant power is nonzero.
Then $G=g/\Lambda_D(h)^m$ is nonzero and has value below one.
The negated maximality condition supplies the hypothesis of v279909.
Choose $`a`$ of value below one with $v_V(G)\le v_V(a)^m$.
Multiply by the determinant power's positive value.
This gives the target comparison in the remaining case, so w253013 finishes fin at $O$.

The assembly w307609 first reindexes the given finite frame by a finite initial segment.
See [P.M15410, lines 81–99](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M15410.lean#L81-L99) and [the corresponding reading proof](../../Edition/P/AdditionalResults/J/JacobianBoundsAtAllValuations.lean#L87-L105).
The simultaneous permutation of determinant rows and columns preserves it.
This transports the duality identities and all the local bound hypotheses.
Apply fin to this indexed frame.
To obtain its strict logarithmic input, split the frame cardinality into zero and a successor.
In dimension zero the field is algebraic over $k$ and every valuation ring over $k$ is the whole field by v784864.
There is no nontrivial valuation to test.
In the successor case extend each derivation to the algebraic closure of $K$ by w463765 of P.M38759, using characteristic zero for separability.
The extended frame still has the prescribed dual values on the basis image.
The lemma v675756 provides the strict estimate at every special tuple in the algebraic closure.
The approximation input of w307609 provides the strict logarithmic estimate there at all nontrivial valuations.
Apply v105279 to descend it to $K$.
The theorem fin now produces the ordinary bound at the original valuation ring.
Undo the reindexing, using the determinant identity again.

Finally the wrapper w769232 supplies the approximation input to w307609.
See [P.M55356, lines 7–16](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M55356.lean#L7-L16) and [the corresponding reading proof](../../Edition/P/AdditionalResults/D/DifferentialIdealTopCoefficientBound.lean#L12-L21).
Choose a root $\gamma^m=g$ in the algebraically closed field.
Apply w723203 at exponent $`m`$ with the singleton tuple $s=(1)$, whose supremum of values is one.
The strict special-tuple inequality for $g$ gives exactly the required inequality for $\gamma$ by multiplicativity and the transposition formula.
The output differences satisfy $v_O(\gamma\prod_i\zeta_i)^m<1$.
Their product is nonzero and the logarithmic determinant equals its inverse by w026797.
Rearrangement of the strict inequality gives

$$
v_O(g)<v_O(\Lambda_D(\zeta))^m.
$$

Its determinant is nonzero.
The assembly therefore proves w762566, upgrading the unweighted local bound from all relative DVRs to all valuation rings over the coefficient field, with the stated positive exponent.

### The homogeneous determinant certificate

Now work over $\Omega$ in the field $R$, with the given dual derivation frame $D$ indexed by $\kappa$.
Put $q=|\kappa|+1$.
For a finite tuple $x$ in $R$, write $V=\operatorname{span}_\Omega(\operatorname{range}x)$.
For a tuple $f$ indexed by $\operatorname{Option}(\kappa)$, put

$$
B_D(f)=\det\begin{pmatrix}
f_0& f_1&\cdots\\
D_1(f_0)&D_1(f_1)&\cdots\\
\vdots&\vdots&
\end{pmatrix}.
$$

The row indexed by none contains the entries themselves and the other rows contain their derivatives.
Let $W$ be the span of the determinants $B_D(x\circ I)$ for all $I:\operatorname{Option}(\kappa)\to\operatorname{Fin}(M)$.
The index maps are arbitrary, so the entries need not be distinct.
The certificate w558391 of P.M69038 consists of a tuple $x$, a scalar $\theta\ne0$, a positive integer $e$, and a natural number $N$.
See [P.M69038, lines 10–23](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69038.lean#L10-L23) and [the corresponding reading proof](../../Edition/P/AdditionalResults/W/WronskianCertificatesAndFiberPowerCriteria.lean#L16-L29).
Its range contains one and the given basis tuple and generates $R/\Omega$.
Its last field is the inclusion

```math
\Omega\theta\,V^{N+eq+1}\subseteq W^e V^N.
```

This is an inclusion of submodule powers and not merely an inequality of their dimensions or of local valuations.
The proposition w811516 gives such a certificate for general type.
The proposition w870198 recovers general type and unweighted local bounds for a specified family of submodules from such a certificate.
See [P.M69038, lines 47–50](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69038.lean#L47-L50) and [the corresponding reading proof](../../Edition/P/AdditionalResults/W/WronskianCertificatesAndFiberPowerCriteria.lean#L53-L56).
We trace the finite-generator saturation lemma needed for the construction first.

### Saturation and a common threshold for finite generators

For submodules $T,V$ and $t\in V$, the definition w856118 in P.M55610 gives the submodule of all $g$ for which some $`n`$ satisfies

$$
t^n g\in T V^n.
$$

See [P.M55610, lines 6–19](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M55610.lean#L6-L19) and [the corresponding reading proof](../../Edition/P/AdditionalResults/Q/QuadraticSaturationSubmodules.lean#L12-L25).
Products of members of $V$ with prescribed powers belong to the power of $V$ whose exponent is the sum of those powers, by the finite-product induction w177876.
The lemma up says that if $t^n g\in TV^n$, then multiplication by $t^m$ gives $t^{n+m}g\in TV^{n+m}$.
For two members of the saturation with witnesses $n,m$, use up to pad both witnesses to $n+m$.
Add the two resulting elements in the same submodule.
Multiplication by a scalar in $\Omega$ preserves the original witnessing membership.
The zero element is admitted with witness zero.
These verifications make w856118 a submodule.
The multiplication lemma w299582 multiplies a member of the saturation for $T=1$ by a member of the saturation for general $T$.
Their exponents add, and the product of the witnessing memberships lies in $TV^{n+m}$.
This proves membership of the product in the latter saturation.

The criterion v122109 assumes $T\subseteq V^s$ and the following valuation property at every valuation ring $O$ over $\Omega$:

$$
t\ne0\ \Longrightarrow\ \exists a\in T,\quad v_O(t)^s\le v_O(a).
$$

See [P.M55610, lines 20–37](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M55610.lean#L20-L37) and [the corresponding reading proof](../../Edition/P/AdditionalResults/Q/QuadraticSaturationSubmodules.lean#L26-L43).
It asserts that $t^s$ belongs to w856118 for $T$.
If $t=0$, exponent one witnesses the desired membership directly.
For $t\ne0$, the saturation for $T=1$ is a subalgebra $B$ by the preceding multiplication lemma and the presence of one.
Inside $B$ form the ideal of all $`b`$ such that $bt^s$ belongs to the saturation for $T$.
Its additive closure follows from that saturation's submodule property.
Its closure under multiplication by any member of $B$ follows from w299582.
If the desired membership fails, this ideal is proper because it does not contain one.
Apply the valuation-separation lemma for a proper ideal.
It gives a valuation ring containing $B$ in which each element of the ideal is a nonunit.
The ring contains the coefficient field since $B$ is an $\Omega$-subalgebra.
The valuation hypothesis supplies $a\in T$ with $v_O(t)^s\le v_O(a)$.
Because $T\subseteq V^s$ and $t\ne0$, the quotient $a/t^s$ belongs to $B$: multiplying by $t^s$ gives a member of $V^s$.
It belongs to the proper ideal since multiplication by $t^s$ gives $a\in T$, a member of the saturation with witness zero.
As a nonunit of the chosen valuation ring, it has value strictly below one.
But dividing the assumed inequality by the positive $v_O(t)^s$ gives value at least one for this same quotient.
This contradiction proves v122109.

The finite-generator lemma w814753 uses $V=\operatorname{span}_\Omega(\operatorname{range}x)$.
See [P.M55610, lines 38–58](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M55610.lean#L38-L58) and [the corresponding reading proof](../../Edition/P/AdditionalResults/Q/QuadraticSaturationSubmodules.lean#L44-L64).
Suppose every $x_j^s$ belongs to its saturation for $T$.
Choose a witness $n_j$ with $x_j^{s+n_j}\in TV^{n_j}$.
The finite index set gives a common upper bound $M$ on the witnesses.
The desired inclusion, for all sufficiently large $c$, is

$$
V^{s+c}\subseteq T V^c.
$$

Choose $c>|\iota|(s+M)$, as in the source.
Expand the left side as the span of products of $s+c$ elements of the generating range.
For each product choose one generator index for each factor.
The pigeonhole lemma gives an index $j$ used more than $s+M$ times.
In particular its multiplicity is at least $s+n_j$.
Write the multiplicity as $s+n_j+r$ with $r\ge0$.
Padding the saturation witness by $r$ gives $x_j^{s+n_j+r}\in TV^{n_j+r}$.
The factors at all other indices give a product in $V$ to the power of their number.
This number is nonnegative by construction.
Its sum with $n_j+r$ is $c$, since the full number of factors is $s+c$.
The product of the two memberships is therefore in $TV^c$.
Use the finite product splitting identity at the chosen index to identify it with the original generating product.
The inclusion follows by taking spans.
The proof gives an eventual condition on $c$; it does not assert the inclusion for every $c$.

### The finite local-factor construction

The first lemma w804227 of P.M81997 compares subset products in a valuation ring.
See [P.M81997, lines 11–18](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M81997.lean#L11-L18) and [the corresponding reading proof](../../Edition/P/AdditionalResults/V/ValuationBoundsToSubmodulePowers.lean#L16-L23).
Let $S$ be a finite set and $T\subseteq S$.
Split the product of $T$ into the factors in $O$ and the factors outside $O$.
The product of the values of members in $O$ is at most one.
Removing those factors can only increase the value.
Each outside factor has value above one.
Enlarging the remaining subset to all elements of $S$ outside $O$ can only increase the product of their values.
This gives

$$
v_O(\prod_{t\in T}t)\le v_O(\prod_{s\in S\setminus O}s).
$$

The source uses finite sets of elements and their products, without additional multiplicities.

The lemma v185148 assumes a submodule $Z$ containing one and each coordinate of a tuple $z$.
See [P.M81997, lines 20–34](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M81997.lean#L20-L34) and [the corresponding reading proof](../../Edition/P/AdditionalResults/V/ValuationBoundsToSubmodulePowers.lean#L25-L39).
Every polynomial evaluated at $z$ belongs to $Z^l$ for all sufficiently large $l$.
For a constant, use $1\in Z$, the membership of $1^l$ in $Z^l$ and scalar closure.
For a sum, intersect the two eventual membership conditions.
For multiplication by a variable, choose the eventual threshold for the old polynomial and raise it by one.
At the new exponent $l$ use the previous membership at $l-1$ and the given membership of the variable evaluation in $Z$.
Induction on multivariate polynomials proves the assertion.

The lemma den further assumes that the tuple $z$ generates the whole field over $\Omega$.
See [P.M81997, lines 35–46](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M81997.lean#L35-L46) and [the corresponding reading proof](../../Edition/P/AdditionalResults/V/ValuationBoundsToSubmodulePowers.lean#L40-L51).
For every element $`a`$ choose polynomials $P_a,Q_a$ such that $Q_a(z)\ne0$ and $Q_a(z)a=P_a(z)$.
If the initial rational representation has zero evaluated denominator, its quotient is zero, and the source instead takes numerator zero and denominator one.
Otherwise multiplying the rational representation by its denominator gives the required equality.
For a finite tuple $x_i$ take

$$
d=\prod_i Q_{x_i}(z).
$$

The denominator is nonzero by nonvanishing of all factors.
For each $`i`$, factor $Q_{x_i}(z)$ out of the product defining $d$.
Substitution of $Q_{x_i}(z)x_i=P_{x_i}(z)$ expresses $dx_i$ as an evaluated polynomial.
Use v185148 for this polynomial.
Intersect the finitely many eventual memberships to obtain

$$
\exists d\ne0,\quad \forall^{\mathrm{eventually}} l,\ \forall i,\ dx_i\in Z^l.
$$

The conclusion concerns one denominator for the entire finite tuple.

The elementary iteration lemma w848355 starts from

$$
S V^{N+q}\subseteq A V^N\qquad(N\ge N_0).
$$

See [P.M81997, lines 48–55](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M81997.lean#L48-L55) and [the corresponding reading proof](../../Edition/P/AdditionalResults/V/ValuationBoundsToSubmodulePowers.lean#L53-L60).
Induction on $l$ gives $S^l V^{N_0+lq}\subseteq A^l V^{N_0}$.
The zero case is the unit-submodule identity.
For the successor step apply the input at $N_0+lq$ to one factor $S$ and use the induction hypothesis on the remaining factors.
This uses associativity of submodule multiplication and addition of exponents.

The determinant input w597183 splits a matrix indexed by $\operatorname{Option}(\kappa)$ whose column at none has zeros except at the none row.
See [P.M81997, lines 59–65](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M81997.lean#L59-L65) and [the corresponding reading proof](../../Edition/P/AdditionalResults/V/ValuationBoundsToSubmodulePowers.lean#L64-L70).
Reindex by the disjoint sum of $\kappa$ and a singleton.
The upper-right block is zero.
Its determinant is the determinant of the $\kappa$-block times the singleton corner entry.
For w367182 apply this fact to the augmented determinant of $(1,u)$.
See [P.M81997, lines 67–77](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M81997.lean#L67-L77) and [the corresponding reading proof](../../Edition/P/AdditionalResults/V/ValuationBoundsToSubmodulePowers.lean#L72-L82).
The derivative entries in the column corresponding to one vanish.
The determinant is therefore $J_D(u)$.
For a nonzero $`t`$, the tuple $(t,tu)$ multiplies all entries of $(1,u)$ by $`t`$.
Each derivative row of its matrix is $`t`$ times the original derivative row plus $D_i(t)$ times the original first row, by the product rule.
Equivalently the extra term is $D_i(t)/t$ times the scaled first row.
Adding that multiple of the first row preserves the determinant.
The common factor $`t`$ in each of the $q$ rows contributes $t^q$.
Thus

$$
B_D(t,tu)=t^qJ_D(u).
$$

This proves the required membership in the augmented determinant span when the entries of $(t,tu)$ all belong to the generating tuple.

The abstract lemma w524305 works with any function $J$ on $\kappa$-tuples and any submodule $`A`$ satisfying the homogeneous membership condition.
See [P.M81997, lines 80–86](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M81997.lean#L80-L86) and [the corresponding reading proof](../../Edition/P/AdditionalResults/V/ValuationBoundsToSubmodulePowers.lean#L85-L91).
Let the finite set of elements be $S$ and let $x$ enumerate the set of products of its subsets.
For every $t\ne0$ and tuple $u$ such that each entry of $(t,tu)$ is in the range of $x$, assume $t^qJ(u)\in A$.
Suppose that at every valuation ring over $\Omega$ there is a factorization

$$
s=aJ(u)^m
$$

with $`a`$ and all the $u_i$ in $S\cap O$.
Set $V=\operatorname{span}x$.
The target is the eventual inclusion

```math
\Omega s\,V^{N+mq}\subseteq A^m V^N.
```

Introduce the auxiliary submodule

```math
T=V^{mq+1}\cap\{b:sb\in A^m V\}.
```

The second submodule is the inverse image under the linear map multiplication by $s$.
We first verify the saturation test v122109 at each generator $x_j$, with degree $mq+1$.
See [P.M81997, lines 87–104](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M81997.lean#L87-L104) and [the corresponding reading proof](../../Edition/P/AdditionalResults/V/ValuationBoundsToSubmodulePowers.lean#L92-L109).
Fix a valuation ring $O$ and use the given local factorization of $s$.
Write $x_j$ as the product of a subset of $S$.
Let $`t`$ be the product of all elements of $S$ outside $O$.
It is nonzero because zero belongs to $O$.
It belongs to the range of $x$ by the subset-product condition.
For each $b\in S\cap O$, the product $tb$ is also in that range: insert $`b`$ into the subset of outside elements, in which it is not already present.
Apply this observation to the factor $`a`$ and to every $u_i$.
Thus the entries of $(t,tu)$ all belong to the range of $x$.
The homogeneous hypothesis gives $t^qJ(u)\in A$.
Since $t\in V$, its power $t^{mq+1}$ belongs to $V^{mq+1}$.
The exact factorization yields

$$
s t^{mq+1}=(t^qJ(u))^m(ta)\in A^m V.
$$

Consequently $t^{mq+1}\in T$.
By w804227 its valuation is at least that of $x_j^{mq+1}$.
This supplies the valuation test for each generator at every valuation ring, with the auxiliary submodule $T$ as constructed.
Apply the saturation criterion and the finite-generator inclusion w814753 to obtain eventually

$$
V^{mq+1+c}\subseteq T V^c.
$$

Choose a threshold for this eventual inclusion.
See [P.M81997, lines 105–114](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M81997.lean#L105-L114) and [the corresponding reading proof](../../Edition/P/AdditionalResults/V/ValuationBoundsToSubmodulePowers.lean#L110-L119).
For $N=c+1$ beyond the shifted threshold, the exponent $N+mq$ equals $mq+1+c$.
Multiply by $\Omega s$.
The definition of $T$ implies $`\Omega s\,T\subseteq A^m V`$ by linearity.
Hence the result lies in $A^m V V^c=A^m V^N$.
This proves w524305 with exponent exactly $N+mq$.

### A finite family valid at every valuation ring

The construction v537254 assumes $m>0$, $g\ne0$, a finite field-generating set $Z_0$, and local bounds for $g$ and $gz$ for every $z\in Z_0$ at every valuation ring over $\Omega$.
See [P.M81997, lines 117–133](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M81997.lean#L117-L133) and [the corresponding reading proof](../../Edition/P/AdditionalResults/V/ValuationBoundsToSubmodulePowers.lean#L122-L138).
Let $z'$ be the tuple indexed by $\operatorname{Option}(Z_0)$ consisting of one and the listed generators.
For each $j$ and every such valuation ring there is an integral tuple $u$ with

$$
v_O(gz'_j)\le v_O(J(u)^m).
$$

The characterization of valuation comparison gives a factor $a\in O$ with $aJ(u)^m=gz'_j$.
This equality is required also when the left side is zero; it follows from the comparison lemma used by the source.
Apply the finite valuation-cover theorem w115587 of P.M21288 for each $j$.
For one local pair $(u,a)$, its finite set of witnesses is the set of entries of $u$ together with $`a`$.
Every valuation ring containing these witnesses admits the same pair: the field equality is unchanged, and all its required entries remain integral.
This verifies the finite-witness condition in that theorem.
It produces for each $j$ a finite family of pairs such that at every valuation ring some pair in the family works.
No individual pair is asserted to work everywhere.

Choose $S$ as the finite union of all entries of the given basis $y$, the elements of $Z_0$, and all witness entries and factors in these finite families.
See [P.M81997, lines 134–147](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M81997.lean#L134-L147) and [the corresponding reading proof](../../Edition/P/AdditionalResults/V/ValuationBoundsToSubmodulePowers.lean#L139-L152).
The proof uses a finite indexed union over $j$, then over the pairs in each family.
Parametrize the finite set of all products of subsets of $S$ by a tuple $x$ on $\operatorname{Fin}(M)$.
The range of $x$ is precisely that set of products.
Each member of $S$ is in the range by the singleton subset.
One belongs to it by the empty subset.
Thus the range contains one and the basis tuple.
It contains $Z_0$, so it generates the field over $\Omega$.

For every $j$ use w524305 with $s=gz'_j$ and this common $S,x$.
See [P.M81997, lines 148–155](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M81997.lean#L148-L155) and [the corresponding reading proof](../../Edition/P/AdditionalResults/V/ValuationBoundsToSubmodulePowers.lean#L153-L160).
The finite family ensures the local factorization hypothesis and the membership of all witnesses in $S$.
Intersect the resulting eventual inclusions over the finite set of indices $j$.
Obtain a common threshold $N$ valid for the whole list.
Write $Z=\operatorname{span}z'$ and $V=\operatorname{span}x$.
By distributing products over the sum of singleton spans $\Omega z'_j$, the family of inclusions yields

```math
\Omega g\, Z\,V^{n+mq}\subseteq A(M,x)^mV^n
\qquad(n\ge N).
```

In this passage the product of the singleton spans of $g$ and $z'_j$ equals the singleton span of $gz'_j$.

Apply den to the submodule $Z$, which contains one and the finite set of field generators.
See [P.M81997, lines 156–168](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M81997.lean#L156-L168) and [the corresponding reading proof](../../Edition/P/AdditionalResults/V/ValuationBoundsToSubmodulePowers.lean#L161-L173).
It gives $d\ne0$ with $dx_i\in Z^l$ for all $`i`$ and all sufficiently large $l$.
Intersect with the eventual condition $l>0$ and choose such an $l$.
Set

$$
\theta=g^l d,\qquad e=ml.
$$

The scalar is nonzero and the exponent is positive.
For each generator $x_i$, the element $\theta x_i=g^l(dx_i)$ belongs to $(\Omega g)^l Z^l$.
Taking spans gives $`\Omega\theta V\subseteq(\Omega g\,Z)^l`$.
Apply the iteration lemma w848355 to the common inclusion at threshold $N$, with step size $mq$, exactly $l$ times.
It yields

```math
(\Omega g\,Z)^l V^{N+lmq}\subseteq A(M,x)^{ml}V^N.
```

Combining with the inclusion for $\Omega\theta V$ gives

$$
\Omega\theta V^{N+eq+1}\subseteq A(M,x)^e V^N.
$$

The extra one in the exponent comes from the common denominator comparison for the generator $x_i$.
The earlier range conditions retain one and $y$ and field generation.
This completes the abstract construction v537254.

To specialize it, v452872 of P.M33049 starts with general type and chooses a finite field-generating set $Z_0$.
See [P.M33049, lines 9–24](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M33049.lean#L9-L24) and [the corresponding reading proof](../../Edition/P/AdditionalResults/A/AdmissibleThetaChoiceAssembly.lean#L14-L29).
Use the published witness theorem w641148 for the tuple of these generators.
It supplies $m>0$ and $g\ne0$ with discrete local bound of degree $`m`$ and weight $ht(Z_0,O)^{-1}$.
For each $j$ of $z'=(1,Z_0)$ the value of $z'_j$ is at most $ht(Z_0,O)$.
For the index of one use the maximum with one in the height.
For each generator use the supremum bound for its index.
The height is nonzero because it is at least one.
Multiply the witness inequality by the coordinate value comparison.
The two weights cancel, proving the unweighted bound for $gz'_j$ at all relative DVRs.
Apply the result w769232 proved above to these elements, with the same $`m`$.
This gives unweighted bounds at all valuation rings over $\Omega$ and thus the abstract local-bound hypothesis.
Choose $J=J_D$ and $A(M,x)=W$.
See [P.M33049, lines 25–28](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M33049.lean#L25-L28) and [the corresponding reading proof](../../Edition/P/AdditionalResults/A/AdmissibleThetaChoiceAssembly.lean#L30-L33).
If $t\ne0$ and each coordinate of $(t,tu)$ is in the range of $x$, choose one index of $x$ for each of these entries.
The augmented determinant therefore belongs to the generating family of $W$.
Its value as a field element is $t^qJ_D(u)$ by w367182.
This verifies the homogeneous membership hypothesis of the abstract theorem.
Apply v537254 and retain the tuple, scalar, exponents and the five certificate fields.
This proves w811516 with $q=|\kappa|+1$.

### Normalizing the determinant at a valuation ring

The converse requires the estimate w209993 of P.M74617, derived first from the normalized determinant formula w307282.
See [P.M74617, lines 8–24](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M74617.lean#L8-L24) and [the corresponding reading proof](../../Edition/P/AdditionalResults/W/WronskianValuationReduction.lean#L13-L29).
Let $f$ be option-indexed with $f_0\ne0$.
Divide every entry by $f_0$.
The normalized tuple starts with one, so its augmented determinant equals the ordinary determinant of the derivatives of the remaining entries by the block decomposition.
For each derivative row of the original tuple, the Leibniz rule for $f_b=f_0(f_b/f_0)$ gives the scaled normalized row plus a multiple of the original first row.
That multiple has coefficient $D_i(f_0)/f_0$.
The first row is simply the normalized first row multiplied by $f_0$.
Use invariance of the determinant under adding those row multiples, then factor the scalar $f_0$ from each of the $q$ rows.
The result is

$$
B_D(f)=f_0^q J_D\bigl((f_i/f_0)_{i\ne0}\bigr).
$$

It is an exact equality of field elements, not merely equality of values.

Now suppose $v_O(f_b)\le\mu$ for every entry of $f$.
See [P.M74617, lines 25–45](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M74617.lean#L25-L45) and [the corresponding reading proof](../../Edition/P/AdditionalResults/W/WronskianValuationReduction.lean#L30-L50).
Choose an index $`b`$ attaining the maximal value.
If $f_b=0$, all the entries are zero, because their values are bounded by its zero value.
Then the entry row is zero and the augmented determinant vanishes.
The zero tuple gives the required integral witness.
If $f_b\ne0$, swap $`b`$ into the first coordinate.
Normalize the remaining coordinates by dividing by $f_b$.
By maximality each resulting coordinate is integral at $O$.
The swap changes the augmented determinant by a permutation sign, whose value is one.
The normalized determinant formula identifies its value with $v_O(f_b)^q$ times the value of the ordinary Jacobian of the normalized tuple $u$.
Since $v_O(f_b)\le\mu$, obtain

$$
v_O(B_D(f))\le \mu^q v_O(J_D(u)),\qquad u_i\in O.
$$

The ordinary determinant has exponent one; the homogeneous scale has exponent $q$.

### Recovering the regular-section family from a certificate

Fix a certificate $x,\theta,e,N$ in v707840 of P.M80641.
See [P.M80641, lines 9–29](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80641.lean#L9-L29) and [the corresponding reading proof](../../Edition/P/AdditionalResults/E/EliminationCertificateBounds.lean#L14-L34).
For each relative DVR $O$ write $A_O(m,\gamma)$ for the set of elements satisfying the local bound w588642 at degree $`m`$ and weight $\gamma$.
The closure part of w840570 makes this set an $\Omega$-submodule.
In detail, addition preserves the local degree and weight.
Multiplication by a coefficient-field element preserves the bound because its value is at most one.
The zero element has an integral zero-tuple witness.
Any element of value at most $\gamma$ belongs to $A_O(0,\gamma)$, since the Jacobian power at degree zero is one.
The product closure in w840570 gives

$$
A_O(m,\gamma)A_O(m',\gamma')\subseteq A_O(m+m',\gamma\gamma').
$$

Consequently, if $U\subseteq A_O(m,\gamma)$, then

$$
U^n\subseteq A_O(mn,\gamma^n).
$$

Induction proves the power assertion: the zeroth power is the unit submodule and one has value one, and the successor follows from the product closure.

Put $\mu=ht(x,O)$, so every coordinate value is at most $\mu$.
See [P.M80641, lines 30–42](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80641.lean#L30-L42) and [the corresponding reading proof](../../Edition/P/AdditionalResults/E/EliminationCertificateBounds.lean#L35-L47).
The certificate includes one among the entries of $x$.
Hence its index set is nonempty and a maximal-value coordinate $x_i$ has value exactly $\mu$, including the maximum with one.
As $\mu\ge1$, this coordinate is nonzero.
The degree-zero property and the span definition imply $V\subseteq A_O(0,\mu)$.
For every generator $B_D(x\circ I)$ of $W$, apply w209993 to its option-indexed tuple.
All its coordinate values are at most $\mu$.
It gives a degree-one bound with weight $\mu^q$.
Taking spans therefore gives $W\subseteq A_O(1,\mu^q)$.

The certificate inclusion puts $\theta x_i^{N+eq+1}$ into $W^e V^N$.
See [P.M80641, lines 43–48](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80641.lean#L43-L48) and [the corresponding reading proof](../../Edition/P/AdditionalResults/E/EliminationCertificateBounds.lean#L48-L53).
By the power and product rules this product submodule is contained in $A_O(e,\mu^{eq+N})$.
Multiply by the nonzero inverse power $x_i^{-(N+eq+1)}$.
The scalar-multiplication bound of w840570 permits this operation, with the new weight equal to the old weight times the value of the scalar.
Since $v_O(x_i)=\mu$, that weight is

$$
\mu^{eq+N}\mu^{-(N+eq+1)}=\mu^{-1}.
$$

The element simplifies to $\theta$.
We have proved $\theta\in A_O(e,\mu^{-1})$ for this relative DVR.
The exponent shift by one in the certificate is exactly what produces the reciprocal height.

The family w467740 is

```math
U_{a,w}=\Omega\theta^a\,W^w V^{a-wq}
```

for natural numbers $a,w$ with $wq\le a$.
See [P.M80641, lines 49–54](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80641.lean#L49-L54) and [the corresponding reading proof](../../Edition/P/AdditionalResults/E/EliminationCertificateBounds.lean#L54-L59).
The power of $\theta$ has degree $ea$ and weight $\mu^{-a}$.
The power $W^w$ has degree $w$ and weight $\mu^{wq}$.
The power $V^{a-wq}$ has degree zero and weight $\mu^{a-wq}$.
The product closure adds the degrees and multiplies the weights.
The total degree is $ea+w$ and the weight is

$$
\mu^{-a}\mu^{wq}\mu^{a-wq}=1.
$$

The hypothesis $wq\le a$ is used for the natural-subtraction identity.
Thus every member of $U_{a,w}$ satisfies the unweighted local bound at $O$ in degree $ea+w$.
The argument applies separately at every relative DVR, giving the original global predicate w161820 at weight one.
It gives precisely the whole filtered submodule, not just its generating determinants.

Finally apply the converse of w641148 to the tuple $x$.
See [P.M80641, lines 55–56](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80641.lean#L55-L56) and [the corresponding reading proof](../../Edition/P/AdditionalResults/E/EliminationCertificateBounds.lean#L60-L61).
The field-generation field of the certificate implies that $R$ is algebraic over $\Omega(x)$.
The exponent $e$ is positive and $\theta$ is nonzero by the certificate.
The first part of the preceding argument gives the reciprocal-height bound at every relative DVR.
These are exactly the hypotheses of the general-type witness equivalence.
It recovers general type of $R/\Omega$.
Together with the degree and weight estimates for all $U_{a,w}$, this completes w870198.

The assembly in P.M30292 first invokes w769232 with the published dual-frame, adapted-basis and local Jacobian results.
It then invokes v452872 with that all-valuation result and the general-type witness theorem.
It invokes v707840 with the local Jacobian closure theorem and the same witness equivalence.
See [P.M30292, lines 75–77](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30292.lean#L75-L77) and [the corresponding reading proof](../../Edition/P/AdditionalResults/U/UniformBoundsPrerequisiteAssembly.lean#L80-L82).
These are the distinct inputs w762566, w811516 and w870198.
The construction uses general type to obtain a certificate; the converse starts with the certificate and recovers general type, rather than assuming it.

---

Previous · [Wronskians and Cartier operators](Cartier.md)

Next · [Taylor estimates and residue bases](TaylorCharts.md)
