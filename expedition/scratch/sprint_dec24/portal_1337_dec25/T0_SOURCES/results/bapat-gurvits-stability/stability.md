# Dimension-free stability for mixed discriminants and real stable polynomials

**Written proof.** This answers [Eriksson, Section 8, problem 1](https://airr.science/papers/ARR-2026-1PNT6T3FZ49QC8WS/versions/v1/ARR-2026-1PNT6T3FZ49QC8WS-v1.pdf#page=15) on the full complex quantum Birkhoff polytope. See the [source and proof audit](AUDIT.md) and [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1698).

The proof works in the larger class of real stable polynomials. After each coefficient extraction we still have real stability. We use a separate determinant for each ternary restriction and retain a variance term inside the capacity infimum. This lets us compare the two consecutive polynomials at compatible points even though their minimizing points can differ.

## Theorem

Let $`p`$ be a homogeneous real stable polynomial of degree $`n`$ in $`n`$ variables with nonnegative coefficients. Real stability means that $`p`$ does not vanish when all arguments have positive imaginary parts. Assume $`p(\mathbf1)=1`$ and $`\partial_i p(\mathbf1)=1`$ for every $`i`$. Write $`d_n=n!/n^n`$ and let $`K`$ be the random exponent vector with probabilities given by the coefficients of $`p`$. Then

```math
 \boxed{\displaystyle
 \log\frac{[z_1\cdots z_n]p}{d_n}\ \ge
 \frac{n-1-\sum_i\mathrm{Var}(K_i)}{50}.}
 \tag{1}
```

In particular, for every nonnegative doubly stochastic matrix $`A`$ and $`J_{ij}=1/n`$,

```math
 \log\frac{\mathrm{per}(A)}{d_n}\ge\frac{\|A-J\|_F^2}{50}.
 \tag{2}
```

Indeed take $`p(z)=\prod_j(Az)_j`$. Each $`K_i`$ is a sum of independent Bernoulli variables with parameters from column $`i`$, giving the claimed numerator. More generally let $`A_i`$ be Hermitian positive semidefinite matrices of order $`n`$ and trace one, with $`\sum A_i=I`$. For $`p(z)=\det(\sum z_i A_i)`$, (1) gives

```math
 \log\frac{[z_1\cdots z_n]\det(\sum z_i A_i)}{d_n}
 \ge\frac1{50}\sum_i\|A_i-I/n\|_F^2.
```

In particular $`e^s\ge1+s`$ gives the requested lower bound with $`c=1/50`$ simultaneously for all $`n\ge2`$. The determinant is stable because the imaginary part of the pencil is positive definite on the specified domain. Its coefficients are nonnegative by Cauchy–Binet applied to square root factors. The variance identity follows from the univariate determinants $`\det(I+(z_i-1)A_i)`$. This formulation specifies the coefficient normalization of the mixed discriminant.

## Context

[Gurvits](https://arxiv.org/abs/math/0406420) proved Bapat's qualitative mixed-discriminant bound and equality case. The starting point here is [his capacity proof](https://arxiv.org/abs/0711.3496) for stable polynomials. For permanents the repository already has [an absolute coefficient of 1/32,000,000](https://github.com/1337isnot1337/solved-conjectures/blob/403b0029642698dddd883d77f5b43be4428d5573/research/minc/nov20-independent/inequalities/uniform_frobenius_stability.md) from a multicolumn estimate and a local expansion. See also [Sra, Proposition 5.2 and Corollary 5.3](https://suvrit.github.io/papers/gurvits-lower/) for a different explicit remainder depending on a lower spectral bound, or on the smallest entry for permanents. [Eriksson's December 8 manuscript](https://airr.science/papers/ARR-2026-2P6RNK4XVV815S4M/versions/v1/) discusses dimension-independent stability. His [December 9 manuscript, Theorem 4.1](https://airr.science/papers/ARR-2026-5P2KW45T778HQAJN/versions/v1/) studies conservation under a flat elimination and proposes sufficient averaged estimates for the mixed-discriminant problem. We do not assume those estimates or claim them. We retain a trace term **inside the infimum** in the capacity argument. At a single step we lose at most a controlled multiple of the variance deficit in the eliminated variable, plus a factor $`1+O(n^{-2})`$ on the remaining deficit. The gain from the eliminated variable covers the first term. The product of the factors on the remaining deficit stays bounded as the dimension grows.

## Local data of a stable polynomial

For a positive vector $`y`$, let $`p_y(z)=p(y_1z_1,\ldots,y_nz_n)/p(y)`$. Define

```math
 U(p,y)=\sum_i -\partial_i^2 \log p_y(\mathbf1)-1.
```

For the moment we only assume degree $`n`$ in $`n`$ variables, homogeneity, stability and nonnegative coefficients, with $`p`$ nonzero. Each univariate restriction at $`\mathbf1`$ has the form

```math
 p_y(\mathbf1+t e_i)=\prod_{\ell=1}^n(1+t\lambda_{i\ell}),\qquad 0\le\lambda_{i\ell}\le1 .
```

This follows by real rootedness, positivity on the positive orthant and padding by zeros. Euler's identity gives $`\sum_{i,\ell}\lambda_{i\ell}=n`$. Thus $`U`$ is the sum of $`(\lambda_{i\ell}-1/n)^2`$. In particular it is nonnegative and is the numerator on the right of (1) at the balanced point $`\mathbf1`$, since for each marginal the negative second log derivative is the mean minus the variance. This nonnegative $`U`$ will be used even when the individual means differ from one.

We will use the [ternary Lax theorem of Helton–Vinnikov and Lewis–Parrilo–Ramana](https://arxiv.org/abs/math/0304104) in the following way. For $`f(\mathbf1)=1`$, and $`v\ge0`$, for each $`i`$ there are real symmetric matrices of order $`n`$ with

```math
 f(t\mathbf1+s v+u e_i)=\det(tI+sR+u A_i).
 \tag{3}
```

Here $`f`$ has the same polynomial hypotheses as $`p`$ in this section, including homogeneity of degree $`n`$, without the balance requirement. The ternary form is hyperbolic in the first coordinate by stability, and is one at $`(1,0,0)`$. This gives (3) with the identity as first coefficient. Any nonnegative direction in the span corresponds to a positive semidefinite matrix, since a negative eigenvalue would give a zero along a positive ray from $`\mathbf1`$. In detail, if $`u=b\mathbf1+c v+d e_i\ge0`$ then $`\det(I+s(bI+cR+dA_i))=f(\mathbf1+s u)\gt0`$ for $`s\ge0`$. In particular $`0\preceq A_i\preceq I`$, $`R\succeq0`$, and $`R\succeq v_i A_i`$.

**Compatibility.** We only need separate ternary representations. The spectrum of $`R`$ is fixed by $`f(t\mathbf1+s v)`$, so we can use a common diagonal $`R`$ by changing each basis. For any real function $`g`$ on that spectrum,

```math
 \sum_i \mathrm{tr}(g(R) A_i)=\mathrm{tr}(g(R)),\qquad
 \sum_i v_i\mathrm{tr}(g(R) A_i)=\mathrm{tr}(g(R)R).
 \tag{4}
```

To see this take the derivative in $`u`$ of the log in (3) at $`u=0,t=1`$, for small $`s`$. Sum with weights one or $`v_i`$. Directional linearity gives (4) for $`g(R)=(I+sR)^{-1}`$. Taking Taylor coefficients and interpolating on the spectrum proves the claim. In particular one may take a spectral projection onto a whole eigenspace. We never require simultaneous determinantal representations of all variables.

## A single elimination

First assume $`p`$ has strictly positive coefficients at all monomials of degree $`n`$. Set $`r=n-1`$, with $`n\ge2`$, and

```math
 q(z_1,\ldots,z_r)=[z_n^1]p .
```

The polynomial $`q`$ is homogeneous real stable by differentiation and specialization, and has full support. Fix any positive point $`y'`$ in the first $`r`$ variables. Choose $`y_n\gt0`$ so that $`f=p_y`$ has $`\partial_n f(\mathbf1)=1`$. The mean exponent of $`z_n`$ varies continuously from zero to $`n`$ as the last coordinate runs from zero to infinity.

Use (3) with $`v=e_n`$, and write $`X`$ for the common diagonal matrix $`R`$, with diagonal $`x_\ell`$. Full support gives $`0\lt X\lt I`$ in the positive definite order and $`\mathrm{tr}X=1`$. Put $`a=1/n`$ and $`V=\sum_\ell(x_\ell-a)^2`$. The probability of exponent one is

```math
 \frac{y_n q(y')}{p(y)}
 =\prod_\ell(1-x_\ell)\sum_\ell\frac{x_\ell}{1-x_\ell}
 \ge\prod_\ell(1-x_\ell)^{1-x_\ell}
 \ge (1-1/n)^{n-1}e^{V/2}.
 \tag{5}
```

The first inequality is weighted AM–GM with weights $`x_\ell`$. The second uses $`((1-x)\log(1-x))''\ge1`$.

We will bound the lost trace at these same two points. Put

```math
 M=I-X,\qquad H=\frac{XM^{-1}}{\mathrm{tr}(XM^{-1})},\qquad
 S_i=M^{-1/2} A_i M^{-1/2},\quad T_i=S_i-I/r\quad(i\le r).
```

We have $`0\preceq S_i\preceq I`$ since $`\mathbf1-e_n-e_i\ge0`$. For every function $`g`$ of $`X`$, (4), with the last direction subtracted, gives

```math
 \sum_{i\le r}\mathrm{tr}(g(X)S_i)=\mathrm{tr}(g(X)),\qquad
 \sum_{i\le r}\mathrm{tr}(g(X)T_i)=0.
 \tag{6}
```

For $`g\ge0`$, use $`S_i^2\preceq S_i`$ to obtain

```math
 \sum_{i\le r}\mathrm{tr}(g(X)T_i^2)\le(1-1/r)\mathrm{tr}(g(X)).
 \tag{7}
```

Extract the linear term in $`z_n`$ from $`\det(M+t A_i+z_n X)`$ and normalize at $`t=0`$. This gives

```math
 q_{y'}(\mathbf1+t e_i)=\det(I+tS_i)\,\mathrm{tr}\big(H(I+tS_i)^{-1}\big).
```

In fact the coefficient of $`z_n`$ equals $`\det(M+t A_i)\,\mathrm{tr}((M+t A_i)^{-1}X)`$, before normalization. The last trace factor in the normalized expression expands as
$`1-t\,\mathrm{tr}(HS_i)+t^2\mathrm{tr}(HS_i^2)+O(t^3)`$.
Taking negative second log derivatives for both polynomials, centering $`S_i`$ at $`I/r`$ and using (6) yields

```math
 \begin{aligned}
 U(p,y)&=\frac nr V+\sum_{i\le r}\mathrm{tr}(M T_i M T_i),
 \\ U(q,y')&=\sum_{i\le r}\left[
 \mathrm{tr}(T_i^2)-2\mathrm{tr}(HT_i^2)+(\mathrm{tr}(HT_i))^2\right].
 \end{aligned}
 \tag{8}
```

In the first line the constant is $`\mathrm{tr}(X^2)+\mathrm{tr}(M^2)/r-1=nV/r`$. In the second, before subtracting one, the constant is $`(n-2+1)/r=1`$. The inequality $`\mathrm{tr}(X T X T)\le\mathrm{tr}(X^2T^2)`$ follows by summing $`2x_jx_k\le x_j^2+x_k^2`$ against $`|T_{jk}|^2`$. Thus for $`\eta\ge0`$,

```math
 U(p,y)-(1+\eta)U(q,y')\le \frac nr V
 +\sum_{i\le r}\mathrm{tr}\left(
 [2(1+\eta)H-2X+X^2-\eta I]T_i^2\right).
 \tag{9}
```

For $`n=2`$ we have $`T_1=0`$ and $`U(p,y)=2V`$. For $`n\ge3`$ take

```math
 \eta_3=1,\qquad \eta_n=\frac{2}{(n-2)(n+1)}\quad(n\ge4).
```

We claim

```math
 U(p,y)\le(1+\eta_n)U(q,y')+C_n V,\qquad
 C_3=12,\quad C_n=\frac{n(8n^2-7n-2)}{(n-2)(n-1)(n+1)}\quad(n\ge4).
 \tag{10}
```

Here is the scalar bound. Write $`x=x_\ell`$, $`h=H_{\ell\ell}`$ and $`\eta=\eta_n`$. By Jensen, $`\mathrm{tr}(XM^{-1})\ge1/(1-a)`$, so $`h\le x`$ for $`x\le a`$. For $`x\gt a`$, apply Jensen to all other eigenvalues to get

```math
 h\le\frac{x(1-2a+ax)}{1-a-x+x^2},\qquad
 h-x\le\frac{x(x-a)}{1-a}.
```

The second inequality follows from $`(1-x)(1-a)\le1-a-x+x^2`$. Put $`B=(1+\eta)/(1-a)`$, $`D=\eta n(n-2)\gt1`$. For $`x\le a`$ the diagonal entry of the bracket in (9) is at most $`a^2-\eta(1-2a)\lt0`$. For $`z=x-a\gt0`$ it is at most

```math
 (1+2B)z^2+2a(1+B+n\eta)z-(D-1)a^2
 \ \le
 \left(1+2B+\frac{(1+B+n\eta)^2}{D-1}\right)z^2.
```

Use the positive part of the bracket in (7). The sum of $`z^2`$ over the positive deviations is at most $`(n-1)V/n`$, since the negative deviations balance them on at most $`n-1`$ indices. Thus the coefficient of $`V`$ in (9) can be taken to be

```math
 \frac nr+\frac{n-2}{n}\left(1+2B+\frac{(1+B+n\eta)^2}{D-1}\right).
```

Substitution gives (10). All these bounds hold at an arbitrary positive point $`y'`$ of the smaller polynomial.

## Induction with a modified capacity

Use $`c_2=1/12`$ and $`c_n=(n+1)/(48(n-1))`$ for $`n\ge3`$. For $`n\ge3`$, $`c_n(1+\eta_n)=c_{n-1}`$ and $`c_n C_n\le1/2`$. For the latter check equality at three, and for $`n\ge4`$ clear denominators in $`24(n-1)/(n+1)-C_n`$. With $`z=n-4`$ the numerator is $`16z^3+103z^2+178z+40`$.

For any homogeneous real stable polynomial of degree $`n`$ in $`n\ge2`$ variables with full positive support, without assuming balance or normalization, we claim

```math
 \log\frac{[z_1\cdots z_n]p}{d_n}
 \ \ge\ \inf_{y\gt0}\left[
 \log\frac{p(y)}{\prod_i y_i}+c_n U(p,y)\right].
 \tag{11}
```

For degree one the claim holds with the trace term omitted. Indeed, $`U`$ vanishes there. Apply the induction hypothesis to $`q`$. For each $`y'`$ choose $`y_n`$ as in (5). Since $`d_n/d_{n-1}=(1-1/n)^{n-1}`$, (5) pays $`V/2`$ in the logarithm above that ratio. For $`n\ge3`$, (10) gives

```math
 V/2+c_{n-1}U(q,y')\ge c_n U(p,y).
```

For $`n=2`$ use $`U(p,y)=2V`$. Thus in either case the child expression, after adjusting the factorial, satisfies

```math
 \begin{aligned}
 \log\frac{q(y')d_r}{d_n\prod_{i\le r}y_i}+c_r U(q,y')
 &=\log\frac{p(y)}{\prod_{i\le n}y_i}
   +\log\left(\frac{y_n q(y')}{p(y)}\frac{d_r}{d_n}\right)
   +c_r U(q,y')
 \\ &\ge\log\frac{p(y)}{\prod_{i\le n}y_i}+c_n U(p,y),
 \end{aligned}
```

where $`c_1=0`$. Since $`[z_1\cdots z_r]q=[z_1\cdots z_n]p`$, taking the infimum over $`y'`$ proves (11).

## Returning to the balanced point

Let $`p(\mathbf1)=1`$ and $`\partial_i p(\mathbf1)=1`$ for all $`i`$. Write $`L=\log(p(y)/\prod_i y_i)`$. We show

```math
 \sqrt{U(p,\mathbf1)}\le\sqrt{U(p,y)}+\sqrt{2L}.
 \tag{12}
```

Use (3) for $`f=p`$, $`v=y`$, with $`R`$ positive diagonal of entries $`\rho_j`$. Put $`D_i=y_i R^{-1}`$. Then $`B_i=A_i^{1/2}D_i A_i^{1/2}`$ has the spectrum of the $`i`$th univariate restriction at the new point, since

```math
 \frac{\det(R+t y_i A_i)}{\det R}
 =\det(I+t B_i).
```

In particular $`U(p,\mathbf1)=\sum_i\|A_i-I/n\|_F^2`$ and $`U(p,y)=\sum_i\|B_i-I/n\|_F^2`$. We have $`A_i^2\preceq A_i`$ and $`A_iD_iA_i\preceq A_i`$, the latter by $`y_i A_i\preceq R`$. For each $`i`$ abbreviate $`A_i=A`$, $`D_i=D`$, $`d_j=D_{jj}`$. Then

```math
 \begin{aligned}
 \|A_i-B_i\|_F^2
 &=\sum_{j,k}|A_{jk}|^2(1-d_j)(1-d_k)
 \\ &\le\sum_{d_j\le1} A_{jj}(1-d_j)^2
 +\sum_{d_j\gt1}A_{jj}(1-d_j)^2/d_j
 \\ &\le 2\sum_j A_{jj}(d_j-1-\log d_j).
 \end{aligned}
```

Drop terms of opposite sign. On the first block apply $`2uv\le u^2+v^2`$ and $`A^2\preceq A`$. On the second use $`2uv\le u^2 d_k/d_j+v^2 d_j/d_k`$ and $`ADA\preceq A`$. The last scalar inequality on either side of one follows by differentiation.

Sum over $`i`$. By (4) with $`g(R)=R^{-1}`$, the terms linear in $`d_j`$ and the constant terms cancel. Since $`\mathrm{tr} A_i=1`$ and (4) applies to $`\log R`$, the remaining sum is $`2(\log\det R-\sum_i\log y_i)=2L`$. The triangle inequality for the list of matrices proves (12).

Finally, $`c_n\ge1/48`$. Cauchy–Schwarz and (12) give $`U(p,\mathbf1)\le50(L+c_n U(p,y))`$ for every $`y`$. Combining with (11) proves (1). To remove full support replace the input $`z`$ of $`p`$ by $`(1-\epsilon)z+\epsilon Jz`$ for $`0\lt\epsilon\lt1`$. This preserves stability and balance and makes all coefficients positive. Pass to the limit in the exponentiated inequality. The case $`n=1`$ is immediate.

The [exact checks](check_stability.py) exercise the two trace calculations, scalar constants, complex Hermitian tuples and stable polynomial examples. The proof is independent of these computations. There is no independent review. The mixed-discriminant bound and (2) have since been [proved in Lean](FORMALIZATION.md). The general bound (1) has not.
