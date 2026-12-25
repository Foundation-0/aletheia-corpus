# The sharp six-vector bound for equal row norms

Let $U$ range over real $`6\times3`$ matrices with orthonormal columns and equal row norms. For a three-element set $S$ write $U_S$ for its row submatrix. Then

```math
\boxed{\displaystyle
 \min_U\ \max_{|S|=3}\ \sigma_{\min}(U_S)^2
    =\frac{1-\sin(\pi/5)}{2}
    =0.2061073738\ldots .}
```

This sharpens the lower bound $`9/50`$ in this normalization. The equal-norm hypothesis matters throughout. The [general real GTZ question](README.md) is open.

**Credit.** [Evko's equal-share result](https://github.com/GrigoryEvko/gtz/blob/1b22e99938286eae2be3ce3a22f36fe370e5c6af/Gtz/Quantitative/EqualShareSixThree.lean) and [margin theorem](https://github.com/GrigoryEvko/gtz/blob/1b22e99938286eae2be3ce3a22f36fe370e5c6af/Gtz/Quantitative/EqualShareSixThreeMargin.lean) already solve the GTZ inequality for this class and give $`9/25`$ for the least eigenvalue with unit directions, reporting a numerical infimum near $`0.4122`$. The same project [records the closed form](https://github.com/GrigoryEvko/gtz/blob/1b22e99938286eae2be3ce3a22f36fe370e5c6af/Gtz/Wave/TenthAverageFloor.lean#L125-L128) of the sharp constant as a numerical measurement, without a proof. Unit directions give twice our squared singular values. The hollow involution, the use of complementary triples, the light and heavy triangle argument and the zero-edge patterns have precedents in that work. Our contribution is the proof of the exact infimum, through the block estimates that force it and the attaining construction.

## Reduction to a hollow involution

Put

```math
a=\sin(\pi/5),\quad d=a^2,\quad c=1-2d,\quad
r_*=\sqrt{1-c^2}=a(3-4d).
```

Indeed $`c=\cos(2\pi/5)=(\sqrt5-1)/4`$ and $`\sin(3\pi/5)=\sin(2\pi/5)`$. All finite decimals used as bounds below are exact rationals.

The matrix $`M=2UU^T-\mathrm{Id}`$ is real symmetric with zero diagonal and $`M^2=\mathrm{Id}`$. Conversely, every such matrix of order six comes from a $U$ of the required kind. Its trace is zero, so its positive eigenspace has dimension three and an orthonormal basis of that eigenspace gives $U$.

For a triple $S$ write $M[S]$ for its principal submatrix. The spectra of $M[S]$ and $`M[S^c]`$ are negatives of each other as multisets. This follows from
$`U_{S^c}^T U_{S^c}=\mathrm{Id}-U_S^TU_S`$
and the fact that both row submatrices are square.

For the three off-diagonal entries $x,y,z$ of $M[S]$ above the diagonal let

```math
W=x^2+y^2+z^2,\qquad p=|xyz|.
```

Complementary triples have the same $W$ and $p$, and opposite signed products, by their characteristic polynomials. Also $`W+2p\le1`$ since $`\mathrm{Id}\pm M[S]`$ are positive semidefinite. At most one eigenvalue of either signed block can be below $`-1/2`$, by trace zero and the norm bound. Thus a member of this complementary pair has least eigenvalue at least $-a$ if and only if

```math
W-\frac{2p}{a}\le d.
```

Indeed the larger of the two shifted determinants is $`a^3-aW+2p`$, and the other two shifted eigenvalues are strictly positive since $`a\gt 1/2`$. The strict comparison works as well.

**Throughout the lower-bound argument suppose no triple has least eigenvalue strictly greater than** $-a$. Then every triple obeys

```math
W\ge d+\frac{2p}{a}. \tag{1}
```

We show that this forces the sharp example described below.

## A small entry

Write $`u=(1-a)/2`$. Color a pair light if its squared entry is at most $u$, and heavy otherwise. Among six vertices some triangle is monochromatic. Indeed a vertex has three incident edges of one color, and either one of their other endpoints' mutual edges has that color or all three have the other color.

A heavy triangle would have $`p\gt u\sqrt{W-2u}`$, by expanding its squared entries as $u$ plus positive increments. With $`v=\sqrt{W-2u}`$, the cap $`W+2p\le1`$ then gives $`\sqrt u\lt v\lt 1-2u=a`$. Hence

```math
W-2p/a\lt 2u+v^2-2uv/a\le d.
```

For the last step use convexity in $v$. The endpoint values are $`3u-2u^{3/2}/a\lt 0.301`$ and $d$. This contradicts (1).

A light triangle with all absolute entries at least $`0.114`$ also contradicts (1). In the three squared entries, $`W-2p/a`$ is convex in each variable separately. Check the corners of $`[0.114^2,u]^3`$. According as zero, one, two or three coordinates equal $u$, the values are below $`0.035,0.213,0.3453,0.301`$, respectively, while $`d\gt0.34549`$.

Thus the smallest absolute entry off the diagonal is below $`0.114`$. Pair its endpoints. The [paired block calculation](blocks.md) shows how to choose the other two pairs and reduce (1) to four bounded scalar parameters. We record exactly what is needed.

## The scalar inequality

There are numbers $`0\le\lambda\lt0.114`$ and $`0\le q_i\le c-3\lambda/4`$ for $`i=1,2,3`$ such that

```math
\prod_i\sqrt{1-q_i^2}
+a\sum_{i\lt j}q_i q_j
-\frac{\lambda}{4}\sum_i q_i-\lambda^2
\le r_* . \tag{2}
```

Moreover $`\lambda=0`$ occurs precisely for a zero off-diagonal entry. See [the derivation of (2)](blocks.md).

The left side is strictly concave in each $q_i$ separately. Its minimum on the box is therefore attained only at corners. Set $`b=c-3\lambda/4`$. At a corner with $n$ coordinates equal to $b$ the left side is

```math
f_n(\lambda)=(1-b^2)^{n/2}
+a\binom n2 b^2-\frac{n\lambda b}{4}-\lambda^2.
```

Each of these four functions is strictly concave for $`0\le\lambda\le0.114`$. For $`n\le2`$ this follows immediately by differentiation. For $`n=3`$ the second derivative is

```math
-\frac{27}{16}\frac{1-2b^2}{\sqrt{1-b^2}}
+\frac{27}{8}a+\frac98-2\lt0,
```

using $`b\le c\lt0.310`$ and $`a\lt0.588`$. The endpoint evaluations below are lower bounds, with the entry $`r_*`$ exact.

| $`\lambda`$ | $f_0$ | $f_1$ | $f_2$ | $f_3$ |
| --- | ---: | ---: | ---: | ---: |
| $0$ | $1$ | $`r_*`$ | $0.960$ | $1.028$ |
| $0.114$ | $0.987$ | $0.955$ | $0.953$ | $0.981$ |

Since $`r_*\lt0.952`$, (2) forces $`\lambda=0`$ and, up to order, $`(q_1,q_2,q_3)=(c,0,0)`$. In particular every involution with all off-diagonal entries nonzero gives a strict improvement over the claimed minimum.

## Attainment

For clarity construct the zero case directly. Use three pairs in cyclic order. In pair $i$ let

```math
v_i=\begin{pmatrix}\sqrt{(1+q_i)/2}\\\sqrt{(1-q_i)/2}\end{pmatrix},
\qquad w_i=\begin{pmatrix}-(v_i)_2\\(v_i)_1\end{pmatrix},
\qquad (q_1,q_2,q_3)=(c,0,0).
```

Give $M$ zero diagonal blocks and blocks $`v_i w_{i+1}^T`$ between consecutive pairs, using the transposes for the reverse direction. Orthogonality of $v_i,w_i$ gives $`M^2=\mathrm{Id}`$.

A triple containing a whole pair has $`p=0`$ and $`W=(1\pm q_i)/2\ge d`$ for the remaining vertex's pair $i$. A triple meeting all three pairs has $`W=3/4`$ and $`8p=r_*`$ by multiplication. Hence $`W-2p/a=d`$ on every such triple. The shifted determinant criterion proves both attainment and the lower bound, since the zero-case blocks in the [calculation](blocks.md) have these same absolute values. Finally $`\sigma_{\min}(U_S)^2=(1+\lambda_{\min}(M[S]))/2`$, as required.

[Arithmetic checks](check_sharp.py) reproduce the rational estimates used here and in the paired block calculation.
