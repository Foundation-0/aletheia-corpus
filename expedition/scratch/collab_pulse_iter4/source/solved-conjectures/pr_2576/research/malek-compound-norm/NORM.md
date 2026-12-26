# Malek’s transform on the second permanental compound

*Joint work with Cinna Davis, building on the [Malek subpermanent theorem](https://github.com/1337isnot1337/solved-conjectures/blob/dadaaae8c4a91f953740c790566281c5850c27d4/results/malek-subpermanent/proof.md) and the [permanental compound transfer matrix](https://github.com/1337isnot1337/solved-conjectures/blob/dadaaae8c4a91f953740c790566281c5850c27d4/results/perron-root-permanental-compounds/proof.md) at `dadaaae8c`.*

Let $A$ be a nonnegative doubly stochastic matrix of order $n\ge3$. Put $J=\mathbf 1\mathbf 1^\top/n$, $T=J-(A-J)/(n-1)$, and write $P(A)$ for the matrix of two-by-two permanents indexed by unordered pairs. The degree-two subpermanent sum is the sum of all entries of $P(A)$, and at degree two Malek’s inequality is the exact identity

```math
\sigma_2(A)-\sigma_2(T)=\left(1-\frac1{(n-1)^2}\right)\frac{\lVert A-J\rVert_F^2}{2}.
```

The same sharp difference survives taking the largest singular value, and a variance term comes for free.

## The theorem

Write $\ell=1/(n-1)$, $N=\binom n2$ and $R=\lVert A-J\rVert_F^2$. Let $V$ be the population variance of the combined list of the $N$ row sums and $N$ column sums of $P(A)$. Then

```math
\boxed{\lVert P(A)\rVert_2-\lVert P(T)\rVert_2
\ \ge\ \frac{(1-\ell^2)R}{2N}
+\left(\frac12-\frac{\ell^4}{1-1/n-\ell}\right)V .}
```

The variance coefficient is positive already at $n=3$. The coefficient of $R$ is sharp. Equality in the bound with the variance term omitted holds exactly when $AA^\top=J+\lambda(I-J)$ for some $\lambda\ge0$, which includes every permutation matrix. For symmetric $A$ both norms are the Perron roots.

The row of $P(A)$ indexed by $i,j$ sums to $1-\langle A_i,A_j\rangle$, and the same identity holds for columns. The mean of the combined list is $m=1-1/n+R/(2N)$. For $T$ every deviation from $1-1/n$ is multiplied by $\ell^2$, so its mean is $m'=m-(1-\ell^2)R/(2N)$ and its variance is $\ell^4V$.

## A stronger coefficient from the missing diagonal

Allow $T_t=J-t(A-J)$ for $0\le t\le1/2$ whenever $T_t$ is nonnegative. Put $b=1-1/n$, $m_t=b+t^2(m-b)$ and

```math
\gamma_t=\frac{(n-2)t+2t^2}{n}.
```

Then

```math
\lVert P(A)\rVert_2-\lVert P(T_t)\rVert_2\ge
(1-t^2)\frac{R}{2N}+
\left(\frac1{1+m}-\frac{t^4}{m_t-\gamma_t}\right)V.
```

For the uniform unit vector $f$ in pair space, the average of $\lVert P(A)f\rVert^2$ and $\lVert P(A)^\top f\rVert^2$ is $m^2+V$. Since both lists of sums lie in $[0,1]$, $\sqrt{m^2+V}\le1$, and rationalising gives the lower bound $m+V/(1+m)$ on the norm.

Embed a pair as $(e_i\otimes e_j+e_j\otimes e_i)/\sqrt2$. The compression of $T_t\otimes T_t$ is exactly $P(T_t)$. Let $e$ be the uniform unit vector in the original $n$ dimensions. Both $A$ and its transpose fix $e$ and are contractions by weighted Cauchy–Schwarz. On symmetric tensors perpendicular to $e\otimes e$ the two invariant summands are

```math
W=\{(e\otimes z+z\otimes e)/\sqrt2:z\perp e\},
\qquad \mathop{\mathrm{Sym}}^2(e^\perp).
```

The operator bounds on these summands are $t$ and $t^2$. A unit vector of $W$ has exactly $2/n$ of its squared norm on the diagonal. A unit pair vector perpendicular to $f$ has diagonal zero and is perpendicular to $e\otimes e$, so by projection its squared component in $W$ is at most $1-2/n$. For two such vectors the absolute bilinear form is bounded by $\gamma_t$, by Cauchy–Schwarz with weights $t,t^2$.

Write $H=P(T_t)$ and take unit vectors $\alpha f+x$ and $\beta f+y$ with $x,y\perp f$. Put $a=\lVert Hf-m_tf\rVert$ and $d=\lVert H^\top f-m_tf\rVert$, so that $a^2+d^2=2t^4V$. Bounding $\lvert\alpha\beta\rvert$ by $(\alpha^2+\beta^2)/2$ and the two mixed terms separately gives

```math
\lvert(\alpha f+x)^\top H(\beta f+y)\rvert
\le m_t+a\lVert x\rVert+d\lVert y\rVert-\tfrac12(m_t-\gamma_t)(\lVert x\rVert^2+\lVert y\rVert^2)
\le m_t+\frac{t^4 V}{m_t-\gamma_t}.
```

Here $m_t-\gamma_t\ge(n-1)/(2n)\ge1/3$. In fact the variance coefficient is at least $7/20$ throughout this range. For fixed $n,t$ its derivative in $m$ is

```math
-\frac{1}{(1+m)^2}+\frac{t^6}{(m_t-\gamma_t)^2}
\le -\frac14+\frac9{64}\lt0 .
```

Thus take $m=1$. The denominator $b+t^2/n-\gamma_t=b-((n-2)t+t^2)/n$ decreases with $t$, so the worst choice is $t=1/2$. The resulting coefficient $1/2-n/(4(2n-1))$ is smallest at $n=3$, where it equals $7/20$. At $t=\ell$ this proves the first inequality, since $\gamma_\ell\lt\ell$, $m_\ell\ge b$ and $m\le1$. At order three the uniform variance coefficient improves from $1/8$ to $7/20$.

Zero variance means the distinct rows have constant pairwise inner product, and the row sums of $AA^\top$ are one. This gives the stated Gram identity. Conversely, restriction to $\mathbf 1^\perp$ shows that $A^\top A$ has the same Gram form, so the two compounds each have constant row and column sums. Their norms are then their means by the row and column norm bound. Permutations have $R>0$ and attain the leading term. For symmetric $A$, the two nonnegative compounds are symmetric and their Perron roots are their norms.

## A directed obstruction for Perron roots

The norm statement does not transfer to Perron roots for directed matrices. Take

```math
A=\tfrac12\begin{pmatrix}1&1&0\\0&0&2\\1&1&0\end{pmatrix}.
```

Here $R=1$, so the sharp norm term is $(1-1/4)/6=1/8$. In pair order $12,13,23$,

```math
P(A)\,(13,8,13)^\top\le\tfrac{13}{16}(13,8,13)^\top,\qquad
P(T)\,(136,112,136)^\top\ge\tfrac{79}{112}(136,112,136)^\top .
```

Thus the Perron difference is at most $3/28\lt1/8$. Whether simple Perron monotonicity holds in greater generality is a separate question.

The two roots can also be read off exactly. Rows one and three coincide in each compound. On vectors $(x,y,x)$ the quotient matrices for $4P(A)$ and $16P(T)$ are respectively

```math
\begin{pmatrix}2&2\\2&0\end{pmatrix},\qquad
\begin{pmatrix}8&4\\6&4\end{pmatrix}.
```

Every nonzero eigenvalue occurs there. The Perron roots of the unscaled compounds are $(1+\sqrt5)/4$ and $(3+\sqrt7)/8$.

## Checks

[`check.py`](check.py) uses only exact integers and fractions, bounding norms by Rayleigh quotients from below and Collatz–Wielandt ratios from above.

- For 199 doubly stochastic averages of three permutation matrices of orders three to seven, including 57 symmetric ones, the mean identity, the lower envelope $m+V/(1+m)$ and the $\ell^2$ transform of the row and column sums hold exactly.
- For 429 nonnegative $T_t$ with $`t\in\{1/4,1/3,1/2,1/(n-1)\}`$ the upper envelope $m_t+t^4V/(m_t-\gamma_t)$ holds. The 26 zero-variance cases have constant off-diagonal Gram entries and attain the leading term.
- The coefficient $1/2-n/(4(2n-1))$ is replayed for $3\le n\lt200$, and the full coefficient is at least $7/20$ on a rational grid of $(n,t,m)$.
- The directed example’s compounds, subinvariant vectors and characteristic polynomials are replayed exactly.

These are finite checks of the written argument, not a proof of it.
