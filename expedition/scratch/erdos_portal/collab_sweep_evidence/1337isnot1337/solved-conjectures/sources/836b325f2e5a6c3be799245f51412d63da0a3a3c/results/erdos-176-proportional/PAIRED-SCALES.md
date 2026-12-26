# Progression discrepancy with a fixed proportional threshold

**Theorem.** For every fixed $`0<\varepsilon<1`$ there is a $`c_\varepsilon>0`$ such that for each sufficiently large integer $`k`$ there is a signing of $`\mathbb Z`$ with

```math
\left|\sum_{i=0}^{k-1} X(a+id)\right|\lt \varepsilon k
\quad\text{whenever}\quad
a\in\mathbb Z,\qquad
1\le d\le \exp\left(c_\varepsilon\frac{k^{3/2}}{\sqrt{\log k}}\right).
\tag{1}
```

Here $`d`$ is an integer, and logarithms are natural. In particular the exponential upper bound asked about in [Erdős 176](https://www.erdosproblems.com/176) fails at **every** fixed positive interior threshold. Indeed, restrict the signing to the initial interval of the displayed length, rounded down. Every $`k`$-term progression in it has an allowed step. The logarithm of this length divided by $`k`$ tends to infinity. At $`\varepsilon=1/2`$ every such progression has more than a quarter of its terms in each color. This also gives the same lower scale for the two-color van der Waerden numbers. No matching upper estimate is asserted.

We construct a finite label at every integer. On every progression of interest a label occurs at most twice. The number of different **words of labels** will be small enough to assign one independent sign per label.

The starting idea of using boxes and squared norms comes from the [September van der Waerden paper](https://github.com/openai/math/tree/main/preprints/Quantitative-Superexponential-Bounds-for-van-der-Waerden-Numbers-September-23-2026). Here a squared norm is observed modulo one. At one scale this can miss a nonzero second difference. We pair scales so that one observation must catch it, while the integer corrections from reducing coordinates modulo one use the same data across many observations.

## 1. A label with two scale indices

Let $`B\ge 10`$ and $`10\le D\le B`$ be integers. Set

```math
 Q=B^{\lfloor D^2/4\rfloor},\qquad U=B^{12},\qquad
 J=\{0,\ldots,D-1\},\qquad
 \mathcal E=\{0,\ldots,D-1\}\cup\{D,2D,\ldots,D^2\}.
```

Take positive integers $`H,A`$ with $`H\mid A`$. Assume either $`H=1`$ or $`H/A\le B^{-4D^2}`$. **For (1) just take $`H=A=1`$.** We allow the other case for the simultaneous version.

Use fractional parts in $`[0,1)`$, coordinatewise on vectors, and Euclidean norm $`|\cdot|`$. Write

```math
 \theta_r=\frac{H}{A Q^r}\quad (1\le r\le D),\qquad
 t(n)=\lfloor n/H\rfloor,\qquad y_j(n)=\{B^j\theta\,t(n)\}.
```

The label $`F(n)`$ consists of the following integers.

* For every $`j\in J`$, record the $`D`$ entries of $`\lfloor U y_j(n)\rfloor`$.
* For every $`j\in J`$, $`E\in\mathcal E`$ with $`E\ge j`$, record
  $`\lfloor U\{ B^{E-j}|y_j(n)|^2\}\rfloor`$.

The important scale for the last measurement will be the **sum** $`E+j`$. Every integer $`0\le s\le D^2`$ has a representation

```math
 s=E+j,\qquad j\in J,\qquad E\in\mathcal E,\qquad 0\le j\le s/2 .
\tag{2}
```

For $`s\lt D`$ take $`j=0`$. Otherwise take $`j`$ to be the remainder on division by $`D`$ and $`E=s-j`$.

## 2. Counting words at all steps

For every integer $`m\ge 1`$, as the integers $`a,d`$ vary without restriction, there are at most

```math
 \exp\big(C D^2\log(2Bm)\big)
\tag{3}
```

different words $`(F(a+id))_{0\le i\lt m}`$, with an absolute $`C`$.

We recall an elementary counting fact. The signs, including equality, of $`s`$ affine functions in $`r`$ real variables have at most $`(2s+2)^{O(r+1)}`$ joint patterns. For strict signs the bound follows by adding one hyperplane at a time, with the new regions bounded by the number of regions cut out on that hyperplane. This gives the sum of the binomial coefficients up to $`r`$. For signs including zeros choose at most $`r`$ of the vanishing equations defining their common flat, then count strict patterns on the flat after discarding equations identically zero there.

Write $`t(a+id)=a_0+i d_0+f_i`$, where $`a_0=\lfloor a/H\rfloor`$, $`d_0=\lfloor d/H\rfloor`$ and

```math
 f_i=\lfloor\{a/H\}+i\{d/H\}\rfloor .
```

These words have $`O(\log(2m))`$ logarithmic count by testing integer boundaries in the two fractional parts. Fix one such word. For every nonnegative integer $`l`$ put

```math
 x_l=\{B^l\theta a_0\},\qquad v_l=\{B^l\theta d_0\},\qquad
 z_l=\{B^l\theta\},\qquad L_{i,l}=x_l+i v_l+f_i z_l .
```

Thus $`y_j(a+id)=L_{i,j}-b_{i,j}`$ with $`b_{i,j}=\lfloor L_{i,j}\rfloor`$. For each of the $`D|J|`$ choices of a coordinate and $`j`$, the corresponding $`L_{i,j}`$ coordinate is in $`[0,2m+1]`$. Testing the multiples of $`1/U`$ in this interval for all $`i`$ in three real variables fixes the integer parts as well as the first part of the label. The total logarithmic cost is $`O(D^2\log(2Bm))`$. Fix all these data.

For a pair $`(j,E)`$ as in Section 1 we have the congruence of real numbers modulo one

```math
 B^{E-j}|y_j(a+id)|^2
 \equiv B^{E-j}|L_{i,j}|^2 -2 b_{i,j}\cdot L_{i,E}
 \pmod 1.
\tag{4}
```

In fact $`B^{E-j}|b_{i,j}|^2`$ is an integer and $`B^{E-j}L_{i,j}-L_{i,E}`$ is an integer vector. The latter uses the integrality of $`i,f_i`$.

The first term on the right of (4) is a linear combination of

```math
 1,\quad i,\quad f_i,\quad i^2,\quad i f_i,\quad f_i^2.
```

Reduce its six coefficients modulo one separately for each pair. This preserves the value modulo one. In the second term we use just **three vectors per $`E`$**, independent of $`j`$. All told there are at most $`6|J||\mathcal E|+3D|\mathcal E|=O(D^2)`$ real parameters in $`[0,1)`$. We may allow them to vary independently for an upper bound. With the integer data fixed, the resulting expressions are affine in these parameters and bounded in absolute value by $`O(D(m+1)^2)`$. Test multiples of $`1/U`$ in that range for all pairs and positions. This fixes all the remaining labels, including at negative values and exact boundaries. The number of comparisons is polynomial in $`Bm`$ since $`D\le B`$. The sign count proves (3).

Charging three new vectors per **pair** in (4) would lose a factor of $`D`$. Expanding the corrections at their common endpoint avoids that loss.

## 3. No three occurrences

Suppose $`A\le d`$ and $`B d\lt A Q^D/2`$. Then every label occurs at most twice among the $`B`$ terms $`n_i=a+id`$ for $`0\le i\lt B`$.

First, for any real $`1\le u\lt Q^D/2`$,

```math
 \max_{1\le r\le D}\|u/Q^r\|_{\mathbb R/\mathbb Z}
 \ge \frac{1}{2Q}.
\tag{5}
```

Choose the least $`r\ge1`$ with $`u\lt Q^r/2`$. Then $`u/Q^r`$ is below $`1/2`$ and at least $`1/(2Q)`$, also when $`r=1`$.

Assume one label occurs at three positions $`a_1\lt a_2\lt a_3`$ in the index set $`\{0,\ldots,B-1\}`$. Write $`u_i=y_0(n_i)+\delta_i\theta`$ and $`u_{i,j}=y_j(n_i)+B^j\delta_i\theta`$, where $`\delta_i=\{n_i/H\}`$. These lifts satisfy

```math
 u_i\equiv (n_i/(A Q^r))_{r=1}^D\pmod{\mathbb Z^D},
 \qquad u_{i,j}\equiv B^j u_i\pmod{\mathbb Z^D}.
```

For $`j\in J`$ the added error in each coordinate is zero if $`H=1`$ and at most $`B^{-3D^2}`$ otherwise. At the three chosen positions, the corresponding $`u_{i,j}`$ differ pairwise by at most $`2/U`$ in sup norm, for each $`j`$, by equality of the first part of their labels.

The three $`u_i`$ lie on an affine path with slope $`w`$. Indeed, the vector

```math
 (a_2-a_1)(u_{a_3}-u_{a_1})-(a_3-a_1)(u_{a_2}-u_{a_1})
```

is integral by the lift congruence, and its sup norm is at most $`4B/U\lt1`$. Thus it vanishes. By (5) applied to $`(a_2-a_1)d/A`$, and by closeness in the common cell,

```math
 \frac{1}{2BQ}\le |w|\le 2\sqrt D/U.
\tag{6}
```

Choose the least nonnegative integer $`s`$ such that $`B^s |w|^2\ge B^{-6}`$. By (6), $`s`$ exists, is at most $`D^2`$, and is positive. Therefore

```math
 B^{-6}\le B^s|w|^2\lt B^{-5}.
\tag{7}
```

Use the pair $`(j,E)`$ from (2). Since $`2j\le s`$, we have $`B^j |w|\lt B^{-5/2}`$. On our three positions the differences of $`u_{i,j}`$ are congruent to the corresponding differences of $`B^j u_i`$. Both have sup norm below $`1/2`$, the former by the common cell and the latter by $`B B^j|w|\lt B^{-3/2}`$. Thus they are **equal**. The three $`u_{i,j}`$ lie on an affine path of slope $`B^j w`$.

Consequently $`B^{E-j}|u_{i,j}|^2`$ at the three positions agrees with a quadratic in $`i`$ with leading coefficient $`B^{E+j}|w|^2=B^s|w|^2`$. Replacing $`u_{i,j}`$ by $`y_j(n_i)`$ changes the value by at most $`3D B^{D^2} B^{-3D^2}\lt1/U`$. The three fractional parts for $`y_j`$ are in one cell of length $`1/U`$ by the second part of the label. Hence the three **lifted** quadratic values are within $`2/U`$ of the same real number modulo integers.

Take the linear combination with coefficients

```math
 a_3-a_2,\quad -(a_3-a_1),\quad a_2-a_1 .
```

It kills the constant and linear terms. The result is within $`4B/U`$ of an integer. But it equals

```math
 (a_2-a_1)(a_3-a_2)(a_3-a_1) B^s|w|^2 ,
```

which by (7) lies between $`B^{-6}`$ and $`B^{-2}`$. This contradicts $`4B/U\lt B^{-6}`$, proving the assertion.

## 4. Signing the labels

Take $`B=k`$, $`H=A=1`$, and $`D=\lfloor\gamma\sqrt{k/\log k}\rfloor`$ with a sufficiently small fixed $`\gamma>0`$. Assign independent uniform signs to the finitely many labels. If a word has multiplicities $`m_F\le 2`$, then $`\sum_F m_F^2\le 2k`$. The exponential moment of its signed sum at $`t`$ is at most $`\exp(t^2\sum_F m_F^2/2)`$ by $`\cosh x\le e^{x^2/2}`$. Taking $`t=\varepsilon/2`$ and testing both signs bounds the probability of absolute sum at least $`\varepsilon k`$ by $`2\exp(-\varepsilon^2 k/4)`$.

By (3) with $`m=k`$, for sufficiently small $`\gamma`$ the log count of words is below $`\varepsilon^2 k/8`$ for large $`k`$. Section 3 applies to every step in (1) because

```math
 \log\frac{Q^D}{2k}
 =(\gamma^3/4+o(1))\frac{k^{3/2}}{\sqrt{\log k}},
```

so we may take $`c_\varepsilon=\gamma^3/8`$. A union bound gives a single assignment working even for every integer start. This proves (1).

**Verification.** Lean checks the [fixed-length theorem](../../lean/Conjectures/Erdos176Proportional.lean) with a smaller positive constant. No independent review.
