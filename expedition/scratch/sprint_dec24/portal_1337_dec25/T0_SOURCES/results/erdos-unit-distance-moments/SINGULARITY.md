# Recovering the linear term in a Gaussian integral

[Planar unit distances](MOMENTS.md) · [Sources and scope](SOURCES.md)

For independent standard Gaussian points $X_i$ in the plane, put

```math
 I_n(t)=\mathbb E\prod_{i\lt j}
 \frac{\exp(-1/r_{ij})}{t+(r_{ij}-1)^2},
 \qquad r_{ij}=\|X_i-X_j\|^2 .
```

At $r_{ij}=0$ set the factor to zero. Keep this same interaction for every $n$. The expectation is between zero and $t^{-m}$ for $m=\binom n2$ and $0\lt t\lt1$, with strict positivity. Write $F(n)$ for the maximum number of unit pairs among $n$ distinct points in the plane.

**Theorem 3.** For each $n\ge2$ the following limit exists and is rational.

```math
 g(n)=\lim_{t\downarrow0}\frac{\log I_n(t)}{\log(1/t)} .
```

For any integers $q\ge1$ and $1\le r\le n$ such that some $r$ distinct points give at least $2qr$ unit pairs,

```math
 \frac32\le n+g(n)-F(n)\le r+\frac{3n}{q+1}. \tag{3}
```

In particular, for an absolute $c>0$,

```math
 n+g(n)-F(n)=O\left(n\exp\left(-c\,\frac{\log n}{\log\log n}\right)\right).
```

Thus the exponent loses $n+o(n)$ from the count. This determines the leading term of the loss even though we do not know the leading term of the count as an elementary function of $n$.

[Theorem 4](ANCHORS.md) improves the error to $O(n^2/F(n))$ by choosing an order in two-round stages. It reuses the integration argument below. [Theorem 5](TREES.md) then improves the error to $o(n^2/F(n))$.

## Why two contacts save one power

First we prove (3) with the upper limit in place of the limit. The lower inequality is the annulus estimate in [Theorem 2](MOMENTS.md#a-scale-using-one-fixed-interaction). For the upper one, fix $r,q$ and abbreviate $F=F(n)$ and $E=r+3n/(q+1)$.

Consider any distinct tuple $y$ with $h$ contacts, meaning unit pairs. Write $d=F-h$. Let $s$ be the number of vertices of contact degree less than $q$. Deleting them removes at most $(q-1)s$ contacts. If $s\ge r$, put $\lfloor s/r\rfloor$ disjoint copies of the given $r$-point example far from one another and the retained vertices. Add the extra points anywhere distinct. The copies give at least $2qr\lfloor s/r\rfloor\ge qs$ contacts. Consequently $d\ge s$ in this case, and always $s\le d+r$.

In a random ordering, the position of any vertex among itself and its neighbors is uniform. The expected number of vertices with fewer than three earlier neighbors is at most $s+3n/(q+1)$. Choose an ordering attaining at most that bound. At each of the $k$ remaining vertices choose two earlier neighbors so the two unit vectors from the vertex are linearly independent. Three distinct points on a circle cannot all lie on a diameter. There are $2k$ different chosen edges, and

```math
 k\ge n-d-E,\qquad h-k\le F-n+E. \tag{4}
```

This selection depends on the tuple. We next turn it into one estimate valid even near collisions and degeneracies.

### A simultaneous polynomial bound

Use variable points $y_i\in\mathbb R^2$, $`r_e=\|y_i-y_j\|^2`$ and $u_e=(r_e-1)^2$ for $e=ij$. Form a finite collection as follows.

* Choose an ordering, some $k$ vertices and two distinct earlier parents $a_i,b_i$ for each chosen vertex. Denote these $2k$ edges by $L$.
* Take any subset $S$ of the other edges with $m-|S|-k\le F-n+E$.
* Use the polynomial
```math
 P_{L,S}(y)=\prod_{e\in S} u_e
 \prod_{i\ \mathrm{chosen}}\det(y_i-y_{a_i},y_i-y_{b_i})^2 .
```

Let $P$ be the sum of these polynomials, with repetitions allowed. At any distinct tuple, (4) and the choice of all noncontacts as $S$ give a positive summand. The collection is only used in the proof of (3). It plays no role in defining or evaluating the integral.

For some constants $C,N$ depending on $n,r,q$, we have on distinct tuples

```math
 \exp\left(-\sum_e1/r_e\right)
 \le C(1+\|y\|)^N P(y). \tag{5}
```

To see this on an unbounded domain, write $y_i=x_i/z$ with $x_i\in[-1,1]^2$ and $0\le z\le1$, using $z>0$ for finite tuples. Set $`A=z\prod_e\|x_i-x_j\|^2`$ and $B=z^{4m}P(x/z)$, extending the latter as a polynomial. Indeed $4|S|+4k\le4m$. The two polynomials are nonnegative on this box, including at $z=0$ by continuity. Whenever $B=0$ we have $A=0$. Substitute $x=2w-1$ coordinatewise to use the [separation lemma](MOMENTS.md#a-uniform-separation-lemma) with integer coefficients on a cube, taking sufficiently large degree and norm bounds. It gives $A^p\le C B$ for some positive integer $p$.

Now take $`z=(1+\|y\|)^{-1}`$ and $x_i=zy_i$. Then $A=z^{2m+1}\prod_e r_e$. Each $e^{-1/r_e}$ is at most a constant times $r_e^p$ for $r_e>0$. This proves (5), for instance with $N=(2m+1)p$.

### Integrating the selected pairs

Multiply (5) by the Gaussian density and divide by $\prod_e(t+u_e)$. Each factor $u_e$ from $S$ cancels at a cost of at most one. Bound the $m-|S|-2k$ factors outside $S\cup L$ by $t^{-1}$ each. For each determinant keep one absolute value and absorb the other copy, together with $`(1+\|y\|)^N`$, into the density. A polynomial times $`\exp(-\|y\|^2/2)`$ is bounded by a constant times $`\exp(-\|y\|^2/4)`$.

Integrate in reverse order. At a chosen vertex with fixed parents $a,b$ (now denoting their positions), discard its remaining Gaussian factor. The required estimate is

```math
 \int_{\mathbb R^2}
 \frac{|\det(x-a,x-b)|\,dx}
 {(t+(\|x-a\|^2-1)^2)(t+(\|x-b\|^2-1)^2)}
 \le \frac{\pi^2}{2t}.
```

For coincident parents the numerator vanishes. Otherwise the map $`x\mapsto(\|x-a\|^2,\|x-b\|^2)`$ is injective on each open half-plane bounded by the line through the parents. The difference fixes the coordinate along that line, and the first squared distance fixes the perpendicular coordinate up to sign. The absolute Jacobian is $4|\det(x-a,x-b)|$. Change variables on each half-plane and extend to two whole real axes, using $\int_{\mathbb R}(t+(v-1)^2)^{-1}dv=\pi/\sqrt t$.

At an unchosen vertex only a Gaussian integral remains. These bounds are uniform in all parents, which come earlier. Thus each summand contributes at most a constant times $t^{-(m-|S|-k)}$. Summing gives $I_n(t)\le C' t^{-(F-n+E)}$, as required.

## Why a rational limit exists

We use the Tarski–Seidenberg projection theorem in the form that finite real quantification preserves semialgebraic sets. This argument proves a property of the integral. The finite moment calculation in Theorem 1 does not use quantifier elimination.

Set $b=2n$. For $B\ge2$ keep only tuples in $[-B,B]^b$ with every $r_e\ge1/B$. Let $f_0(y)$ be $\prod_e(t+u_e)^{-1}$ there and zero elsewhere. Write $J(B,t)=\int f_0$. For fixed $B$ the omitted Gaussian density and collision weights are bounded below by a positive constant on this set. Thus $I_n(t)\ge c_B J(B,t)$. In the other direction,

```math
 I_n(t)\le J(B,t)+C_b t^{-m}(e^{-B}+e^{-B^2/4}). \tag{6}
```

Indeed the collision cutoff removes tuples with at least one weight at most $e^{-B}$, and outside the box the Gaussian tail gives the other term.

Starting from $f_0$, successively remove the last coordinate by taking

```math
 f_{j+1}(x)=\sup_{\lambda>0}\lambda
 \left|\{v\in[-B,B]: f_j(x,v)>\lambda\}\right| .
```

Here the bars denote length. The final number $D(B,t)=f_b$ is nondecreasing in $B$. All these functions are semialgebraic in the remaining variables and parameters. To check the length assertion, write the set of $v$ by a fixed Boolean combination of polynomial sign tests. Disregard specialized polynomials that vanish identically. Their remaining roots and the two endpoints cut the interval into a uniformly bounded number of pieces. The lengths sum over the included intervals. Ordered endpoints, membership of each interval and the sum can all be specified with real quantifiers. Points have zero length. The supremum also has a quantified description since the functions are bounded for each $B,t$.

We record why replacing integrals by these weak $L^1$ quantities costs at most logarithmic factors at the scales needed here. Always $D\le J$ by integration of a single level bound at each step. For $2\le B\le1/t$, all $f_j$ are bounded by $M=(2B)^b t^{-m}$. Put $\eta=t^{2b+1}$. Integration of the lengths of the superlevel sets first below $\eta$ and then between $\eta$ and $M$ gives

```math
 \int_{-B}^B f_j(x,v)\,dv
 \le 2B\eta + f_{j+1}(x)\log(M/\eta).
```

After integration in the remaining coordinates and iteration, each of the $b$ additive terms costs at most $(2B)^b\eta$ times a power of $\log(M/\eta)$. In particular, uniformly in this range,

```math
 J(B,t)\le C_{b,m}(1+|\log t|)^b(D(B,t)+t). \tag{7}
```

Let $\gamma$ be the supremum of rational $a$ for which some fixed $B\ge2$ has $D(B,t)>t^{-a}$ for all sufficiently small $t$. We have $0\le\gamma\le m$. A small product of intervals around any separated tuple in a sufficiently large box supplies a positive constant lower bound for $D$ at every small $t$. Hence every rational $a<0$ works. Also $D\le(2B)^b t^{-m}$. The compact lower comparison gives a lower limit at least $\gamma$ for the logarithmic quotient of $I_n$.

Take a fixed finite system of polynomial sign tests in $B,t,z$ for $D(B,t)>z$. At $z=t^{-a}$ each polynomial is a sum of terms $c_{ij}(B)t^{i-aj}$. For fixed $B$ its eventual sign is given by the first nonzero coefficient in order of increasing exponent, combining ties. If all coefficients vanish, the sign is zero. The ordering can change only at finitely many rational $a$. On each intervening interval the eventual truth value is thus constant for each $B$, hence also after asking whether some fixed $B$ works. This proves $\gamma$ rational.

Fix a rational $a>\gamma$. For every fixed $B$ the strict test eventually fails. Combine terms with equal exponents and drop identically zero coefficients. For all sufficiently large constant $B$ each remaining coefficient has the sign of its leading term in $B$. The same eventual test result holds on $B=t^{-\delta}$ for a sufficiently small fixed $\delta\in(0,1)$. Indeed a term of degree $j$ in $B$ shifts its exponent by $-\delta j$, and $\delta$ can be chosen so that distinct groups of exponents stay in order in every polynomial. Within each group the highest degree leads. Zero polynomials remain zero. Hence $D(t^{-\delta},t)\le t^{-a}$ for small $t$.

Now (6) and (7) give an upper limit at most $a$, since both discarded tails decay faster than every power on this choice of box. Letting $a$ decrease to $\gamma$ proves the claim, including agreement with the dyadic definition.

## Size of the error

A simple version needs only the subset sums in [Theorem 2](MOMENTS.md#a-scale-using-one-fixed-interaction). Choose $r$ to be the largest power of two at most $\sqrt n$. Then $r\log_2(r)/2$ contacts allow $q=\lfloor(\log_2 r)/4\rfloor$, giving error $O(n/\log n)$.

For the stated stronger estimate we give the standard lattice argument in detail to specify the uniformity in the size. The lower bound itself goes back to [Erdős](https://doi.org/10.1080/00029890.1946.11991674).

For every sufficiently large integer $l$, there are $l$ distinct odd primes at most $l^{O(1)}$ at which $-1$ is a square. Here is an elementary count. Consider $\prod_{j=1}^M(j^2+1)$, whose logarithm is at least $2\log(M!)=(2+o(1))M\log M$. For each prime power $p^i$ dividing one of the factors there are at most two solution classes to $x^2=-1$ modulo $p^i$. For odd $p$, two roots agree up to sign since the product of their sum and difference vanishes and both factors cannot be divisible by $p$. For $p=2$ there are no roots modulo four. So the contribution of a prime $p$ to the logarithm is at most

```math
 2M\frac{\log p}{p-1}+2\log(M^2+1).
```

For integral $X\ge2$, $\sum_{p\le X}(\log p)/(p-1)\le 4\log X$ by counting at least $X/(2p)$ multiples of each $p$ in $X!$ and using $1/(p-1)\le2/p$. Take $X=\lfloor M^{1/16}\rfloor$. The contribution through $X$ is at most $(1/2+o(1))M\log M$. Each larger prime contributes $O(M\log M/X)$, so at least a constant times $X$ different primes occur above $X$. Taking $M=l^{32}$ suffices for large $l$.

For each such $p$, fix $u^2\equiv-1\bmod p$. Two of the pairs $0\le a,b\le\lfloor\sqrt p\rfloor$ have the same $a+ub$ modulo $p$. Their nonzero difference $(v,w)$ has $v^2+w^2$ a multiple of $p$ strictly below $2p$, hence equal to $p$. Choose one of $v+iw,v-iw$ for each prime and multiply. The $2^l$ products all have the same length $R$ with $\log R=O(l\log l)$. They are distinct. Reduction modulo any chosen $p$, sending $i$ to $u$, kills exactly one of its two choices since $v+uw=0$ modulo $p$ and $2v$ is nonzero there. Factors for the other primes remain nonzero by their norms.

On a square grid of side $\lfloor\sqrt r\rfloor$, take $l=\lfloor c_0\log r/\log\log r\rfloor$ with $c_0>0$ sufficiently small. Choose $c_0$ small enough that $\log R\le (\log r)/4$, hence $R\le\sqrt r/8$ for large $r$. Each product gives an integer displacement from at least a constant times $r$ starting points. At most two directed displacements with their starting points give the same unordered pair. Rescale by $1/R$ and append points to reach $r$. This gives at least $`c_1 r\,2^l`$ unit pairs for an absolute $c_1>0$. Taking $r=\lfloor\sqrt n\rfloor$ and $q=\lfloor c_1 2^l/2\rfloor$ in (3) proves the stated bound.

This is an estimate of the difference between two sequences. Evaluating the integral exponent as a function of $n$ still presents a separate growth problem.
