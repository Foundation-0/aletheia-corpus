# Scope and separation for the low-moment bound

The [variance theorem](VARIANCE.md) is a sufficient condition for
[Green's Problem 12, p. 9](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=9).
All fifteen conditions and all ten labels are retained. The empty set
is trivial. Here $m=|A|$, $N=|G|$, $p=m/N$, and $r$ is the normalized
difference count, so $`r(h)=N|A\cap(A+h)|/m^2`$.

## Sparse sets with a large Fourier coefficient

There are examples with $`Np^3\to16`$ and normalized nonconstant
Fourier coefficient $`1/2`$ where the theorem succeeds but both the
[spectral](SPECTRAL.md) and [rooted operator](MOMENT.md) tests fall
short. In fact the conclusion persists after deleting any $o(m)$
elements. All limits below are along odd primes $q$ tending to infinity.

Use $`G=\mathbb Z/2\mathbb Z\times\mathbb F_q^3`$ and
$`Q(u,v,w)=uv+w^2`$. Choose four different nonsquares and divide
them into sets $`S_0,S_1`$ of sizes three and one respectively. Put

```math
 A=\{(i,a):Q(a)\in S_i\}.
```

Each level has $`q(q-1)`$ points, since fixing $w$ leaves $uv$
equal to a nonzero value. Hence $`m=4q(q-1)`$,
$`N=2q^3`$, and the bias against parity is $`1/2`$.
For the deletion variant $m$ will denote the size after deletions,
and the parity bias becomes $`1/2+o(1)`$.

No line is contained in a chosen level. Indeed write $B$ for the
polar form $`B(a,b)=Q(a+b)-Q(a)-Q(b)`$. A line in a level with
direction $`(a,b,c)\ne0`$ would have $`ab=-c^2`$ and
$`av+bu+2cw=0`$ at its points. If $`a\ne0`$ then
$`uv+w^2=(w-cu/a)^2`$, and if $a=0$ then $c=u=0$.
Each case is impossible on a nonsquare level. Each line therefore
meets the four levels in at most eight points.

### The moments

For a nonzero vector $h$, two prescribed levels $`Q(a)=\lambda`$,
$`Q(a+h)=\mu`$ cut a plane $`B(a,h)=\mu-\lambda-Q(h)`$ and
a quadric. The intersection contains at most $2q$ points, by
partitioning the plane into lines. For all but $`O(q^2)`$ choices
of $h$, simultaneously for the sixteen level pairs, the count is
$`q+O(1)`$. To see this, exclude the values $t=Q(h)$ with

```math
 t=0 \quad\text{or}\quad 4\lambda t=(\mu-\lambda-t)^2 .
```

There are boundedly many such values, each taken at most $`2q^2`$
times by counting $u,w$ first and separating $u=0$.
For a remaining $h$, translate the plane by subtracting
$`(\mu-\lambda-t)h/(2t)`$. The restriction of $Q$ to the perpendicular
plane is a nondegenerate binary form, with a prescribed nonzero value.
It has $`q-1`$ or $`q+1`$ solutions. Indeed after diagonalizing and
scaling it is either a product of two independent linear forms or
the norm from the quadratic extension. In the second case the norm
on nonzero elements is the $`(q+1)`$st power map on a cyclic group
of order $`q^2-1`$.

For shift $`(j,h)`$ the number of level pairs to count is ten
for $j=0$ and six for $j=1$. Thus for generic $h$ the normalized
counts are $`5/4+o(1)`$ and $`3/4+o(1)`$ respectively. On
exceptional nonzero vectors they are bounded. At vector zero,
the two counts are $1/p$ and zero by disjointness. Consequently

```math
 x=\mathbb E r^2-1\longrightarrow 1/16,\qquad
 d=\mathbb E r^3-1\longrightarrow 3/16+1/16=1/4 .
```

The last $`1/16`$ comes from the zero shift. Deleting $o(m)$ points
changes the difference counts in total by $`o(m^2)`$. After
normalizing, the $L^1$ change is $o(1)$, and away from the zero shift
the normalized counts remain uniformly bounded. The zero shift keeps
the same limiting contribution, proving the assertions also for
deletions.

Now $`(\sqrt{3}/2)d^2`$ tends to $`\sqrt{3}/32`$, strictly below
$`1/16`$. Thus even the condition with $z$ omitted works. In contrast
$`p(1+d)^2\to0`$, and the parity coefficient rules out the spectral
criterion. It also rules out its flexible test with $`C=1/p`$,
since the term $`C^3s^4 M`$ there diverges.

### Excluding the optimized rooted test

The [previous operator](MOMENT.md) has
$`(U1_D)(h)=|\{a\in D:a+h\in A\}|`$ for $`D\subseteq A`$.
Use counting norms and put $b=|D|\ge1$. On expanding the third
moment we count translates of ordered triples in $D$ into $A$.
There are $b$ constant triples, each with $m$ choices of shift.
Any two distinct labels have distinct vector parts and hence
$`O(q)`$ choices of shift by the plane estimate.

There are $`O(b^2)`$ nonconstant triples with vector parts on
one line, by choosing two distinct labels and using the eight-point
bound. For every other triple we have only $`O(1)`$ shifts.
In fact, after choosing its three target levels and the shift parity,
subtracting the first equation from the others gives two independent
linear equations on the vector shift, since $B$ is nondegenerate.
The remaining line meets the translated first level in at most
two points. It follows that

```math
 \|U1_D\|_3^3
 \ \ll\ q^2 b + q b^2 + b^3
 \ \ll\ q^{5/2} b^{7/4},
```

using $`1\le b\le4q^2`$. For a nonnegative vector $v$ arrange
its entries in decreasing order, with $`v_{m+1}=0`$. Write it
as the sum of $`v_j-v_{j+1}`$ times the indicators of the first
$j$ entries. The triangle inequality, summation by parts and
Hölder's inequality give

```math
 \|Uv\|_3
 \ \ll\ q^{5/6}\sum_{j=1}^m j^{-5/12}v_j
 \ \ll\ q^{5/6}(1+\log m)^{5/12}\|v\|_{12/7}.
```

Positivity covers signed inputs too. Thus
$`\|U\|_{12/7\to 3}=o(q)`$, whereas the operator test needs
at least $`m^{5/4}/N^{1/2}\asymp q`$. This separation holds
for all sufficiently large $q$.


## Comparison and author checks

The [12 December source screen](https://github.com/1337isnot1337/solved-conjectures/issues/1414#issuecomment-7654977020),
[earlier sources](SOURCES.md) and [prior moment audit](MOMENT-AUDIT.md)
give the bounded searches and scope. The common-neighbor method and
the underlying moments are standard. The new estimate expands the
five centered triples and controls the quartic and quintic remainder
jointly. The [Peng–Wu paper](https://doi.org/10.5281/zenodo.25032663)
also uses a fourth moment, of the input kernel. That moment is
$`p^{-3}`$ on our normalized examples. These examples lie strictly
between their very sparse and dense regimes.

The checker uses the following exact plane counts for odd $q$.
For $t=Q(h)\ne0$ write $`\eta(t)`$ for the quadratic character.
There are $`q(q+\eta(t))`$ vectors of norm $t$, by counting
solutions of $`uv=t-w^2`$. The binary form on the perpendicular
plane is split precisely for $`\eta(t)=1`$. Indeed $Q$ has
determinant $`-1/4`$, so the determinant of the restriction is
$`-1/(4t)`$ up to squares. For a nonzero prescribed value it
therefore represents it $`q-\eta(t)`$ times. For zero the count is
$`q+(q-1)\eta(t)`$. If $`h\ne0`$ is isotropic, for equal levels
there are no solutions by the nonsquare argument. For distinct
levels each line parallel to $h$ in the plane gives exactly one
solution, since the linear term is nonzero. There are $`q^2-1`$
nonzero isotropic vectors.

Run the [integer checker](check_variance.py) in this directory.

```sh
python3 -I -O -B check_variance.py
```

I checked the pointwise inequality on 3,125 inputs and the moment
identities, cubic lower bounds and full estimate for every nonempty
subset of every cyclic group of order at most six. Of these 120
sets, 49 pass the sufficient test. At primes 11 and 13 the checker
compares the entire difference histogram with direct ordered-pair
enumeration. At 1009, 2003 and 4001 it checks the exact moment
criterion without the Fourier term or the $x^2$ term.

The estimates for arbitrarily large primes and the separation from
the optimized operator test use the proof above. The finite checks
do not establish those limits. These are author checks only.
No independent review is claimed. The [variance theorem](VARIANCE.md)
has a [Lean proof](FORMALIZATION.md). The examples on this page do not.
