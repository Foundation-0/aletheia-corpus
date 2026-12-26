# Residues and geometric floors below the plastic constant

This is a partial result for [Erdős–Graham 349](https://www.erdosproblems.com/349), tracked in [#1134](https://github.com/1337isnot1337/solved-conjectures/issues/1134). The [original question, printed p. 57](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=53), asks which pairs give a complete sequence. Write

```math
a_n=\lfloor t\alpha^n\rfloor,\qquad n\ge1,\qquad t>0,\qquad
1\lt\alpha\lt\rho,\qquad \rho^3=\rho+1,\quad \rho>1.
```

Here $`\rho=1.324717957\ldots`$ is the plastic constant. Let $`A`$ be the sequence, possibly with any finite deletion. Write $`S(A)`$ for the finite subset sums including zero. Complete means that $`S(A)`$ contains every sufficiently large integer. Strongly complete means complete after every finite deletion. One may use distinct indices or distinct numerical values throughout, using the same convention for the residue test. Only a finite prefix can contain zeros or repeats.

## Results

**1. Every algebraic base in this interval.** Write the primitive minimal polynomial as $`P(X)=\sum_{j=0}^d c_j X^j`$, with positive leading coefficient. Set

```math
D=\max\left(\sum_{c_j>0}c_j,\ \sum_{c_j\lt 0}(-c_j)\right)-1,
\qquad M=\mathop{\mathrm{lcm}}(1,\ldots,D).
```

For every real $`t>0`$, the set $`S(A)`$ is ultimately periodic modulo $`M`$. More precisely, it contains every sufficiently large integer in every residue class it meets. Thus completeness is equivalent to a finite prefix representing every residue modulo $`M`$. For a reduced rational base $`p/q`$ we can take $`D=p-1`$.

**2. All real bases in this interval.** Outside a countable set of pairs $`(\alpha,t)`$, the same result holds with $`M=6`$. For $`\alpha\le6/5`$ one can take $`M=2`$ outside a countable set of pairs.

**3. Fixing either parameter.** For each fixed base in this interval, with at most countably many exceptional multipliers, completeness is equivalent to the presence of an odd term. Strong completeness is equivalent to infinitely many odd terms. The same assertions hold for each fixed multiplier with at most countably many exceptional bases. For each fixed base the set of multipliers giving failure of strong completeness has Hausdorff dimension at most $`\log(31)/\log(32)`$.

**4. Strong completeness without exceptions.** For any strictly increasing sequence of positive integers with $`\limsup a_{n+1}/a_n\lt\rho`$, strong completeness is equivalent to

```math
\sum_n\|a_n\theta\|=\infty
\quad\text{for every nonzero }\theta\in\mathbb R/\mathbb Z,
```

where $`\|x\|`$ is distance to the nearest integer.

In 1–3 the exceptions, where allowed, can be chosen independently of the deletion. The prefix test certifies positive instances without a claimed deadline by which to find a witness. In particular, a countable exceptional set in 2 or 3 refers to **failure of the stated test**, not to the number of incomplete sequences.

## A partition for one sequence

For an increasing sequence of positive integers $`B`$, use

```math
H_q(B)=\left\{\theta\in\mathbb R/\mathbb Z:
\sum_{b\in B}\|b\theta\|^q\lt\infty\right\},\qquad
H(B)=H_1(B),\qquad
\Delta(B)=\sup_{b\in B}\left(b-\sum_{\substack{b'\in B\\b'\lt b}}b'\right).
```

The spectra do not change under finite deletions. If $`0\ne\theta\in H(A)`$, choose $`\epsilon>0`$ with $`\|m\theta\|>\epsilon`$ for infinitely many positive integers $`m`$. Such a choice exists since convergence to zero would force the difference of consecutive multiples to be zero on the circle. Remove a prefix to make the remaining sum of norms less than $`\epsilon`$. None of these integers can then be represented.

For the converse suppose $`H(A)=\{0\}`$. We use the following thinning from [Steve Fan, arXiv:2607.14071v7, proof of Theorem 1.2, pp. 23–24](https://arxiv.org/pdf/2607.14071v7#page=23). For any integer $`s\ge1`$ we can extract $`C\subseteq A`$ with successive index gaps between $`s`$ and $`9s`$ and $`H(C)=\{0\}`$. Here is why Fan's argument applies under just our bounded-ratio assumption.

- Split the sequence into consecutive blocks of length $`3s`$. Take the $`s`$-th element of each as a set $`D_0`$. Bounded ratios give countable $`H(D_0)`$ by Fan's Lemma 3.1. Choose one block from each consecutive pair of blocks so that on their union $`Y`$ the norm sums still diverge for all nonzero angles of $`H(D_0)`$. This is Fan's Lemma 3.2 applied to block sums.
- The set $`T=D_0\setminus Y`$ has index gaps at most $`9s`$, hence countable $`H(T)`$. Also $`T\cup Y=D_0\cup Y`$, so $`H(T)\cap H(Y)=\{0\}`$. Group the chosen blocks into maximal runs, each of length one or two blocks. By the same selection lemma choose one element per run while retaining divergence for every nonzero element of $`H(T)`$. The retained fraction in each run is at least $`1/(6s)`$.
- Adjoin the selected elements to $`T`$. Each is separated from elements of $`T`$ by at least $`s`$ indices, and an unchosen block separates different runs. This gives the asserted $`C`$. Its bounded ratios also give countable $`H_2(C)`$ by Lemma 3.1.

Now take $`1\lt r\lt\rho`$ above the limiting upper ratio. Choose $`L`$ such that

```math
\sum_{k=1}^L r^{-(2k+1)}>1.
```

This is possible since the infinite sum is $`1/(r(r^2-1))>1`$. Use $`s=2L+2`$ in the extraction and **alternate the remaining terms** between $`B_1`$ and $`B_2`$. For either color and every sufficiently late term $`a_n`$ of this color, its $`k`$-th predecessor of the same color is at most $`2k+1`$ indices earlier for $`1\le k\le L`$. Indeed the preceding $`2k+1`$ indices contain at most one removed term and thus at least $`2k`$ remaining terms. The predecessors therefore sum to more than $`a_n`$. This proves $`\Delta(B_i)\lt\infty`$ for both colors. [Fan's Theorem 2.2](https://arxiv.org/pdf/2607.14071v7#page=8) gives strong completeness. This proves 4.

### Limit of this partition argument

For geometric floors with $`\alpha\ge\rho`$ there cannot even be a partition into three infinite subsequences with both $`\Delta(B_i)`$ finite. For a late index $`n`$ in $`C`$, consider the first later term of each color. Each needs its own preceding color sum at indices below $`n`$, up to an additive constant. Thus

```math
t\alpha^n(\alpha+\alpha^2)-O(1)
\le a_{n+1}+a_{n+2}
\le \frac{t\alpha^n}{\alpha-1}
-\sum_{\substack{j\lt n\\a_j\in C}}a_j+O(1).
```

But $`(\alpha+\alpha^2)(\alpha-1)=\alpha^3-\alpha\ge1`$, and the removed sum tends to infinity. This is a limitation of this three-set criterion only.

## From finite spectrum to ordinary completeness

$`H(A)`$ is a subgroup of the circle. If it has finite order $`h`$, it consists of the multiples of $`1/h`$. Then $`h`$ divides every sufficiently late term since $`\|a_n/h\|\to0`$. Divide that tail by $`h`$. Its spectrum is trivial, since a real representative $`\theta`$ of a spectral angle of the quotient would give $`\theta/h`$ in the old spectrum and hence $`\theta\in\mathbb Z`$. Part 4 applies to this increasing quotient. Thus every late tail represents all sufficiently large multiples of $`h`$.

Choose one finite witness for each attained residue modulo $`h`$, then add sums from a common tail disjoint from all witnesses. This proves the conclusion on ultimate periodicity for $`h`$, and hence for any multiple $`M`$ of $`h`$. If every residue modulo $`M`$ occurs, finitely many witnesses lie together in a prefix. Conversely completeness forces all residues to occur. Strong completeness is equivalent to $`h=1`$. These arguments are unchanged by any initial repetitions.

## Algebraic bases

In the notation of 1 both coefficient signs occur and $`D\ge1`$ since a positive root greater than one cannot solve a difference of two monomials with unit coefficients. For the original floors, put $`u_n=t\alpha^n-a_n\in[0,1)`$. The integers

```math
R_n=\sum_{j=0}^d c_j a_{n+j}=-\sum_{j=0}^d c_j u_{n+j}
```

satisfy $`|R_n|\le D`$ by the strict upper bounds from the two coefficient sums.

Suppose $`R_n=0`$ eventually. The rational companion map advancing the length-$`d`$ state vector then preserves the lattice generated by all sufficiently late integral state vectors. Their rational span is full because it is nonzero and invariant, and the characteristic polynomial $`P/c_d`$ is irreducible. In a basis of this full lattice the advancing map has integer entries, so $`\alpha`$ is an algebraic integer.

The recurrence has distinct nonzero roots and gives $`a_n=\sum_\gamma t_\gamma\gamma^n`$ on the tail, indexed by the conjugates of $`\alpha`$. Inverting the Vandermonde system puts the coefficients in the splitting field. Galois automorphisms permute them transitively because the state is rational, so none vanishes. Apply the fixed inverse Vandermonde matrix to $`d`$ consecutive values of the bounded sequence $`u_n`$. Each individual exponential contribution is bounded. Consequently $`t_\alpha=t`$ and all other conjugates have modulus at most one.

No conjugate equals one. Geometric sums now show that $`u_n`$ has Cesàro mean zero. Since $`0\le u_n^2\le u_n`$, its mean square also tends to zero. On the other hand, averaging $`|u_n|^2`$ would give the sum of $`|t_\gamma|^2`$ over the conjugates on the unit circle, since distinct unit powers are orthogonal in Cesàro mean and all smaller powers decay. Thus every other conjugate is strictly inside the unit circle. This would make $`\alpha`$ a Pisot number, impossible by [Siegel's theorem on the least Pisot number](https://projecteuclid.org/journals/taiwanese-journal-of-mathematics/advance-publication/Monogenic-Pisot-and-Anti-Pisot-Polynomials/10.11650/tjm/211003.pdf#page=1).

Some fixed nonzero integer $`b`$ with $`|b|\le D`$ therefore occurs infinitely often as $`R_n`$. For every $`\theta\in H(A)`$, along those occurrences

```math
\|b\theta\|\le\sum_{j=0}^d |c_j|\|a_{n+j}\theta\|\longrightarrow 0.
```

Thus $`H(A)`$ is a subgroup of the $`|b|`$-torsion, and its order divides $`M`$. The preceding argument proves 1.

## Counting the exceptional pairs

We prove a stronger counting fact. There are at most countably many triples $`(\alpha,t,\theta)`$ in the indicated ranges with

```math
\|a_n\theta\|\longrightarrow0,\qquad
j\theta\ne0\pmod1\ \ (1\le j\le3).
```

Use real representatives $`0\le\theta\lt1`$. Choose a positive integer $`p`$ such that $`\min_{1\le j\le3}\|j\theta\|\ge1/p`$. Choose $`N\ge5`$ such that for all $`n\ge N`$ we have $`a_n>0`$, $`a_{n+1}\le2a_n`$ and

```math
|a_n\theta-\ell_n|\lt 1/(8p)
```

for integers $`\ell_n`$. We claim that the integer list

```math
(p,N,a_{N-4},\ldots,a_N,\ell_N)
```

determines the triple uniquely.

Consider two triples with the same list, using primes for the second sequence and $`x\ge y`$ for their two bases after interchanging them if necessary. Suppose the floors agree from $`N-4`$ through $`m\ge N`$ and $`\ell_m=\ell'_m`$. Put $`U_i=t x^i-t' y^i`$. For $`k=4`$, the quantities $`|U_{m-k}|,|U_m|`$ are both less than one. With $`V=\sum_{i=0}^{k-1} x^{k-1-i} y^i`$ we have the identity

```math
U_{m+1}=\left(x+\frac{y^k}{V}\right)U_m
-\frac{x^ky^k}{V}U_{m-k}.
```

It follows directly by substituting the two geometric sequences, including when $`x=y`$. Since $`V\ge k y^{k-1}`$,

```math
|U_{m+1}|\lt\frac{(k+1)\rho+\rho^{k+1}}{k}\lt3
```

using $`\rho\lt4/3`$. Thus $`|a_{m+1}-a'_{m+1}|\le3`$. The shared integer $`\ell_m`$ gives $`|\theta-\theta'|\lt2/(8p a_m)`$. Consequently

```math
\left|(a_{m+1}-a'_{m+1})\theta-(\ell_{m+1}-\ell'_{m+1})\right|
\lt \frac{2}{8p}+a'_{m+1}\frac{2}{8p a_m}
\le \frac{6}{8p}\lt\frac1p.
```

By separation, the floors agree. Then the integers $`\ell_{m+1},\ell'_{m+1}`$ agree too. This proves the induction. The ratios of the floors converge to the base, the floors divided by powers of that base converge to the multiplier, and $`\ell_n/a_n`$ converges to the chosen angle. This proves the counting fact.

Outside the projected countable set, every element of the subgroup $`H(A)`$ has order at most three. In particular it is a subgroup of the six-torsion. This proves the first assertion in 2. For bases at most $`6/5`$, take $`k=7`$, $`N\ge8`$ and record floors starting at $`N-7`$. Now $`(8(6/5)+(6/5)^8)/7\lt2`$, so separation only for $`1\le j\le2`$ suffices. The spectrum is then a subgroup of the two-torsion outside a countable set. Both inductions concern the original floors, whose spectrum persists after finite deletions.

### One parameter fixed

With fixed base, equality of the floors at $`m`$ gives $`|U_{m+1}|=\alpha|U_m|\lt2`$. With fixed multiplier and unequal bases,

```math
\frac{|U_{m+1}|}{|U_m|}
=\frac{x^{m+1}-y^{m+1}}{x^m-y^m}
\le (1+1/m)x\lt2
```

by the Cauchy mean value theorem for $`m\ge5`$. Equal bases and multipliers give identical floors. Thus on each fixed-parameter slice the same proof with separation through two bounds the spectrum by the two-torsion off a countable set. The residue criterion gives completeness exactly when some term is odd. Applying this to every tail gives the strong version.

For the dimension assertion, fix the base. Outside the countable set just found, the only failure of strong completeness is eventual evenness. For fixed $`N`$ let $`E_N`$ consist of the multipliers giving even floors for all $`n\ge N`$. In any interval of sufficiently small length $`l`$ take the first $`n\ge N`$ with $`\alpha^{-n}\le l/4`$. Then $`l/(4\alpha)\lt\alpha^{-n}\le l/4`$. The interval contains a full open cell of length $`\alpha^{-n}`$ on which the floor at $`n`$ is odd. This cell contains the closure of at least one of the 32 equal subintervals, since its length exceeds $`2l/32`$. At each subdivision at most 31 children meet $`E_N`$. Iteration on a countable cover by short intervals proves the stated bound for each $`E_N`$, hence also for their union together with the countable exceptional set. This proves 3.

## Scope, sources and checks

The old universal prediction for bases below the golden ratio already has all-even counterexamples. See [Dubickas](https://doi.org/10.1017/S0017089506003090) and [Geneson, Theorem 9](https://arxiv.org/abs/2609.25107). [Van Doorn](https://arxiv.org/abs/2602.23394) treats the upper range. The present argument leaves open the full classification between the plastic constant and the golden ratio, and does not classify ordinary completeness for every exceptional transcendental pair below the plastic constant.

[Earlier work here](https://github.com/1337isnot1337/solved-conjectures/blob/439275a2f4e5e79f402a78c780c3455b35bde66f/research/erdos-349-geometric-completeness/modular-classification.md) treats all multipliers on a dense family of bases with a special relation for the square of the base. The [trinomial argument](https://github.com/1337isnot1337/solved-conjectures/blob/439275a2f4e5e79f402a78c780c3455b35bde66f/research/erdos-349-geometric-completeness/trinomial-carries.md) includes the plastic constant itself. The [two-ray spectral argument](https://github.com/1337isnot1337/solved-conjectures/blob/439275a2f4e5e79f402a78c780c3455b35bde66f/research/erdos-354-variable-base/SPECTRAL-CRITERION.md) applied to the even and odd exponents reaches the square root of the golden ratio. The [phase-swapping result](https://github.com/1337isnot1337/solved-conjectures/blob/439275a2f4e5e79f402a78c780c3455b35bde66f/research/erdos-354-variable-base/PHASE-SWAPPING.md) concerns almost every second coefficient in a region. Its two coefficients need not be coupled as they are here. We use Fan's extraction and three-set theorem, and supply the one-sequence partition, polynomial argument and counting argument above.

The [bounded prior-work screen](https://github.com/1337isnot1337/solved-conjectures/issues/1134#issuecomment-7648279110) is not a priority guarantee. The [exact arithmetic checks](check-single-ray.py) exercise the estimates, interpolation identity and residue witnesses. The proof is written, with no independent review. The results above are [proved in Lean](FORMALIZATION.md), except the modulus 2 statement, the dimension bound and the limit of the partition argument.
