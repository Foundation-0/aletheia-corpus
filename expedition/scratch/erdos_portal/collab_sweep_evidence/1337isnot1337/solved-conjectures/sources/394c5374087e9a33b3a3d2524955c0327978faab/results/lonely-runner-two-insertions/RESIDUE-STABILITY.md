# Lonely Runner with a majority of bounded speeds

**Written partial result.** See the [proof audit and earlier results](RESIDUE-AUDIT.md). The unrestricted target is [ProofAtlas 409](https://www.proofatlas.ai/open-problems/#problem-lonely-runner-conjecture), tracked in [issue 2485](https://github.com/1337isnot1337/solved-conjectures/issues/2485).

Write $`[s]=\{1,\ldots,\lfloor s\rfloor\}`$. One runner is stationary and $`V`$ consists of $`N-1`$ distinct positive integer speeds. Write

```math
 M(V)=\max_{t\in\mathbb R/\mathbb Z}\min_{v\in V}\|vt\|,
 \qquad
 G_N(V)=\mathrm{meas}\{t:\min_{v\in V}\|vt\|>1/N\}.
```

Here the norm is distance to the nearest integer and measure on the circle has mass one. The [stationary-runner formulation](https://arxiv.org/html/2409.20160v1) asks whether $`M(V)\ge 1/N`$ always. The strict measure $`G_N`$ can vanish even when the bound holds.

## Results

Call a finite set $`W`$ of positive integers **closed under subtraction of $`m`$** if $`w\in W`$ and $`w>m`$ imply $`w-m\in W`$. Each residue class can stop at its own height, or be empty.

The theorem describes what happens if times with strict clearance become rare. Even when nearly half the speeds can be arbitrarily high, the model then loses its high exceptional part and approaches a single dilated interval. The proof uses rational denominators just below $`N`$ to determine the possible heights in the residue classes. Denominators just above $`N`$ force those heights to agree up to a small mean error.

**Stability theorem.** Suppose $`N\to\infty`$, with positive integer steps $`D`$ and moduli $`m`$ allowed to vary. Assume

* $`m=o(N)`$ and its smallest prime factor tends to infinity, with the convention that $`1`$ has smallest prime factor infinity.
* $`W`$ is closed under subtraction of $`m`$. For fixed $`C\ge 1`$ and $`\tau>0`$ at least $`(1/2+\tau)N`$ of its elements are in $`[CN]`$.
* Up to $`o(N)`$ edits, $`V`$ is the disjoint union of $`DW`$ and a set $`E`$ with $`\min E/(DN)\to\infty`$, taking the minimum of the empty set to be infinity. An edit adds or deletes one element.

Then

```math
 G_N(V)\to0 \quad\Longrightarrow\quad
 |V\mathbin{\triangle} D[N]|=o(N).
```

There is no upper bound on $`W`$ other than what its cardinality and closure imply. The speeds in $`E`$ need not be divisible by $`D`$.

**Finite consequence.** For every fixed $`C\ge 1`$ and $`0<\tau<1/2`$ there are $`\eta>0`$, $`P,H`$ and $`N_0`$ with the following property. For $`N\ge N_0`$ impose the same majority and closure assumptions, with $`m\le\eta N`$, no prime factor of $`m`$ below $`P`$, at most $`\eta N`$ edits, and every element of $`E`$ at least $`HDN`$. Then $`M(V)\ge 1/N`$.

For example, for any fixed $`C`$ the moving speeds may be arbitrary initial segments in classes modulo a prime $`p`$ with $`P\le p\le\eta N`$, all bounded by $`CN`$, provided the total count is $`N-1`$. The number of segments may grow with $`N`$.

The finite consequence uses [Jiaxuan Ren, study L6, Theorem 1.1](https://github.com/Jiaxuanren030125/lonely-runner-quantitative-bounds/blob/1e0dd558a77ad718ff046ba786ff756b3c0e71a8/papers/local-spectrum.tex). This part uses the preprint as an input. In Ren's notation $`n=N-1`$. If $`M(V)\ge 1/n`$ there is nothing to prove. For $`M(V)<1/n`$ the cited theorem gives the required inequality for large $`N`$ when $`|D[N]\setminus V|\le\epsilon N`$ for an absolute $`\epsilon>0`$. Indeed, a sequence violating the consequence with $`\eta\to0`$ and $`P,H,N_0\to\infty`$ would have $`G_N=0`$ and hence eventually meet Ren's hypothesis. The stability proof below is independent of that input.

The method starts from the rational grids of [Dumitru and Nacu, Theorem 1.2 and Section 6](https://hexagonmath.org/pdf/2612.01658v1). Their stability theorem at height two requires no subtraction hypothesis. Here grids below the population force integer heights, and grids above it yield partitions in a varying cyclic group. A logarithmic average makes it possible to use the lower grids in the presence of nearly half the speeds at uncontrolled heights.

## A logarithmic average for one speed

Use times

```math
 t=\frac{A+u/N}{Q}, \qquad A\in\mathbb Z/Q\mathbb Z,\qquad
 a\le u\le b,\qquad 0\lt a\lt b,
```

with $`A`$ uniform and $`u`$ independently distributed with density $`1/(u\log(b/a))`$. These times are taken modulo one. Write $`v/Q=j/l`$ in lowest terms and put $`\lambda=l/N`$, $`x=ju/N`$. Throughout the proof probabilities that require a unit numerator count the joint event with $`(A,q)=1`$. In particular, upper bounds over all numerators still apply after we discard the nonunits.

The event $`\|vt\|\le 1/N`$ requires

```math
 |x-i|\le\lambda,\qquad i\equiv -jA\pmod l
```

for some integer $`i`$. Count just witnesses $`i\ne0`$. The probability is at most

```math
 \frac{2+O(1/\log(b/a))}{N},
```

uniformly in all parameters. In fact for each $`i`$ the congruence costs $`1/l`$. For any $`0<s<t'`$,

```math
 \int_s^{t'}\#\{i\in\mathbb Z\setminus\{0\}:|x-i|\le\lambda\}\,\frac{dx}{x}
 \le 2\lambda\log(t'/s)+O(\lambda).
```

To see this, the counting function with zero included is periodic of period one, of mean $`2\lambda`$. Over any interval the integral of its difference from the mean is $`O(\lambda)`$ by discarding full periods and using nonnegativity on the remainder. On $`x\ge 1/2`$ integration by parts gives the asserted estimate, even including zero there. For $`0<x<1/2`$ the number of nonzero integers in the interval is at most $`2\lambda`$. Indeed for $`\lambda<x`$ it is zero, and otherwise it is $`\lfloor\lambda+x\rfloor+\lfloor\lambda-x\rfloor`$.

The excluded witness $`i=0`$ requires **both** $`l\mid A`$ and $`vu\le Q`$. In particular if $`Q=Dq`$, $`v=Dw`$ and $`(A,q)=1`$, it requires $`w=kq`$ with $`ku\le1`$.

## A necessary condition without the subtraction hypothesis

We record a consequence for the general problem. Fix $`C,\tau`$ as above and $`0<\delta<1`$. There are $`J`$ and $`\rho>0`$ such that if at least $`(1/2+\tau)N`$ speeds are at most $`CN`$ and $`M(V)\le 1/N`$, then

```math
 q\le(1-\delta)N,\qquad \frac{\varphi(q)}q>1-\rho
 \quad\Longrightarrow\quad V\cap q[J]\ne\varnothing.
```

Choose $`b<\delta/(2C)`$, then $`a>0`$ so small and $`\rho>0`$ so small that

```math
 (1/2-\tau)\bigl(2+O(1/\log(b/a))\bigr)<1-2\rho.
```

Take $`J=\lceil1/a\rceil`$ and use $`Q=q`$. In the absence of the indicated multiple the zero witness is impossible for unit $`A`$. Speeds at most $`CN`$ have $`x+\lambda=(vu+q)/(N\gcd(v,q))<1`$, so cannot have a nonzero witness either. The remaining speeds block probability less than $`1-2\rho`$. At least $`\rho`$ of the total probability gives strict clearance, a contradiction.

## Two counting facts

First, for $`Q=Dq`$ we use only $`(A,q)=1`$. If $`q/N`$ lies in a fixed compact subinterval of $`(0,\infty)`$, the centers $`A/(Dq)`$ for all such pairs are distinct and separated on the circle by $`\gg1/(DN^2)`$. Indeed $`A/q`$ is reduced and is considered modulo $`D`$. For fixed $`a,b`$ each shifted interval has length $`O(1/(DN^2))`$, so the overlap is bounded independently of $`N,D`$. On that interval the conditional density in time for a given $`A`$ is $`O(DN^2)`$. Consequently if $`G_N\to0`$, the sum over such $`q`$ of the probabilities of strict clearance **and** $`(A,q)=1`$ is $`o(N)`$. This follows by integrating the densities, including the factor $`1/(Dq)`$ for the choice of $`A`$.

Second, in any fixed nonempty open interval of positive $`q/N`$, any set of at least $`\beta m`$ classes modulo $`m`$ supplies $`\gg N`$ denominators with $`\varphi(q)/q>1-\rho`$, for fixed $`\beta,\rho>0`$. Choose a fixed large $`L`$ and avoid divisibility by primes up to $`L`$. Their product is eventually coprime to $`m`$, so the Chinese remainder theorem leaves at least a constant times $`\beta N\prod_{p\le L}(1-1/p)`$ choices, with error $`O_L(m)=o(N)`$. The sum over $`q`$ in the interval of $`\sum_{p>L,\ p\mid q}1/p`$ is $`O(N/L)`$ by counting multiples. The claim follows by the Euler product for $`\varphi(q)/q`$ and $`\prod_{p\le L}(1-1/p)\gg L^{-1/2}`$, the latter by bounding the sum of reciprocal odd primes by the sum of reciprocal odd integers.

We also use the following two-variable version. In a fixed open rectangle of positive $`(q/N,h/N)`$, any set of at least $`\beta m^2`$ pairs of residue classes supplies $`\gg N^2`$ pairs with $`(q,h)=1`$. The same argument gives the product $`\prod_{p\le L}(1-p^{-2})`$ bounded away from zero, error $`O_L(mN+m^2)`$, and at most $`O(N^2/L)`$ pairs with a common prime above $`L`$.

## Below the population

Assume $`G_N(V)\to0`$. Replacing $`V`$ by the indicated disjoint union changes the measure by $`o(1)`$ since each edited speed costs at most $`2/N`$. For $`r\in\mathbb Z/m\mathbb Z`$ let $`U_r`$ be the largest member of $`W`$ of class $`r`$ divided by $`N`$, or zero for an empty class. Thus class $`r`$ contains every positive integer of that class up to $`NU_r`$. With averages over the cyclic group,

```math
 \mathbb E_r U_r=|W|/N+O(m/N)\le1+o(1).
```

Choose a small $`0<\delta<1/4`$ and apply the preceding necessary-condition argument on $`1-2\delta<q/N<1-\delta`$, with $`Q=Dq`$. For these grids, no $`v\in E`$ can have $`vu\le Q`$ for large $`N`$. Thus if none of $`q,2q,\ldots,Jq`$ belongs to $`W`$, the probability of strict clearance with a unit numerator exceeds $`\rho`$ whenever $`\varphi(q)/q>1-\rho`$. Here we may take $`b=\delta/(4C)`$, $`a=b/R`$ with $`R`$ fixed sufficiently large in terms of $`\tau`$, and $`J=\lceil 1/a\rceil`$. For $`v=Dw`$ with $`w\le CN`$, the earlier estimate uses $`x+\lambda=(wu+q)/(N\gcd(w,q))<1`$. At most $`(1/2-\tau+o(1))N`$ other speeds remain after the edits. The strict slack in the choice of $`R,\rho`$ absorbs the $`o(1)`$ term. In particular $`J`$ is of order $`1/\delta`$.

For a class $`c`$ to supply such missing denominators it suffices that there be no $`1\le j\le J`$ with $`U_{jc}\ge (1-2\delta)j`$. By the two counting facts this happens for only $`o(m)`$ classes. Set

```math
 k_r=\min(J,\lfloor U_r/(1-2\delta)\rfloor).
```

Thus for all but $`o(m)`$ classes $`c`$ there is a $`1\le j\le J`$ with $`k_{jc}\ge j`$. The mean of these heights is at most $`(1+o(1))/(1-2\delta)`$ and at least $`1-o(1)`$, since each multiplication by $`1\le j\le J`$ permutes the classes for large $`N`$, giving

```math
 \mathbb E_c\sum_{j=1}^J 1_{\{k_{jc}\ge j\}}=\mathbb E_r k_r.
```

Since $`U_r\ge(1-2\delta)k_r`$, it follows that $`\mathbb E|U_r-k_r|=O(\delta)+o(1)`$.

Let $`\delta`$ go to zero sufficiently slowly along the sequence. More explicitly, use $`\delta=1/i`$ for integers $`i\ge5`$ on successive blocks, beginning each block late enough for the exceptional proportion, the mean errors and $`m/N`$ to be below $`1/i`$, and for $`J`$ to be below the least prime factor. We obtain integral $`k_r`$ with

```math
 \mathbb E|U_r-k_r|\to0,\qquad \mathbb E k_r\to1,\qquad |E|=o(N).
```

Here $`|E|=o(N)`$ follows since $`|W|/N\to1`$ while $`|W|+|E|=N-1+o(N)`$. Moreover the heights have uniformly small tails in the sense that

```math
 \lim_{K\to\infty}\limsup_{N\to\infty}
 \mathbb E_r (U_r-K)_+=0. \tag{1}
```

Indeed for each fixed small $`\delta`$ the approximation before diagonalization has fixed cap $`J`$ and mean error $`O(\delta)+o(1)`$. This proves (1) by taking $`K\ge J`$. The same holds for the diagonal $`k_r`$.

Replace the speeds by the model of all $`w`$ in class $`r`$ up to $`Nk_r`$, dropping $`E`$ and dividing out $`D`$. This costs at most $`N\mathbb E|U-k|+O(m)+|E|=o(N)`$ edits before division, and multiplication by $`D`$ preserves uniform measure in time. Hence the new model still has strict measure tending to zero. Write $`A_0=\{r:k_r>0\}`$ and $`\alpha=|A_0|/m`$. By (1) and the mean, $`\alpha`$ stays bounded away from zero.

## Above the population

A class $`c`$ is usable if $`k_{jc}\le j`$ for every $`1\le j\le J`$. By the same permutations, the number of unusable classes is at most

```math
 \sum_{j=1}^J|\{r:k_r>j\}|=\sum_r(k_r-1)_+=m-|A_0|+o(m).
```

Choose a subset $`F`$ of usable classes of size $`|A_0|+o(m)`$, rounding down if necessary. Every $`q>N`$ with residue $`c\in F`$ is free of multiples in the model. Indeed $`jq>jN`$ while $`k_{jc}\le j`$ for $`j\le J`$ and $`k_{jc}\le J`$ otherwise. For such $`c`$ define

```math
 R_c(s)=\#\{i\ge0:k_{s+ic}\ge i+1\}.
```

We claim $`R_c(s)=0`$ for only $`o(m^2)`$ pairs $`(c,s)`$ with $`c\in F`$. Suppose instead that at least $`\beta m^2`$ pairs have this property on a subsequence. Fix a large integer $`K`$ and use the rectangle

```math
 1+\delta\lt q/N<1+2\delta,\qquad 1/3\lt h/N<2/3,
 \qquad \delta=1/(100K).
```

The two-variable count gives at least $`c_0\beta\delta N^2`$ coprime pairs in the exceptional classes, for an absolute $`c_0>0`$. Indeed its main term is bounded below by an absolute constant times the rectangle area times $`\beta N^2`$, and the sieve cutoff can be taken after fixing $`K,\beta`$.

Write $`(c,s)=(q,h)\bmod m`$. For each pair choose $`A`$ with $`Ah\equiv-1\bmod q`$, and use $`Q=q`$, $`1/(8K)\le u\le1/(4K)`$. For a model speed $`w\le KN`$, the displacement in residue units is $`uw/N\le1/4`$. No such speed can block the shifted time.

* Here we take residues of $`Aw`$ modulo $`q`$. Residue zero is absent. Residues of absolute value at least two stay farther than $`q/N`$ from $`q\mathbb Z`$.
* A speed with residue $`+1`$ is at least $`q-h>N/3`$. Its shifted residue exceeds $`1+1/(24K)>q/N`$.
* A speed with residue $`-1`$ would be $`h+iq`$ for some $`i\ge0`$. This is greater than $`iN`$, so its presence demands $`k_{s+ic}\ge i+1`$, contrary to $`R_c(s)=0`$.

By (1) the number of larger speeds is at most $`N\mathbb E(k_r-K)_++O(m)`$. For each $`q`$ they have no zero witness on units. By the logarithmic average with $`b/a=2`$, their total blocking probability there is at most a constant times $`\mathbb E(k_r-K)_++O(m/N)`$. Distinct $`h`$ give distinct $`A`$ at a fixed $`q`$. The exceptional pairs therefore supply a sum of probabilities over $`q`$ of at least $`c_0\beta\delta N/2`$ before the large speeds are tested. Taking $`K`$ sufficiently large and then $`N`$ large, the large speeds consume less than half of this, since there are at most $`2\delta N`$ denominators. This contradicts the first counting fact, proving the claim.

For each $`c`$, summing $`R_c`$ over the group gives $`\sum_r k_r=m+o(m)`$. The number of missing positions just bounded therefore also gives

```math
 \sum_{c\in F}\sum_s |R_c(s)-1|=o(m^2). \tag{2}
```

## From partitions to a single interval

For $`c\in F`$ each class $`r`$ contributes the positions $`r,r-c,\ldots,r-(k_r-1)c`$ to $`R_c`$, with no contribution if $`k_r=0`$. Subtract the shifted counts to get

```math
 R_c(s)-R_c(s+c)
 =1_{A_0}(s)-\sum_{r\in A_0}1_{\{r-k_rc=s\}} .
```

Sum the absolute difference over $`s\notin A_0`$ and $`c\in F`$. Each endpoint outside $`A_0`$ contributes one, counted with multiplicity. The triangle inequality bounds this sum by twice the left side of (2). Thus all but $`o(m^2)`$ pairs $`(r,c)\in A_0\times F`$ have $`r-k_rc\in A_0`$.

Suppose along a subsequence $`\alpha\to\alpha_0<1`$. Since $`\alpha_0>0`$ and the mean of $`k`$ is bounded, we may fix a positive integer $`k`$ for which $`B=\{r:k_r=k\}`$ has density bounded below on a further subsequence. Let $`T=-kF`$, of density $`\gamma=\alpha+o(1)`$ since $`k`$ is invertible. Put $`f(x)=\mathbb E_{r\in B}1_T(x-r)`$. Then $`0\le f\le1`$, $`\mathbb E f=\gamma`$ and $`\mathbb E f1_{A_0^c}=o(1)`$. Hence $`\|f-1_{A_0}\|_1=o(1)`$ and

```math
 \mathbb E|f-\gamma|^2\longrightarrow\alpha_0(1-\alpha_0)>0.
```

Every nontrivial character $`\chi`$ of the cyclic group satisfies $`|\mathbb E_{r\in B}\chi(r)|\le 1-\kappa`$ for some uniform $`\kappa>0`$. Indeed the order of any such character tends uniformly to infinity. Its values on the whole group are equidistributed on the roots of that order. An arc of sufficiently small fixed angular radius about the direction of the mean contains at most half of $`B`$, since the density of $`B`$ is bounded below. Projecting onto that direction gives the bound, with zero mean immediate. Under normalized counting measure $`f`$ is the convolution of $`1_T`$ with $`1_B/(|B|/m)`$, whose nonconstant Fourier coefficients have modulus at most $`1-\kappa`$. By Parseval,

```math
 \mathbb E|f-\gamma|^2\le(1-\kappa)^2\gamma(1-\gamma),
```

a contradiction. For $`m=1`$ the positive density already implies $`A_0`$ is the whole group. It follows that $`\alpha\to1`$. Since $`k_r`$ are nonnegative integers of mean tending to one, $`\mathbb E|k_r-1|\to0`$. The model differs from $`[N]`$ by $`o(N)`$ entries, proving stability.

## Scope and checks

A second Codex worker [checked this written argument](RESIDUE-AUDIT.md). It is unrefereed and unformalized. It uses no computer enumeration. The only external mathematical input to the finite consequence beyond elementary facts is the cited local theorem. The conclusion for arbitrary speed sets remains open. In particular there is no argument here forcing subtraction closure at a suitable modulus, even for a counterexample with every speed of order at most $`N`$ times a fixed constant.
