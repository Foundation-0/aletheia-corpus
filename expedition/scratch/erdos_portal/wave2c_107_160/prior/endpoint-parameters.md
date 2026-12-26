# Checking the schedule at logarithmically many digit pairs

This gives the estimates used in the [finite weight criterion](README.md). It depends on the [prime schedule](../guards.md), [group operations](../schedule.md), [field estimates](../fields.md), [rank estimates](../sparse.md) and [graph estimates](../extended.md) in this research package. We supply the changes in their bounds. In particular a sufficiently large **constant** ratio between two lengths now replaces a divergent ratio in several steps.

## 1. Parameters and order of choices

Use the fixed arity bound $`M=2^{32768}`$ and the same epoch lengths and number of live powers as in [the schedule with guards](../guards.md). Put

```math
d=\kappa\log_2 j,\qquad z=j/d,\qquad
h=C_h z,\qquad B_0=z d^{0.80},\qquad T=j^\tau .
```

All these quantities use the stage index as in that construction. They are comparable across $`j/3\le k\le j`$ and their ratios tend to one for $`j-k=O(B_0)`$. The intended $`g_j=A z`$ affects only the final sampling probability.

Use the same ideal shares of main and guard prime powers and rounding as before. Each prime has $`\log p\asymp z`$. Indeed $`d_N^{0.80}/M\lt a\le d_N^{0.80}`$ for the full guard degree at birth in its epoch, and the epochs and lifetimes have fixed ratios. At most a fixed number of doubling intervals need to be considered for the choices of primes. The total number of digit pairs is $`O(d)`$. These constants can be taken independent of the later choices of $`C_h,\tau,\kappa`$, since $`h=o(j)`$ for each fixed $`C_h`$ and $`z_{cj}/z_j\to c`$ for any fixed $`c\gt0`$.

Choose $`C_h`$ sufficiently large in terms of the fixed schedule. In detail, the estimates for rounding, the log sizes of a single new plane and a correction, and omission of the last ordinary plane at each prime have errors bounded by $`C_* z`$ with $`C_*`$ independent of $`C_h`$. This follows from the [rounding and spacing argument](../guards.md), since the derivatives of $h$ and $B_0$ tend to zero, the number of active powers is bounded, and each change has log size $`O(z)`$. For $`t=j-k=O(B_0)`$ even $`h_j-h_k=O(C_h zB_0/j)=o(z)`$. In the estimates below we may enlarge $`C_*`$ by any fixed factors from these counts **before** taking $`C_h`$ so large that $`C_* z\le 10^{-6}h`$. There is no requirement of a small error compared with $z$.

Choose a fixed power $K$ of $M$ larger than the total possible number of changed digit pairs in $`10h`$ steps, including the rounding allowance. This is possible by the total log variation $`O(t+z)`$ and the uniform lower bound on $`\log p/z`$. On a changing power keep the last $K$ to $`2K-1`$ pairs marked as in [the original group operations](../schedule.md), or all if shorter. Release the marks in a full-size hold as in [the guard schedule](../guards.md). This costs $`O(1)`$ marked positions. The constant may depend on $`C_h`$. It is used in the graph description length, **not** in $`C_*`$. The rule for the index of a cyclic shift still omits at most **one** pair per ordinary power.

The number $r$ of groups is $`O(\log d)`$. The original bound is $`300\log_M d+O_M(1)`$ up to an additive constant from the fixed suffix. With $`s_p\asymp d^{10}`$ labels and $`J_p\asymp d^4`$ periods as before,

```math
 S=\prod_{\text{groups}}s_p=2^{O((\log d)^2)},\qquad
 \prod_{\text{primes}}J_p=d^{O(1)} .
```

In particular the former allowance $`\exp(O(d\log d))`$ is unnecessary in these counts. Below $D$ denotes bounds of the form $`2^{O(d)}2^{O((\log d)^2)}`$. This includes all carry guesses, the Bézout bound of two per digit pair in an arbitrary comparison, the finite label products, periods and any fixed powers or products of these costs. It does not count the rows themselves.

Choose $`\tau\lt1/100`$ positive and small enough for [the rotation estimate](boxes.md), then $`\kappa\gt0`$ sufficiently small relative to $`\tau`$ that every occurrence of $D$ in the estimates below is bounded by $`j^{\tau/10}`$ eventually. This is possible for each of the finitely many fixed bounds above. Polynomially many operations in $d$ with spacing $`T^3`$ take $`o(z)`$ steps. All the regroupings and full matrix refreshes still fit with the required spacing, including the quotient ramps with speed a fixed constant. All simultaneous field minor tests have count at most $`j^{O(1)}D`$ per lifetime and degrees $`2^{O(d)}`$, negligible compared with the primes.

## 2. Near graphs

For $`0\le t\le T`$ there is at most one elementary change. The [field and carry calculation](../extended.md) applies with [the new rotation estimate](boxes.md). Its accumulated discrepancy and class rounding error $`O((1+R/T)D)`$ is $`o(R)`$. In an unchanged group the relative error $`O(s_p^{-1/2})`$ in the count at nonzero vectors costs $`o(1)`$ in the whole product. Discarding phases with a zero target also costs $`o(1)`$ in the lower estimate. A single split, merge or matrix entry change costs only a fixed constant since $M$ is fixed. The common counts are therefore $`O(RS_1S_2)`$ without the label factor of any extra plane, and $`\gg R S_1^2`$ for same-stage targets. Reintroducing an extra plane costs at most $`s_p\sqrt P`$. The number with specified rows is at most $D$ on the common part, and the extra plane is fixed by its key.

The ordinary near graphs have expectation $`O(g_j 2^{-t/2})`$ at each gap and $`\gg g_j`$ for the lower graph, by [the index counts](../near.md). There are at most $`O((1+T)D)`$ incident edges per vertex with multiplicities, since a given corrected quotient leaves boundedly many choices for the other quotient per low pair. During a transfer it also forces boundedly many extra points by the quotient congruence when the vertex is on the smaller side. There are only boundedly many orientations and row choices per gap. All these bounds apply before any key refinement.

The [description of the whole window](../extended.md) costs

```math
 O(h+z)+O\big((1+T)D(d\log(2R)+T+1)\big)=O(z)
```

bits before refinement. Indeed the marked ends and any exposed coordinates involve a bounded number of positions, and the ordinary orbit enumeration and the comparisons with unknown thresholds use the second term. The estimate concerns a whole window, since its expensive structural data need only be specified for at most two configurations. No full live target is included.

## 3. Intermediate and far comparisons

Here $`T\lt t\le C_0 B_0`$ with $`C_0=10^6`$, followed by the more distant range. Use the notation of [the shift sparsity proof](../sparse.md), in particular $G$ the common live product, $`b_G=\log G`$, $Q$ the possible detached power and $`U=L_2/\gcd(L_1,L_2)`$, $`V=L_1/\gcd(L_1,L_2)`$. The main facts that require scale comparisons are as follows.

The rank cutoff $`\lceil d^{0.49}\rceil`$ and saving $`z d^{0.53}`$ work unchanged. Their product dominates $j$ by a diverging factor. All losses of order $`z d^{0.49}`$, $`z d^{0.53}`$ or $h$ are $`o(B_0)`$. Likewise the factor $`(C\log p)^{2a}`$ in cyclic Fourier inversion has log size $`O(d\log j)=o(z)`$. Thus the short interval estimate with any one prescribed live shift, the progression estimate and the second range $`t\ge b_G/8`$ of the shift graph proof apply without weakening the needed conclusions. In particular $`\log Q\le b_G/500`$ and $`b_G\ge500 B_0`$.

For $`h/10\le t\le b_G/8`$ we use the actual error sizes in that proof. The schedule gives $`|\log(U/V)-t|\le C_*z`$ and $`\log V\le(2/(2^{20}-1)+o(1))t+C_*z\le t/100`$. In the bound for the sum of edge probabilities or the conditional sum at a vertex,

```math
j^{O(1)}D\sqrt{UV}\left(2^{t/8}/U+G^{-1/4+o(1)}\right),
```

the first term has logarithm at most $`-3t/8+C_*z+o(t)`$ and the second at most $`0.52t-(1/4-o(1))b_G+o(t)`$. Both are less than $`-t/4`$ eventually. The fixed loss $`C_*z`$ need not be $`o(t)`$.

Use a matching and star cutoff $`l'=\lceil C_6 d\rceil`$ for a sufficiently large fixed constant $`C_6`$. This pays for the $`2^{O(j)}`$ tests of the sparsity proof, since $`td\ge C_h j/10`$ in the first range and $`td/j\to\infty`$ in the second. The number of realized index pairs per interval is still $`O(d^2)`$. For given indices only the row and at most one omitted ordinary plane per prime must be guessed. This costs at most $`2^{C_*z}`$ including the $D$ factor in the other equations. Therefore the number of matches in an interval of length $`L_1 2^{t/8}`$ is at most $`2^{C_*z}`$ for $`t\ge h/10`$.

In the distant range $`t\gt C_0 B_0`$, the main-modulus rank argument and injectivity calculation are unchanged. The latter costs at most $`2^{O(d)}j^{O(1)}(2^{-h}+1/W_2)`$ up to the same fixed polynomial factors for truncated main modulus $W_2$. This is summable. The shift success cost $`2^{-\Omega(B_0)}`$ on the resulting list of $`2^{o(B_0)}`$ candidates pays for all targets at cutoff $`\lceil d\rceil`$, since $`d B_0/j\to\infty`$.

For clarity we check the final conversion from interval counts to the [intermediate exact graphs](../extended.md). If $`T\lt t\lt h/10`$, then $`\log U\le t+h/100+C_* z`$. The first stage has $`\log H_1\ge h-C_*z`$, so the number of lifts per compatible pair is $`O(H_1/U)`$. The mean bound is $`j^{O(1)}D\,2^{-t/2}`$. The degree with multiplicities is at most $`2^{C_*z}\sqrt{UV}\le 2^{h/8}`$ after using the corrected index interval. These bounds use $`\log V\le h/100`$ for $`t\le 10h`$, directly from the same slope bound.

For $`h/10\le t\le C_0 B_0`$ subdivision gives an expectation at most

```math
2^{C_*z}(2^{-h}+2^{-t/8}).
```

The degree on the earlier side is bounded by the single interval estimate. On the later side for $`t\le 10h`$ the extra horizontal entries there are marked, giving at most $`2^{C_*z}\sqrt V`$ neighbors with multiplicities. Beyond $`10h`$ the whole earlier interval fits in one of the short intervals. A fixed pair of keys, including the two corrected indices, permits at most $D$ integer pairs. For $`t\le 10h`$ this follows from the marks and the common equations. For larger $t$ the $`O(d^2)`$ realized shift index pairs, given rows and marked omitted entries fix the ordinary systems. The remaining common equations give at most $D$ possibilities, absorbing the polynomial factor. All constants absorbed into $`C_*`$ here concern the bounded number of omitted pairs, correction ranges and $`O(z)`$ rounding bounds, independent of the length of the marked ends.

The union over at most $j$ intermediate gaps therefore has maximum degree at most $`2^{h/4}`$, expectation at most $`2^{-\Omega(T)}`$ and maximum weight at most $D$. The vertex probabilities in all graphs are at most $`2^{-0.49h}`$.

## 4. The remaining probability bounds

In the [argument removing adjacent selected edges](../proof.md) take cutoff $`\lceil C_7 d\rceil`$ with $`C_7`$ sufficiently large to pay for $`2^{O(j)}`$ tests since $`hd=C_h j`$. The cost in weight is $`O(d^2 D)=o(g_j)`$ on the complement of the summable failures. The bound follows from the weighted degree estimate and the original maximum weight $D$, which both survive splitting vertices into finer keys. For the intermediate matching bound, $`Tg_j/D`$ dominates $j$ by a diverging factor since $`T/D\ge j^{0.9\tau}`$. These estimates require no improvement of the old pointwise bound on a class. It is only the nearby sampling exponent that still has to pay for $`O(z)`$ bits. The [finite weight criterion](README.md) is one sufficient condition for it to do so.
