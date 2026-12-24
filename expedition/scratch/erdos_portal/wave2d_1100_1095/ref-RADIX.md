# An upper bound for binary digits in a larger radix

For each of the $`m\ge1`$ positions, indexed by $`0\le i<m`$, choose $`r_i\ge2`$ binary coordinates, set $`q_i=2^{r_i}`$, and choose a radix $`b_i`$ with $`q_i/2<b_i<q_i`$. Put $`P_0=1`$ and $`P_{i+1}=b_iP_i`$. The primary weights at position $`i`$ are $`2^jP_i`$ for $`0\le j<r_i`$. Order subsets by primary sum and break each tie using an additive secondary vector with distinct values in every tied group. The [paired ternary case](TERNARY.md) has $`r_i=2`$ and $`b_i=3`$ at every position.

**Theorem.** The number of disjoint adjacencies is at most $`6\varphi^n`$, uniformly over all choices of digit sizes and radices, where $`n=\sum_i r_i`$ and $`\varphi=(1+\sqrt5)/2`$. For fixed $`(r,b)`$ repeated at every position, the upper exponential base per weight is strictly below $`\varphi`$.

## Counting the possible unions

For the local calculation, omit the position subscript. A subset chooses a binary mask digit $`d\in[0,q-1]`$ at each position. Its ordinary radix-$`b`$ target digit $`t`$ and carries $`c,c'`$ satisfy $`d+c=t+bc'`$. Each carry is zero or one since $`q-1<2b-1`$. For a pair of disjoint subsets the two mask digits have disjoint bits, and their sum is the union digit. This sum is at most $`q-1`$. Both outgoing carries cannot be one, since the two mask digits would then sum to at least $`2b-2\ge q`$. The two possible states are therefore two zero carries and unequal carries.

For a fixed target, suppose two disjoint subsets have union $`U`$. Then the primary sum of $`U`$ is twice the target. Consider just the subsets of $`U`$ having that target. Complementation inside $`U`$ reverses their secondary order, because complementary secondary scores add to the secondary sum of $`U`$. Only the middle edge in that restricted order can join complements. An edge between those subsets in the full tied group remains adjacent in the restricted order. Consequently each union can account for at most one disjoint adjacency.

Let $`C_r(d)`$ count pairs of disjoint binary masks $`(a,a+d)`$ with both masks in $`[0,q-1]`$. For $`d\ge q`$ this count is zero. Define

```math
s_b=C_r(b),\qquad u_b=C_r(b-1)+C_r(b+1).
```

Let $`h_b`$ count the digits $`0\le t<b`$ for which at least one of the pairs $`(t,t+b-1)`$ and $`(t+b,t-1)`$ consists of valid mask digits with disjoint bits. In particular $`h_b\le u_b`$. For two representations of the same target, the matrix counting digit choices for the transitions between carry states is

```math
M=\begin{pmatrix}1&s_b\\ r&h_b\end{pmatrix},
```

with the state of two zero carries first. From zero carries the only way to stay at zero is $`t=0`$, and to split they use $`(t,t+b)`$. From unequal carries they reset to zero when $`(t,t-1)`$ is disjoint, which occurs exactly when $`t`$ is one of the $`r`$ powers of two below $`b`$. The two pairs defining $`h_b`$ account for the ways to keep the carries unequal. A digit counts only once in this last transition. For a fixed target digit and carry transition the union digit is determined by the sum of the two carry equations, even if both orientations of unequal carries are possible.

Write $`M_i`$ for the local matrix at position $`i`$, and $`e_0=(1,0)^{\mathsf T}`$. The total primary weight is less than $`2(P_m-1)`$, since $`(q_i-1)P_i<2(b_i-1)P_i`$ at each position and $`\sum_i(b_i-1)P_i=P_m-1`$. A tied group admitting a disjoint pair therefore has target below $`P_m`$, so the carry path starts and ends at zero. Its digits and carry states determine the union. Summing the path counts bounds the disjoint adjacencies within tied groups by $`e_0^{\mathsf T}M_0\cdots M_{m-1}e_0`$.

## Consecutive primary sums

The primary sums fill an interval of integers. Ordinary mixed-radix digits cover $`0`$ through $`P_m-1`$, and complements cover the rest because the intervals overlap. An edge between groups therefore joins targets $`t`$ and $`t+1`$. If the two subsets are disjoint, both targets are below $`P_m`$ by the bound on the total primary weight.

Reading from the least significant position, adding one changes an initial run of maximal digits to zeros, then increases the next digit by one. In the initial run the two representation carries stay zero. At a position of radix $`b`$, the only possible disjoint pair of digits there is $`(b-1,0)`$. The alternative $`(b-1,b)`$ shares a bit since no admissible radix is a power of two. At the first increased position $`j`$, an ordinary pair $`(d,d+1)`$ is disjoint for at most $`r_j`$ choices of $`d`$. If one outgoing carry is one, the mask digits differ by $`b_j-1`$ or $`b_j+1`$, giving at most $`u_{b_j}`$ choices. The remaining digits coincide and follow their local matrices. Each possible pair of consecutive targets allows at most one edge between their groups. The total number of edges between groups is therefore bounded by

```math
\sum_{j=0}^{m-1} (r_j,u_{b_j}) M_{j+1}\cdots M_{m-1}e_0.
```

## A bound uniform in the digit sizes

Every local matrix satisfies $`Mv<xv`$ entrywise for $`v=(1,3/2)^{\mathsf T}`$ and $`x=\varphi^r`$. The two scalar inequalities are

```math
1+\tfrac32 s_b < x,\qquad h_b+\tfrac23 r < x.
```

Each shift in $`s_b`$ or $`u_b`$ is at least $`q/2`$. Its disjoint-pair count is at most $`F_r`$. The smaller mask has top bit zero, the larger has top bit one, and deleting those bits leaves a shift on $`r-1`$ bits. The [binary shift bound](GROWTH.md#a-bound-from-dyadic-intervals) gives $`F_r`$. Thus $`s_b\le F_r`$ and $`h_b\le u_b\le2F_r`$.

For $`r\ge10`$, Binet's formula gives $`x>(11/5)F_r-1`$. Since $`F_r\ge4r`$ and $`F_r\ge55`$ in this range, we have $`x-h_b>F_r/5-1>F_r/6\ge2r/3`$ and $`x-1>2F_r\ge(3/2)s_b`$. The bound $`F_r\ge4r`$ follows by induction from $`F_{10}=55`$ and the increments $`F_{r-1}\ge34`$.

For $`2\le r\le9`$, the following check uses the stricter comparison point $`y=(161/100)^r<x`$ and covers all 502 admissible pairs $`(r,b)`$ in this range.

```python
from fractions import Fraction

for r in range(2, 10):
    q = 1 << r
    y = Fraction(161, 100) ** r

    for b in range(q // 2 + 1, q):
        s = sum(t & (t + b) == 0 for t in range(q - b))
        h = sum(
            (t + b - 1 < q and t & (t + b - 1) == 0)
            or (t > 0 and t + b < q and (t + b) & (t - 1) == 0)
            for t in range(b)
        )
        assert 1 + Fraction(3, 2) * s < y
        assert h + Fraction(2, 3) * r < y
```

For each position let $`x_i=\varphi^{r_i}`$. We have $`e_0\le v`$, so the bound within tied groups is at most $`\prod_i x_i`$. Also $`(r,u_b)v \le r+3F_r \le 5F_r < 3x`$ because $`r\le2F_r`$ and $`\varphi^r\ge2F_r`$ for all $`r\ge2`$. The latter follows by induction from $`r=2,3`$ as both sequences satisfy the Fibonacci recurrence. Dividing the bound between groups by $`\prod_i x_i`$ now gives at most $`3\sum_{j=0}^{m-1}\varphi^{-2j}<3\varphi`$. The total is at most $`(1+3\varphi)\varphi^n<6\varphi^n`$.

When $`(r,b)`$ is fixed, the strict inequality $`Mv<xv`$ gives a single $`y<x`$ such that $`Mv\le yv`$. We can choose $`y>1`$. The same two matrix sums are then $`O_{r,b}(y^m)`$, establishing the strict bound on the exponential base per weight.

For smaller radices, [exact carry counts](CARRY-GROUPS.md) exhibit many groups with disjoint representations and quantify the loss under two explicit endpoint orders.
