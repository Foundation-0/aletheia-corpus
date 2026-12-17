# A counterexample to the all-rank formula

Let $`E_s`$ denote the extraspecial group of order $`3^{2s+1}`$ and exponent three. For a group $`G`$, write $`d(G)`$ for the largest length of an indexed list with no nonempty selection that can be ordered to multiply to the identity.

[Volkmann, formula (1)](https://arxiv.org/pdf/2609.37262v1#page=1) proposes $`d(E_2\times C_3^r)=2r+10`$ for every nonnegative integer $`r`$. Theorem 1.1 there verifies it through $`r=3`$. It fails in high rank.

**Theorem.** For integers $`s\ge 2`$, $`r\ge 0`$ with $`s+r\ge 1675`$,

```math
d(E_s\times C_3^r)=4s+2r+3.
```

In particular $`d(E_2\times C_3^{1673})=3357`$. The proposed value is 3356. Andreas Volkmann’s [rank-31 certificates](https://doi.org/10.5281/zenodo.25222814) give the same equality for $`s+r\ge33`$ under the other hypotheses above. The least rank of failure for $`s=2`$ remains open.

This proof uses the [equation file](equations.txt) for the numerical threshold. An alternative [realization theorem](REALIZATION.md) disproves the all-rank formula without this file, using the degree theorem of [Volkmann](https://arxiv.org/pdf/2611.31324v1#page=2).

## 1. Turning labels into group elements

Use the model of [Volkmann, Section 1](https://arxiv.org/pdf/2611.31324v1#page=1). Write $`F=\mathbf F_3`$ and $`P=F^4`$. The alternating form is

```math
\omega(v,w)=v_1w_2-v_2w_1+v_3w_4-v_4w_3.
```

Elements of $`E_2\times C_3^r`$ are triples $`(v,a,h)\in P\times F^r\times F`$. Multiply by adding the three coordinates and adding $`2\omega(v,w)`$ to the height, where $`v,w`$ are the first coordinates of the factors. The identity has all coordinates zero. The coefficient 2 is the inverse of 2 in $`F`$.

Choose distinct nonzero types $`t_1,\ldots,t_m\in P`$ spanning $`P`$, and write

```math
\tau:F^m\longrightarrow P,\qquad e_i\longmapsto t_i,
\qquad U=\ker\tau\oplus F.
```

A label $`(b,h)\in U`$ is **allowed** if the following test passes. Interpret $`b_i`$ as the integer 0, 1 or 2. Use $`b_i`$ copies of each $`t_i`$. For every ordering $`w_1,\ldots,w_l`$ of these terms, require

```math
h+2\sum_{i\lt j}\omega(w_i,w_j)\ne0.
```

This includes the empty order when $`b=0`$. In particular the zero label is forbidden.

Suppose there are $`2k+3`$ columns $`(b_j,h_j,q_j)\in U\oplus F^k`$, where $`k\ge 4`$, such that every nonempty selection with $`\sum q_j=0`$ has an allowed label sum. Here and below each sum over a selection uses each chosen index once.

**Transfer.** These columns give a product-one-free list of length $`2r+11`$ for $`r=m+k-4`$. This is the fixed-sequence construction of [Volkmann, Section 3](https://arxiv.org/pdf/2611.31324v1#page=4) with a spanning set of types.

Indeed, choose a coordinate inclusion $`\iota:F^4\to F^m`$ at four indices whose types are independent. Write $`q_j=(u_j,z_j)\in F^4\oplus F^{k-4}`$ and use $`F^r=F^m\oplus F^{k-4}`$. The list is

```math
\begin{array}{ll}
(t_i,\ (e_i,0),\ 0) & \text{twice for each type }i,
\\(0,\ (-b_j+\iota(u_j),z_j),\ h_j) & \text{once for each column }j.
\end{array}
```

Suppose a selection has identity product. Let $`a_i\in\{0,1,2\}`$ count the chosen copies of the first kind, and denote the sums over the second kind by $`b,u,z,h`$. Vanishing of the first two group coordinates gives

```math
\tau a=0,\qquad a-b+\iota(u)=0,\qquad z=0.
```

Apply $`\tau`$ to the middle equality. Since $`\tau b=0`$ and $`\tau\iota`$ is invertible, we have $`u=0`$. Hence $`a=b`$ as ternary vectors, which fixes the actual multiplicities since only two copies of each type exist. If no column was selected, this makes the whole selection empty. Otherwise the label is allowed, and all terms of the second kind are central. The displayed ordering test excludes height zero in every order. This proves the transfer, since $`2m+2k+3=2r+11`$.

## 2. The 1,646 equations

The first line of [equations.txt](equations.txt) gives $`m=31`$ types. Read each integer as four base-three digits with leading zeros, most significant first. The first, second, fourth and eleventh types are

```math
(0,0,0,2),\quad(0,0,1,1),\quad(0,1,0,0),\quad(1,0,0,0).
```

They are independent and specify $`\iota`$ in that order.

Start with three Boolean variables and give their columns label zero. Each remaining line gives one equation and appends two new Boolean variables $`y,z`$. The 32-digit word is a label $`d\in U`$, with the last digit giving the height. Assign labels $`d,-d`$ to the new columns, respectively. The remaining entries are signed one-based indices of earlier variables. They specify a linear form $`f`$ with coefficient $`+1`$ at a positive index and $`-1`$ at the absolute value of a negative index. Impose

```math
y+z-f=0.
```

For instance the first equation reads $`x_4+x_5=-x_2-x_3`$. After all $`k=1646`$ lines, the coefficient vector of variable $`x_j`$ down these equations is $`q_j`$. Thus the $`3295`$ variables index the required columns and their Boolean solutions are exactly the selections with quotient sum zero.

## 3. Finite verification

At each step the possibilities for $`(y,z)`$ depend only on $`f`$ on the current solution.

| Value | Extensions |
| --- | --- |
| 0 | 00 |
| 1 | 10 and 01 |
| 2 | 11 |

Every old solution extends, distinct solutions stay distinct, and the table exhausts all extensions. Earlier equations use no new variable. This proves by induction that the following enumeration is exact.

1. Start with all eight binary triples, including the zero triple. At each row check $`\tau(d_1,\ldots,d_{31})=0`$, read the form and replace every solution by all its extensions in the table.
2. Omit the zero solution at the end. For each remaining binary vector sum the labels of the columns with bit one. For each distinct sum $`(b,h)`$, form the list specified by $`b`$ and inspect every distinct permutation.
3. For each permutation start with $`v=0`$ and height $`h`$. For each term $`w`$ in order, add $`2\omega(v,w)`$ to the height and then set $`v\gets v+w`$. Reject if any order ends with height zero.

The [checker](check.py) implements these steps with integer bit sets. Run it from the repository root.

```sh
python3 results/extraspecial-davenport/check.py
```

| Quantity | Value |
| --- | ---: |
| Rows splitting exactly two solutions | 1,207 |
| Rows splitting exactly three solutions | 439 |
| Nonempty solutions at the end | 3,738 |
| Distinct labels among those solutions | 451 |
| Solutions with commuting type lists | 2,540 |
| Solutions with a balanced triangle | 1,198 |
| Largest number of type occurrences in any such list | 6 |
| Distinct orders summed over the solutions | 131,234 |
| Orders attaining height zero | 0 |

For example, the final nonempty count is $`7+2\cdot1207+3\cdot439`$. Equal labels have identical order tests, so the program performs that test once per label and counts the orders with solution multiplicity. Every label passed. The transfer gives $`r=31+1646-4=1673`$ and length $`62+3295=3357`$.

## 4. Propagation and the upper bound

Use the two extensions in [Volkmann, Theorem 1 and its proof](https://arxiv.org/pdf/2611.31324v1#page=2). Adding two copies of a generator in a fresh radical direction preserves avoidance, since its coordinate forces both to be omitted in an identity product. Also, a radical direction can become the first axis of a new symplectic plane. This leaves the form unchanged on the old space. Add two copies of the second axis, again forced out. These two operations take $`(s,r)`$ to $`(s,r+1)`$ and, when $`r\ge1`$, to $`(s+1,r-1)`$. Each adds two terms.

For the desired pair first increase the radical rank from 1673 to $`s+r-2`$, then convert $`s-2`$ axes. The resulting length is $`4s+2r+3`$. The matching upper bound is precisely [Volkmann, Theorem 1](https://arxiv.org/pdf/2611.31324v1#page=1). In particular the conclusion includes $`d(E_s)=4s+3`$ for $`s\ge1675`$.
