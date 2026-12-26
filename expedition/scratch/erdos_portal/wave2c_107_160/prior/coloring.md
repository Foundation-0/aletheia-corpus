# At most one repeated pair in a bounded arithmetic progression

## Theorem

Fix an integer $`H\ge3`$. For all sufficiently large $`N`$, the integers in $`[1,N]`$ admit a coloring with at most

```math
\exp\left(C_H\frac{\log N}{\log\log N}\right)
```

colors with the following property. Take any integers $`u,d`$ with $`d\ne0`$. Among the terms $`u+jd`$ with $`0\le j\le H`$ lying in the interval, at most one unordered pair of distinct terms has the same color.

In particular, every progression of a fixed length $`k\ge4`$ receives at least $`k-1`$ distinct colors. Also, in a fixed increasing integer pattern of even length at least four, equality of colors at every pair of symmetric positions is impossible. Take $`H`$ at least the span of the pattern and translate its first index to zero. This proves Conjectures 1.6, 1.14 and 1.21 of [Deng, Tidor and Zhao](https://doi.org/10.1017/S0305004125000106). For [Erdős 160](https://www.erdosproblems.com/160) this gives the subpolynomial upper bound. The order of the minimum number of colors is a separate question.

The proof has two parts. A squared norm detects that the outer pair of a symmetric progression is farther from the center. In many blocks this produces two **ordered** vectors of norms. We show how each vector, given only its own entries, can specify a small set of blocks such that some differing block is specified on at least one of the two sides.

## 1. Choosing positions from one set at a time

We use $`k`$ as an integer scale parameter throughout the construction, independently of the progression length. For $`k\ge2`$ put

```math
m=k^{30},\qquad D=k^{25},\qquad \ell=5k^{20},\qquad t=k^{15}.
```

**Selection lemma.** To each $`A\subseteq[m]`$ one can assign a set $`T(A)\subseteq[m]`$ of size at most $`10k^{25}`$ such that

```math
A\subseteq B,\qquad |B\setminus A|\ge 2D
\quad\Longrightarrow\quad
(B\setminus A)\cap(T(A)\cup T(B))\ne\varnothing .
\tag{1}
```

The union matters. Neither side needs to find a difference by itself.

**Proof.** First fix nonnegative integers $`x_0,y_0`$ with $`x_0+y_0+D\le m`$. For each $`X`$ of size at most $`x_0`$ we want a list $`L(X)`$ of length $`\ell`$ outside $`X`$. Similarly we want $`R(Y)`$ outside $`Y`$ when $`|Y|\le y_0`$. We require

```math
L(X)\not\subseteq Y\quad\text{or}\quad R(Y)\not\subseteq X .
\tag{2}
```

Containment means that every entry belongs to the set. Sample $`M(x_0)`$ left lists and $`M(y_0)`$ right lists, where

```math
M(z)=2^t m\left(\left\lfloor\frac{m^\ell}{(m-z)^\ell}\right\rfloor+1\right).
```

Choose all entries independently and uniformly from $`[m]`$, allowing repetitions. Orient every edge between the two index sets independently and fairly. Even identical lists keep distinct indices.

Fix $`X`$ with $`|X|\le x_0`$. The probability that at least $`t`$ right lists lie inside $`X`$ is at most

```math
\binom{M(y_0)}{t}(|X|/m)^{\ell t}
\le \left(2^{t+1}m\,e^{-D\ell/m}\right)^t
\le e^{-2m}.
```

Indeed $`M(y_0)\le 2^{t+1}m(m/(m-y_0))^\ell`$ and $`x_0/(m-y_0)\le1-D/m`$. For the last bound use $`D\ell/m=5t`$, $`2^{t+1}\le e^{t+1}`$ and $`m\le e^{30k}\le e^{2t-1}`$, so the expression is at most $`e^{-2t^2}`$.

Now fix a right family with fewer than $`t`$ lists inside $`X`$. A left index succeeds if its list avoids $`X`$ and all edges from it to these right indices point right. Its success probability is at least

```math
p=2^{-(t-1)}((m-|X|)/m)^\ell .
```

The trials are independent because each uses its own list and row of edges. Since $`M(x_0)p\ge2m`$, the probability of no success is at most $`e^{-2m}`$. Exchanging sides gives the same two bounds for each $`Y`$. The union bound over both sides is at most $`4\cdot2^m e^{-2m}\lt1`$. Choose a successful index for each admissible input. If both containments excluded by (2) held, the edge between the chosen indices would have to point both ways.

For each $`0\le p\lt k^5`$ use this rule with $`x_0=pD`$, $`y_0=m-(p+1)D`$. Form $`T(A)`$ by taking the union of the entries of $`L(A)`$ and $`R([m]\setminus A)`$ over the rules, choosing a successful index whenever one exists and the empty set otherwise. Its size is at most $`2k^5\ell=10k^{25}`$. Given (1)'s hypotheses take $`p=\lceil |A|/D\rceil`$. Then $`p\lt k^5`$ and $`(p+1)D\le|B|`$. Both choices apply to $`X=A`$ and $`Y=[m]\setminus B`$, so (2) supplies a point outside both sets. This proves [`selection`](../../lean/Conjectures/RuzsaUniformColoringSelection.lean).

## 2. Keeping equal pairs affine in digits

Take any base $`q`$ relatively prime to $`H!`$. We give a digit color from a bounded palette depending only on $`H`$. For $`0\le z\lt q`$ record

* $`z\bmod H!`$ and $`\lfloor4Hz/q\rfloor`$,
* $`g(z+1)`$ and $`g(q-z)`$ reduced modulo $`P=2H^2+1`$, where $`g(x)`$ is the least nonnegative integer $`e`$ with $`xH^e\lt(H+1)^e`$.

The last two tests use the idea of measuring distance to the ends of the digit interval in [Shi and Dong, Lemma 5.3](https://arxiv.org/pdf/2607.20752v2). Write $`\gamma=1+1/H`$. For $`x\ge1`$ we have $`g(x)=1+\lfloor\log_\gamma x\rfloor`$. If $`\gamma\le y/x\le1+2H`$, then $`1\le g(y)-g(x)\le2H^2`$ by $`\gamma^{2H^2}\ge1+2H`$. Thus the residues differ. See [`flog_mod_ne` and the digit lemmas](../../lean/Conjectures/RuzsaUniformColoringDigits.lean).

Suppose the numbers on an integer progression are written with the same number of base-$`q`$ digits. We only need the terms at the indicated positions in $`[0,H]`$. Suppose the digits of these terms agree in digit color at every place within a triple of positions, or within each of two disjoint pairs. We claim that **at every digit place the actual digits of the indicated terms are affine in their position indices over the integers**.

For a triple $`a\lt b\lt c`$, first look at the units digits $`z_a,z_b,z_c`$. Then

```math
(b-a)(z_c-z_a)\equiv(c-a)(z_b-z_a)\pmod q.
```

Both products have absolute value less than $`q/4`$ by the bin test, so they are equal. The slope $`(z_b-z_a)/(b-a)`$ is integral by the residue test.

For two pairs write them as $`(a,b),(c,e)`$ with $`a\lt b`$, $`c\lt e`$ and $`a\lt c`$. Put $`s=b-a`$, $`t=e-c`$ and $`w=c-a`$. Again $`h=(z_b-z_a)/s`$ is integral. The two within-pair differences give

```math
t(z_b-z_a)\equiv s(z_e-z_c)\pmod q .
```

The bin test again gives equality, hence $`z_e-z_c=th`$. The other relation gives $`z_c\equiv z_a+wh\pmod q`$ since $`s`$ is invertible modulo $`q`$.

It remains to exclude wrapping between the two pairs. We can assume $`h\ge0`$ by reflecting the four digits about $`(q-1)/2`$ if necessary. This preserves the within-pair distance bounds and interchanges the two boundary tests. We have $`wh\lt q`$ by the bound on $`sh`$. If wrapping occurs then $`h>0`$, $`z_c=z_a+wh-q`$ and the positive integers

```math
r=q-z_b,\qquad v=z_c+1
\quad\text{satisfy}\quad r+v=(w-s)h+1 .
```

In particular $`w>s`$. If $`r\ge v`$, then $`(w-s)h/2\le r\le(w-s)h`$, and the ratio $`(q-z_a)/(q-z_b)=1+sh/r`$ lies between $`\gamma`$ and $`1+2H`$. If $`v\ge r`$, the same conclusion holds for $`(z_e+1)/(z_c+1)=1+th/v`$. Both contradict the boundary tests. Thus there is no wrap.

In either case the units digits have integer intercept and slope. Subtracting them and dividing by $`q`$ preserves the affine progression on the indicated positions, since the slope difference is divisible by $`q`$ by the congruence on the first pair and coprimality. The intercept difference is then divisible by $`q`$ as well. Iteration proves the claim for every place.

## 3. The coloring

Set $`F=H!`$, $`V=F+1`$ and take the scale $`k`$ sufficiently large. Put

```math
m=k^{30},\quad n=k,\quad q=1+Fk,\quad
N_k=q^{mn},\quad J=nq^2+1,\quad r=k^{29}.
```

Translate $`x`$ to $`x-1`$ on $`[1,N_k]`$. Write its $`mn`$ base-$`q`$ digits, including leading zeros, in $`m`$ blocks of length $`n`$. The energy $`E_i`$ of block $`i`$ is the sum of its squared digits, an integer in $`[0,J-1]`$. Use the following data as the color.

1. Record the digit colors of Section 2 at all places and the energies of all blocks.
2. Use an [auxiliary coloring](../../lean/Conjectures/RuzsaBlocksHamming.lean) distinguishing distinct words that differ in at most $`r`$ blocks. A closed ball has size at most $`2^m(q^n)^r`$. Encode a neighbor by its set of differing indices and the replacements at those indices, padded to length $`r`$. Greedy coloring thus works with $`2^m(q^n)^r+1`$ colors.
3. For each integer $`0\le j\lt J`$ form $`A(j)=\{i:E_i\ge j\}`$. Record the **full blocks** at positions in $`T(A(j))`$ separately for this threshold. For each selected set fix an injection of its subwords into strings of $`10k^{26}`$ blocks. Such an injection exists by Section 1, for instance by enumeration and padding. Equal energies determine the same selected set and injection.

Suppose two distinct pairs $`(a,b),(c,e)`$ have equal colors within each pair, where $`a\lt b`$, $`c\lt e`$ and $`a\le c`$. If they meet we have an equal-color triple. In either case Section 2 puts the digits at each place on an integer affine line in the position index.

Consider one block. Its energy as a function of position $`z`$ is $`Qz^2+Rz+S`$ with $`Q`$ the sum of the squared slopes. If $`Q=0`$, all indicated blocks coincide. Otherwise both pairs change in this block, and equality of energies within each pair gives

```math
(a+b)Q+R=(c+e)Q+R=0 .
```

Thus $`a+b=c+e`$. Distinctness and the ordering force $`a\lt c\lt e\lt b`$. Writing $`B_i`$ for the energy at $`a`$ and $`A_i`$ for that at $`c`$, we have

```math
B_i-A_i=(c-a)(b-c)Q>0 .
```

This [block comparison](../../lean/Conjectures/RuzsaBlocksNorm.lean) gives $`A(j)\subseteq B(j)`$ for every threshold. Each block changed in the first pair belongs to at least one $`B(j)\setminus A(j)`$, and every block in any such difference changes in both pairs. A difference of size greater than $`2k^{25}`$ would, by (1), give a changed block stored by one of the pairs. This contradicts equality of that pair’s [recorded colors](../../lean/Conjectures/RuzsaBlocksColor.lean).

The first pair therefore differs in at most $`J\cdot 2k^{25}\le r`$ blocks, since $`J\le(V^2+1)k^3`$ and we take $`k\ge2(V^2+1)`$. The auxiliary coloring forces identical words. Uniqueness of the digit expansion contradicts the nonzero step. This proves [`finiteColoring`](../../lean/Conjectures/RuzsaBlocksFinite.lean) on every interval of length at most $`N_k`$ starting at one.

## 4. Cost and interpolation

With $`D_H=H!(4H+1)(2H^2+1)^2`$ digit colors available, the full palette has size

```math
D_H^{mn}\left(2^m(q^n)^r+1\right)J^m
\left((q^n)^{10k^{26}}\right)^J .
```

Use $`D_H\le 2^{D_H}`$, $`q\le Vk\le 2^{Vk}`$, $`J\le2kq^2\le2^{(2+2V)k}`$ and $`2^m(q^n)^r+1\le 2^{2m}(q^n)^r`$. Using also $`J\le(V^2+1)k^3`$ in the last factor, the [palette bound](../../lean/Conjectures/RuzsaBlocksCost.lean) is $`2^{A k^{31}}`$, where

```math
A=D_H+2+V+(2+2V)+10V(V^2+1).
```

For large $`N`$ choose $`k`$ with $`N_k\lt N\le N_{k+1}`$. Then $`\log N\ge k^{31}\log k`$. For $`k\ge\max(V,3)`$ we have $`k+1\le k^2`$ and $`1+F(k+1)\le k^3`$, so $`\log N\le k^{65}`$. Thus $`0\lt\log\log N\le65\log k`$. Restrict the coloring at scale $`k+1`$ to the desired interval. The logarithm of its palette size is at most

```math
A(k+1)^{31}\le A\,2^{31} k^{31}
\le 65\cdot 2^{31} A\frac{\log N}{\log\log N}.
```

The [assembly](../../lean/Conjectures/RuzsaBlocksAssembly.lean) uses the padded selector bound from Section 3. The [final theorem](../../lean/Conjectures/RuzsaUniform.lean) supplies this selector from Section 1 and proves `Conjectures.Ruzsa.coloring`.
