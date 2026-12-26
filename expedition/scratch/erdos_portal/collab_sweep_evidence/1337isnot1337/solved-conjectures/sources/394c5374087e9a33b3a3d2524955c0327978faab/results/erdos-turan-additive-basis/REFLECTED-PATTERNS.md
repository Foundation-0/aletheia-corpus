# A bounded representation set that cannot lie in any bounded representation basis

[ProofAtlas rank 374](https://www.proofatlas.ai/open-problems/#problem-erdos-turan-conjecture-on-additive-bases) · [Project discussion](https://github.com/1337isnot1337/solved-conjectures/issues/379) · [Numeral languages](GRAMMARS.md)

**Partial result.** Write $`r_{D,U}(s)`$ for the number of ordered pairs in $`D\times U`$ with sum $`s`$, and $`r_D=r_{D,D}`$. All sets below consist of nonnegative integers. There exists one infinite set $`D`$ satisfying

```math
 \sup_s r_D(s)\le4,\qquad
 \sup_s r_{D,U}(s)\le k
 \ \Longrightarrow
 |U\cap [x,x+2^d)|\le 8(d+1)^3\sum_{i=0}^{k-1}\binom di
 \quad(x,d\ge0,\ k\ge1).
```

The parameters are integers. This holds simultaneously for every $`U`$. Hence no asymptotic basis of order two with bounded representation function can contain $`D`$. Indeed, eventual coverage gives $`|U\cap[0,N)|^2\ge N-O(1)`$, and inclusion would bound the mixed count by the self count of the basis. This also rules out containing any translate of $`D`$. One can discard finitely many elements of the translate, since restoring them costs a bounded number of representations.

We also give the exact binomial estimate with self cap six, a quantitative obstruction with a different fixed set and a finite obstruction against every small list of possible next stages. None requires the obstructing set to cover an interval by its own sums. Whether a bounded representation basis exists **without** prescribed elements remains open.

## 1. Reflection and extraction

Call a finite set increasing in gaps if every triple $`a<b<c`$ in it satisfies $`b-a<c-b`$. The condition applies even to nonconsecutive points. Decreasing in gaps means that the strict inequality is reversed.

* Any two increasing-in-gaps sets have mixed count at most two, including when they coincide. Three pairs for one sum would exhibit a triple in the first set and its reflection in the second, reversing the inequality.
* If $`U`$ in an interval of length $`2^d`$ contains no decreasing-in-gaps subset of size $`k+1`$, it has size at most $`F(d,k)=\sum_{i=0}^{k-1}\binom di`$. Put $`F(d,0)=0`$.

For the second assertion, suppose $`U`$ is nonempty, $`k\ge1`$, and take its least point $`x`$. In each interval

```math
 [x+2^i,x+2^{i+1}),\qquad 0\le i\lt d,
```

a decreasing-in-gaps subset can be enlarged by prepending $`x`$. The distance to its first point is at least $`2^i`$ and its whole span is smaller. Thus induction on $`k`$ bounds the size by $`1+\sum_{i=0}^{d-1} F(i,k-1)=F(d,k)`$, including $`d=0`$. The last equality sums Pascal's identity.

## 2. The exact binomial bound with self cap six

Enumerate all nonempty finite increasing-in-gaps sets with minimum zero. Place one translate of each as a block to the right of all earlier blocks. More precisely, if the previous maximum is $`M`$ (initially zero) and the next pattern has maximum $`w`$, choose its translating integer $`t>2M+w`$. Call the union $`D_6`$.

All sums introduced at this step exceed $`2M`$. Sums internal to the new block start at $`2t`$, above the mixed sums with older blocks. The internal count is at most two. At a fixed mixed sum the participating old points form a decreasing-in-gaps set, by reflection in the sum. It meets at most two old blocks. Otherwise three points from three successive occupied blocks would have second gap greater than their first by the placement rule. Within each of the two blocks it meets at most two points by the opposite gap inequalities. In fact, **at most one point can lie in the earlier of the two blocks**, since two of its points and any point in the later block have larger second gap.

There are therefore at most three mixed pairs with the new operand first, or **six** counting both orders. For every decreasing-in-gaps subset $`Y`$ of $`U`$, the pattern $`\max Y-Y`$ occurs in translation in $`D_6`$. It gives $`|Y|`$ pairs for one mixed sum. A mixed bound of $`k`$ therefore implies the interval bound $`F(d,k)`$.

## 3. The self cap of four

Use mixed radices $`8v_i`$ for $`i=0,1,\ldots`$, with $`v_i\ge2`$, least significant first. A payload has digit $`p_i`$ in $`[0,v_i)`$. For a nonnegative integer $`b`$ let $`T(b)`$ have digit $`2v_i b_i`$ where $`b_i`$ is the corresponding binary digit of $`b`$.

List any sequence of finite increasing-in-gaps patterns made of payloads. Translate the $`m`$-th pattern by $`T(b_m)`$, taking $`b_m`$ from an increasing Sidon sequence (all unordered pair sums, including doubles, are distinct). Such a sequence with $`b_m=O(m^4)`$ follows by greedy choice starting at one. Above the previous maximum, at most $`m^3`$ values are forbidden by an equation $`b_m+b_i=b_j+b_\ell`$ with old indices. The new double exceeds all other sums.

A sum of two translated points has digit at most $`6v_i-2`$, so there are no carries. Dividing each digit by $`2v_i`$ and taking floors recovers the sum of the two tag bits at each position. Weighting by $`2^i`$ recovers the ordinary sum of the two labels, hence their unordered pair. For each order of that pair the reflection argument gives at most two representations. This proves the ordered self cap of four.

Take $`v_i=2^{2^i}`$ and list all nonempty finite increasing-in-gaps patterns of payloads. Call the resulting set $`D`$. Let $`h`$ be least with $`\prod_{i<h}8v_i\ge 2^d`$. Subtract the left endpoint of the test interval from its points of $`U`$. Group the resulting numbers by the quotients of each digit upon division by $`v_i`$, at most $`8^h`$ classes. Within each class the numbers are translates of payloads by a common integer. A decreasing-in-gaps subset reflects to a pattern of payloads by subtracting each payload digit from $`v_i-1`$ in the first $`h`$ positions. This is ordinary reflection about a fixed sum, with no borrows. Thus a mixed cap of $`k`$ bounds each class by $`F(d,k)`$. For $`h\ge1`$, minimality gives $`2^{h-1}-1<d`$, so $`8^h\le8(d+1)^3`$. The bound holds for $`h=0`$ as well.

## 4. A quantitative version

There is another fixed $`D'`$ with ordered self cap four such that **every** order-two asymptotic basis $`A`$ satisfies, for all sufficiently large $`X`$,

```math
 \max_{s\le X} r_{D',A}(s)\ \ge\ c\sqrt{\log X}
```

for an absolute $`c>0`$. In particular the same lower bound holds for self counts of any such basis containing $`D'`$.

Use the construction in Section 3 with $`v_i=32`$, hence radix 256. List by increasing $`h\ge16`$ all increasing-in-gaps patterns of exactly $`k+1`$ payloads below $`256^h`$, where $`k=\lfloor h/16\rfloor`$. Repetitions across lengths are harmless. Up to and including length $`h`$ there are at most $`h(32^h)^{k+1}=2^{O(h^2)}`$ patterns. The greedy label bound gives the same bound for the labels. Each tag therefore uses $`O(h^2)`$ base-256 digits.

For large $`h`$ there are at least $`2^{4h-1}`$ elements of $`A`$ below $`256^h`$. Group as before. Some class has at least $`2^{h-1}`$ elements. This exceeds $`F(8h,k)`$ since

```math
 F(8h,k)\le (8eh/k)^k\le (128e)^{h/16}<2^{h-1}
```

for large $`h`$. The first inequality follows by weighting the binomial sum by powers of $`k/(8h)`$, and the middle one by monotonicity in the exponent up to $`8h`$. Extract and reflect a subset of size $`k+1`$ as in Section 3. The resulting sum is below $`2^{Ch^2}`$ for an absolute $`C`$. Take $`h=\lfloor\sqrt{(\log_2 X)/C}\rfloor`$.

## 5. A finite lower bound for the number of possible next stages

Fix $`a>0`$ and an integer $`j\ge2`$. There are constants $`\rho,c>0`$ depending only on these parameters such that the following holds for all sufficiently large $`N`$. For **any** list of at most $`\exp(\rho\sqrt N)`$ sets $`U\subset[0,N)`$ of size at least $`a\sqrt N`$, there is a single $`P\subset[0,N)`$ with

```math
 |P|\ge c\sqrt N,\qquad \max_s r_P(s)\le4,\qquad
 \max_s r_{P,U}(s)\ge j\quad\text{for every listed }U.
```

There is no restriction on the candidates' own sums, short differences or interval occupancies. This differs from the earlier catalogue bound in [the project discussion](https://github.com/1337isnot1337/solved-conjectures/issues/379) in its hypotheses and conclusion. Here the input $`P`$ need not be a covering basis.

**Locations.** Choose a large constant $`L=2^d`$, specified below. Use a Sidon set $`B`$ in $`[0,\lfloor N/(2L)\rfloor)`$ of size at least $`c_0\sqrt{N/L}`$ with $`c_0>0`$ absolute. For completeness the classical Erdős–Turán construction uses

```math
 2px+(x^2\bmod p),\quad 0\le x\lt p,
```

for an odd prime $`p`$ with $`2p^2\le\lfloor N/(2L)\rfloor`$ and $`p\gg\sqrt{N/L}`$, available by Bertrand's postulate. Equality of two sums fixes both the sum and the sum of squares of the indices modulo $`p`$ by the absence of low-digit carries. These determine the product and thus the unordered pair.

For each $`b\in B`$ put one nonempty increasing-in-gaps pattern inside the cell $`2Lb+[0,L)`$. Whatever the choices, dividing a sum by $`2L`$ and taking the floor fixes the unordered pair of cells. Reflection gives the ordered self cap four. Reserve a different cell for each possible increasing-in-gaps pattern in $`[0,L)`$ and put that pattern there in translation. This takes a constant number of cells independent of $`N`$. In each remaining cell choose one point independently and uniformly. Write $`m`$ for the number of these cells. For large $`N`$, $`m\ge(c_0/2)\sqrt{N/L}`$.

**Clusters.** Trim each candidate arbitrarily to $`\lceil a\sqrt N\rceil`$ points. If any interval of length $`L`$ contains more than $`H=F(d,j-1)`$ points of a trimmed candidate, extract a decreasing-in-gaps subset of size $`j`$. Subtract it from its maximum. The result occurs in translation in a reserved cell, so this candidate is handled deterministically.

**Dispersed candidates.** Fix a remaining trimmed $`U`$. For a target $`s`$ record each random cell meeting $`s-U`$ and choose one witness point in that intersection. Let $`n_s`$ count the recorded cells. Counting all potential pairs and using the bound of $`H`$ points per intersection gives

```math
 \sum_s n_s\ge mL|U|/H\ge (c_0a/2)N\sqrt L/H.
```

Since $`H`$ grows only polynomially in $`d`$, choose $`d`$ large enough to make the last expression at least $`4jN`$. At each target form $`\lfloor n_s/j\rfloor`$ disjoint groups of $`j`$ recorded cells. Fewer than $`2N`$ targets occur, so there are at least $`2N`$ groups in total. A given cell occurs in at most $`L|U|`$ groups, by counting possible sums involving it. Greedily retaining a group and deleting all groups sharing a cell with it therefore leaves a selection of at least

```math
 \frac{2N}{j L|U|}\ge c_1\sqrt N
```

pairwise cell-disjoint groups, with $`c_1>0`$ fixed. Each selected group realizes all its witnesses with probability $`L^{-j}`$ independently of the other selected groups. Failure for this candidate has probability at most $`\exp(-c_1 L^{-j}\sqrt N)`$. A union bound works with $`\rho=c_1L^{-j}/2`$. Restoring deleted candidate elements can only increase counts.

In particular any rule that works for **all** such prefixes at a fixed mixed cap needs exponentially many possible outputs in $`\sqrt N`$. This statement concerns arbitrary bounded-count prefixes, including ones that cannot occur in a successful construction. It does not force exponentially many choices along one growing sequence.

## 6. Checks, sources and scope

The exact open statement is [Erdős and Turán (1941), p. 215, (2)](https://old.renyi.hu/~p_erdos/1944-02.pdf#page=5). Translation and ordering preserve the boundedness question. [Astronage](https://hexagonmath.org/pdf/2612.00888v1) controls mixed sums with an earlier prefix at a growing cap. The independent-cell strategy comes from [this project's obstruction](https://github.com/1337isnot1337/solved-conjectures/blob/74d05d0cfb67c9394e1a3171fceaa7e916506de5/research/erdos-turan-additive-basis/TRIANGULAR-STAGE-OBSTRUCTION.md) and the [bounded-input construction](https://github.com/1337isnot1337/solved-conjectures/issues/379#issuecomment-7605875704). The gap patterns remove the need to restrict clustering of the candidates. The Sidon construction is classical. The parameter $`d`$ and the number of reserved cells in Section 5 can be very large even for a fixed threshold.

The gap is the quantifier over prefixes. The proof produces prescribed sets that obstruct bounded extensions. An unrestricted basis can avoid these particular inputs. Sections 2 and 3 correct the initial issue sketch. The exact binomial estimate here uses six ordered representations. The cap of four comes with the extra polynomial factor. See the [source and proof audit](AUDIT.md).
