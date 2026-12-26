# Local independence and multiple colourings of integer distance graphs

Let $D$ consist of $`k\ge5`$ positive integers with gcd one. In $G(D)$ on the integers, vertices at distances in $D$ are adjacent. A $b$-fold colouring assigns $`b\ge1`$ distinct colours to each vertex, with adjacent colour sets disjoint. Write $`\chi_b`$ for the smallest palette size.

**Theorem.** Suppose no three vertices of $`[0,2k-1]`$ form an independent set. The only families that can have $`\chi_b\gt kb`$ are in the table, where positive excess specifies exactly when this occurs. The displayed formulas on the families hold unconditionally.

| $D$ | $`\chi_b-kb`$ | First interval length with $`\chi_b\gt kb`$ |
| --- | --- | --- |
| $`[1,k-1]\cup\{ks\}`$, $`s\ge1`$ | $`\lceil b/s\rceil`$ | $`ks+1`$ |
| $`[1,k-2]\cup\{k,2k-2\}`$, $k$ odd | $`b\bmod2`$ | $`3k-2`$ for odd $b$ |
| $`\{1,4,5,6,7\}`$ | $`b\bmod2`$ | $17$ for odd $b$ |

The same conclusion holds without the local independence hypothesis for $`5\le k\le8`$ **conditional on** the four written speed classifications R5–R8. Indeed $`\chi_b\gt kb`$ implies $`\chi_1\gt k`$ by using disjoint copies of a colouring. Apply [@aadrianvv’s relative Theorem A](PROOF.md) for the list. In particular, conditional on those speed classifications, the fractional chromatic number $`\inf_b \chi_b/b`$ is strictly above $k$ exactly for the first row. Its value there is $`k+1/s`$.

## Why a window of length $2k$ suffices

Write $`S=[1,2k-1]\setminus D`$. Independent triples correspond exactly to $`x,y,x+y\in S`$ with $`x,y\gt0`$, allowing $`x=y`$. Thus $S$ is sum-free. If $`M=\max S`$, then $S$ and $`M-S`$ are disjoint subsets of $`[0,M]`$, so $`k-1\le \lvert S\rvert\le k`$.

If $`\lvert S\rvert=k`$, the theorem of Deshouillers, Freiman and Sós [as stated in Theorem 1.1 here](https://www.numdam.org/item/AST_1999__258__149_0.pdf#page=2) gives either all odd elements or $`\min S\ge k`$, since $`k\gt0.4M+0.8`$. In the former case $`D=2[1,k-1]\cup\{L\}`$, with $`L\ge2k`$ odd by primitivity. Here $`2[1,k-1]`$ denotes the even multiples. At times $`1/(2k)`$ and $`1/(2k)+1/2`$, the even distances have phases of distance at least $`1/k`$ from an integer, and at one of those times the odd distance has phase at least $`1/4`$ from an integer. Colour by $`\lfloor k\{nt\}\rfloor`$ at this time, giving a proper $k$-colouring. In the latter case $`D=[1,k-1]\cup\{L\}`$, and reduction modulo $k$ works unless $`k\mid L`$.

Now $`\lvert S\rvert=k-1`$, so $`D\subset[1,2k-1]`$. Put $`T=S\cap(2k-S)`$. An element $`d\in T`$ of even order modulo $2k$ gives a $k$-colouring. Indeed the cycles with step $d$ on the residues modulo $2k$ admit a perfect matching, and each matched pair can have its own colour since neither directed difference is in $D$. In particular, any odd $`d\in T`$, or $`k\in T`$, suffices.

For $`k\ge8`$, $`k-1\gt0.4M+0.8`$. If $S$ consists of odds, at most one of the $k$ odd residues is missing, so $T$ contains an odd residue. Otherwise $`S\subset[k-1,2k-1]`$. We may exclude $`k\in S`$. If $`k-1\notin S`$ then $`S=[k+1,2k-1]`$ and $`D=[1,k]`$. If $`k-1\in S`$, sum-freeness excludes $`2k-2`$. This fills both omissions and forces the second row, where even $k$ admits the odd step $`k-1`$.

For $`5\le k\le7`$, [check_packing.py](check_packing.py) tries all $`\binom{2k-1}{k-1}`$ subsets. It keeps sum-free $S$ without an even-order step in $T$. The corresponding $D$ are precisely $`[1,k]`$, the second row for $`k=5,7`$ and the third row for $`k=5`$.

## Exact palette sizes and the shortest obstructions

In the first row, $`ks+1`$ consecutive vertices contain at most $s$ occurrences of a colour. Indeed $`s+1`$ occurrences would have all gaps exactly $k$ and endpoints at forbidden distance $ks$. So at least $`kb+\lceil b/s\rceil`$ colours are needed, while on $ks$ vertices reduction modulo $k$ suffices. For $`p=kb+\lceil b/s\rceil`$, use the rotation $`ns/(ks+1)`$ on the unit circle. Give vertex $n$ the first $b$ of the $p$ grid points $`j/p`$ encountered clockwise from that rotation, including a point at the start. Adjacent rotations have circular separation at least $`s/(ks+1)\ge b/p`$ since $`ks\cdot s\equiv-s\pmod{ks+1}`$. The half-open clockwise arcs of length $`b/p`$ therefore have disjoint grid points, as required.

For each of the last two rows $S$ is sum-free. In the second row this follows because the two smallest possible gaps are $`k-1,k+1`$ and $`2k-2`$ is forbidden. In the third row $`S=\{2,3,8,9\}`$. A colour occurs at most twice in any $2k$-window. This gives the lower bound $kb$. Equality forces every colour to occur exactly twice in every such window, so comparing adjacent windows forces period $2k$ wherever both positions exist.

On an interval of length $`2k+r`$, $`0\le r\le2k`$, each colour at equality determines a pair $`0\le i\lt j\lt2k`$ of residues with $`j-i\in S`$. If $`i\lt r`$ we must also have $`2k-(j-i)\in S`$ since $`i+2k`$ is present. These conditions are sufficient, since all forbidden distances are less than $2k$.

- In the second row, $`T=\{k-1,k+1\}`$. For $`r=k-2`$, all pairs must have difference in $T$, since any other allowed difference is at least $`k+2`$, forcing $`i\le k-3`$. For $`r=k-3`$ the extra pair $`(k-3,2k-1)`$ is legal.
- In the third row, $`T=\{2,8\}`$. For $`r=7`$ all pairs must have difference in $T$, since either other allowed difference is at least three. For $`r=6`$ the extra pair $`(6,9)`$ is legal.

The graph on the $2k$ residues with steps in $T$ consists of two $k$-cycles of opposite parities, both odd. A palette of size $kb$ would give a degree-$`b`$ multigraph on these cycles, impossible when $b$ is odd by the degree sum on either cycle. On the interval one shorter the extra pair joins the cycles. After removing its two endpoints the remaining paths both have even order, so we have a perfect matching and hence a $k$-colouring. This proves sharpness of the interval lengths.

For even $b$, use each cycle edge as a distinct colour with multiplicity $`b/2`$. This gives a periodic colouring on the whole integer line with $kb$ colours, unique up to colour names because the two incident multiplicities sum to $b$ at every vertex of each odd cycle. For odd $b$ combine the even construction for $`b-1`$ with a $`(k+1)`$-colouring. The latter exists by greedy colouring in order $`0,1,-1,2,-2,\dots`$, since at most one previous neighbour lies at each distance.

## How much of the original conjecture remains

The local hypothesis is necessary on every listed family. For $`k\ge5`$, [Oravcová–Soták, Conjecture 2.7](https://arxiv.org/pdf/2401.12347#page=5) is equivalent to the assertion that **every primitive $D$ with $`\chi_1\gt k`$ has no independent triple on $`[0,2k-1]`$**. The theorem proves that this assertion implies the conjecture. Conversely the conjecture forces one of the last two rows or a $k$-clique. Here is a direct verification for the clique alternative.

Translate the clique to have minimum zero and divide by its gcd $g$, obtaining $A$ with maximum $M$ and gcd one. Its set $P$ of positive differences has at most $k$ elements. Put $`H=A\bmod M`$, with $`\lvert H\rvert=k-1`$. The set $`P\setminus\{M\}`$ and its reflection about $`M/2`$ each have at most $`k-1`$ elements and both contain the $`k-2`$ interior elements of $A$. Hence $`\lvert H-H\rvert\le k+1`$. Except when $`k=5`$ and $`\lvert H-H\rvert=6`$, this gives $`\lvert H-H\rvert\lt3\lvert H\rvert/2`$. For any $`x=a-b\in H-H`$, the translates $`H-a,H-b`$ inside $`H-H`$ have intersection larger than $`\lvert H\rvert/2`$. Thus more than half the elements of $H$ can be shifted by $x$ while staying in $H$. For $`x,y\in H-H`$ their two sets of starting elements meet, so $`x-y\in H-H`$. This subgroup is the full cyclic group by the gcd condition. Consequently $`k-1\le M\le k+1`$.

In the exceptional counting case $`k=5`$, $`\lvert H-H\rvert=6`$, the two reflected sets of differences above must each have size four, with intersection exactly the three interior elements. This intersection is reflection invariant and has odd size, so $`M=2d`$ and the interior elements are $`x,d,2d-x`$ with $`0\lt x\lt d`$. The two further differences $`d-x`$ and $`2d-2x`$ are distinct, so one must be an interior element. This gives either $`d=2x`$ or $`2d=3x`$. By primitivity $`M=4`$ or $6$, again within the stated bound.

If $`M=k+1`$, two deletions from $`[0,k+1]`$ must destroy some positive difference. For differences up to $`k-3`$ there are at least five pairs, and two deletions hit at most four. For $`j=k-2,k-1`$ the three pairs $`(i,i+j)`$ for $`i=0,1,2`$ are disjoint. Thus only $k$ can be absent, and $`P=[1,k-1]\cup\{k+1\}`$. Primitivity gives $`D=P`$, which is $k$-colourable modulo $k$. If $`M=k`$, one deletion leaves all $k$ differences, so $`D=[1,k]`$. Finally, for $`M=k-1`$, $`D=g[1,k-1]\cup\{L\}`$. If $`g\ge2`$, at the $g$ times $`(1/k+j)/g`$ the $L$-phases form a coset of the order-$`g`$ subgroup by primitivity. One is at distance at least $`1/4`$ from an integer, yielding a $k$-colouring as above. Thus $`g=1`$ and $`k\mid L`$. This completes the reduction.

The independent-triple exclusion in general remains open. The $`b=1`$ exceptional chromatic numbers are due to [Oravcová and Soták](https://arxiv.org/pdf/2401.12347#page=3), and the two shortest lengths 13 and 19 and the length 17 for $`b=1`$ were checked in [the main proof](PROOF.md). The all-$`b`$ parity obstruction, sharp general interval lengths and equivalent local criterion are proposed written results with finite checks in [check_packing.py](check_packing.py) and no Lean verification. A limited search by the authors’ names, integer distance graphs, fractional, circular, multicolouring and $b$-fold terminology found no matching classification; global priority remains unestablished.
