# Faraday · Wave 3 — Three anomalies in finite combinatorics

| Family | Exact search coverage | CPU s | Rejected lead | Surviving law |
|---|---|---:|---|---|
| A · NOR and composition | 5,832 quotient tests on 66,770 inputs. Formulas cover 18,447,307,092,416,070,162 labeled relations through order 8. | 1.773 + 0.014 | Extra actors with singleton diagonals. A universal four-twin threshold. | A nonidentity reduced actor exists iff some twin class has size at least four through order 10. First exception at 11. |
| B · Signed edge flow | 25,018,757 score-sorted starts represent 68,990,043,211 labeled tournaments through order 9. | 4.701 | Universal period two. Only fixed points or full rotations at odd orders. | Even orders force period 2. Odd orders admit every divisor of the order, plus 2 from order 5 onward. |
| C · Smith form | 33,868 tournament, 202,443 signed and 9,856 structured reductions. Separately, 66,560 ternary subsets and 5,838,488 compatible extensions. | 14.439 + 3.893 + 0.050 | A new order-13 bound. A triangle test alone. | At ternary rank at most four, 5-torsion occurs exactly on reduced signed cliques of orders 4–6 with half their triangles negative, or on the complement of an 8-cycle. |

**Reproduce all three** with `./verify_all.sh` in this directory. The recorded run exited 0 in 28.849492 CPU s including compilation and 3.383 s of independent A/C checks, with 56,128 KiB peak RSS. Stage times sum rounded user and system seconds. Counts below distinguish computations from weighted coverage.

## A · When can an actor move the diagonal?

On a nonempty finite set $X$, generate the reduced algebra from $M,M^\top,I$ by $R\downarrow S=\overline{R\cup S}$ and relational composition, written by juxtaposition. An actor $J$ maps this algebra into $\mathcal P(X^2)$, preserves both operations and fixes $M$. Here $I$ is equality and may move. Twins have identical incoming and outgoing neighborhoods, including loops.

**Law.** For twin classes $T$ of sizes $t_T$ and $n=\#X\le10$, the actor count including identity is
$$\prod_T\ \sum_{b=\min(3,t_T)}^{t_T} S(t_T,b),$$
where $S(t,b)$ counts partitions into $b$ nonempty parts. This is a lower bound at every order. Adding all singleton diagonals as generators gives exactly $\operatorname{Aut}(M)$ acting by relabeling.

**Why.** NOR gives all Boolean operations. Every actor is injective since $\top R\top=\top$ for nonempty $R$, where $\top=X^2$. In the full algebra, singleton diagonals generate all pair atoms via $\top$, and composition forces one common permutation of their endpoints.

In the reduced algebra, $E=J(I)$ acts as a two-sided unit on each image and its complement. Thus $xEy$ forces identical rows and columns in every image. Applying this to $E$ and using $E\top=\top$ makes $E$ an equivalence refining twins.
Both $M\overline{M^\top}$ and $\overline M M^\top$ miss $I$, so their images miss the diagonal, forcing $J(M^\top)=M^\top$. Hence $E$ determines the actor by evaluating terms on $X/E$ and pulling back.
Retaining at least $\min(3,t_T)$ parts per class preserves all term identities by induction. Two endpoints and one composition witness need at most three distinct representatives in a class.

**Sharpness.** Row and column disagreement are expressible by composition with complements, so twin equivalence $T_0$ is definable. For $D=T_0\setminus I$, the domains of $D$ and $D\cap D^2$ detect class sizes at least two and three. Restricting $\overline{T_0}$ to each size category and repeating the test counts its classes up to three. Injectivity forces these truncated counts to agree on $X$ and $X/E$.
Thus shrinking a class of size at least three below three requires four such classes, costing 12 vertices. Otherwise losing a pair requires four pairs and three pre-existing singletons. At 11, the equivalence relation of type $2^4 1^3$ permits exactly four pair collapses to $2^3 1^4$. Both types realize the same equality and class patterns on three variables.

| Paired refinement inputs | Inputs | Quotient tests | Partitions tested by weight | Nonidentity actors | Beyond formula | Inputs with a hit |
|---|---:|---:|---:|---:|---:|---:|
| All relations, $n\le4$ | 66,066 | 3,100 | 3,238 | 12 | 0 | 2 |
| Circulants, $n\le8$ | 510 | 330 | 11,298 | 10,164 | 0 | 12 |
| Equivalence types, $n\le11$ | 194 | 2,402 | 1,153,169 | 1,050,920 | 4 | 113 |

Refinement compares realized pair colors on $X$ and $X/E$, starting with membership in the three generators and adjoining the set of color pairs through a witness until stable. The first hits are the empty and universal relations at order four, six nonidentity actors each.
Stirling inversion on twin-free quotients and permutation cycle counts give the totals below for $1\le n\le8$. Independent nonidentity full counts with loops allowed through four are $(0,4,112,7520)$.

| Relations | Labeled inputs | Inputs with reduced hits | Nonidentity reduced actors | Nonidentity full actors |
|---|---:|---:|---:|---:|
| Loops allowed | 18,447,307,092,416,070,162 | 2,336,529,778 | 14,125,835,622 | 31,797,957,757,784,020 |
| Loopless subset | 72,061,993,159,233,605 | 72,639,161 | 442,522,107 | 250,696,055,573,330 |

## B · Majority reversal on the oriented edges of a simplex

Orient every edge of an $(n-1)$-simplex. Put $H=\{v:d^+(v)>d^-(v)\}$ and $L=V\setminus H$, so ties go to $L$. Simultaneously direct every cross edge from $L$ to $H$, preserving internal edges. The sweep concerns tournaments only.

**Law.** Let $\tau$ be the number of steps before first entering a cycle and $m$ its least period. Then $\tau\le\binom n2$. The recurrent states have exactly these forms.
- For $m=2$, two nonempty blocks have all cross edges in one direction. Each block $D$ satisfies $\#D-\lfloor n/2\rfloor\le d_D^+(v)<\lceil n/2\rceil$ at every vertex, precisely the condition for the blocks to exchange roles.
- Otherwise $n$ is odd and $m\mid n$. There are $m$ linearly ordered regular tournaments of size $b=n/m$, with all edges pointing from stronger to weaker blocks. The scores $jb+(b-1)/2$ occur $b$ times each for $0\le j<m$. Moving the weakest $(m+1)/2$ blocks to the top has order $m$.

**Why.** Strong components are totally ordered from weakest to strongest. Scores strictly increase between components, so a step can split a component but never merge any. Without a split it rotates the low prefix to the top. At most $k$ distinct states occur while there are $k$ components. At $k=n$ the transitive state is already periodic, giving $\tau\le\sum_{k<n}k$. A fixed point has $H=\varnothing$ and hence is regular.

On a nonconstant cycle, mark component boundaries on a circle of circumference $n$. For a low prefix of length $s$, let $a,c$ be the sizes of the last low and first high components. Their mean scores $s-(a+1)/2$ and $s+(c-1)/2$ give $2s-a\le n<2s+c$, with left equality possible only for odd $n$.
The new cut is therefore nearest the antipode, breaking ties forward. The distance to the antipode cannot increase since the previous cut is a candidate for the return. On a cycle it is constant. For $m>2$ every move must tie the return and advance past it. Thus each two-step move crosses exactly one component of constant size $2s-n=a$. Equality in the low mean forces regularity. These moves visit every boundary.

**Sharp checks.** Equal halves realize period two for even $n$. For odd $n=2h+1$, blocks of sizes $h,h+1$ work when the larger has no sink. This first happens at five with an edge and a directed triangle. At three the only periods are 1 and 3. Three ordered directed triangles realize period 3 at nine.
The exact maximum tails for $n=1,\ldots,9$ are $(0,0,0,1,2,1,3,2,5)$. Weighting sorted scores by $n!/\prod_d(\#\{v:d^+(v)=d\})!$ gives the following labeled basin counts. Dashes denote zero.

| $n$ | $m=1$ | $m=2$ | $m=3$ | $m=5$ | $m=7$ | $m=9$ |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | — | — | — | — | — |
| 2 | — | 2 | — | — | — | — |
| 3 | 2 | — | 6 | — | — | — |
| 4 | — | 64 | — | — | — | — |
| 5 | 24 | 280 | — | 720 | — | — |
| 6 | — | 32,768 | — | — | — | — |
| 7 | 2,640 | 1,807,232 | — | — | 287,280 | — |
| 8 | — | 268,435,456 | — | — | — | — |
| 9 | 3,230,080 | 68,236,263,936 | 4,609,920 | — | — | 475,372,800 |

## C · Ternary rank controls the 5-primary Smith factors

Let $A$ be the symmetric adjacency operator of a finite simple signed graph, with entries $0,\pm1$ and $\operatorname{rank}_{\mathbb F_3} A\le4$. Delete isolates and identify vertices whose signed neighborhoods agree up to a global sign, keeping one per class. Write $G$ for the reduced support and $\Delta$ for the sum over its triangles of the product of their three signs.

**Computer-assisted law, all orders.** The 5-primary subgroup of $\operatorname{coker}_{\mathbb Z} A$ is $\mathbb Z/5$ exactly when $G\cong K_r$ for $r\in\{4,5,6\}$ and $\Delta=0$, or when $\overline G\cong C_8$. Otherwise it vanishes. Thus the rank drops by one from $\mathbb Q$ to $\mathbb F_5$ in these cases and by zero elsewhere.
The possible torsion exponents, taking 1 for trivial torsion, are $(1,2,3,5,6,9,12,15,18)$. Their respective subset counts are $(11357,720,45920,252,7464,199,180,252,216)$.

**Why.** Sign switching and integral row and column subtraction split off only zero factors. Quotient the ternary form by its radical and extend orthogonally to dimension four. The remaining vertices give distinct isotropic lines, with pairings lifting uniquely to $0,\pm1$ up to switching.
The two nondegenerate form types have 16 and 10 isotropic lines. Exact Smith reduction on all $2^{16}+2^{10}=66,560$ subsets, including repeats across isomorphism types, found respectively 180, 72, 180 and 72 hits at orders 4, 5, 6 and 8. No subset had two factors divisible by 5.
An independent conference tensor and bordered Paley construction recovered the same rank defects by order. The row norm bound gives minors of magnitude at most $3^{16}<2^{31}-1$, so reduction modulo that prime preserves rational rank.

**Sharp failures.** The 72 order-eight hits require the second clause. For example, choose $(i,i),(i,i+1)$ modulo four in the conference tensor. Missing edges join points sharing a row or column, forming an 8-cycle. At ternary rank five, take $K_5$ missing edges $35,45$, with only $12,25$ negative. Its Smith factors $(1,1,1,1,10)$ violate both the exponent list and the support criterion.

The auxiliary census counts labelings and sign switches by weight. Profiles include matrix order. The two nullity columns give sums over all weighted inputs.

| Family | Weighted inputs | Smith profiles | $\mathbb Q$ nullity | $\mathbb F_2$ nullity | With 5-torsion |
|---|---:|---:|---:|---:|---:|
| Skew tournaments through 7 | 2,131,019 | 14 | 2,098,185 | 2,098,185 | 4,608 |
| Signed graphs through 7 | 10,474,761,919 | 239 | 2,253,401,520 | 13,832,918,336 | 1,044,141,760 |
| Circulant, Sylvester and Paley families | 9,856 | 188 | 4,279 | 11,765 | 2,492 |

The rank-six skew search over 14 odd primes recovered maximum order 13 at $p=3$ with 24,240 normalized extensions and 1,313 invertible six-sets in the cyclic witness. The corresponding partial-ovoid maximum in $W(5,3)$ is already in [Ceria et al., Remark 3.13](https://biblio.vub.ac.be/vubirfiles/107605060/partial_ovoids_rev.pdf#page=13).

## Escalation

**Advance C first** to cross-family adversarial review and Phase 2 in Lean 4.37.1. The specific link between ternary rank, signed triangles and 5-torsion is the novelty candidate. Check for prior classifications of the two quadrics and their principal minors. Formalize the reduction and rank-drop certificates first, then certify the Smith exponents separately.
**B ranks second** and offers the shortest structural Lean proof. Test sensitivity to tie handling and incomplete graphs before generalizing. **A ranks third** because the threshold follows from three-variable witness counting. No priority claim or Lean verification is implied.
