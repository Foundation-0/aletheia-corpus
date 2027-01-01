# Wave 2B · Carry words and lifts of alternating products

**A1 and A2 — PROVED_UNIVERSAL.** Only the two constant words stay outside the cycle. Maximize first entry over all other seeds.
**B1 — PROVED_UNIVERSAL** for both stated rings. **B2 — SHARP_BOUNDARY.** The three-pair diagonal fails to determine rank. The block lemma uses a finite proof.

## A · The moving last one

Read units first. Rotate right one bit to get $r$. Put $C=(x\oplus r\oplus(x+r+1))\gg1$ with the sum **untruncated**, and $F(x)=x+(r\oplus C)\pmod{2^n}$.
The XOR isolates incoming carries, so the shift includes overflow as the last outgoing carry. Put $m=n-1$, $L=2\lfloor m/2\rfloor$, $p=L+1$.

**Scan.** For current bit $b$, cyclic next bit $y$ and incoming carries $h,g$ (initially $1,0$), put
$h'=\lfloor(b+y+h)/2\rfloor$, $z=b+(y\oplus h')+g$. Emit $z\bmod2$ and move to $(y,h',\lfloor z/2\rfloor)$.
Substitution gives the complete reduction of reachable triples $bhg$.
Initial $010$ emits 0 and enters $000$ or $110$ according to $y$. Group $000$, $\{011,100\}$, $110$ as states $0,1,2$ respectively.
In state $s$ emit $y\lor[s=1]$ and replace $s$ by $\min(2,\max(0,s+2y-1))$.
Thus an even word stays even. On its length-$m$ tail start at twice the first tail bit, read the remaining bits then a sentinel 0, emitting one bit per read.
An odd word starts in state 2 and reads the remaining bits then a sentinel 1. Both constants are fixed.

**Cycle.** Let $W_a$ be 0 followed by the first $m$ letters of $1^a(01)^\infty$, $0\le a\le L$.
For $a>0$ the scan copies the shifted alternating part (states 2 and 1), giving $W_{a-1}$.
For $a=0$ the initial state 0 makes every following 10 emit 11, giving $W_L=2^p-2$.
The initial runs distinguish all $p$ words.

**Boundary lemma.** Number tail positions from 1. Let $h$ now denote the last 1 position of a nonzero even tail.
After processing that 1 (including initialization if first), its state is 2 or 1. Every read 1 survives one place to the left.
In state 2 the following zeros emit 01 then zeros, so $h$ advances by one if $h<m$, and becomes $m-1$ if $h=m$ (only the sentinel fits).
In state 1 they emit 1 then zeros, so $h$ stalls. This requires $h\ge2$. Thus $h\ge m-1$ is invariant.

Track a chosen 1 leftwards until it reaches position 1. Suppose the segment from it through the last 1 is $1^a(01)^b$, $a\ge1$.
This holds initially for the last 1 itself. While the chosen 1 moves, the shape persists.
Indeed if $a\ge2$ or the chosen 1 has state 2, the segment copies and gains 01, or just a trailing 0 at the boundary, excluded from the segment.
Otherwise $a=1$ and state 1 makes all following 01 pairs emit 11, then the next zero emits 1. The new segment is all ones.
A stall at height $h$ leaves a final 11 since the old last 1 survives and its successor is filled.
Track the first of these two ones. Before the boundary, the next $h-2$ shifts preserve that pair and extend the alternating part.
The resulting leading 11 gives another advance, then the remaining leading 1 starts in state 2 and gives one more.
Thus consecutive stall heights before reaching $m-1$ at least double, starting at 2 or higher.

**Even upper bound.** Start at height $h_0$. At time $h_0-1$ the tracked last 1 has reached the front.
If the boundary region was reached, the tail is now a cycle tail, except possibly $1^m$ for odd $m$, which becomes $1^{m-1}0$ next.
Otherwise the whole segment has form $1^a(01)^b$, now allowing $a=0$.
Until $h=m-1$, positive $a$ changes $(a,b)$ to $(a-1,b+1)$, and $(0,b)$ changes to $(2b,0)$.
So the first hit of $m-1$ in this case gives a cycle tail. For $m\ge3$ at most $\lfloor\log_2(m-2)\rfloor$ stalls precede that hit.
The time in this case is at most $m-1-h_0+\lfloor\log_2(m-2)\rfloor$. The earlier boundary case costs at most $h_0\le m$.

**Sharpness.** Seed 2 starts with $(1,0)$. From $(d,0)$ exactly $d$ advances give $(0,d)$ and one stall gives $(2d,0)$ whenever $2d\le m$, including equality.
Summing $d+1$ over successive powers of two proves $F^{2^j+j-1}(2)=2^{2^j+1}-2$ for $2^j\le m$.
It stalls at exactly the powers of two from 2 through $m-2$ before reaching $m-1$. No cycle tail ends in two zeros.
Thus its first entry for $m\ge3$ is exactly $m-2+\lfloor\log_2(m-2)\rfloor$.

**Odd seeds.** A nonconstant odd word with $d$ initial ones loses exactly one per step until even, since state 2 copies the first zero.
Each step appends a 1 and preserves the shifted final ones. At time $d$ the tail ends in $1^d$.
Track the first of these for $m-d$ steps. The boundary lemma gives entry by $m+(m\bmod2)$.
Seed $2^m-1$ stays odd up to time $m-1$ and then has tail $1^m$, attaining this bound.
This proves uniqueness of the nonconstant cycle and $H(3)=2$. For every $n\ge4$ the two witnesses give exactly
$$H(n)=\max\{2\lfloor n/2\rfloor,\ n+\lfloor\log_2(n-3)\rfloor-3\}.$$

## B1 · Crossed flattening and the two rings

Write $xy=x\otimes y$ for coordinate forms, $J=e_0e_1-e_1e_0$, $E_k=J^{\otimes k}$.
Take $T=E_k+qX$ over $\mathbb Z/q^2$, $q=2,3$, with $X$ over $\mathbb F_q$. Rank counts pure terms in all $2k$ slots.
Crossing odd slots against even slots gives an invertible residue matrix, hence rank at least $2^k$.
At equality the left and right product columns are dual bases under the inverse matrix pairing, by inverting the square factorization.
Explicitly a frame consists of $2^k$ terms of paired projective forms $(a_i,b_i)_{i=1}^k$ with $a_i\ne b_i$.
For every ordered pair of different terms some left form of the first equals the corresponding right form of the second.
Indeed the pairing is the product of determinants $\det(a_i,b_i)$, so these zero and nonzero conditions also suffice by duality.
Lift each projective representative consistently. Cross zeros persist and dividing each term by its own determinant product recovers $E_k$ exactly.
All lifts of this frame therefore give precisely the corrections in the span of its terms and single-slot variations.
This follows by expanding modulo $q^2$ after absorbing scalars into factors. Every variation is available independently and mixed corrections vanish.

**Two pairs.** Each right point covers the other three left points by its row and column, forcing a repeated coordinate.
Say two left points are $(a,c),(a,d)$. The other two have first coordinates different from $a$ and distinct second coordinates by independence modulo $a\otimes V$.
The first two right points have second coordinates $d,c$ respectively. If the remaining left first coordinates differ, each right first coordinate covers at most one of them.
Thus the remaining second coordinates are $c,d$, and we can interchange axes. In either case we obtain
$$\text{left }(a,c),(a,d),(b,e),(b,f),\qquad \text{right }(b,d),(b,c),(a,f),(a,e),$$
where the right points are forced by coverage, and $a\ne b,c\ne d,e\ne f$.
In the first pair's $ab,ba$ blocks the second pair varies freely, since varying either slot of $cd,dc$ together spans all four entries, likewise for $ef,fe$.
The $aa,bb$ blocks independently span $\langle cd,dc,ef,fe\rangle$ by first-pair variations.
On taking quadratics this span contains the whole alternating kernel and maps onto the span of the split products $cd,ef$ (now commutative).

Hence rank four holds exactly when two distinct projective rows of $D(u,v)=X(u,u,v,v)$ lie in a common span of two distinct split quadratics with distinct roots, or likewise for columns.
Indeed evaluate at the dual basis of $a,b$ to isolate those blocks, and a single split product can always be extended to two.
Rank is at most five. Fix independent row representatives $u_1,u_2$ and a column $w$. Choose forms with $l(u_i)=1$, $r(u_i)=D(u_i,w)$ and $s(w)=1$.
Subtract $q\,lrss$. The two rows now vanish at $w$, a plane spanned by two split products sharing that root.

**Binary.** The three split products are the three point indicators. Thus rank four means two zeros in one row or column, exactly $2\cdot3\binom32=18$ maximal spaces.
Rank five means the zeros form a partial matching in $K_{3,3}$. The nine indicator products give independent coordinates, so the $1+9+18+6$ matchings yield $34\cdot2^7=4352$ of $65536$ lifts.

**Ternary.** In the projective plane of quadratics the four squares form a conic $C$ (any three independent by Vandermonde).
The four lines of quadratics vanishing at a given root contain three split points each, and their six intersections are precisely the split points.
Each of the six chords of $C$ contains just one split point (in coordinates $x^2,y^2$ it is $x^2-y^2$).
Any other line outside the four root lines contains at most two split points by intersecting those four lines.
Counting $6\cdot4=24$ split incidences leaves two on each of the remaining three lines. Thus precisely the chords are inadmissible.
Every point lies on a chord and on an admissible line. Indeed the four conic points lie on three chords each, and the three intersections of opposite chord pairs are distinct off the conic.
The six remaining chord incidences are at six distinct points since only opposite chords can meet off the conic.

Failure forces all four rows nonzero and projectively distinct, with every joining line a chord.
The coefficient matrix of $D$ maps the input Veronese points $[s^2:st:t^2]$ to these rows and must be invertible.
Otherwise a projective kernel point lies on an input chord (the input conic differs only by coordinate scaling), collapsing its endpoints.
Thus the six image chords are distinct and exhaust the chords of $C$. Their triple intersections force the images to be exactly $C$.
Every permutation of four points is induced by $\mathrm{PGL}_2(3)$ (faithful of order 24), and four points with no three collinear determine a projectivity by fixing a basis and its sum.
Hence $D=\lambda(u^tMv)^2$ with $M$ invertible and $\lambda\ne0$. Conversely such squares fail in both directions.
There are $24\cdot2=48$ failing coefficient patterns among $3^9=19683$, each with $3^7$ lifts.

## B2 · Equal marks, ranks eight and nine

Put $A=e_0e_1,B=e_1e_0$. For binary corrections $X=A\otimes U+B\otimes V$, rank eight is equivalent to rank four for both $E_2+2U,E_2+2V$.
Sufficiency follows by multiplying the two decompositions by $A,-B$ and adding. Here is the finite proof of necessity implemented by six_way.
Enumerate the $6^3$ ordered-pair triples as vertices. Join mutually compatible vertices by the two directed determinant tests above.
Selecting each next vertex in increasing order and intersecting the remaining pool with its higher neighbors visits every eight-clique once. There are 17,793.
For each frame eliminate the 00 and 11 first-pair blocks first in its binary variation generators. The rows left with those blocks zero span the full intersection with our family, since pivot rows have independent outer projections.
For each of 01 and 10, contract the original terms at those coordinates and discard zeros and the first pair.
The verifier checks the survivors are one of the 45 lower frames and **every** corresponding projection of an intersection basis row reduces to zero against its lower variation basis.
Linearity proves necessity for every $U,V$. The reverse inclusions are also checked for all $45^2$ ordered joins.
The reported support counts diagonal positions accessible by some variation, equivalently at most one factor vanishes there in some term.

Set $P=A\otimes e_0e_0$, $Q=e_0e_0+A+e_1e_1$, $S=Q\otimes Q$.
Take $T_8,T_9$ with respective block corrections $(P,0)$ and $(P+S,S)$.
The difference in corrections is $J\otimes S$ modulo two, invisible on paired diagonals.
The common diagonal is $u_0u_1v_0v_1w_0^2$, nonzero at exactly two of 27 points, hence 25 identical marks.
The diagonal of $S$ is everywhere one. That of $P$ has two ones in one row, so $P+S$ has two zeros there.
By B1 the blocks for $T_8$ both pass, while the second for $T_9$ fails. Subtracting the single pure term $2B\otimes P$ leaves two passing $P+S$ blocks. This proves the exact ranks.

## Novelty and Phase 2

**N0** for carry arithmetic, dual bases and first-order expansion. **N1** for adapting product bases to crossed duality, related to [McNulty, Pammer and Weigert](https://arxiv.org/abs/1510.08085).
**Provisional N2** for the sharp carry law, lift classifications and separation. A limited search established neither priority nor a general conjugacy classification.
**Lean 4** is pending. Use finite words and induction on the tracked position for A, matrix duality and finite projective incidence for B1, then certified clique recursion and binary elimination for B2. The Python replay remains outside the Lean kernel.

## Exact replay

SHA-256 `4ffb25b2a9fcd7ff190e24b70b2ca87c6fe77e839d21a639c3a56979ae6d4d96` for `verify_wave2b_proofs.py`. Running it with `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error` gave exit 0 and identical output.

```text
A  all words n=3..16, checkpoints at 144 widths through 4099
B1  45 frames, 18 maximal spaces, 4352/65536 fail by matching size [(0, 128), (1, 1152), (2, 2304), (3, 768)]
B1/F3  396 frames, 84 maximal spaces, 48/19683 fail, line counts q=3,5,7,11
B2  17793 frames, 5832 attain support 17, 2025 block joins
    equal 25 marks, rank-8 frame counts for T8, T9, repaired T9 [3977, 0, 168]
PASS
```
