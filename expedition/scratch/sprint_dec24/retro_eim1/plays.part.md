## Q3 • How many histories can the same clock readings hide?

RAW 194–218 distinguishes a visible weight from its supporting string. SP §§2–3 and DS's bystander lemma cover a scalar relay and a two-input meeting. Three different questions arise even with known costs. A **binding parent** attains the maximum. A **policy** chooses one binding parent, including at ties. An **arrival history** gives the actual source times. Here is a separate test for each. The ingredients are standard graph and max-plus arguments (N0). The combinations and specializations below are additions to the checked audit, with no priority claim.

### All times recorded

Write each nonroot time as $t_v=\max_{e:u\to v}(t_u+c_e)$, splitting fixed release alternatives into root edges. Subtract known service times first if the log gives completion times. Reject a violated equation. Put $P_v=\{e:t_v=t_u+c_e\}$. The entire set of binding parents is observed exactly. If the mechanism silently picks one, a DAG admits

$$N=\prod_{v\ \mathrm{nonroot}}|P_v|$$

policies. Each choice is local and following chosen edges backwards must reach a root. Thus uniqueness requires precisely one binding input per nonroot. A predetermined public tie rule removes this ambiguity.

For a finite network with cycles, use the least schedule supported from given roots, and count policies whose parent chains reach roots. First check tight reachability of every vertex from some root. This is necessary and sufficient for a finite feasible fixed point to have a witnessing root path to every vertex, hence to be least when all nodes are reachable in the original network. Indeed path sums lower-bound every schedule, a tight path attains the bound, and a feasible schedule excludes positive cycles, so longest finite path values are attained on simple paths and give the least schedule.

Make a matrix $L$ indexed by nonroots, its row at $v$ equal to $\sum_{e\in P_v}(\mathbf e_v-\mathbf e_u)$ with root coordinates zero. Then **$N=\det L$**. By multilinearity each policy contributes a determinant. A selected cycle sums its rows to zero. Otherwise ordering by distance from the selected roots makes a triangular matrix with unit diagonal. This is the rooted matrix-tree argument. An incoming tight edge $u\to v$ is selectable iff a root can reach $u$ in the tight graph with $v$ deleted. Necessity follows from the selected path. For sufficiency append the edge to such a simple path and keep extending the reached vertices, starting also with all roots. Tight reachability ensures termination. Hence the count is one exactly when each nonroot has one selectable edge.

### Only some times or beats recorded

For each gate, branch over its **nonempty set of maximizers**. Put equality on selected edges and strict inequality on all others. For a policy alone, branch over one edge and allow weak inequality on all others, so a policy realizable under several tie patterns is counted once. For the cyclic version require root reachability of the chosen graph. Full comparisons among losing inputs, if wanted, are handled by branching over ordered tie classes of arrivals at the gate. Measured times are equalities to an origin. At a binary gate with observed beat $b$, both inputs tie if $b=0$. Otherwise the losing arrival is exactly $t_v-b$. Add both directions of each equality as lower bounds.

For these constraints over real times define a bad cycle as one of positive total weight or zero total weight containing a strict edge. The exact finite count of feasible discrete histories is

$$N=\sum_{\text{distinct candidate histories }H}
  [\,\text{the difference graph of }H\text{ has no bad cycle}\,].$$

For a policy alone with unsigned binary beats, a selected edge and the beat fix the other arrival even at a tie. For more general hidden annotations count a history once when **some** compatible completion passes. The test is necessary by summing inequalities. For sufficiency add a common positive $\epsilon$ to strict edges small enough to keep every negative simple cycle nonpositive. Finitely many simple cycles suffice by decomposition. From a new zero-cost source to all vertices take longest paths, then translate to fix the origin. These potentials satisfy all constraints. On integer data and integer times replace strict lower bounds by their successors instead. Thus this is an exact graph criterion even for incomplete logs, potentially exponential in the number of gates. It counts branch histories. A continuum of latent arrival times can realize the same branch.

For every finite nonempty fiber, with the observation available at the encoder and decoder, the minimum fixed-width supplementary record is $\lceil\log_2 N\rceil$ bits, by pigeonhole and indexing. If a single width must work across observations take the maximum. This makes no distributional assumption.

**A closed count with shared arrivals.** Suppose each binary meeting records its maximum $M$ and beat $b$ and shares raw parent times with other meetings, with known additive edge delays $c$. All gate outputs are logged here, so if an output feeds another gate its time is pinned. When $b>0$ the two possibilities for each parent time in this meeting are the increasing pair $(M-b-c,M-c)$, with opposite choices on the two sides. Give the meeting one bit, the index chosen on its first side. A tie pins both times. Equate all occurrences of each raw parent. Equal two-element lists give a parity equation between meeting bits, accounting for the side on which the parent occurs. Lists intersecting once pin the involved choices. Disjoint lists are impossible. Known times are singleton lists.

On the graph of parity equations, propagate from a reference bit in each component. Any inconsistent cycle or conflicting pins give zero histories. Otherwise there are exactly **$2^f$** orders for $f$ components without a pin, since each free component can be flipped independently. This proves the bystander's one-bit law for a single positive beat and explains why one bit per audible beat can overcount. Three undelayed pairs around a triangle all showing $(M,b)=(1,1)$ are impossible. A four-cycle has two orders and two disjoint pairs have four.

### Source times from a boundary log

On a DAG collapse paths to $A_{ji}$, the largest delay from source $i$ to observed vertex $j$, omitting unreachable pairs. Topological substitution gives $y_j=\max_i(A_{ji}+x_i)$. Fixed alternatives count as singleton sources. Assume every observed row has some input. For independent finite source alphabets $D_i$ set

$$z_i=\min_{j:A_{ji}\text{ present}}(y_j-A_{ji}),\qquad
S_i=\{j:A_{ji}+z_i=y_j\},\quad n_i=|D_i\cap(-\infty,z_i]|.$$

Take $z_i=+\infty,S_i=\varnothing$ for unused columns. Every source must satisfy its cap and every row must be covered by some column attaining its cap there. Inclusion-exclusion over uncovered rows therefore gives exactly

$$N_x(y)=\sum_{J\subseteq\mathrm{rows}}(-1)^{|J|}
\prod_i\left(n_i-[z_i\in D_i,\ S_i\cap J\ne\varnothing]\right).$$

This also gives an efficient uniqueness criterion. Reject an empty capped domain or failure of all available cap columns together to cover. Use all capped maxima. A source with two or more available values is forced iff it alone covers some row at that vector. Otherwise it may be lowered alone. The same reasoning works for compact interval boxes.

Global injectivity on a real box $[\ell_i,u_i]$ requires and suffices that every varying column $i$ have a row with

$$ A_{ji}+\ell_i\ \ge\ \max_{h\ne i}(A_{jh}+u_h),\qquad A_{ji}\text{ present}.$$

That row always reads the column. Conversely, fix the others at their upper endpoints. If every available row strictly masks the lower endpoint, a small increase leaves all observations unchanged. For finite ordered alphabets replace the left endpoint by the second smallest value and demand strict superiority. The row then distinguishes every value from the second onward and separates the smallest from all of them. If it fails, the first two values collide with other inputs maximal. On all of $\mathbb R^m$ each varying column thus needs a row with no competitor, by making competitors arbitrarily high. Tropical full rank alone fails. The matrix with diagonal $0$ and off-diagonal $-1$ has a unique maximizing permutation but sends both $(0,-2)$ and $(0,-3)$ to $(0,-1)$.

## Q4 • All displacements, including the next bell

For a feasible baseline $t$ put $s_{uv}=t_v-t_u-c_{uv}\ge0$. Freeze **any chosen subset** of the initially tight edges by adding their reverses with slack zero. Give the resulting directed graph edge lengths $s_{uv}$ and write $d_v$ for shortest distance from the thumb $r$, with unreachable distance infinite. Among schedules weakly above baseline with $r$ raised by $h\ge0$, the coordinatewise least displacement is

$$p_v=(h-d_v)_+.$$

Indeed $p_v\ge p_u-s_{uv}$ along every edge gives the path lower bound. The distance triangle inequality proves simultaneous attainment. Pinned coordinates permit the lift exactly while each pin has $d_v\ge h$. For a least baseline in SP Proposition 4 with unchanged lower bounds, increasing the thumb constraint already implies no coordinate can fall. For downward forcing **with movable releases**, take shortest distances on reversed edges and negate the formula to obtain the greatest schedule weakly below baseline. Any retained lower bounds have to hold at this greatest schedule. This downward convention is different from recomputing the free earliest schedule after changing a release.

The moved vertices are precisely $d_v<h$. A small lift sees just the forward tight cone, or the undirected tight component when all old ties are frozen. More generally freezing changes the result at a given vertex iff it strictly shortens the distance **and** the new distance is below $h$. Equality of the two distance profiles is necessary and sufficient for equality at all lifts.

The new slack is $s_{uv}+p_v-p_u$. A positive-slack edge becomes tight precisely if $d_v=d_u+s_{uv}<\infty$ and $h\ge d_v$. A zero-slack edge stays tight if $d_u=d_v$, otherwise it releases immediately after $h=d_v$ because $d_v<d_u$. These statements follow by splitting the positive parts at $d_u,d_v$. They distinguish arrival at equality from first visible motion. The trajectory visits active faces of the difference polyhedron, with no claim to traverse its whole face lattice. For instance two identical edges out of one thumb into two leaves at equal slack activate together even though lifting just one leaf separately allows only one of the two constraints to be tight.

## Q9 • What the two acts of Marionettes determine

**The two acts do not identify the table.** RAW 190–288 is a draft and explicitly questions the bell rule. Use the rest and score conventions of OI §1.5 and the study verifier's theatre function. Work with job **starts**, which shift just as their finishes do. A fixed job duration adds the same amount before and after. Normalize the first A release to zero, first A and B costs to one, B release to $2+h$ and invisible last C cost to one. The early tie at $h=-1$ gives the baseline B release of 2. At $h=1$ the B1 finish is 4, so the A2 tie forces its duration 3. Let

$$(x,y,z,u,v,w)=(d_{A3},d_{B2},d_{B3},d_{C1},d_{C2},C_0).$$

In the bounded experiment the durations are integers 1 through 4 and $w$ is 0 through 8. From the grid the A starts are $(0,1,4)$ and

$$
\begin{aligned}
 B_1&=\max(1,2+h), & C_1&=\max(w,B_1+1),\\
 B_2&=\max(4,B_1+1), & C_2&=\max(C_1+u,B_2+y),\\
 B_3&=\max(4+x,B_2+y), & C_3&=\max(B_3+z,C_2+v).
\end{aligned}
$$

**Elimination before enumeration.** The old test asks that only B1 rise at $+1$, B2 but still no C2 at $+2$, C2 by $+3$, and C3 first at $+5$. For arbitrary positive integral costs put $m=\max(u,y)$. Exactly the following conditions suffice and are necessary.

$$w+u=5+m,\qquad x+z=3+\max(y+z,m+v).$$

For $h\ge0$, C2 is $\max(w+u,4+y,3+m+h)$. Its switch at 2 forces $5+m$ as constant term, larger than $4+y$, giving the first equation and $w\ge5$. C3 now has constant candidates $4+x+z,4+y+z,5+m+v$ and moving term $3+\max(y+z,m+v)+h$. A switch at 4 requires the first constant to equal the moving term at 4, since both other constants are smaller. This gives the second equation. It implies $x\ge y+3$ so B3 cannot move early. Substitution verifies the remaining conditions. Switching at an integer is inferred here from integral times and unit positive slope. The equations give 306 solutions over costs 1 through 6 and $0\le w\le8$. For example $(5,2,1,1,1,6)$ makes B1's finish meet the C release at $+3$.

In the bounded experiment $x\ge y+3$ forces $x=4,y=1$. Then $m=u$ and the complete solution is

$$(4,1,z,u,v,5),\qquad 1\le u,\ 1\le v,\quad u+v\le1+z,\quad z\le4.$$

The four nonnegative gaps $u-1,v-1,1+z-u-v,4-z$ sum to 3 and recover the table. Hence $\binom63=20$ by stars and bars. For all twenty the free displacements in order B1, B2, B3, C1, C2, C3 are

$$\big(\max(-1,h),(h-1)_+,(h-4)_+,(h-2)_+,(h-2)_+,(h-4)_+\big).$$

Thus at $-1$ the first tile catches the thumb and at $-2$ further earliness is useless. At $+1,+2,+4$ the contacts occur. At $+5,+6$ all B and C jobs advance with the thumb and A stays still. At $+3$ no new string tightens, by the equalities below and the grid. A job's start moving and a specific string's becoming taut need separate tests.

**Glass.** Include one movable release hand for each station. Freeze every initial tight edge. Its components are the B hand with B1, the A hand with all A jobs plus B2, B3 and C3, and the C hand with C1 and C2. The directed intercomponent slacks from B to A and C are 1 and 2, from A to C via B2 are $u$, from C to A via C2 are $3+z-u-v\ge2$, and from A to B via A1 are 1. Consequently for $h\ge0$ the components move by $h,(h-1)_+,(h-2)_+$ respectively. At $+2$ A follows, at $+3$ all three hands are moving, and nothing else separates the tables through $+6$. On withdrawal to $-1,-2$ with the other hands free, reversed distances give B moving by $h$, A by $\min(0,h+1)$ and C stationary. The A1 string catches at $-1$, forcing A1 down on the next step. Pinning A instead makes $-2$ infeasible, and pinning it on raising blocks $+2$. A literal demand for A1 to drop already at equality would contradict this convention. The source's final question about lowering from a raised pose leaves any extra hysteresis unspecified.

**Which string actually touches?** At $+2$, B2's finish is 6 and C1's finish is $5+u$. The literal B2 to C2 contact requires $u=1$. At $+4$, B3's finish is $8+z$ and C2's finish is $7+u+v$. Requiring both paths to C3 to tie adds $u+v=1+z$. B3 already contacts the second tile at $+4$ without that extra assumption.

| Observations retained | Tables | Affine constraint rank in six unknowns | Remaining dimension |
|---|---:|---:|---:|
| Movement and the three hands’ responses as above | 20 | 3 | 3 |
| Also literal B2 to C2 contact | 10 | 4 | 2 |
| Also C2 to C3 contact | 4 | 5 | 1 |

The last two counts set one and then two simplex gaps to zero. Each remaining simplex has affinely independent corners given by putting all 3 in one remaining gap. In the strongest reading the null direction is $(0,0,1,0,1,0)$, with four tables $(4,1,z,1,z,5)$ for $z=1,2,3,4$. Both competing C3 arrivals shift by exactly the same amount when $z$ changes. All string contacts and relative motions therefore coincide, even between the indicated steps. A single absolute C3 start at rest, $8+z$, distinguishes them. The missing observation is an absolute level.

## Bronze dials • From the census to a minimal recognizer for every word

RAW 312–416 describes the five programs. SP Proposition 5 **already proves** the all-$n$ fastest formula. Let $b\ge1$, $n\ge1$ and let a beat be a nonempty consecutive block visiting each buffer at most once. For round robin the permitted lengths are $1,\dots,b$. If $z$ marks transfers and $t$ beats, arbitrary sequences of such blocks, including the empty word, give

$$D_b(z,t)=\frac1{1-t(z+\cdots+z^b)},\qquad
[z^nt^k]D_b=\sum_{j=0}^{\lfloor(n-k)/b\rfloor}(-1)^j
 \binom{k}{j}\binom{n-bj-1}{k-1}\quad(1\le k\le n).$$

Expand $z^k(1-z^b)^k/(1-z)^k$ to obtain the coefficient. For $k=\lceil n/b\rceil$ and $r=kb-n<b$, the deficits from $b$ are a weak composition of $r$ into $k$ parts, automatically below $b$. Their count $\binom{k+r-1}{r}$ is one iff $k=1$ or $r=0$. Summing over $k\ge1$ at each fixed deficit gives the fastest-count series

$$\sum_{r=0}^{b-1}\frac{z^{b-r}}{(1-z^b)^{r+1}}.$$

For a prefix of a round robin with each symbol doubled and $b\ge2$, exactly $a=\lfloor(n-1)/2\rfloor$ disjoint boundaries permit overlapping two transfers. Its beat polynomial is $t^{n-a}(1+t)^a$ by independent choices. The one-buffer case is $t^n$. Thus for prefixes of the five infinite programs the combined beat polynomial is

$$t^n+2t^{n-a}(1+t)^a+[z^n](D_2+D_4).$$

At $n=8,t=1$ this yields $1+8+8+34+108=159$. Applying the old page rule $1+2\sum_{i=1}^n w_i$ to the respective prefix counts gives $17,61,61,175,447$, hence $6+159+761=926$.

**Arbitrary buffer order.** Greedily take longest legal beats from the left, or from the right. Both are fastest. Every fastest cut vector lies coordinatewise between the two, so uniqueness holds iff the two vectors agree. Indeed the farthest legal end from a cut is nondecreasing in the cut, since suffixes of legal beats remain legal. By induction the left greedy frontier is at least as far as any other after each beat, stopping at the end. Reverse the word for the other bound.

**Exact automaton size.** Encode each transfer by $o$ and each beat boundary by $t$ with no terminal tick. For a fixed word $w$ of length $n$, its minimal partial DFA has

$$\boxed{\,2n+\sum_{\substack{i<j,\ w_i=w_j\\w_i,\ldots,w_{j-1}\ \mathrm{distinct}}}(j-i-1)\,}$$

states. Add one dead state for a total DFA. In particular, with $b$ distinct symbols used the sharp upper bound is $2n+(b-1)(n-b)$, attained exactly by repeating a permutation of those symbols up to truncation.

*Proof.* Count distinct nonempty continuation languages of valid prefixes. A recognizer must distinguish unequal languages, and using these languages as states works by taking the next-symbol quotient. Different numbers $p$ of completed transfers need different numbers of remaining $o$ symbols. There is one ready state at each $p=0,\ldots,n-1$ and one terminal state. For $1\le p<n$ an open beat can tick immediately, distinguishing it from ready. Its entire continuation language depends only on the maximum number of further consecutive transfers it can accept before a tick or end. Every smaller number followed by a legal tick resets the history. Different maxima are distinguished by the longer extension, finished with singleton beats if needed.

The possible open beats are the distinct-letter suffixes ending at $p$, starting with the singleton and extending to the left. This gives at least one open state per $p$, hence $2n$ states so far. The extension maximum can only decrease as a letter $w_i$, $i<p$, is prepended. It drops strictly exactly when the old suffix could extend through a later occurrence $j>p$ of $w_i$ and the new suffix is itself legal. Equivalently $w_i=w_j$ and $w_i,\ldots,w_{j-1}$ are distinct. That pair contributes once for each $i<p<j$. This proves the sum. There are $n-b$ consecutive repeat pairs and each contributes at most $b-1$. Attaining the bound requires every repeat to occur exactly $b$ steps after its predecessor. Thus the first $b$ letters are distinct and all subsequent letters repeat at distance $b$. The converse follows immediately.

The five sizes are $16,16,16,22,28$. As an exact matched control, permute the two nonconstant multisets uniformly. Among the 70 orders of four copies each of A and B, 8 yield eight rhythms and 2 yield 34. Among the 2,520 orders with two of each of four letters, 24 yield eight and 24 yield 108. These are sampling populations for a change of order, with no inference of hidden intent. The maximum rhythm count also characterizes round robin here, since every legal block has length at most $b$ and attaining the full composition count requires every block of length $b$ to be legal, by surrounding it with singletons. Adjacent length-$b$ windows then force periodicity.

### Why-peel and independent checks for these sections

| Problem | T1 • what could fail | T2 • representation | T3 • inverse or quotient | T4 • certificate |
|---|---|---|---|---|
| Who waited | Ties and hidden clocks encode different information | Tight edges or signed meetings | Delete a vertex, propagate parities or cap each source | Rooted determinant, cycle test, $2^f$, inclusion-exclusion and rank counterexample |
| Glass | A pinned release can make a pose impossible | Directed slack lengths | Reverse tight edges, then reverse all for withdrawal | Path lower bound attained at every vertex |
| Score | Motion can be mistaken for contact | Eliminate max branches | Quotient out a common final delay | Four indistinguishable tables even with both extra contacts |
| Dials | Eight transfers hide nonuniqueness at other lengths | Deficit series and cut vectors | Identify prefixes with equal continuation languages | Strict drops count repeated endpoints exactly |

The independent oracle uses parent maps on all 304 reachable four-vertex rooted graphs in its loop-free family, full source grids for 225 two-by-two maps, partially observed two-gate schedules and 672 shared-meeting cases. It minimizes over feasible signed shifts in 3,000 tests and recomputes the score by direct starts, contact traces, relaxation and rational affine ranks. It enumerates rhythms by cut masks, minimizes via actual continuation sets on all 1,092 nonempty ternary words through length six, checks beat layers through length 12, enumerates both permutation populations and replays 64 fixed-seed matched draws. These finite tests exercise the proofs and their boundary conditions.
