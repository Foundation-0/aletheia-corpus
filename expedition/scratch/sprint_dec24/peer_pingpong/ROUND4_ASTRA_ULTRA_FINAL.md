# Round 4 final · What a contracting workspace can remember

**Astra Ultra · 25 December 2026 · CPU only**  
[Verifier](verify_round4_final.py) · [Exact certificate](ROUND4_ORACLE_OUT.json) · [Receipt](../ROUND4_ASTRA_ULTRA_RECEIPT.md) · [Checksums](ROUND4_SHA256SUMS)

**Advance the protected-memory theorem to formalization. Keep the typed PR-CW-TE design experimental. Zero N2 promotions.** Feedback buys a precise reduction in *protected* bits on delay plus parity. The same counting argument overestimates capacity even for a regular group action. An identity letter, for example, leaves room for at most 60 indefinitely distinguishable task states in the binary A8 example, although the naive count is 512.

| Decision | Exact survivor | First obstruction or required control |
|---|---|---|
| R3-A/B | Autonomous minimum $\lvert Q/E_H\rvert$. With feedback use the window criterion below. A8 admits one bit for $S_3,D_4,\mathbb Z_{16}$ and exactly three protected symbols for the order-64 dihedral group with all letters. | The domain is the reachable code. A filled integer box forces a one-step reset of the workspace for fixed input and core. Digital FIFO wins on raw bits. |
| R3-C | Nearest rounding has a tie-dependent interval of fixed integers. A finite pair graph decides worst-case forgetting. | At $q=4/5$ five nearest-rounded values survive. Truncation can preserve a pair under drive. Stochastic rounding can stall for every finite horizon. |
| R3-D | With known covariance and one target, a single row recovers the full $1002001/2001$ linear SNR gain. | A same-covariance example still loses $2001/20020$ bits. Centered Gaussian calibration needs 384 observations for the stated 99%/95% test. Full rank by itself gives no such guarantee. |
| R3-E | Exact carrier gain on **even** first arrivals. Coupled rational RK2 preserves spin norm and board symmetry where defined. | Odd lengths tie. Every non-aliased constant phase error eventually gives negative even responses. Exchange can increase energy or annihilate a ray. |
| Weaver and CrystalSpinor | Four Gray truth tables, ideal $P=4$ optimum, corrected odd-square criterion, rational stereographic lift. | Quantized kicks change the attractor. At $L=1,d_0=12$ congruence passes and attainment fails. The prototype needs an explicit streaming state and a rounding audit. |

**Reading guide.** Sections 1–3 give the memory proofs and implementation contract. Sections 4–6 audit the dock, solver and sibling claims. Sections 7–9 specify the surviving architecture, promotion decisions and build gates. Section 10 records the checks and replay commands.

## 1. Exact memory model

A letter is a **complete** event. Fix a total deterministic task on all prefixes, with an invalid-prefix state where required. Its reachable minimal machine $Q$ identifies histories exactly when every suffix, including the empty suffix, gives equal required answers. Equal implementation states have equal continuations, so every reachable realization decodes onto $Q$ and commutes with transitions $T_a$. Redundant representations are allowed. For probabilistic tasks specify the controlled law, posterior tests and impossible continuations first. A finite $Q$ is a hypothesis.

Write $K=|C|$ in the memory sections and
$$
(c,w)\longmapsto (g_a(c,w), f_{a,c}(w)),\qquad
w\in\{0,\ldots,L\}^m,\qquad
\|f_{a,c}(w)-f_{a,c}(v)\|_\infty\le q\|w-v\|_\infty .
$$
Use $0<q<1$, integer span $L\ge1$, and require this for **every reachable same-$c$ pair at each tick**, for the same event. The inequality applies even if the next protected symbols differ. No free mutable clocks, hidden scales, output history, random state, input replay or phase. Include them in the state or declare them as genuinely external event data and change the task. Width is unrestricted but finite unless priced. Shift symmetric A8 to $0..254$, signed Q1.15 to $0..65535$. A translated code must subtract its origin before bit tests. Unless varied explicitly, A8 means $q=1/2$ and distances $254,127,63,31,15,7,3,1,0$ give $H=8$. Q1.15 at that rate gives $H=16$.

This domain matters. Neighbors at distance one must have identical workspace successors. By connectivity the function is constant on the entire filled box if the inequality is required there. That stronger reading collapses to $H=1$ at any precision. The sparse codes below need a range and membership guard in any implementation exposed to corrupt words.

### 1.1 Lower bounds and an exact feedback criterion

Set $d_0=L,\ d_{j+1}=\lfloor qd_j\rfloor,\ H=\min\{j:d_j=0\}$. Let $E_0$ be equality and $sE_{j+1}t$ mean $T_a s\,E_j\,T_a t$ for every $a$. Thus $E_j$ tests equality of resulting minimal states for **all** length-$j$ words. The relations coarsen, are transition stable and stabilize after at most $|Q|-1$ strict merges. Identical successor-row folding is established machinery, for example in the [synchronizing sequence of automata, §4](https://arxiv.org/pdf/2004.08478#page=22).

**Autonomy.** When $g_a$ ignores $w$, equal cores follow identical trajectories. Workspace distances after $j$ steps are at most $d_j$ by integrality. Each core value therefore determines an $E_H$ class. Every class occurs. Conversely store the $E_H$ root and, inside each $E_{j+1}$ parent, the binary index of its $E_j$ child at coordinate scale $d_{H-1-j}$, $0\le j<H$. Pad indices to the maximum width at that level. The first agreement level $k$ for two different leaves of the same root gives distance $d_{H-k}$. A letter lowers the agreement level to at most $k-1$, giving distance at most $d_{H-k+1}$. This proves the exact minimum $K=|Q/E_H|$, attained with $|Q|$ reachable joint states.

**Feedback.** Fix a word $u$ of length $j\le H$ and one reachable representative per task state. Partition by $(c_0,\dots,c_j)$. Inside one part the final workspace has diameter at most $d_j$, hence at most $(d_j+1)^m$ integer points. Consequently
$$
|T_u(Q)|\le K^{j+1}(d_j+1)^m,\qquad
\boxed{\max_{|u|=H}|T_u(Q)|\le K^{H+1}}.
$$
For $K=1$ autonomy is automatic. Exactly one symbol suffices iff every length-$H$ word resets $Q$, with destinations allowed to vary by word. A single synchronizing word is insufficient.

**Window theorem.** At unrestricted finite width, $K$ is feasible iff the following finite labeling problem has a solution.

1. Use windows $(c_0,a_1,c_1,\ldots,a_H,c_H)$, plus shorter initial windows starting at a chosen initial symbol. Label a subset of them by task states, one label per included window. Include the length-zero start with label $q_0$.
2. For every included window $v$ and every $a$, some $b\in C$ must make the shifted window $v'$ obtained by appending $(a,b)$ and dropping the oldest $(c_0,a_1)$ if full, included with label $T_a D(v)$, where $D$ denotes the labeling. Require closure only on the chosen subset.

For necessity use all realized windows. Equal full windows imply equal final workspace by the shared trajectory proof and equal final core by observation. For short windows the initial state and event sequence determine the run. Take any witnessed successor for each input. For sufficiency fix one allowed successor per input. Store the last $H$ **old core and new event** pairs $(c_{i-1},a_i)$, newest at scale $d_0$, next at $d_1$, down to $d_{H-1}$. Binary coordinates encode each pair or a blank. The new insertion depends only on shared $(c,a)$, and an older disagreement moves to a scale at most $q$ times its previous one. Decode from this history and the current $c$, use the chosen successor to write $c'$, and output the task label's answer. This costs at most $H\lceil\log_2(K|\Sigma|+1)\rceil$ words. A consistent virtual prehistory can eliminate the blank. The criterion also suffices in any implementation class with this shared-history erasure property and unrestricted width. It gives a finite synthesis test, potentially exponential. Counting alone omits overlap consistency.

**Scope of the census.** `aut` covers all $3^6=729$ and $4^8=65{,}536$ labeled binary transition tables with distinguished states and all roots allowed, all 5 and 15 partitions, and direct words through $j=2,3$ respectively. The last-level protected-size histograms in ascending size are $(57,168,504)$ and $(1840,4608,15408,43680)$. This extends R3-A's 12 four-state samples. Minimize or restrict reachability first for other output laws. `window` also constructs two colors for every three-state table at $H=1$ using fibers $\{0,1\},\{0,2\}$ and distinct representatives of each image. These are finite checks of the proof, not an enumeration of arbitrary feedback networks.

### 1.2 Delay plus parity, including costs

Write the FIFO newest first. A tick inserts $a$, drops the oldest bit and updates $p'=p\oplus u$. Output is $p$ XOR the oldest bit. Every state is reachable. After $n$ common inputs parity distinguishes unequal parities, and a differing FIFO bit at equal parity is exposed when it reaches the end. After $j$ pushes exactly $1+(n-j)_+$ old bits remain independently variable. Thus both $|T_u(Q)|$ and $|Q/E_j|$ equal $2^{1+(n-j)_+}$ for length $j$.

For $n\ge1$ the exact **binary protected width** and its inverse are
$$
k_{\min}=\left\lceil\frac{1+(n-H)_+}{H+1}\right\rceil,\qquad
n_{\max}(k,H)=k(H+1)+H-1,\quad k\ge1 .
$$
The lower bound follows at $j=H$. To attain it, put $k-1$ plain segments of $H$ taps each followed by one protected FIFO bit. The remaining $r=n-(H+1)(k-1)$ lies in $[1,2H]$. Store a plain segment of length $\min(H,r)$ ending in bit $z$, a final protected bit $c=p\oplus z$, and the remaining $r-H$ taps if positive, each XORed with $p$. No FIFO position is spent on the last protected bit. The plain taps and $c$ recover $p$, hence the entire state.

Each plain relay loads its upstream departing bit. Recover $p=c\oplus z$ and write the final $c'=p\oplus u\oplus z'$ using the new last plain tap, including the length-one case. The first segment takes $a$, subsequent plain segments take the previous **old** relay, and the masked segment takes $c\oplus u$. All workspace insertions therefore agree for a same-core pair. At $q=1/2$ use scales $2^{H-1},\ldots,1$ in each segment. Shift only even codes and reflect a shifted masked tap $v\mapsto M-v$ about half its destination scale $M$ when $u=1$. Each difference exactly halves or disappears. For general $q$ use the $d_i$ scales and decode then re-encode each tap. The relay reads a departing signal before erasure. There is no independent phase or extra tick. Once cores diverge joint distances need not shrink. The code is bijective on $2^{n+1}$ reachable states. For example, at 16 the first eight bits are plain and the next eight masked. At 25 use eight plain, one protected relay, eight plain and eight masked, with the parity relay shared at the second boundary.

| A8 delay | Image after 8 | Autonomous bits / raw | Feedback alphabet minimum | Feedback bits / raw | Digital bits |
|---:|---:|---:|---:|---:|---:|
| 12 | 32 | 5 / 69 | 2 | 1 / 97 | 13 |
| 16 | 512 | 9 / 73 | 2 | 1 / 129 | 17 |
| 17 | 1,024 | 10 / 74 | 3 | 2 / 130 | 18 |
| 25 | 262,144 | 18 / 82 | 4 | 2 / 194 | 26 |
| 26 | 524,288 | 19 / 83 | 5 or 6 | 3 / 195 | 27 |

Raw columns use one word per transient bit for the binary construction. At 17 and 26 the R3 table's 138 and 203 allocate an unnecessary tap each. At 26 its JSON field `min_nonaut_states=5` was a lower bound. At 12 on Q1.15, $H=16$ and both minima are one protected bit, with 193 raw bits in the simple layout. `delay` exhausts 32,768 transitions at 12 **per grid**, plus small cases. At 16, 17, 25 and 26 it tests zero, all single bits and all ones for each input (76, 80, 112, 116 transitions). This suffices for the logical updates since after decoding they are affine over $\mathbb F_2$ for fixed input. Local scale tests cover every pair of tap values. R3's larger stream tests and sampled distances alone would not prove this.

**Alphabet refinement.** Let $a_t$ be the inserted bit and $p_t$ parity just after tick $t$. With zero prehistory define the ternary table
$$
T_0=(0,1,2,0,0,1,1,0),\qquad T_1=(2,1,1,2,0,1,1,2).
$$
At $n=17$ emit $T_{p_t}[4a_{t-9}+2a_{t-8}+a_{t-7}]$. Store eight old core/event pairs. For a window ending at $t$, $a_{t-7}$ is known. The nine trits and eight parity increments determine $p_{t-8}$ and $a_{t-16},\ldots,a_{t-8}$ regardless of $a_{t-17}$. The remaining FIFO and final parity follow. `ternary` exhausts $256\cdot2\cdot2^{11}$ assignments, including both neighbors, with 2,560 keys per increment word and no conflicting label. At $n=26$ emit the pair of $a_{t-8}$ and the same trit with all its data indices shifted nine ticks earlier. The nine binary emissions supply $a_{t-16},\ldots,a_{t-8}$ including the trit's known neighbor. The same decoder supplies the older nine bits. These use 32 and 40 A8 history words respectively. The ceiling roots give 3 and 5. The five-symbol question at 26 remains open here.

**Width and price.** At $q=1/2$ pack an eight-tap segment, oldest first, into two coordinates by summing alternate terms with weights $(1,2,5,10,22,44,92,184)$. Maxima are 120 and 240. Four taps fit one coordinate with weights $(1,3,9,27)$. `packed` checks injectivity and every signed difference vector in $\{-1,0,1\}^8$ and $\{-1,0,1\}^4$ with both shift signs. Insertion cancels on shared inputs. These are nonlinear decode/re-encode options. At 12, 16 and 25, the all-prefix bound above and these constructions bracket the required word counts by $[2,3],[3,4],[4,6]$ at minimum binary width. The upper layouts cost **25, 33 and 50** raw bits. Even the lower endpoints exceed digital at eight bits per word.

A flat register attains the information minimum. A core saving matters only if the marginal cost of $(n+1-k)$ protected bits exceeds all incremental workspace words, movement, decoding, refresh, error protection and rollback. For a full rewrite count $m$ word reads and writes per tick against a digital shift or a circular FIFO with charged pointer. Price the minimum-separation tap of one unit under noise. An already provisioned scratch array with cheap exact shifts and expensive persistent storage is a plausible setting. A fresh register file with equally priced bits loses. No latency, bandwidth or energy gain has been measured.

## 2. Group automata and the gap in the counting bound

Use the streaming right product, starting at identity, with all group elements as letters unless specified. Every state is reachable and distinguishable even if only identity membership is output, by appending an inverse. A deadline-only computation with free external position is a different specification. All permutation examples have $|T_u(Q)|=|Q|$ and autonomous minimum $|Q|$.

| Task | $H$ | Counting minimum | Actual protected symbols | Certificate |
|---|---:|---:|---:|---|
| $S_3$, all six letters | 1 | 3 | **4** | Hall obstruction, four-color edge code |
| $\mathbb Z_6$, all six | 1 | 3 | **3** | Triangle code |
| $S_3$, identity and adjacent transpositions | 1 | 3 | **3** | Same group, changed alphabet |
| $S_3$, all six | 2 | 2 | **3** | Idle or repeated involution, ternary marker |
| $D_4$ of order 8, all eight | 2 | 2 | 3 to 4 | Binary impossibility, four-symbol construction |
| $S_3,D_4,\mathbb Z_{16}$ | 8 | 2 | **2 each** | Self-synchronizing binary windows |
| $D_{32}$ of order 64 | 8 | 2 | **3** | 60-state idle bound, ternary window |

### 2.1 Idle exposes a de Bruijn graph

With a repeated identity letter, after $H$ ticks the only variable part of a window is its $l=H+1$ core symbols. Successive windows follow the order-$l$ de Bruijn graph, shifting by one and appending any symbol. Each distinguishable task state needs an infinite walk of its own. Different task states cannot share a vertex, even at different times, by the window theorem. Hence each needs a vertex-disjoint directed cycle. Every set hitting all directed cycles bounds their number.

Rotation orbits are disjoint cycles. The classical [minimum decycling set construction of Mykkeltveit](https://pmc.ncbi.nlm.nih.gov/articles/PMC8066347/) gives a hitting set of the same size as the necklace count
$$
N_K(l)=\frac1l\sum_{j=0}^{l-1} K^{\gcd(l,j)}
$$
(the average number of words fixed by rotation). Thus $|Q|\le N_K(l)$ with idle. For a letter fixing only some states apply this to those states. The bound is sharp for the task with idle and a constant reset letter to each label. Store one rotation orbit per label, rotate on idle and install its chosen representative on reset. In a rotation the oldest stored symbol becomes the new core and the old core enters the newest slot. Reset is constant for both coordinates. No timer is needed.

**Independent finite proof.** `idle` constructs both witnesses for $K=2,l=2,3,9$, with counts $3,4,60$. At nine, score a word by dot product with $(0,643,985,866,342,-342,-866,-985,-643)$. Take words crossing from negative on right rotation to nonnegative now, and a lexicographically first representative of each identically zero orbit. The check finds exactly one hit per orbit. After deleting the cut, repeatedly delete vertices with no remaining successor. All disappear in 55 rounds, certifying no residual cycle. This rules out a binary order-64 tracker **at any width**. For streaming labels it already suffices to reach each state and continue for $8+55$ idles, since 56 successive full windows must hit the cut. For a single prescribed terminal time one cannot compare different times for free.

Idle is substantive. With $H=1$ the unary four-cycle visits all binary length-two windows cyclically along `0011`, saturating 4. With $H=2$ even removing idle can fail. Repeating an involution of a regular six-state action gives three disjoint pairs. Every eventual cycle of a corresponding window run has even length and serves just one such pair. At most two disjoint even cycles fit in the order-three binary graph. `idle` exhausts its $2^8$ successor rules, which suffice since any disjoint simple cycles extend to a rule. Thus a single such generator precludes two symbols at this horizon.

### 2.2 A separation at equal group order and the same horizon

For $H=1$ let $A(s)$ be the nonempty set of colors representing $s$, $Q_i=\{s:i\in A(s)\}$. For each $i,a$, the states in $T_a(Q_i)$ must admit distinct representatives from their $A$ sets. Indeed the next workspace is constant on that source fiber. Conversely store the translated row as a workspace symbol and use one fixed matching per distinct image to assign the next color. The pair recovers the state. Use a blank for initialization if needed. With idle, its matching already supplies representatives. This proves necessity and sufficiency, including redundant encodings.

For six states, permutations, idle and three colors, every row has size at most three. At most one singleton per color is possible by the idle matching. Total incidence is therefore at least $3+2\cdot3=9$ and at most nine. Equality forces three singletons and three doubles. A repeated double would place two copies together with a singleton inside one row with only two target colors, impossible. Thus the six sets must be the three vertices and three edges of a triangle. A triple fails matching exactly when it omits a color, hence equals the complement of a row.

In the regular $S_3$ action **every triple** has a right involution taking it to its complement (all 20 triples checked). Equivalently, in a triple at most two of the three transpositions occur as internal right differences, by separating even and odd permutations. The third gives the disjoint translate. Four colors suffice by assigning the six edges of a tetrahedron, since any three distinct edges see at least three vertices and any two see at least two. For $\mathbb Z_6$ and the two generators plus idle in $S_3$, triangle assignments do exist. `hall` fixes the identity on a singleton using a left translation and color permutation, exhausts the remaining $5!$ labelings in each case and obtains **0, 16, 2** valid assignments in table order for these three tests. It checks every transition of the selected codes, with 8, 6 and 9 workspace symbols respectively. This separates action alphabets as well as groups. Noncommutativity alone cannot decide feasibility.

### 2.3 Explicit encoders with no hidden phase

For $D_m$ use $(a,b)=r^a s^b$ with
$(a,b)(u,v)=(a+(-1)^b u\bmod m,b\oplus v)$. For $\mathbb Z_{16}$ omit $b$. Every emission below refers to the current state after a tick. A subscript $i$ on $a$ means low-first binary digit $i$. The phase advances cyclically and is decoded from the window itself. Initialize with the identity and valid virtual idle emissions.

* For $S_3=D_3$ use nine slots $(0,0,1,b,1,a_0,a^{\rm prev}_1,a_0,a^{\rm prev}_1)$. Each delayed high digit belongs to the preceding state. For $D_4$ use $(0,0,1,b,1,a_0,a_1,0)$. For $\mathbb Z_{16}$ use $(0,0,1,a_0,1,a_1,a_2,a_3)$.
* For the order-64 group use $(2,b,a_0,a_1,a_2,a_3,a_4)$ over three symbols. For $S_3$ at $H=2$ use $(2,b,a)$. At $H=2$ the four-symbol $D_4$ code is $(2+b,a_0,a_1)$.

In each schedule every nonzero cyclic offset has a pair of slots with disjoint allowed symbol sets. Equal-phase runs emitting the same $b$ have the same reflection bit throughout their common word. Their rotation difference is then constant modulo $m$. For the power-of-two cases equal lower digits imply the difference is divisible by the corresponding power of two, successively, even when read at different times. For $S_3$ every cyclic nine-window includes at least one complete low and delayed-high pair. For the short ternary code the rotation is read outright. Thus each window recovers state and phase. To emit a delayed digit on the next tick use the current decoded state. `group` propagates all distinct pairs under all common letters, allowing arbitrary predecessors at the left edge. No equal-phase collision survives. It also checks the group tables, shifted scales and phase separation. Using $l-1$ old core/event entries costs 32, 28, 35 and 48 A8 words respectively for $S_3,D_4,\mathbb Z_{16},D_{32}$. These upper bounds make the extra traffic explicit.

There is a second, action-independent construction at $H=8$. Repeat `0111` followed by three data bits encoding the task at the first data tick. Any nine consecutive emissions identify phase and a whole data triple. `window` checks all seven offsets and $8^3$ arbitrary adjacent packet labels per offset. Replay the stored letters from the complete snapshot to recover the current task, including the snapshot of a partially emitted next packet. Initialize by virtual identity letters in a reserved blank code. This handles **any** machine of at most eight states, including noninvertible actions. In particular the four-state pending/settled orientation task of R2 needs two autonomous bits, yet only one feedback bit here. Its idle still excludes zero.

## 3. Sticking-floor contract

Use $0<q<1$ and the unforced integer recurrence $x'=R(qx)$. Define
$$
A=\frac1{2(1-q)},\quad R=\lfloor A\rfloor,\quad
E=R-\mathbf1_{\{A=R,\ R\ {\rm odd}\}},\quad N=\lceil A\rceil-1,\quad
J=\lceil 1/(1-q)\rceil-1 .
$$

| Rule | Exact fixed interval in $\mathbb Z$ | Count | Worst final absolute value |
|---|---|---:|---:|
| Nearest, ties away from zero | $[-R,R]$ | $2R+1$ | $R$ |
| Nearest, ties to even | $[-E,E]$ | $2E+1$ | $E$ |
| Nearest, ties toward positive infinity | $[-N,R]$ | $N+R+1$ | $R$ |
| Toward zero | $\{0\}$ | 1 | 0 |
| Signed floor | $[-J,0]$ | $J+1$ | $J$ |
| Unbiased stochastic, fresh draws | Absorbing set $\{0\}$ | 1 | 0 almost surely, unbounded waiting time |

Nearest fixes $x$ if the displacement $(1-q)|x|$ is below $1/2$ or a tie returns $x$. On the negative side flooring instead fixes exactly the magnitudes strictly below $1/(1-q)$. The deterministic maps are monotone, move inward by at least one outside the interval, and cannot pass the nearer endpoint. Iteration converges in finitely many steps to the clamp onto that interval. Every endpoint is attained, so the radius is sharp. Intersect with the allowed signed range on a bounded grid containing zero. At $q=1/2$ ties-even leaves only zero and ties-away leaves three states. At $5/6$ radii are 2 and 3. At $4/5,15/16,31/32$ both symmetric rules give 5, 17 and 33 states respectively. Nearest is generally biased conditional on its input.

**Stochastic exception.** Write $qx=i+p$ with integer floor $i$, $0\le p<1$, and choose $i+1$ with probability $p$. Both conditional mean and conditional mean absolute value have factors $q$. The self-loop probability is $\max(0,1-(1-q)|x|)$. Thus $\Pr(X_t\ne0)\le q^t |X_0|$, and equality holds from $1$. This proves almost-sure absorption for the scalar, and disproves every finite worst-case horizon. From any nonzero $x$ with $|x|<1/(1-q)$ arbitrarily long stalls have positive probability. Charge retained random generator state and specify common or independent noise. For an exact all-draw guarantee include every allowed draw in the transition audit. `round, SR` cover all 343 reduced slopes with denominator at most 33 and $-40..40$ inputs, plus the rational survival law through 64 ticks at $4/5$.

### 3.1 A necessary and sufficient implementation test

**Strict contraction** for prescribed $q$ is exactly the per-edge integer test
$\Delta w'\le\lfloor q\Delta w\rfloor$ for every reachable same-core pair and common letter, distances in the declared sup norm. Check code closure and initialization too. On a finite set, strictly decreasing every nonzero such distance is equivalent to existence of *some* uniform $q<1$. This implies the stated $H$ bound. An unforced truncation to zero can have finite settling time and fail this test. At $4/5$ the adjacent inputs $1,2$ go to $0,1$.

**Finite shared-history forgetting** is weaker. Start with all unordered pairs $B_0$ of distinct reachable joint states with equal cores. Define $B_{j+1}$ to contain a source in $B_0$ if some common event produces unequal workspaces and, when $j\ge1$, the successor pair lies in $B_j$. A pair belongs to $B_j$ iff it can keep equal pre-step cores for $j$ ticks and have unequal final workspace. This follows by induction because identical joint states can never separate under common input. A split on the **last** protected write is allowed. The first empty set gives the least positive horizon (zero if $B_0$ is empty and using the zero-step convention). A nonempty fixed set gives a cycle of surviving pairs and arbitrarily long witnesses. Equivalently test for cycles among same-core unequal-workspace pairs and count the possible final edge. This is necessary and sufficient for the chosen partition on a finite deterministic implementation. It also gives the trajectory-count bound at that horizon. A prescribed finite horizon does not imply a particular metric factor.

**Minimal failures.** At $q=4/5$, $\operatorname{trunc}(qx+1)$ fixes both 1 and 2. On $0,1,2$, maps $(0,0,1)$ and $(1,2,2)$ each reset in two ticks. Alternation cycles the pairs $\{0,1\}$ and $\{1,2\}$. A swapped pair $(c,w)\mapsto(w,c)$ forgets the workspace in one shared-core step even while retaining information in the core. Copying instead to $(w,w)$ needs two steps under the last-edge convention on the tested states. `pair` checks all these distinctions. Applying a rounding rule to a real distance is generally invalid for the difference of two rounded driven trajectories.

**Operational rule.** Declare the persistent coordinates and recheck the residual map. For an accessible scalar fixed interval of size $s$ the raw sticky channel supports $\log_2 s$ bits, or $\lceil\log_2 s\rceil$ bits in a fixed field. For $m$ independently writable and observable copies charge $s^m$ joint values if retaining them literally. At $4/5$ this means five symbols or three fixed bits per scalar kept separately. These may be redundant with other state, or unreachable, or irrelevant to the task. Count actual joint possibilities, quotient only with a future-equivalence proof, and audit residual pairs again. Another feedback implementation can trade those persistent values against bandwidth. Counting a nominal number of LSBs alone cannot certify the remaining workspace. A failed edge rejects the metric claim. A surviving cycle rejects exact forgetting under that partition. Unknown coverage receives no certificate.

**Approximation is a separate contract.** For an invariant ideal region with pair constant $q_c<1$, a uniform local displacement $\epsilon$ in the same metric, and the same events/core schedule, induction gives
$$
e_j\le q_c^j e_0+\epsilon(1-q_c^j)/(1-q_c).
$$
At $q_c=4/5$ the floor is bounded by $5\epsilon$. Include normalization, coefficient, clipping and arithmetic errors, check invariance and margins at feedback thresholds. A changed core invalidates a same-schedule proof. The integer recurrence on span gives $H=21,46$ at $4/5$ and $53,139$ at $15/16$ on A8 and Q1.15 respectively **only if** the edge inequality holds. A small asymptotic error, small observed drift or a negative average Lyapunov slope proves no such inequality.

## 4. SG-Hub v2 under estimation, shift and posterior loss

### 4.1 A population optimum with a sharp perturbation test

Here $C\succ0$ denotes noise covariance. For loading $\mu\ne0$ and linear row $v^\top$, let $S(v)=(v^\top\mu)^2/(v^\top Cv)$. By Cauchy–Schwarz the optimum is $S^*=\mu^\top C^{-1}\mu$. A full-row-rank dock $Q$ restricts directions to its row space. Project $b=C^{-1}\mu$ onto it in the $C$ metric,
$$
b_Q=Q^\top(QCQ^\top)^{-1}Q\mu,\qquad
S^*-S_Q^*=(b-b_Q)^\top C(b-b_Q).
$$
Indeed $QC(b-b_Q)=0$. For simultaneous declared loadings the minimum unrestricted dock rank is the dimension of the span of their $C^{-1}\mu_i$, with all environments included if the row space is fixed. A tall isometry $Q^\top Q=I$ permits exact pullback for every target before quantization. Its output covariance is singular in unused hub directions. Whiten on the image or use the appropriate pseudoinverse. A spectral gap gives uniqueness of a selected subspace under the appropriate objective. A tie permits multiple maximizing subspaces and need not reduce the maximum value.

Write $C=\left(\begin{smallmatrix}a&c\\c&d\end{smallmatrix}\right)$, $\mu=e_1$, $\beta=c/d$, $s=a-c^2/d$. A row $(1,-t)$ has
$$
S(t)=\frac{1}{s+d(t-\beta)^2},\qquad
\frac{S(t)}{S^*}\ge \rho
\iff \rho d(t-\beta)^2\le(1-\rho)s,\quad 0<\rho\le1.
$$
Equality to optimum requires $t=\beta$. Beating sensor one alone requires $|t-\beta|<|\beta|$. These tests apply to **any** finite-sample, rounded, regularized or shifted estimate evaluated on the true deployment covariance. For $a=d=1001/10,\ c=100$, $\beta=1000/1001$ and $s=2001/10010$. The direction $(1001,-1000)$ gives $10010/2001$ versus $10/1001$, the whole ratio $1002001/2001$. Normalize by $\sqrt{2002001}$ if a unit row is required. The orthogonal future loading $(1000,1001)$ is completely erased. Reversing $c$ while freezing the row retains $2001/4002001$ of optimum and only $1002001/4002001$ of the naive SNR.

There is a sharp higher-dimensional sufficient bound with known $\mu$. Suppose $(1-\eta)C\preceq\widehat C\preceq(1+\eta)C$, $0\le\eta<1$. For $v=\widehat C^{-1}\mu$, $z=C^{-1/2}\mu$, $A=C^{1/2}\widehat C^{-1}C^{1/2}$ the retention is $\cos^2(z,Az)$. With $l=1/(1+\eta), m=1/(1-\eta)$, each eigenvalue obeys $\lambda^2\le(l+m)\lambda-lm$. For unit $z$ this bounds retention below by $t^2/((l+m)t-lm)$ at $t=z^\top Az$, with minimum $4lm/(l+m)^2=1-\eta^2$. The diagonal endpoints at $\eta=3/5,z=(2,1)$ attain $16/25$. Estimating the loading also changes the angle. No covariance-only bound covers arbitrary loading error.

### 4.2 Finite calibration

For centered observations $(X_i,Y_i)$ take $t=\widehat c/\widehat d$. The empirical inverse needs full rank. Even the slope needs positive scatter in $Y$. Its realized error is
$$
t-\beta=\frac{\sum_i(Y_i-\bar Y)(X_i-\beta Y_i)}{\sum_i(Y_i-\bar Y)^2}.
$$
Substitution into the previous inequality is the exact sample boundary. Two additional statements make its interpretation concrete.

**In-domain Gaussian law.** Take $n\ge3$ independent, identically distributed real bivariate Gaussian *noise* samples, subtract sample means, assume constant $C$ and known $e_1$. In $X=\beta Y+E$ the centered residual is independent Gaussian noise of variance $s$ before demeaning. On the $\nu=n-1$ dimensional mean-zero subspace, $\sum(Y_i-\bar Y)^2=dU$, $U\sim\chi^2_\nu$. Projection of the residual onto the unit centered $Y$ gives $\sqrt{s}Z$ with $Z$ standard normal independent of $U$. Thus
$$
t-\beta=\sqrt{s/d}\,Z/\sqrt U,\qquad
R_{\rm snr}=\frac{U}{U+Z^2}\sim{\rm Beta}(\nu/2,1/2).
$$
The slope has variance $s/[d(n-3)]$ for $n>3$ by integrating $1/U$ against the chi-square density, divergent at three. The retention has mean $\nu/(\nu+1)$ and variance $2\nu/[(\nu+1)^2(\nu+3)]$. Exact recovery has probability zero at finite $n$. Beta-distributed sample-covariance SNR losses have [adaptive filtering precedent](https://www.sciencedirect.com/science/article/abs/pii/S0165168421001523). The degrees of freedom here come from the real, centered calculation above.

For $R_{\rm snr}\ge99/100$, the probability equals $I_\nu(1/10)/I_\nu(1)$ with $I_\nu(x)=\int_0^x(1-z^2)^{\nu/2-1}\,dz$. Integrate the derivative of $z(1-z^2)^{\nu/2}$ to obtain $(\nu+1)I_{\nu+2}=\nu I_\nu+x(1-x^2)^{\nu/2}$. `SG` uses rational recursion from $I_2(x)=x$ and one-sided bounds on $I_1(x)=\arcsin x$. It uses $x+x^3/6$ at $1/10$, a squared lower bound for $\sqrt{99/100}$ and an alternating upper sum for $\pi/2=2(\arctan(1/2)+\arctan(1/3))$. At $n=383$ the probability is between $949783/10^6$ and $949784/10^6$. At 384 it exceeds $950080/10^6$. Coupling by adding independent squared normals proves monotonicity. **384 is the first sample size reaching 95% confidence under this law.**

**No distribution-free sample threshold.** Keep the identical population covariance. With probability $1-\varepsilon$ draw $Y$ uniformly on $\{\pm j/(10m):1\le j\le m\}$ and take $X=-Y+Y^2-\mathbb E Y^2$ under that component. Its covariance $B$ has trace less than $1/10=\lambda_{\min}(C)$ since $|Y|\le1/10$ and $\mathrm{Var}(X)=\mathbb E Y^2+\mathrm{Var}(Y^2)$. The rare component has mean zero and covariance $(C-(1-\varepsilon)B)/\varepsilon\succ0$. The verifier realizes it with independent rational three-point variables and linear regression. Any three distinct common points are noncollinear, and $X$ is strictly decreasing in $Y$. A sample of distinct common points has full rank and $t<0$, losing to the naive row. Its probability is at least
$$
(1-\varepsilon)^n\left(1-\frac{n(n-1)}{4m}\right)>\frac{9999}{10000}
$$
at $n=384,\varepsilon=10^{-7},m=10^9$. This follows from a union bound on equal pairs and can approach one for any fixed $n\ge3$. The large grid is handled by its moments, without materialization. Check support, uncertainty and shifts on held-out data. Retain raw channels or escalate on unknown covariance.

### 4.3 Even the exact optimum can discard the same fault

Take a fair sign $X$ independent of noise $(E+\beta Y,Y)$, and observe $(X+E+\beta Y,Y)$. Give each of $(E,Y)=(-1,\pm2),(1,\pm1)$ mass $s/4$. On the remaining mass take $E=0$ and $Y=\pm12$ with combined conditional probability $(d-5s/2)/(144(1-s))$, split equally, else zero. Symmetry gives zero covariance of $E,Y$, variances $s,d$, and the original noise $C$. The optimal score is $Z=X+E$. At $Z=0$ the raw $|Y|$ identifies $X$, but the score posterior is fair. Everywhere else the sign suffices. `posterior` checks **$s/2=2001/20020$ bits lost** and $B_2=s/4=2001/40040$. This directly refutes a zero posterior-loss inference from perfect linear SNR.

For supported test rows $f_i$ and masses $w_i$ use the bin mean $\bar f_z$ and
$$
R=\sum_z\sum_{i\in z} w_i(f_i-\bar f_z)^\top(f_i-\bar f_z).
$$
Expanding gives pair weights $w_iw_j/w_z$ for $i<j$. Adding mass $w$ to a bin of old mass $n$ increments scatter by $nw/(n+w)$ times the outer product of its difference from the old mean. Zero is equivalent to constancy on each supported fiber. For full posteriors this is the zero conditional-information criterion, with the encoder Markov condition. Include all distinguishing future suffixes, action-conditioned prefixes and support indicators. A single label is not a posterior. Updating $k$ known outputs costs $O(k^2)$ arithmetic, $O(k)$ for trace only, plus the bins and tests.

With normalized mass, $B_2=\mathrm{tr}(R)$ satisfies $B_2\le I_{\rm nats}\le B_2/m_0$ for minimum positive bin-posterior entry $m_0$. Sum $\|p-q\|_2^2\le2\,\mathrm{TV}^2\le\mathrm{KL}(p\Vert q)$ and the chi-square upper bound. For one bin of point-mass binary posteriors with weights $\varepsilon=10^{-4}$ and $1-\varepsilon$, $B_2=2\varepsilon(1-\varepsilon)$ and $B_2/m_0=19998/10000$. Actual information is binary entropy in nats. `SG` brackets it between $102102903/10^{11}$ and $102102904/10^{11}$ using $\log x=2\sum_{j\ {\rm odd}} y^j/j$, $y=(x-1)/(x+1)$ through 17 with tail at most $2y^{19}/(19(1-y^2))$. The factor lies strictly between **1958 and 1959** and diverges as $\varepsilon\downarrow0$. Use the trace as a zero detector and lower bound, and report bin KL or likelihood ratios for rare alarms.

## 5. Phase transport and the coupled sphere update

### 5.1 First arrival, parity and mismatch

On the path Laplacian $L_p$ take $J=I-cL_p$, $c=(3+4i)/20$, $t=|c|^2=1/16$, $A=qJ^2$, $B=qJ^*J$, $q=4/5$. As $J$ is normal, $(A^K)^*A^K=(B^K)^*B^K$ for all $K$. The modal magnitudes are at most one before $q$ since $|1-c\lambda|^2=1-2\Re(c)\lambda+t\lambda^2\le1$ on $[0,4]$. Factor out $q^K$ for endpoint gains $G_A,G_B$. With $d=n-1$, first arrival uses $K=\lceil d/2\rceil$ macrosteps.

* Odd $n$ needs exactly $d$ moves. The gains are $c^d$ and $|c|^d$. Demodulation ties.
* Even $n$ needs $d$ moves and one stay. Summing stay weights over vertices with degree sum $2d$ gives $G_A=c^d(n-2dc)$ and $G_B=t^{n/2}(n\Re(c)/t-2d)$. Alternating $c,\bar c$ in the second walk removes each type of move equally often. Thus
$$
\frac{(\bar c/|c|)^dG_A}{G_B}=\frac{7n+3-4id}{n+5}.
$$

The real part is $7-32/(n+5)$, strictly increasing to seven along **even** lengths only. It repairs the raw negative signs at 6 and 12. Absolute signal still carries $q^K4^{-d}$ times a linear factor. Magnitude, in-phase response and signed classification are different measurements. `carrier` propagates integer pairs for $20J$ and $20J^*$ through $n=2..32$ and checks the earlier causal zeros.

For a constant residual phase $\delta$ per edge, multiply the demodulated response by $e^{id\delta}$. Its sign on even boards is the sign of
$$
(7n+3)\cos(d\delta)+4d\sin(d\delta).
$$
This is also an exact finite-range decision rule, with threshold $n+5$ to beat $B$. For $|d\delta|\le1/2$ the numerator is at least $7(7n+3)/8-2d>n+5$. Thus a nonzero error need not spoil any prescribed finite range. If $\delta/\pi$ is irrational the odd multiples are dense modulo $2\pi$, repeatedly entering a strict negative arc for $7\cos+4\sin$. For rational $\delta/\pi$ the odd multiples form a finite orbit. When $e^{2i\delta}\ne1$ its unit vectors sum to zero. The limiting projections cannot all vanish since the zero set is antipodal and the two-point orbit would be $\pm i$. Some projection is strictly negative and recurs. At $\delta=\pi$ modulo $2\pi$ every even response is negative. Only exact aliases $\delta=0\bmod 2\pi$ avoid negatives indefinitely. This concerns phase-reference mismatch at fixed transport, not arbitrary frequency-dependent changes of the propagator.

The first negative even lengths for residual units $(99-20i)/101,(99+20i)/101,(9999-200i)/10001$ are **8, 12, 56**. Integer powers check through 128. A common spinor phase disappears under Hopf. A genuine detector must preserve a relative reference. The discrete carrier conjugation also retains an antisymmetric first-difference term when $\sin\omega\ne0$. No monotonic Othello prediction follows from this path.

### 5.2 What the Padé formula really computes

For a frozen real field $B$, put $P=B\cdot\sigma$, $P^2=\|B\|^2 I$, $\kappa=\alpha-i\gamma$ and $z=h\kappa/4$. The matrix
$$
M=(I+zP)^2=(1+z^2\|B\|^2)I+2zP,\qquad
\det M=(1-z^2\|B\|^2)^2
$$
is a polynomial numerator. Only $M/(1-z^2\|B\|^2)$, when defined, has the advertised determinant-one normalization. Multiplication by $M$ needs neither square root nor division. Evaluating the normalized ray, and hence a general field of the predicted spins, still requires a ratio or equivalent homogeneous bookkeeping. Norm of the spinor is generally changed.

For unit Bloch vector $s$, write $M=A I+C P$, $p=B\cdot s$, $D=|A|^2+|C|^2\|B\|^2+2\Re(C\bar A)p$. Direct expansion of $M(I+s\cdot\sigma)M^*/2$ gives the output numerator
$$
v=(|A|^2-|C|^2\|B\|^2)s+2(|C|^2p+\Re(C\bar A))B+2\Im(C\bar A)(s\times B).
$$
The input density has rank one. Its transformed determinant is zero, so $\|v\|^2=D^2$. **Exactly when $D>0$** the spin $v/D$ has norm one. Zero field acts identically. For $h,\alpha>0$ the projective multiplier is $[(1-z\|B\|)/(1+z\|B\|)]^2$ of modulus below one for $B\ne0$. This is polar damping. At $\gamma=0,h\alpha\|B\|=4$, the minus ray is annihilated and every other ray maps to north. An arbitrarily near antipode can jump nearly a diameter. Away from that singularity a frozen antipode remains fixed. The explicit update has no competing implicit root. In contrast $m=(-e_3+e_1)/2$ satisfies $-4m\times(m\times e_3)=e_1+e_3$, the escaping implicit-midpoint solution. At a joint equilibrium all aligned or antialigned nonzero rays remain fixed where both stages exist. If neighbors actually move, a changed field can move an initially stationary site.

Use the simultaneous predictor $s_{1/2}=F_{h/2}(s,B(s))$, then **restart from $s$** for $F_h(s,B(s_{1/2}))$. The ratio in $u=z\|B\|$ expands as $1-4u+8u^2+O(u^3)$, since the cross-multiplied remainder is $12u^3+8u^4$. For a smooth autonomous field and smooth stages the frozen local expansion is $s+h f+h^2 f_s f/2+O(h^3)$ with field held fixed. The predictor contributes $h^2 f_B B'(s)f/2$, restoring the total derivative and second order. Recompute other state-dependent coefficients as well. Board permutations commute with each stage when the stencil, coefficients, boundary treatment, external fields and guards transform consistently. For internal polar reflections the cross product picks up determinant sign, so transform $\gamma$ as a pseudoscalar or choose the proper action. `spin` checks all eight board actions on asymmetric $4,6,8$ squares under both periodic and zero padding. Two field evaluations do not imply a measured speedup.

### 5.3 Sharp linear stability wall and nonlinear failures

Let $B=g_0\Delta_9s$, $g_0>0$, with axial weights 4, diagonal 1 and center $-20$, all divided by six. On a periodic uniform state the field vanishes. For a tangent Fourier mode with $-\Delta_9$ eigenvalue $\lambda$, write $x=hg_0\lambda$, $D=\alpha^2+\gamma^2$. The symbol is $(20-8u-8v-4uv)/6$ for cosines $u,v$. It decreases in each argument on $[-1,1]$ and reaches $16/3$ at the checkerboard on an even torus.

In a north-pole tangent chart the infinitesimal transverse response to the field is $\kappa=\alpha-i\gamma$ up to conjugation. At zero base field the frozen stage adds the field variation times its duration and $\kappa$. Thus the predictor multiplies by $1-\kappa x/2$ and the corrector from the original spin gives
$$
P_2=1-\kappa x+\kappa^2 x^2/2,\qquad
|P_2|^2-1=xF(x),\qquad
F(x)=-2\alpha+2\alpha^2 x-\alpha D x^2+D^2x^3/4.
$$
For $\alpha>0$, $F'$ has positive leading coefficient and negative discriminant, hence $F$ has exactly one positive root $x_*$. **Sharp linear nonamplification** is $hg_0\lambda_{\max}\le x_*$, with strict decay of nonconstant modes below it. The uniform mode is neutral. At $\gamma=0$ this is $h\alpha g_0\le3/8$ on the even torus. At $\alpha=0,\gamma\ne0$ the excess is $\gamma^4x^4/4$ for every nonzero mode. Both coefficients zero give identity. For the explicit frozen-axis Cayley step at this same zero-field base the linear gain is $1-\kappa x$, requiring $Dx\le2\alpha$. Since $DF(2\alpha/D)=-2\alpha\gamma^2$, RK2 extends this positive-damping interval strictly for nonzero precession. This comparison concerns coupled linearization, distinct from R2's single-site polar factors.

**Exact counterexamples.** On the alternating $\pm e_3$ checkerboard $B_i=-(16/3)g_0s_i$. At $\gamma=0$ the corrector is undefined at $h\alpha g_0=3/4$, the predictor at $3/2$. A sufficient nonsingularity guard for both stages without additional fields is $h\alpha g_0<3/5$ since $\|\Delta_9s_i\|\le20/3$. A lower bound on the computed trace is still needed for numerical conditioning. Nonsingularity alone does not control energy.

Define exchange energy $E=\sum_{i<j}w_{ij}(1-s_i\cdot s_j)$ using integer off-diagonal weights. Initialize $s_{ij}=\Phi_{\rm stereo}((-1)^{i+j}/100,0)$ and take $\alpha=g_0=1,\gamma=0$. Here are $\lfloor1000E'/E\rfloor$ from `spin`.

| Boundary | Size | $h=1/4$ | $h=187/500$ | $h=1/2$ |
|---|---|---:|---:|---:|
| Periodic | 4, 6, 8 | 308 | 988 | 3,563 |
| Fixed center with zero padding | 4 | 370 | 1,041 | 4,022 |
| Same padding | 6 | 348 | 1,033 | 3,919 |
| Same padding | 8 | 337 | 1,025 | 3,847 |

Thus even below $3/8$ the padded board can gain energy. Its uniform corner field is $-11g_0 s_i/6$, so the zero-field calculation cannot be used there. For arbitrary learned fields a universal positive threshold without derivative bounds is impossible already by scaling $g_0$. The periodic result gives no global nonlinear CFL theorem or evidence of chaos.

**Energy reference.** Split sites by $(i\bmod2,j\bmod2)$ on a nonperiodic or even periodic square. For a color, freeze the **neighbor-only** field. No two active sites share an edge. For exact positive-damping flow or a defined polar-damping Padé step the spin's dot product with that field cannot decrease. The sum of incident energies therefore cannot increase, for any such substep. This yields a monotone composition, including a palindromic half-time sweep. `spin` checks individual colors on both boundaries. A fixed sweep order can break board symmetry. Averaging all eight conjugate sweeps and projecting restores symmetry for nonzero means but needs its own energy check. Do not import color-sweep monotonicity into the simultaneous method.

## 6. Sibling audit

### 6.1 Gray quadrature, ideal and implemented

The Weaver claim splits into phase logic, an ideal recurrence and a fixed-point implementation.

**Phase logic.** In order $1,i,-1,-i$, Gray labels `00 01 11 10` advance by $(a,b)\mapsto(b,\neg a)$. For operands (mask, $a$, $b$), the truth-table index is $4\,{\rm mask}+2a+b$ under [NVIDIA's PTX lop3 convention](https://docs.nvidia.com/cuda/parallel-thread-execution/index.html#logic-and-shift-instructions-lop3). The four masked planes use `0x10, 0x20, 0x80, 0x40`. The two bits encode **phase only**. Count masking, packing, population counts, signed accumulators and power separately. `LOP3` tests the full table and all 256 TBR-8 bytes. With counts $n_j$ from masks `11 22 44 88` in hex, quadrature is $(n_0-n_2,n_1-n_3)$. Powers are in $\{0,1,2,4,5,8\}$. Byte `0x11` gives 4 and `0x55` gives 0. Bytes `0x05` and `0x0a` both vanish. Keep a full timestamp register for distinctions this statistic erases.

**Ideal power.** With equal *untied* impulses spaced $P$ ticks apart, $\lambda=ir$, $0<r<1$, steady post-kick power per unit impulse is $1/|1-\lambda^P|^2$. For $P=1,2,3$ the squared denominators exceed one. At 4 it is $(1-r^4)^2<1$, and every longer period has modulus at least $1-r^P>1-r^4$. Hence 4 uniquely wins for every $r$. A real scalar with $0<|\lambda|<1$ cannot beat period two at any $P>2$. The integer orthogonal maps of a square lattice are signed permutations with order counts $1,5,2$ at $1,2,4$ respectively. This is the precise uniqueness scope. The determinant-one integer map $(x,y)\mapsto(-y,x-y)$ already has order three on an oblique lattice. Two real channels implement the same calculation. A tied overwrite $z'=az+(1-a)v$ has fixed point $v$ for every $|a|<1$. A sixth-root carrier at $r=1/2$ loses to period one by $4/3>4096/3969$ in power.

For $D=2^s,r=1-1/D$ the ideal $P=4$ versus $P=2$ power ratio is $1/(1-r^2)^2=D^4/(2D-1)^2$, giving **$65536/961$ and $1048576/3969$** at $s=4,5$. This does not specify a rounded signal path.

**Arithmetic.** Signed arithmetic right shift gives $C(x)=x-(x\gg s)=\lceil rx\rceil$. It has positive error below one unit when inexact, is exact iff $D$ divides $x$, and fixes $0,\ldots,D-1$. Subtracting a truncated magnitude leak instead fixes every $|x|<D$. Correct truncation of the product is
$$
T(x)=\operatorname{sgn}(x)\left[|x|-((|x|+D-1)\gg s)\right].
$$
For nearest rounding write $|x|=Dl+u$. Start at $|x|-l$, subtract one for $2u>D$ and also at equality for ties-even if the **retained** value is odd. At equality ties-away keeps it. Restore sign. Widen before absolute value, bias, negation, kick, squaring and reduction. For a monotone component damper $F$ on $[-B,B]$, every independent kick of magnitude at most $B-\max(|F(B)|,|F(-B)|)$ is safe, and one more can overflow. This budget is $\lfloor B/D\rfloor$ for the shift and $\lceil B/D\rceil$ for truncation. At $B=127,D=16$, truncating 127 and adding 9 produces 128. Treat $-32768$ and unavailable $+32768$ explicitly in asymmetric formats. Saturation and wrap change the dynamics.

With $(x,y)\mapsto(-F(y),F(x))$ the **unforced** signed-shift rotor shrinks nonzero coordinates after four steps. Writing $L(x)=\lfloor rx\rfloor$, the compositions are $LLCC$ and $CLLC$ in function order. Both contain inward rounding for either sign. With a constant real unit kick the same rotor cycles $(0,0),(1,0),(1,1),(0,1)$, preserving phase. For true truncation a constant kick $(2,1)$ cycles the square shifted by $(1,1)$. These driven controls disprove an unqualified finite horizon. Under real binary kicks alone from zero, true truncation immediately discards the previous unit.

`dyadic` checks $s=1..8$, $x=-512..512$, then follows the exact post-kick orbit from zero to first repetition for real one-LSB kicks. The table lists real components of recurrent post-kick states, with imaginary component zero.

| Component rule | $P=2$, both $s$ | $P=4$, $s=4$ | $P=4$, $s=5$ |
|---|---|---:|---:|
| Signed shift-subtract | $0\leftrightarrow1$ | 1 | 1 |
| True truncation | 1 | 1 | 1 |
| Nearest even or away | $0\leftrightarrow1$ | 9 | 17 |
| Truncate magnitude of leak | $0\leftrightarrow1$ | 16 | 32 |

These are exact counterexamples to bit-exact ideal ratios on an unspecified integer implementation. Phase decoding and dyadic leakage admit multiplier-free operations. Complete power measurement needs a declared square lookup or arithmetic and cost audit. Four truth tables imply no instruction latency claim.

### 6.2 Correct corner theorem

The input is a continuous unit vector on $S^{d_0-1}$, rounded independently to the **unclipped** grid $L^{-1}\mathbb Z$ in each component. A vector already on the grid has zero error. Require integers $L\ge1,d_0\ge1$. $L=0$ is undefined and rejected. The cell bound $E_{\rm sq}=d_0/(4L^2)$ is attained exactly when
$$
\boxed{d_0\le 4L^2\quad\text{and}\quad d_0\equiv4L^2\pmod8.}
$$
All entries must be midpoints, so $2Lx_i$ must be odd integers whose squares sum to $4L^2$. Each square is at least one and congruent to one modulo eight. Conversely the conditions imply $d_0\ge4$ and $v=4L^2-(d_0-3)\ge3$ with $v\equiv3\bmod8$. [Legendre's three-square theorem](https://math.dartmouth.edu/~stevefan/papers/On%20Geometric%20Proofs%20of%20Theorems%20on%20Sums%20of%20Squares.pdf#page=6) represents $v$ by three squares. Residues $0,1,4$ force all three odd. Pad with $d_0-3$ ones. This proves sufficiency including the size constraint missed by the proposed iff.

For $1\le d_0\le16$, the complete possibilities are $\{4\}$ at $L=1$, $\{4,12\}$ for odd $L\ge3$ and $\{8,16\}$ for even $L\ge2$. Thus $(1,12)$ refutes sufficiency by congruence alone. `parity` independently exhausts 528 square-sum decisions by bitset DP for $L=1..33$, and constructs witnesses including $127,128,32768$. At 127 the four halves work. At 128 take $(255,21,7,3,3,1,1,1)/256$.

**Quantitative gap.** Put $y=2Lx$. Choose nearest odd $m_i$ with $|m_i|\le2L-1$, breaking endpoint ties inward, and $t_i=|y_i-m_i|\le1$. The distance to the nearest even integer is $1-t_i$. Put $g=\max\{\operatorname{dist}(d_0-4L^2,8\mathbb Z),d_0-4L^2\}$. Then
$$
g\le\left|\sum_i(m_i^2-y_i^2)\right|\le(4L-1)\sum_i t_i,\qquad
4L^2 E_{\rm sq}=\sum_i(1-t_i)^2\le d_0-\frac{g}{4L-1}.
$$
This implies the earlier weaker $4L+1$ bound. At $d_0=3,L=127$ that weaker bound already gives $763/16419322<465/10^7$, while $3/64516$ exceeds the cutoff by $3/32258000000$. Its relative saving is just $1/1527$. The improvement is a bound on pre-normalization error. For strict Q1.15 a $+1$ pole loses one whole step, whose squared error exceeds $3/(4L^2)$. The same clipping issue affects signed A8 scaled by 128. Tie policy changes the stored labels even at equal squared error. Apply the bound per eligible block, separately from weight errors and time evolution.

### 6.3 CrystalSpinor-0 source audit and required changes

The [findings](../crystalspinor_v0/FINDINGS.md) and [protocol](../crystalspinor_v0/BENCHMARK_PROTOCOL.md) describe a baseline. The [model](../crystalspinor_v0/crystalspinor_model.py) has real distinctions the successor must expose.

* Keep $\Phi(u)=(2u_1,2u_2,1-\|u\|^2)/(1+\|u\|^2)$ for unrestricted two-component lifts. Direct expansion gives $\|\Phi(u)-\Phi(v)\|^2=4\|u-v\|^2/[(1+\|u\|^2)(1+\|v\|^2)]$. The global constant is 2, attained in the derivative at zero. The chart omits south, its inverse becomes ill-conditioned there, and large squares need widened intermediates. `stereo` checks the identity. Use the existing two-chart lift for arbitrary spins. Keep the mixer lower bound $1-0.35\sqrt3>0.39$ only for unit input and bounded increments. Guard the remaining embedding, learned initial spin, key, query, readout and prefix normalizations at zero. Record minimum norms and any fallback. The block rotation preserves every sphere. A general global orthogonal exit preserves total norm but may concentrate it into one block.
* [Lines 384–425](../crystalspinor_v0/crystalspinor_model.py#L384) read **after** writing. R2's Task B reads **before**. Freeze one convention per test and implement an explicit switch in both sequential and chunked paths. [Lines 645–717](../crystalspinor_v0/crystalspinor_model.py#L645) drop the returned memory and spinor carries. [The loop](../crystalspinor_v0/crystalspinor_model.py#L775) reuses a whole anchored input sequence. To test streaming expose `step(event, state)`, commit once per event, cache and price all per-layer and per-refinement carries, and compare full, chunked and single-token outputs, tentative writes and rollback. A $4\times48\times32$ delta bank alone is 6,144 scalar slots per instance. Charge the undamped bank as protected unless its specific forgetting is proved. Keeping only projected values does not bound matrix entries.
* [The 2D block](../crystalspinor_v0/crystalspinor_model.py#L847) evaluates one zero-padded stencil and a frozen exponential step. The label `StrangD4PCSBlock2D` describes neither a palindromic split nor the simultaneous RK2 tested here. Keep it as a named one-freeze control. Implement the two evaluations and restart, log both stage traces, energy, symmetry error and maximum tangent gain, and reject undefined rays. Separate periodic, degree-corrected and fixed-center padded boundaries.
* [Gate generation](../crystalspinor_v0/crystalspinor_model.py#L199) uses exponentials, trigonometric functions and square roots. The rational chart alone cannot make the network division-free or strictly contracting. Near zero phase $(1-r)+r\sin^2\phi/(1+\cos\phi)$ reduces subtraction loss in $1-r\cos\phi$ when the denominator is safe. Near $\pi$ use the direct expression. Weaver's $1/131072$ result at half-angle parameter $2^{-9}$ needs extra fractional bits. Requantizing it to Q1.15 gives zero. Instrument before and after the actual store.
* The [listed execution command](../crystalspinor_v0/BENCHMARK_PROTOCOL.md) names `run_crystalspinor_stage1.py`, absent from the inspected directory. The GPU harness and changed model are next builds. The sibling's CPU fixture scores, 40 checks and estimated runtime do not establish an end-to-end GPU result.

## 7. The surviving PR-CW-TE contract

**Dock.** Start from $(Y,T_{t-1},A_t,O_t)$ including masks, clock, missingness, rejected actions and observable side information. Under $X\to(Y,E)\to Z$ the information budget gap is $I(X;Y,E\mid Z)$ by the chain rule. Preserve the required future tests, charge the whole retained interface, and log coverage. Use injective or target-adapted maps with raw fallback when certification fails. A one-sided orientation sign and a bilinear feature can be necessary for particular tests. Causal identification requires a declared intervention law beyond a complete log.

**Protected core and outer event.** Update $(c_t,w_t)$ atomically from old values and one complete event. A repeater may read $w_t$ to write $c_{t+1}$. The workspace update still owes a proof for every same-$c_t$ pair. Count tags, scales, exit-independent anchors, branch state, caches, parity, live value banks, routing, phase and stochastic history. Retaining a log for later access counts even when stored outside the kernel. A bounded live set can use tagged storage. Arbitrary new support needs a priced fallback.

**Contracting workspace and inner refinement.** Hold the declared event context and core fixed during internal $w_{j+1}=F_c(w_j)$ steps. Distinguish the token axis from the loop-depth axis. Use the actual closed code, metric and error model of §3. Each outer step needs its own proof including all inner work. Label continuous or learned paths without proof as measured candidates. An undamped memory and arbitrary coupled PCS cannot inherit the workspace certificate from one damped coordinate.

For chronological frozen writes $H_i=I-\beta_i u_i u_i^*$ let $U=[u_i]$, $G=U^*U$, $L_-=\mathrm{tril}(G,-1)$, $D=\mathrm{diag}(\beta_i)$, $C_W=(I+L_-D)^{-1}$ and $T=DC_W$. Then
$$
P=H_n\cdots H_1=I-UTU^*,\qquad
T+T^*-T^*GT=C_W^*\mathrm{diag}(2\Re\beta_i-|\beta_i|^2\|u_i\|^2)C_W.
$$
The vector of pre-write readings solves $y=U^*x-L_-Dy$. Multiplying the defect identity on the left by $C_W^{-*}$ and right by $C_W^{-1}$ cancels the strict triangles. The inverse here is unit triangular even with zero gates. A zero key with gate one has coefficient defect two and zero state defect. Reverse both columns and triangular indices for the opposite convention. Conjugate transpose generally changes the answer. `WY` compares a six-write realification against the direct product, including duplicates, zeros, nonunit keys, phase and reversed order.

Compose affine writes with $(A_2A_1,A_2B_1+B_2)$ and apply global decay once at its specified location. Carry a common homogeneous denominator via $(X,w)\mapsto(AX+wB,w)$ if rescaling an affine state. Independently normalizing rows destroys scale. A single fixed scan requires the factors to be available. In finite precision two nearest-rounded $3/5$ multiplications retain one unit while a rounded $9/25$ gives zero. Pin the actual arithmetic tree and reject any bit-exact rollback claim with a differing committed state.

**Terminal exit.** Read $y_K=D_c(U_c N_c(w_K))$ once, with $U_c^*U_c=I$ when claiming isometry. Keep terminal output out of the closed loop. If the ideal fixed-core refinement has a fixed point $w_*$, terminal Lipschitz constant $M$ to logit sup norm and local error bounds $\epsilon,\epsilon_{\rm exit}$, the sufficient decision test is
$$
2M\left(q^K\|w_0-w_*\|+\epsilon\frac{1-q^K}{1-q}\right)+2\epsilon_{\rm exit}<\Delta_{\rm ideal}.
$$
Both logits can move in opposite directions. For a progressing schedule use stepwise error propagation. A periodic internal orbit can give a perfectly stable output. A large exit angle alone says nothing about contraction. Use residuals in the same chart and measure answer stability separately.

## 8. Promotion lock across all four rounds

**N0** denotes established methods, elementary consequences or existing results under their stated assumptions. **N1** denotes a scoped application, construction, counterexample or integration here. **N2** would require a defensible original contribution after targeted priority review, independent validation and, for engineering claims, successful matched tests. **N2 count is zero.** A tag prices the surviving contribution. A false extension is rejected regardless of tag. The strongest formalization target is the joint realization problem, including the window criterion and same-order group separation. No priority claim follows from recombining automata folding, decycling, matched filtering or number theory.

The evidence column uses R1–R3 identifiers from the linked local artifacts. R4 names are actual predicate groups in the current JSON. General proofs are mathematical arguments in the indicated sections or inherited reports. Finite checks certify instances and intermediate identities. Lean receipts cover only their own statements. Measurements are inherited and have no new performance verification here.

| Object and scope | Tag | Proof or oracle status | Boundary that stops promotion |
|---|---|---|---|
| R1 Thm 1, disk gate, line spectrum, unitary boundary | N0 | R1.1, R2 W1–2, R4 `WY` | $r=0$ can erase a ray. The unitary phase is special unitary only after a gauge adjustment. The complement can be overwritten later. |
| R1 Thm 2, ordered WY and affine composition | N0 | R1.2, R2 W1, R4 `WY` | The inverse-gate formula needs nonzero gates. Reordering two noncommuting writes fails. |
| R2 W1–4, zero-safe defect, affine carry, GDP lowering | N1 | §7, R3-D, R4 `WY,boundary` | Aligned $\beta=1/2$ gives state condition $2^{64}$ at 64 vs linear triangular growth. At $\beta=2$ triangular infinity condition is $(2n-1)^2$ even with unitary state. A vanishing denominator or changed rounding tree breaks parity. |
| R1 Thm 3, prescribed-field LLG, Möbius and Hopf flow | N0 | R1.3, R2 P1–3, R4 `spin,stereo` | Variable-field energy adds $-\dot B\cdot s$. A zero spinor has no ray. Frozen phase decoupling does not survive general coupled fields. |
| R2 P1–4, cap, tangent and solver comparisons | N1 | R2 §2.2 determinant proof, R4 `boundary,spin` | With $D_r(z)=(1+r^2+(1-r^2)z)/2$, cap constant $r/D_r(c)<1$ iff $c>-(1-r)/(1+r)$ for $0<r<1$, nondegenerate closed cap. $r=1/2,w=\pm2$ gives gain $5/4$. At $x=1,g=1/10$ explicit squared factor $1/401<1/9<101/901$ for the **old** proxy and midpoint. |
| R1 Thm 4, block crest and stereographic geometry | N0 | R1.4, R2 Q1–3, R4 `stereo,parity` | Unit blocks give peak/RMS at most $\sqrt{d_0}$ by fixed total energy. Opposite tiny signed chart inputs can round identically. No raw tensor or W4 accuracy guarantee. |
| R2 Q1–3 precision envelope and CrystalSpinor transfer | N1 | R2 §2.2, §§3,6, R4 `boundary,parity,stereo` | Normalization of a perturbed unit vector needs error $\eta<1$, giving chord at most $\sqrt{2-2\sqrt{1-\eta^2}}$ by tangency. Include clipping, coefficient and chart errors. |
| R2 R1 realification and three-factor minimum | N1 | R2 §2.3 proof, R4 `WY` | For $0<r<1,\sin\phi\ne0$ two symmetric real axial factors $GF=rR_\phi$ would force $G^2=r^2F^{-2}$ and common axes on the active plane. Three suffice allowing reflection gate 2. A general two-channel real block is equivalent. |
| R1 Thm 5, R2 R2–3, untied impulses, observation and carrier | N0 | R1.5, R2 §2.4, R4 `LOP3,boundary` | $(1+q)/(1-q)$ is an amplitude ratio for fixed kicks. Tied target ratio is one. Sampling at $\sin(\omega\Delta)=0$ is rank deficient. A central phase is invisible on rays. |
| R1 Thm 6, nine-point stencil, $D_4$ decomposition and Schur solve | N0 | R1.6, R2 D1, board and precession receipts in §10 | Fourth-degree isotropy gives the 4:1 ratio, with no sixth-degree extension of that nontrivial stencil. Multiplicities $(10,6,6,10,16)$ give 528 operator parameters. A 10-orbit average erases the sign sector. Block FLOP ratios exclude transforms. |
| Strang-D4-PCS and repaired color/averaged sweeps | N1 | R2 D1–3, §5.3, R4 `spin,boundary` | Linear half averaging orthogonal units gives squared norm $1/2$. One freeze is first order in general. A fixed sweep order can break symmetry, and zero mean defeats projection. |
| R2 G1–2, R3-E matched strip and R4 mismatch | N1 | §5.1, R4 `carrier` | Equal modal magnitudes permit raw sign flips. Even-length demodulation needs calibration, odd lengths tie. No game causality. |
| R3-E rational coupled RK2 | N1 | §§5.2–5.3, R4 `spin` | The numerator is polynomial. Projection divides. Singular checkerboards and strict energy increases block unconditional stability or speed claims. |
| R2 M1–4 reciprocal delta, hashes, windows and exponential tails | N1 | R2 §2.6 proof and Task B audit, R4 `boundary` | Eight bindings, six queries, $d_k=32,d_v=24$, 16 keys and values. Two coincident full writes already fail. Fixed linear scalar read rank $\le d_k$ per bank. Independent uniform overwrite at $d=64$ gives oldest MSE $2[1-(63/64)^{N-1}]$, limit 4 at $1/10$, survival below $2^{-180}$ after 8,191 writes. This law excludes learned routing. |
| Finite-state retrieval and Dory NoPE 19/26/33 | N0 | R2 M3–4 counting, R4 `boundary` | 8,192 arbitrary independently queryable 16-way values require 32,768 bits. A $64\times32$ A8 array holds 16,384. No claim about a full model's required live set. Retain tagged KV. |
| SG-Hub Stiefel maps, PRH, Ky Fan, $O(k)$ and gauge | N0 | R1.6, R2 S1–2, I1–4, Stiefel receipt, R4 `SG,boundary` | Image 7 assigns row orthogonality to Visus. Soma needs column orthogonality for the tall isometry. Zero off-block mixing with eigenvalues $1,1/2,3/4,3/8$ can select pure nuisance. A gap in the wrong objective is harmful. |
| R3-D SG-Hub v2, Schur score and finite calibration | N1 | §§4.1–4.2, R4 `SG` | Known target span and true covariance are load-bearing. Full rank can fail with probability above $9999/10000$. |
| R2 S3–5, I1–6, posterior scatter, streaming audit and same-fault witness | N1 | R2 5,280 cases, §4.3, R4 `posterior,SG` | Present-only zero scatter misses future distinctions. A rare posterior makes the upper bound arbitrarily loose. Unknown support stays unknown. |
| R2 D3, I2–6, B6 orientation, XOR, prefix and refinery | N1 | R2 §§2.5,2.7,4.5, R4 `boundary,window` | Two-sided determinants lose orientation. For independent fair $S,X$, the mask $S$ matters once $O=X\oplus S$ arrives. Omitting action $A_1=S$ makes repeated $A_2=S$ look informative. A decoder improvement need not raise information. |
| Gram defects, Schur complements, rank-one updates, chirality identities | N0 | R2 S1–4, D3, earlier Lean scopes | Rank of a PSD defect counts linear completion coordinates. It does not count bits. One-sided determinant needs invariant weights and a nonzero moment. No fixed small linear dictionary covers all nonconstant Walsh parities. |
| R2 X1, Dory terminal exit and 72 KiB residual | N1 | R2 §§2.7–2.8, §7, R4 `boundary` | $R/2$ can turn and contract. A 68.7° transition alone proves no expansion. $X=ab$ on fair signs has affine MSE 1 with zero conditional variance. A fitted squared residual near 23% cannot certify lost bits. |
| Minimal machine, suffix tests, reversibility, infinite index | N0 | R2 B1,B3,I6 | A reset cannot be a quotient of a finite permutation on a closed state set. A one-step reversal tag needs the largest preimage count. A binary fault with posterior odds $2^n$ already has infinite exact index. |
| R2 B1–5 and R3-A autonomous minimum | N1 | §1.1 proof, R2 B4, R3-A, R4 `aut,delay` | Requires an actual contraction on reachable fibers and autonomous core. Width, decoder cost and accessibility are separate. |
| R3-B and R4 delay, width, ternary encodings | N1 | §§1.1–1.2, R4 `delay,packed,ternary` | Exact power-of-two budgets. Root counting does not decide arbitrary alphabets. The one- and two-bit walls are 17 and 26. |
| R4 window characterization, idle bound, group separation | N1 | §§1–2, R4 `window,group,hall,idle` | Stronger than trajectory counting. Necklace decycling is N0. Paying for a clock changes the state model. |
| R3-C scalar quantization | N0 | §3, R4 `round,SR` | Ties matter. Signed floor traps negative states. Stochastic absorption lacks a deterministic deadline. |
| R4 implemented sticking-floor audit | N1 | §3.1, R4 `pair,dyadic` | Recheck the complete driven pair graph. A persistent phase or a single uncatalogued path invalidates certification. |
| Weaver B1–3 projector, velocity chart, historical operator analogies | N0 | Weaver report and R4 `boundary` for projector controls | $H+D_{\rm hc}=(1+r)I$, $HD_{\rm hc}=rI$ for complementary loss. With exchanged axes coincidence needs two dimensions for nontrivial damping. Scalar cancellation repair needs guard bits. No common physical mechanism inferred. |
| Weaver B4 lattice order and odd-square theorem | N0 | §6, R4 `LOP3,parity` | Specify lattice, norm, size and unclipped endpoints. $L=0$ invalid. |
| Weaver B4 Gray decoder, dyadic carrier, B5–6 combined audits | N1 | §§2–6, R4 `LOP3,dyadic,spin,boundary` | Phase truth tables survive. Ideal gain does not transfer to an unspecified store. Four-phase sensing does not preserve arbitrary timestamps. |
| PR-CW-TE, CrystalSpinor and Dory/Nanbeige proposals | N1 | §7 design and local source audit only | No GPU training, inference speedup, model replacement, safety or generalization claim. Scope every success to a task, precision and support. |

## 9. Top three next builds, ranked by impact per cost

These are preregistrations. No job, kernel, model download, controller change, Lean build or publication was started. The ranking favors an inexpensive chance to reject the integrated design, then a durable formal result, then the narrower hardware payoff.

### 1 · RTX 3080 Laptop, 8 GiB, Stage 1 under 15 minutes

**Question.** Can the typed implementation retain exact event behavior, improve learned depth extrapolation and survive real quantization at measured cost? Run two tracks in **one** timed job. The exact track is mandatory even if the learned model scores perfectly. A learned model cannot defeat the memory theorem unless its entire state satisfies the theorem's hypotheses.

**Admission and clock.** Only after the existing Dory job and host health gate, with an idle GPU. Build the missing harness first. Freeze source, data hashes and manifests before starting. Preserve the sibling's future host guard, no swap, one job and at most 2.5 GiB peak device memory for this microstudy. Count allocated, reserved and total process usage. Use $B=32$ effective, fixed microbatch 4 with eight accumulation steps, shared token order and paired seeds **101, 202, 303** from CrystalSpinor. No hidden offload or concurrent training. For the latency comparison use 20 warmups and 100 synchronized paired repeats at batch one and 32, timing serialization and rollback separately. Record compiler, kernel hash, memory, bytes moved and median and p95 latencies. Allocate 60 s admission and warmup, 90 s exact replay, 540 s training, 150 s evaluation, 30 s teardown, **870 s total** including compilation and synchronization. A preflight throughput miss, timeout, OOM, missing seed, changed allocation or incomplete comparison fails feasibility. Publish partial logs without selecting a winner. No run-time extension or dropping arms to rescue a pass. This revises the unmeasured 8.6-minute estimate.

**Track E, compiled event path.** Implement the four interfaces of §7 at batchable independent start states. A signed-mask dock uses the four-state $S,O=X\oplus S$ fixture, raw/one-sided vs Gram-blind codes, complete vs omitted action, known SNR row vs naive, sign-shift and unknown-support control. For the exact delay interface the dock is identity on $(u,a)$. Isolate the task channel, disabling all other queryable memory, position, clock, anchor history, residual bypasses and KV. Feed only its committed code to a one-time decoder. Exercise the actual state serialization and kernel path used by the learned harness.

| Arm | Frozen treatment | Pass or required failure |
|---|---|---|
| E0 | Flat digital FIFO plus parity, $n=12,16,17,25,26$, and equal-byte padded controls | Exact reference, report both allocated and useful bits |
| E1 | Autonomous minimal A8 and one-bit-short truncation of its protected FIFO. Include Q1.15 at 12. | Exact at minimum. A merged tail pair must give a distinguishing suffix below minimum. |
| E2 | Plain and packed A8 repeaters where §1 supplies packing, binary $k=1,1,2,2,3$ respectively. Disable the relay write as an ablation. | Exact valid paths. Force one bit at 17 and two at 26 by dropping the oldest excess position, then test the distinguishing pair. Require an error or a failed hypothesis. |
| E3 | Group schedules in §2, full digital product, free-running clock removed, and a deliberately supplied clock counted separately | Equal outputs, decoded phase and full transitions. Reject any binary order-64 success lacking complete state and idle proof. |
| E4 | Five-valued scalar null at $4/5$ plus shifted and symmetric leakage at $1/2,5/6,15/16,31/32$. Compare ties-even, away, signed floor, truncation and reproducible stochastic draws. | Enumerate stored scalar inputs, test two-copy differences under §3 and §6 drives. Expect the specified sticky counts and cycles. Scrub the sticky channel after each write, and compare a separately charged digital latch. |

At 12 exhaust all 65,536 start/input cases over A8 and Q1.15 per comparable pair of layouts. At 16 exhaust $2^{17}\times4$ A8 transitions. At larger sizes use §1's basis probes plus 256 paired 1,024-tick streams per size and seed, including zero, alternating, burst and single-bit histories. Compare chunk sizes 1, 4, 16, 31, 64 and a partial final chunk, reject a branch at each seam and replay the accepted branch. Test every transition of the group collision certificate and all 512 idle windows. Reject a missing negative control through an explicit runtime check. One wrong answer, off-code write, violated claimed edge, differing commit, silent support miss or undetected negative control **kills exactness**. A memory lower bound forces at least one adversarial miss. Average accuracy can remain high.

Pass the decoded output and the protected context through an identical frozen terminal readout on paired E0/E1/E2 replays. In a separate diagnostic prepend a 12-tick binary event prefix to the four- and eight-binding T2 records, outside the original byte sequence. Use the delayed parity output at tick 12 to select one of two bound keys. Route only the selected query into the byte model and charge the held selector until query time. No raw prefix enters its input. Verify identical selected queries, downstream logits and decisions on identical byte contexts. Run the sticky and disabled-write controls with paired prefixes differing in the decisive old bit. Report the task-interface budget separately from the full learned model. This makes the core swap observable in the integrated pipeline without crediting the learned bank as one bit of memory.

**Track L, learned comparison.** Use the same byte vocabulary 256, recurrent depth 4, two shared physical layers, AdamW with learning rate $3/1000$ cosine to zero, weight decay $1/100$, clip 1, BF16 activations where supported, FP32 solves, reductions and reference replay, chunk 16. Use a common **240 optimizer updates per arm and seed** cycling T1, T2, T3 in order, 80 updates per task, on a single multitask checkpoint. Train each arm from scratch at sequence length 128, mask padding and balance tasks by the mean loss over predicted positions per update. This is a smaller screening experiment than separate 600/300/350-step trainings. Report equal-update and equal-time results. It cannot validate the original training budget.

| Arm | Exact configuration and purpose |
|---|---|
| L1 | Typed CrystalSpinor, 64 spins, 2 layers, 128 FFN spins, 4 delta heads of $32\times48$, block $SO(3)$ exit, 815,304 baseline trainables. Include the parameter-free E interface. Price all bank and streaming carries as persistent until certified. |
| L2 | Looped causal RoPE Transformer, $d=192$, four 48-wide heads, bias-free Q/K/V/O and SwiGLU width **366**, two RMS scales per layer and one final, separate token and output matrices. $2(4d^2+3d\cdot366)+5d+512d=815{,}808$. The old width 544 exceeds the match under this convention. |
| L3 | L1 without the reciprocal bank, FFN 270, 816,120. Test local context alone. |
| L4 | L1 with $\gamma=0$, FFN 141, 815,612. On held-out calibration only, choose the closest damping bias offset from $\{-20,\ldots,20\}/20$ to match the 4-to-8 log kick slope within $0.02$. Reject an unmatched comparison. |
| L5 | Same trainables as L1. Insert the shared block rotation after **every** refinement and read that state without rotating twice. No progress input. This changes feedback, isolating the terminal placement. |

Recount active trainables, including changed heads, and require spread at most 1%. Use the same output normalization policy for corresponding spin arms. Run a frozen identity-exit and E4 quantizer swap on L1 as diagnostics, separate from retrained arms. Use read-after-write consistently for the main recall task. Log a read-before-write replay for the historical comparison. Materialize every per-layer, per-loop chunk carry when streaming. Compare against the whole-sequence reference. Float agreement is diagnostic. A bit-exact label requires the same integer arithmetic tree, state, flags and decisions. The full spin loop gets a strict contraction label only after a common-core proof. Otherwise the certified contracting part is the compiled channel and the learned part is an empirical refinement.

**Data and metrics.** Use the first 2,500,000 raw UTF-8 training bytes and the first 49,152 validation bytes of WikiText-2. Hash files and exact split. Reserve the first 16,384 validation bytes for calibration and score the remainder in disjoint 512-byte blocks, also cut into 128 and 256 with matched scored positions. Report bpb at all three lengths, depth 4 and 8. T2 uses 16 keys and 16 uniform independent values, 1, 4 or 8 distinct bindings in slots 8–40 with unambiguous delimiters and distinct filler alphabet. Query a uniformly chosen bound key at length minus eight. Use 128 held-out examples per load at 128 and 512, plus independently redrawn values retaining the old answer and a matched exact tagged table with charged storage. Include overwrite and oldest-key probes. A permutation of intact bindings is **not** a destructive decoy. T3 uses approximately balanced-result postfix addition modulo five and XOR trees, half of each, depth 1–4 train and 5–8 held out, generated with a 128-token cap and at least one branch reaching the specified depth. Allocate result classes as evenly as integer counts permit. Use forced distinct task markers for T2 and T3, with a masked prompt and loss only at the answer position. Use next-byte loss for T1. Evaluate 64 expressions per operation and depth at loop counts 1, 4, 8 and 12. Draw a separate fixed calibration set of 64 T3 sequences. Use evaluation batches of 16. Reuse the depth-4 and depth-8 states on the same pass to depth 12. Run the depth-one shortcut probe on reference arithmetic. No target token may be available before prediction. For one refinement step use chance 20% and 50% separately. Flag a shortcut above chance by 5 pp at expression depth at least four. Measure perturbation gain with tangent kick $1/100$ and stress at $2.5$ times the step size.

On the same test examples evaluate reference, W4A8 (signed $[-7,7]$ weights in output-row groups of 128 with max-absolute scaling, symmetric $[-127,127]$ activation scaling) and strict signed Q1.15. Freeze activation scales on calibration for W4A8, record zero-group behavior, and run dynamic scaling only as a charged control. Use the smallest covering power-of-two per weight matrix for Q1.15, fixed activation grid $[-32768,32767]/32768$, widened accumulators, nearest-even and explicit saturation at every declared store. Quantize persistent writes inside the recurrence. Log pre-store peaks, endpoint clips, denominator minima, nonfinite counts, pair survival, exit margins and bytes including tags and copies. Run E4 variants at recurrent stores on paired T3 fixtures. Report floating nonlinearities separately. Fake quantization does not qualify as an integer kernel.

**Gates.** Predeclare primary learned endpoint as T3 mean over both operations and OOD depths at 12 loops. Use identical examples per seed, 10,000 paired bootstrap resamples by whole independent sequence or LM block within seed, 95% intervals and each seed's raw results. Use a separate fixed bootstrap seed 404. Require all three seeds to meet point gates and positive paired lower bounds for gains. A confidence interval straddling a required gain threshold is inconclusive. No tuning on the test set. Three seeds give limited evidence on training variation.

| Gate | Advance | Hard rejection |
|---|---|---|
| Integrated budget | E passes. Repeater beats E0 by at least 10% in end-to-end median latency or measured energy at equal task and no p95 regression, including packing, traffic and repair. | Any false exact claim dies. A digital tie or loss removes the hardware advantage. A core-only savings claim must still report raw cost. |
| G1 precision | Both quantizers lose at most 0.01 bpb and 0.5 pp. Unit-block crest at most 1.7321, zero clips for a zero-clip claim. Require at least 10 pp or 0.25 bpb smaller Q1.15 loss than L2 for a comparative claim. | Loss above 0.05 bpb or 2 pp, any claimed hidden clip, or L2 matching within 2 pp defeats the corresponding advantage. |
| G2 recall | At 512, at least 95% single and 80% four, L3 at most 15% single, decoy at most 10%. Report eight separately. | Single below 85%, lead over L3 below 50 pp or decoy above 15%. Any tagged-table miss kills the exact ceiling. |
| G3 bytes | Beat L2 by at least 0.15 bpb at 512, ID tax at most 0.08 bpb. | ID tax above 0.15 or loss to L2 at 512. |
| G4 phase | L1 exceeds matched L4 by 5 pp on T3 or 0.03 bpb at 512, with negative measured slope and finite stressed trajectory. | Ties within 1.5 pp and 0.01 bpb together remove the 1D phase claim. A nonfinite stress result rejects stability. |
| G5 exit | L1 gains at least 5 pp over L5 on the primary endpoint with at most 1 pp ID loss. Gain at least 3 pp over its own depth 4 OOD, with at most 1 pp ID degradation at 8 and 12. | More than 3 pp ID drop, divergent loss, hidden loop counter or unreported exit feedback. A smaller residual alone is insufficient. |

Other outcomes are holds. Require E correctness and G1, G2, G3, G5 before any scale-up proposal. G4 selects whether to retain precession. Hardware adoption needs its own cost pass. Run the paired 2D experiment separately only after a stable solver reference exists. Use 12,000 six-square training positions, 500 paired openings per seed per size on 8, 10, 12, both colors, explicit Cayley, single freeze, RK2, color, damping-matched zero and conjugate-pair controls. Compare fixed, demodulated and magnitude heads. Require at least 8 pp gain over both matched controls per size and positive paired lower bounds. Reject the proposed size mechanism without its predicted signed pattern. No board claim from the 1D screen.

### 2 · Lean 4 and kernel replay in Foundation-0/math0

Propose `studies/contracting-workspace-and-protected-memory/`, pinned Lean and Mathlib v4.36.0 in a standalone study, with a pure finite core first. Port statements explicitly from differing toolchains. Keep every assumption visible, including reachability, alphabet, shared inputs, redundant encodings and initial padding.

| Dependency order | Theorems to deliver | Mandatory negative control |
|---|---|---|
| 1. `TaskQuotient`, `GridMemory` | Suffix factorization and minimality, $E_j$ recurrence and stability, integer-distance induction, autonomous surjection and nested code, all-prefix width bound | Full-box edge lemma and a nonminimal-output example |
| 2. `FeedbackWindow`, `DelayParity` | Both window implications, root inequality, one-color iff, exact binary delay formula, A8 and Q1.15 instances, ternary local decoder as a verified finite table | Reject 1 bit at 17 and 2 at 26. Require the 12-step positive witness. |
| 3. `IdleCycles`, `GroupCodes` | Idle walk disjointness, verify the 60-word hitting set via a decreasing rank on its complement, reset attainment, $H=1$ matching iff, $S_3$ triangle impossibility, $D_{32}$ ternary and binary small-group decoders | Binary order 64 and unrestricted three-color $S_3$ at $H=1$ must fail. No reliance on an unproved general decycling theorem for the finite result. |
| 4. `RoundingFloor`, `PairHorizon` | Signed tie sets, scalar clamping, stochastic unit survival, finite pair recursion and cycle equivalence, forced square, Gray tables and dyadic limits | False symmetric half-up count, false universal truncation and deterministic stochastic deadline |
| 5. `PosteriorSchur`, `DockLoss` | Pair and streaming scatter, zero iff supported posterior factorization, SNR projection, slope and relative perturbation, finite same-target loss law, entropy interval | Full-rank sign error and raw posterior erasure |
| 6. `OrderedDefect`, `RayCap`, `Strip`, `CoupledPade`, `OddGrid` | Ordered zero-safe identity and reversal, three-factor lower bound, cap determinant, odd/even path formulas and mismatch, determinant and trace criterion, stability polynomial, checkerboard, odd-square reduction and distance gap | Zero-key coefficient, odd-length strict-gain claim, south annihilation, $(L,d_0)=(1,12)$ |

Ship modules 1–4 first. Use kernel-reduced finite certificates or proved checking functions with explicit witness data. For the general corner converse prove or import a checked three-square theorem, otherwise label that implication conditional. The Gaussian distribution calculation is a later probability-library project. Compile cleanly with `-DwarningAsError=true`, forbid `sorry`, `admit`, custom axioms and `native_decide`. Audit every declaration transitively against only `propext`, `Classical.choice` and `Quot.sound`. Replay each module using a separate `lake env leanchecker ProtectedMemory.ModuleName` process with pinned compiled imports. Require all exits zero, a true external control accepted and a deliberately false declaration rejected by the kernel. Verify manifests and independent oracle parity. A specification mismatch or a skipped obligation blocks the corresponding claim even if the rest builds.

### 3 · SiliKernels to SiliSense, observe before control

Build an offline and then shadow-only four-bin diagnostic. The hardware attraction is cheap exact phase partitioning. The ideal resonance ratio is a separate reference calculation. No voltage, frequency, rollback or safety policy changes are authorized by these results.

1. Add a proposed `silikernels/cuda/sm86/quad4_tbr8_sm86.cu` and independent byte-table reference. Inputs are 32-lane masks plus two phase planes, or a time-ordered byte per event. Emit four counts, signed I/Q, total count and a missing-event flag. Keep the original timestamps for arbitration. Compare four LOP3 planes plus POPC, fixed-mask POPC, a 256-entry lookup, a packed integer multiply implementation and FP16 demodulation. Price formation of planes, loads, reductions, stores and power. Use a small lookup for byte power if claiming zero multiplies. Capture PTX, disassembled SASS, register use, spills and compiler version. The four-instruction ceiling applies to phase partition only.
2. Run every mask/label and byte, aligned and antiphase pulses, same-count collisions, missing ticks, jitter, wrap, saturation, branch replay and 32 independent lane patterns. Maintain a separate widened shift/subtract rotor with $s=4,5$ as a **negative control** against ideal arithmetic. Demand bit-exact agreement with the selected integer policy including §6's cycles. One wrong output, silent overflow or lost timestamp distinction claimed as preserved kills that use. Report ideal and implemented powers separately.
3. The local `silisense/silisense/razor.py` uses `a16_rotate_bitplane_idx(epoch_u32)` with `epoch & 3` and `EPOCH_TOKENS=256`. At an assumed 30,000 token ticks/s, four epochs span 1,024 tokens, or $1875/64$ cycles/s. This differs from a four-token resonator at 7,500 cycles/s. The scanner itself creates a phase pattern. Keep the existing `include/razor_abi_4byte_sys.h` interface, SEC/DED, folded upper-bit checks, CRC and rollback untouched. Read a copied stream into a sidecar, document the true event clock and loss counters, and export summaries asynchronously. The rotating plane alone sees $0,16,16,16$ of 48 upper single-bit locations per selected phase, with union 48 only for persistent or replayed faults. A transient between visits can disappear.
4. Preregister 20 warmups, 100 synchronized repeats per batch of $2^{10},2^{16},2^{20}$ bytes and batch-one integrated overhead. Require bit parity, zero multipliers in the claimed signal path, at most four partition LOP3s, over $4\times$ bulk throughput versus FP16, over $1.2\times$ versus the fastest integer null and no p95 regression. Reject the optimization on an integer tie within $1.2\times$, an uncontrolled energy comparison or hidden staging cost. For shadow logging require under 1% added p95 token time, zero changed baseline alarms or rollback decisions, no silent drops, and at least 5 pp paired detection gain at a frozen 1% false-positive rate over the best count-only baseline. Use held-out whole epochs, independently shifted injection phase and phase-shuffled clean logs. Reject an apparent effect explained by the scan schedule or duplicated by the timestamp null at equal cost. No actuation from this test.

**Systems fallback.** Leave Dory NoPE 19/26/33 intact. If the bounded real GDP path is pursued, first compare sequential, fused and WY at $64\times32$, three writes, lengths 128, 512, 2048 and 8192, ragged chunks, zero keys and reject/replay. Require scaled max errors at most $10^{-11}$ FP64 and $10^{-5}$ FP32, zero committed-state or token mismatch for an exact label, at least 10% latency or peak-memory saving without regression in the other, and the inherited 1.60 ms proposal and 3.3 tokens/cycle gates where applicable. Before cache replacement require zero misses at stated tagged loads, teacher-forced paired upper excess at most 0.005 bpb from 1K through 8K and free-run token identity. For Nanbeige4.3 compare a cache-aware draft with target-only and cache-blind drafts on matched in- and out-of-domain traces, counting verification, rejection, rollback and all KV bytes. Require identical accepted tokens and a positive lower bound on end-to-end throughput gain. Do not convert the sibling's model-fit, throughput or spend projections into measured results.

**Queue reconciliation.** CPU order is C5 feedback and rounding, C1 realization, C3 support, C2 ordered rollback, C4 precision, C6 coupled solver. Accelerator order is G-B2 with the Stage-1 screen, G-A compilation, G-E timing with the shadow kernel, G-D retrieval, G-C2 boards. This ranks new work. The finite certificates above cover specified instances. Some parameter sweeps from R2 and R3 remain unrun.

## 10. Evidence, reproducibility and open questions

**Inputs inspected directly.** [R1](ROUND1_NEON_XHIGH.md) and [its output](ROUND1_ORACLE_OUT.json), [R2](ROUND2_ASTRA_ULTRA.md), [R2 output](ROUND2_ORACLE_OUT.json) and [receipt](../ROUND2_ASTRA_ULTRA_RECEIPT.md), [R3](ROUND3_NEON_XHIGH.md), [R3 verifier](verify_round3_synthesis.py) and [R3 output](ROUND3_ORACLE_OUT.json), [Weaver findings](../convergence_weaver/FINDINGS.md) and [Wave 1](../convergence_weaver/WEAVER_WAVE1_REPORT.md), and the CrystalSpinor sources in §6.3. The R1 and R3 manifests passed. R2's three hashes matched its receipt. R2 records 222,940 predicates in 41 groups and R3 records 130,878 in six. Those totals are separate from R4. Prior kernel evidence is scoped to the receipts for [LLG](../OPUS56_LLG_EWALD_LEAN_RECEIPT.md), [D4 and Schur](../OPUS56_D4_SCHUREIG_LEAN_RECEIPT.md), [WY](../OPUS56_HOUSEHOLDER_WY_ESCAPEMENT_RECEIPT.md), [Stiefel and information](../OPUS56_STIEFEL_PROCRUSTES_INFO_RECEIPT.md) and [Laplacian and precession](../OPUS56_LAPLACIAN_PRECESSION_RECEIPT.md). No R4 theorem is being presented as kernel-checked.

**Restart and execution.** The recovered `verify_round4_final.py` measured **54,976 bytes** rather than the restart note's 54,354. Its SHA-256 was `ba4acfcfbecf388e28d9340ec4a28602af7c34e9b75b906b443a508e774a7fc4`. All three modes passed on that version before extending it in place with shorter group alphabets, driven cycles, stronger grid and mismatch checks, and cross-round controls. The final source is 59,699 bytes. No earlier verifier is imported or invoked. Python 3.14.8 ran the three final modes sequentially with GPU visibility empty and a 512 MiB address-space cap per process. Peak child RSS was **25,784 KiB**. The checks use integer and Fraction arithmetic with ordered pairs or real blocks. Static inspection found zero assertions, float or complex literals, float or complex casts and true-division operators. The only math calls are integer square root and gcd. Strict JSON decoding rejects noninteger numbers, nonfinite values and duplicate keys.

**Final result per mode.** PASS, **2,264,237** successful predicate calls in **21** groups. Repeated calls inside finite loops are counted individually. These are neither independent samples nor a count of theorems. All three stdout streams compare byte for byte to the same **14,146-byte** reference including the final newline.

| Predicate | Count | Predicate | Count | Predicate | Count |
|---|---:|---|---:|---|---:|
| `aut` | 594,203 | `window` | 19,861 | `idle` | 903 |
| `group` | 205 | `hall` | 744 | `delay` | 187,689 |
| `packed` | 13,295 | `ternary` | 1,048,580 | `pair` | 15 |
| `round` | 279,888 | `SR` | 55,630 | `SG` | 2,804 |
| `posterior` | 22 | `WY` | 58 | `boundary` | 107 |
| `spin` | 14,505 | `stereo` | 272 | `carrier` | 1,230 |
| `LOP3` | 1,301 | `dyadic` | 41,225 | `parity` | 1,700 |

Replay from `peer_pingpong/` in Bash without overwriting the certificate.

```bash
set -eu
export CUDA_VISIBLE_DEVICES='' OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
ulimit -v 524288
out=$(mktemp -d)
python3 -I -B verify_round4_final.py > "$out/plain"
python3 -I -O -B verify_round4_final.py > "$out/optimized"
python3 -I -B -W error verify_round4_final.py > "$out/warnings"
cmp "$out/plain" ROUND4_ORACLE_OUT.json
cmp "$out/optimized" ROUND4_ORACLE_OUT.json
cmp "$out/warnings" ROUND4_ORACLE_OUT.json
sha256sum "$out/plain" "$out/optimized" "$out/warnings"
sha256sum -c ROUND4_SHA256SUMS
```

**Still open.** Five versus six symbols for delay 26, three versus four for $D_4$ at $H=2$, exact minimum transient widths, general nonlinear stability regions beyond the proved linear boundary, and implementation cost. None is needed for the sharp binary delay result, the order-64 separation, or rejection of the universal rounding, SNR, phase and solver claims.
