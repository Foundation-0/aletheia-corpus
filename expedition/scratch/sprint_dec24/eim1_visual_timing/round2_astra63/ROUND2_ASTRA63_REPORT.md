# EIM-1 Round 2 | What a scheduler can recover from the bronze dial

**Astra63 · 26 December 2026 · CPU verification**

**EXACT** means a decoded count, a finite exhaustive check, or a theorem under the specified model. **MEASURED** means a pixel fit or a sampled statistic. **TRANSFERABLE RULE** denotes a proposed implementation with explicit prerequisites. **FALSIFIED / OPEN** marks a counterexample or a limit of identification.

|Question|Result|
|---|---|
|What should be optimized first?|**EXACT** The global minimum set under componentwise minimization has three designs. All have zero extra holding. On the first program, 2 → 4 buffers saves zero beats. At two buffers, changing the order saves one beat.|
|What does area charge?|**EXACT** A quadratic integral of remaining transfer work. Thirty-four of 106 area values admit different holding totals. A known program plus area suffices for the aggregate costs in this finite dataset.|
|Does the dial measure stalls?|**EXACT** Of 224 disabled Ask buttons, 159 mark end of work and 65 enforce lane exclusion. Counting along whole paths changes 224 vs 224 into 308 vs 833.|
|Is there an accelerator scheduling primitive in the flower?|**MEASURED** The 13 dots address equal sectors in order $(6+5i)\bmod13$. **EXACT** For 32 items in 32 banks every golden phase incurs 2–5 colliding pairs. Unit stride incurs zero.|
|Is displayed synchrony robust?|**EXACT** Independent rotations of the register cells give $p=0.000323294710$. Omitting the opening and restart lines gives $p=0.0713825765$. A FIFO inverse admits 705–1,081 underlying cross-channel message pairs.|

The [159 schedules](schedules.csv), [766 timeline pages](wavefronts.csv), [DMA runs](dma.csv), [bank and pulse tests](banks.csv), [channel queues](channels.csv), [raster tests](images.csv) and [verifier output](verification/normal.stdout) support the results below. No device was profiled. Information about the agents' work motivates the tests. It supplies no clock ratios, device model, energy weights or additional run data.

## 1. Reconstruction and joint costs

**EXACT.** I read the [Astra report](../round1_astra63/ROUND1_ASTRA63_REPORT.md), [Opus findings](../round1_opus56/FINDINGS.md) and [Opus report](../round1_opus56/ROUND1_OPUS56_REPORT.md) and checked the [current manifest](../artifacts/MANIFEST.json) against every input. It lists 18 files, including the full dial and all 14 present images. The 18 payload hashes match. The Round 1 inventory lists the same payload hashes but a different manifest digest. Descriptions of additional missing items refer to earlier metadata. There are **12** companion images after excluding 08 and 10.

### From instructions to schedules

The [JSON](../artifacts/bronze_dial_full.json) fixes the rules in `first`, `imagine` and `story`. Each buffer has capacity one. An input and an output each take one beat. Issue follows the written list without bypass. Ask at least once per beat, never twice on one buffer. Wait closes the beat, including the final beat. Same-beat issue is ordered in the UI and simultaneous in elapsed time.

Tile $i$ uses lane $(i-1)\bmod B$. The first order is $I_1O_1I_2O_2I_3O_3I_4O_4$. Story takes batches of $B$ and issues their inputs then their outputs, both in ascending order. On each lane the operations alternate input, output. Therefore a nonempty contiguous block with distinct lane letters is feasible, since every previous use has finished. Conversely every beat must be such a block. The verifier tries all 128 boundary masks for each root, reconstructs every page and edge, and compares the lit geometry with the resulting work counts.

|Root|Buffer word|Schedules|Counts for $T=2,3,4,5,6,7,8$|$\sum H$|Blocked Ask / Wait along paths|
|---|---|---:|---|---:|---:|
|A|AAAAAAAA|1|0 0 0 0 0 0 1|0|8 / 8|
|AB|AABBAABB|8|0 0 0 1 3 3 1|0|40 / 52|
|ABCD|AABBCCDD|8|0 0 0 1 3 3 1|0|40 / 52|
|story.AB|ABABABAB|34|0 0 1 10 15 7 1|58|92 / 201|
|story.ABCD|ABCDABCD|108|1 12 31 35 21 7 1|528|128 / 520|

For the first order each input→output cut is compulsory. At $B\ge2$ all $N-1$ intervening boundaries are independent, giving $u^{N+1}(1+u)^{N-1}$. With one lane only $u^{2N}$ survives. Here each story word is periodic. Its beat polynomial is $C_8$ from $C_0=1$, $C_{n<0}=0$, $C_n=u\sum_{j=1}^B C_{n-j}$. This gives the Fibonacci and tetranacci counts and mean $130/27$ for the 108. The 108 contain 14 palindromes and the 34 contain eight. All five languages lie inside the last. No golden-angle rule is needed for these recurrences.

There are 926 reachable pages, 1,241 enabled edges, 873 drawing roots and one sink, `last`. Six named pages accompany 602 decision, 159 completed and 159 Rhythm pages. The 3,158 drawing records comprise 2,450 groups, 31 writings and 677 strokes. The maximum binary64 discrepancy over 6,533 regenerated vertices is zero here. The corrected coordinates are
$$
P(b,r)=(1/2+2r\sin(\pi b/4),1/2-r\cos(\pi b/4)),\qquad
r=6-5(k+du)/8,\quad b\mapsto b+u,\quad u=m/16.
$$
A legal prefix after $b$ beats has $b\le k\le4b$. Conversely split $k$ into $b$ parts of sizes 1–4 and finish after the proposed edge with singletons. With $k+d\le8$ this gives 72/208 possible template arcs and 33/72 dots, including the wrapped endpoint. The 128 rim ticks have twice the per-beat density of the rectangular ruler.

### What is live

Let $i_j,o_j$ denote start beats of tile $j$'s input and output. Use zero-based time and half-open operation intervals. Define
$$
h_j=o_j-i_j-1,\quad H=\sum h_j,\quad
q_t=\#\{j:i_j\le t<o_j\},\quad
p_t=\#\{j:i_j\le t\le o_j\}.
$$
$q_t$ counts complete resident tiles after beat $t$. $p_t$ also charges a slot throughout its incoming and outgoing transfers. The CSV's `peak_live` and `peak_reserved` are their respective maxima. Counting each tile once per covered beat gives
$$
\sum_t q_t=H+N=\sum_{\text{beat cuts}}(\#I-\#O),\qquad
\sum_t p_t=H+2N,\qquad p_t-d_t=\#\{j:i_j<t<o_j\}.
$$
Here $d_t$ is the issue count. The final cut contributes zero. Thus $H$ also counts completely quiet occupied lane-beats. The cut profiles after operations 1–7 are 1010101 in the first order, 1210121 in story.AB and 1234321 in story.ABCD. For a slot of $s$ bytes, $s(H+2N)$ is reserved byte-beats under this lifetime convention. Static allocation can remain $sB$ throughout. $BT-2N$ counts unused transfer opportunities, including holds.

|`2222` beat|Two lanes|$q_t,p_t$|Four lanes|$q_t,p_t$|
|---:|---|---|---|---|
|0|I1 I2|2,2|I1 I2|2,2|
|1|O1 O2|0,2|I3 I4|4,4|
|2|I3 I4|2,2|O1 O2|2,4|
|3|O3 O4|0,2|O3 O4|0,2|

Both use drawing 1497, $T=4$, $A/\pi=43/6$ and four simultaneous issue pairs. Their input/output **direction** traces differ. The second list places two more fills before either early drain. Every output moves from one to two beats after its matching input. $H$ rises from 0 to 4, reserved slot-beats from 8 to 12 and peak from 2 to 4. Their disabled Ask/Wait counts are 4/4 and 1/4. Fewer forced UI boundaries can coexist with longer residence.

**TRANSFERABLE RULE.** Given matched fill and last-use indices, signed timestamps $\sum o_j-\sum i_j$ recover aggregate residence with one accumulator. Alternatively count the integral of a valid mask. Logging only throughput loses this information. The reduction in peak live tiles translates into fewer registers only if those lifetimes actually govern allocation and can be recolored. The dial has no register allocation or spill record.

### Pareto certificate

**EXACT.** Minimize all four components $(T,B,H,A/\pi)$, with $B$ the root's installed capacity. A design dominates another if all costs are no greater and at least one is smaller. Each root has one local winner.

|Root|Rhythm|$T$|$B$|$H$|Peak live / reserved|$A/\pi$|Global|
|---|---|---:|---:|---:|---:|---:|---|
|A|11111111|8|1|0|1 / 1|43/3|yes|
|AB|12221|5|2|0|1 / 2|14285/1536|no|
|ABCD|12221|5|4|0|1 / 2|14285/1536|no|
|story.AB|2222|4|2|0|2 / 2|43/6|yes|
|story.ABCD|44|2|4|0|4 / 4|43/12|yes|

In the first program the winner removes every optional boundary. In a story the winner fills every beat to capacity. These schedules complete at least as much work at every common beat boundary as any rival in their root. Linear interpolation preserves the ordering. Integrating positive squared radius, including any rival's longer tail, proves area minimality. They attain $H=0$. Removing dominated rows gives exactly the three marked designs. The exhaustive comparison also labels each row of `schedules.csv`.
**Sensitivity to the lifetime convention.** With peak live on cuts as a fifth cost, seven rows survive (six distinct cost vectors). AB and story.AB at `12221` both peak at one resident tile. Story.ABCD at `242` and `341` also join the original three, both with $T=3,H=0$ but peaks 2 and 3 respectively. The latter front-loads more work and wins on area. The CSV marks these rows in `front_with_live`. Using peak reservation during a beat instead restores the original three. The four-slot middle beat in both three-beat schedules explains the difference.

## 2. What the spiral integrates and why it almost identifies the rhythm

**EXACT.** Use the continuous linear-in-angle construction, close to the origin by rays, and measure after correcting cell aspect. A beat sweeps $\pi/4$. For continuous unfinished transfer count $R(t)=8-k(t)$,
$$
A/\pi=\frac1{24}\sum_j(r_j^2+r_jr_{j+1}+r_{j+1}^2),\qquad
8A/\pi=\int_0^T(1+5R/8)^2\,dt=T+\frac54\int R\,dt+\frac{25}{64}\int R^2\,dt.
$$
This is an exact quadratic penalty on **unfinished instruction work**, with coefficients fixed by the drawing. Even a transfer that cannot yet issue contributes to $R$. Front-loading decreases this cost at fixed duration when cumulative work dominates pointwise.

**FALSIFIED / OPEN.** It cannot equal residence, unused capacity or blocked requests up to universal rescaling, as `2222` demonstrates. `134` takes three beats with area $5563/768$, while `4211` takes four with $1777/384$. Even at fixed $T$, reversing `134` changes area and preserves issue histogram, peak and pair count. A memory with constant per-operation energy would give identical energy-delay products to these reversals. Wiring, banking, switching weights and leakage are absent. A model charging the squared remaining backlog would implement this objective by design. No independent physical calibration follows.

### Collision proof without looking up 108 areas

Let $k_j$ be completed work at boundary $j$, $z_j=4-k_j$ with endpoints $4,-4$, $U=\sum z_j$, $D=\sum d_j^2$, and $V=\sum_j(z_j^2+z_jz_{j+1}+z_{j+1}^2)$. Direct expansion and telescoping give
$$
1536A/\pi=2352T+840U+25V,\quad
2V=96+6\sum_{0<j<T}z_j^2-D,\quad
(A-A_{\rm rev})/\pi=35U/32 .
$$
1. Equal area forces equal $T\bmod5$. Only 2 vs 7 or 3 vs 8 remain across durations. Put large parts first to minimize area and last to maximize it, by cumulative dominance. The 2-beat area $43/12$ lies below the 7-beat minimum $4111/384$. The 3-beat maximum $5563/768$ lies below the 8-beat $43/3$.
2. At fixed $T$, $168\Delta U=-5\Delta V$. Interior $z$ values are distinct members of $-3,\ldots,3$, so $0\le V\le48+3\cdot28=132$. Hence $\Delta V=\Delta U=0$.
3. Equal sums imply equal parity of the sums of squares. Consequently $\Delta D$ is a multiple of 12. The possible $D$ intervals for $T=2,\ldots,8$ are $[32,32],[22,26],[16,22],[14,20],[12,14],[10,10],[8,8]$, by evening out or concentrating the eight units subject to 1–4. Thus $D$ and the interior second moment agree.
4. The ordered cuts are determined by their set. Complementing both sets reduces the problem to at most three elements. Sum and sum of squares determine a pair via its product. Grouping the 35 triples by those two moments gives just one duplicate, $\{-3,1,2\}$ and $\{-2,-1,3\}$, both with sum 0 and squares 14. They and their complements yield exactly `2141 ↔ 1412` at $11383/1536$ and `13112 ↔ 21131` at $6905/768$. Direct substitution confirms sufficiency.

There are 18 zero-$U$ rhythms, including 14 palindromes. The sampled polygon also preserves just these two collisions. Summing adjacent products along each 16-step arithmetic progression gives $\sum_m r_m r_{m+1}=128A/\pi-25D/(64\cdot48)$, before multiplying by $\sin(\pi/64)/2$. The verifier checks the rational products separately.

**New decoding boundary.** Of 106 areas, 34 have multiple $H$ values, 34 have multiple peak live counts, and 33 have multiple disabled Ask counts. Given the root, each of these costs is single-valued. Even without the root, $T$ and the issue pair statistic $(D-8)/2$ are single-valued by the proof. A lookup can recover them for these sizes. Area has no general proportionality to either. The two collisions still hide which tiles were held, e.g. `0011` versus `1100` for the first pair.

## 3. Decisions, lights and the timing graph

### What the 224 equality counts

**EXACT.** Use each reachable decision prefix once. An empty beat offers only Ask. A nonempty beat offers Wait, and additionally Ask iff there is an unused next lane. End of list also blocks Ask. Let $E$ count empty starts, $D$ nonempty states allowing both, $F$ nonempty states allowing only Wait. Ask has $E+D$ sources. Every nonempty state has exactly one incoming Ask, so $E+D=D+F$. Removing unary vertices gives $D=\text{leaves}-1$ in each rooted binary decision tree.

|Root|$E$|$F$ from reuse|$F$ at end|$D$|
|---|---:|---:|---:|---:|
|A|8|7|1|0|
|AB|23|15|8|7|
|ABCD|23|15|8|7|
|story.AB|54|20|34|33|
|story.ABCD|116|8|108|107|
|Total|224|65|159|154|

Every decision state offers at least one action. On one path the disabled Wait count is $T$, and disabled Ask is one plus the number of forced internal cuts. Their difference counts discretionary cuts, 525 summed across paths. The full-tree identity counts neither stall cycles nor probability-weighted visits.

**General theorem.** For any finite ordered issue tree with deterministic next request, mandatory first issue, one unique post-Ask child per enabled Ask and permission to end any nonempty group, the same bijection holds for arbitrary $N,B,L$ and port constraints. Contract deterministic time skips until the next empty start can issue. If the skips are exposed as $J$ forced Wait-only empty ticks, then $\#\text{blocked Ask}-\#\text{blocked Wait}=J$. For $N=1,L=3$ there are two such ticks, giving 4 versus 2. If neither button advances on an unready empty beat, the machine deadlocks instead. Merging histories or allowing a choice of next tile also removes the bijection in general. The CPU enumerator checks 1,344 unmerged trees with compulsory skips. This explains exactly which conservation law survives asynchronous latency.

### Visible wavefronts

**EXACT.** The 766 rectangular pages are 602 waiting, 159 completed and five named views. Their four records per page reuse 499 dynamic nodes and 764 clock groups. A group is translated by $4c$, where $c$ is the number of Wait clicks. For a transfer starting at $t$, lane $y_0$, direction $b=0,1$ and $u=m\pi/24$, $m=0,\ldots,24$, let $D_3$ round to three decimals. The 50 triples per tile are
$$
s=D_3(t+(1-\cos u)/2),\qquad (s,D_3(4(s-c)),D_3(y_0+(2b-1)\sin u)).
$$
Thus the absolute clock coordinate is linear in sampled time. Cosine gives nonuniform sample spacing. The gradient travels with the same clock. An unasked suffix is laid out serially at $c$ or, after a current Ask, at $c+1$. A further Ask may pull the preview left. The next gold preview can be blocked.

|Decision state|Pages|Incoming now|Previously filled, output unasked|Outgoing now|
|---|---:|---:|---:|---:|
|Wait disabled|224|0|305|0|
|Either enabled|154|49|183|168|
|Ask disabled by reuse|65|73|0|50|
|Ask disabled by end|159|0|0|255|
|Completed plus named|164|0|0|0|

A light is visible from the input Ask through the output beat until Wait retires it. The three data columns total 1,083 stars, checked against every text view. Of 499 distinct records only 206 point at a luminous group. For inter-arc gaps 0,1,2,3 there are 221,132,59,87 records, of which 59,58,39,50 are luminous. The peer's 278 positive gaps include hidden and provisional tracks. There are no intermediate samples across a positive gap. Exact player interpolation remains open.

* Of 378 Ask edges, 73 inputs add a light and 305 outputs change its phase without removing it.
* Of 378 Wait edges, 56,214,73,27,8 remove 0,1,2,3,4 lights respectively. Input lights survive. A disabled button has no edge.
* Sample only immediately **before each chosen Wait**. The lit count is then $p_t$. The middle column's count at those samples sums to $H$ along every terminal path. Earlier decision snapshots can turn a candidate hold into an output on the same beat. In these data no positive hold is forced at an Ask-disabled page.

[wavefronts.csv](wavefronts.csv) records each tile as `-` unasked, `I` incoming, `H` filled and available, `O` outgoing or `.` retired. Each record ID points back to the raw plot array. In [schedules.csv](schedules.csv), digit strings for inputs, outputs and holds are in tile order. Live and reserved strings are in beat order, including the last beat.

### A common max-plus representation, with a boundary

**EXACT.** Write each arc $u\to v$ with weight $w$ as $x_v\ge x_u+w$. The least feasible firing time is the maximum over predecessor bounds. In an unrolled acyclic graph, induction in topological order proves this is the maximum path weight from initialized sources. Equivalently put a single-consumer place with that delay on every predecessor edge. A firing consumes all incoming tokens and sends one to every outgoing place. Source availability supplies initial tokens. Fixed resource order is essential.

* For dial operation $j$, add a program edge from $j-1$ of weight 0, or weight 1 to enforce a chosen boundary. Add weight 1 from the previous use of its lane. Start at zero, add one for final completion. For a proposed cut mask its cumulative starts solve this recurrence exactly iff every repeat has an intervening cut. Without optional cuts the recurrence gives the earliest schedule. Alternatively forbid extra separation by upper bounds when checking an exact proposed mask.
* `count` highlights I1,I2,I3,I4,O4. Each I-to-next-I relation abbreviates a path $I_j\xrightarrow{1}O_j\xrightarrow{0}I_{j+1}$. Combine three paths, the last input-to-output edge and output duration for the five-beat lower bound. The five highlighted operations need not be joined by direct raw edges.
* In [Marionettes](../artifacts/flight_payloads/chunk_163_T14c6.txt), the two incoming edges at a finish each carry the destination's cost. Thus $F_{j,s}=w_{j,s}+\max(F_{j-1,s},F_{j,s-1})$. To connect the machines, gate station A of tile $j$ on its fill completion, and send the last reader's completion to the next producer using that slot. With FIFO order, those return edges advance tile index by $B$ and preserve acyclicity after unrolling. In the periodic graph each slot begins with one free token. If output represents a separate drain, give it its own node before returning the token.
* A varying ready time $b+\delta$ enters a free graph at most once per path. Each downstream finish is $\max(K,L'+\delta)$, with a missing term allowed. A local equality can persist or fail to affect the final critical path. A register channel with next-free placement has the same join $s_j=\max(a_j,s_{j-1}+1)$.

**FALSIFIED / OPEN.** A single autonomous earliest-firing marked graph with fixed delays and fixed inputs cannot select both a voluntary split and its absence. `AB` already has eight choices of completed rhythm for the same input. A switched graph, an external cut word or a Petri net with conflicting choices is needed. The fixed-order timing algebra is shared. The binary UI conservation law has no automatic Marionettes counterpart.

### Solving the bells

**EXACT conditional on the cues.** Fix A ready at zero, $A_1=B_1=1$ from the text. Capitals with subscripts here denote work costs. Interpret −1,+1,+4 as crossings at B1,B2,B3. Then $b-1=1$, $1+A_2=b+1+1$, and $4+A_3=b+4+1+B_2$. Hence $b=2,A_2=3,A_3=3+B_2$. For $d=B_2$, B finishes are
$$
\max(2,3+\delta),\qquad d+\max(4,3+\delta),\qquad B_3+d+\max(7,3+\delta).
$$
At +2 require B2 to tie C1 and strictly overtake it at +3. Since B1 moves from 5 to 6, this requires $c_0=5+d-C_1\ge6$, with $c_0$ initial C readiness. To keep final finish flat through +4 and increase at +5 requires $C_2\le B_3$. Indeed C2 finishes at $7+d+C_2$ at +4 after starting two beats earlier at baseline, while B3 finishes at $7+d+B_3$. After +4 both branches grow at unit slope.

With integer costs 1–6, $d=1,2,3$, there are $0+1+2=3$ possibilities for $(d,C_1)$ and $\sum_{j=1}^6j=21$ choices of $(B_3,C_2)$. All resulting $c_0$ are within the peer search 0–11. The peer's **63** fixes $C_3=1$. The same timing tests leave **378** assignments if $C_3$ can be 1–6. The Astra witness $(d,B_3,c_0,C_1,C_2,C_3)=(1,2,5,1,1,1)$ allows equality at +2 and remains tied thereafter. It fails the strict switch, consistent with the draft's open stage directions.

Freezing a tight edge adds the reverse difference bound, making its endpoints shift together. Contract baseline tight components. For all 63 strict cases, the B0/B1, A-chain/B2/B3/C3 and C0/C1/C2 shifts are $\delta,x,y$. The slack edges require
$$
\delta-1\le x\le\delta+1,\quad y\ge\delta+3-c_0,\quad y\ge x-1,\quad y\le x+2+B_3-C_2.
$$
For $\delta\ge0$ the least nonnegative shifts are $x=(\delta-1)_+$ and $y=(\delta-2)_+$. They also work for the Astra witness. Thus the second and third hands joining at +2 and +3 do not distinguish those cost sets. A lowering policy is unspecified.

## 4. Exactly when to reorder before doubling storage

**EXACT under the following extension.** Use $N,B,L,P$ positive integers. $B$ slots are free at time zero. Input start $x_i$ reserves a slot. Output may start at $y_i\ge x_i+L$ and releases the slot at $y_i+1$. Each beat has up to $P$ independent starts **in each direction**, with fully pipelined latency, independent tiles, no additional hazards, and compulsory time advance if nothing can issue. Inputs and outputs may interleave, each FIFO, with cyclic slot assignment. The first order additionally requires $x_{i+1}\ge y_i$. The original dial is $L=1$ with lane exclusion alone, equivalent to $P\ge B$. Larger $L$ is a modeling choice. A shared single port, unpipelined engine or variable last-read time changes the inequalities.

Index tiles from zero in this section. For $m=N-1$ define
$$
X_i=\max_{0\le j\le\lfloor i/B\rfloor}\left[j(L+1)+\left\lfloor\frac{i-jB}{P}\right\rfloor\right].
$$
Then
$$
T_{\rm opt}(B)=X_m+L+1,\qquad
T_{\rm first}(B)=
\begin{cases}N(L+1)&B=1,\\ NL+1&B\ge2.\end{cases}
$$
**Proof.** Nondecreasing input starts satisfy $x_i\ge0,\ x_i\ge x_{i-P}+1,\ x_i\ge x_{i-B}+L+1$ for existing predecessors. The second inequality is port capacity, the third is slot reuse. Even with interchangeable slots, by the $(i+1)$st start at least $i+1-B$ slots must have been returned, so the same bound holds for ordered start statistics. Expanding paths with $j$ reuse edges leaves at most $\lfloor(i-jB)/P\rfloor$ port edges. Every such path fits. $X_i$ is nondecreasing, so $x_i=X_i,y_i=X_i+L$ satisfies both role capacities, FIFO and release. Sort by start, breaking ties with drains first, to obtain an issue word attaining the bound. First order instead forces successive fills at least $L$ apart, or $L+1$ with one lane. Equality is feasible by immediate drain and overlapped next fill on distinct lanes.

**Necessary and sufficient.** Some legal reordering at $B$ strictly beats the best first-order execution at $2B$ iff $X_m<mL$. Equivalently
$$
N>1,\quad B>1,\quad
\left[L>1\ \lor\ \big(P>1\ \land\ (B>2\ \lor\ N\ {\rm even})\big)\right].
$$
For $B=1$ or $m=0$ the inequality fails. Take $m>0$. For $B\ge2,L>1$, every term is at most $m+j(L-1)\le m(1+L)/2<mL$. At $L=1$ it equals $m$ for $P=1$ with $j=0$. For $P>1$ equality requires $m-jB=0$ and $jB=2j$, precisely $B=2$ and even $m>0$. This proves both directions.

* **Lane-limited $(N,B,L)$.** For $P\ge B$, $T_{\rm opt}=(L+1)\lceil N/B\rceil$. Start a batch per $L+1$ beats. Strict improvement iff $(L+1)\lceil N/B\rceil<NL+1$. At $N=7,B=2,L=1$ both take 8 beats. A partial final batch matters.
* **One producer and one consumer.** For $P=1$, $T_{\rm opt}=N+L+\lfloor(N-1)/B\rfloor(L+1-B)_+$. At $L=1$ and $B\ge2$ the first program already sustains both roles. A general steady stream can sustain $P$ tiles per beat iff $B\ge P(L+1)$, by the reservation bound and the construction $x_i=\lfloor i/P\rfloor$.
* **A specific proposed word.** Add directed edges for list order (0), fill→use ($L$), use→next fill of its slot (1), and each role's $P$th previous use (1). Check feasibility and longest completion against $NL+1$. This test covers a particular batch order, which can miss $T_{\rm opt}$. If the doubled design is also free to reorder, it can emulate the smaller design and cannot lose in this model.

[DMA simulation](dma.csv) contains 1,280 runs. `first` and `double` hold order fixed. `batch` is literal batches including a partial tail. `retime` sorts the witness above. Each cell below gives $(T,H,A/\pi)$. $H=\sum_i(y_i-x_i-1)$ retains the original definition, with avoidable excess $H-N(L-1)$ in a separate column. For the general model I extend the dial to $2N$ transfers by $r=6-5k/(2N)$ and a $1/(2N)$ turn per beat, including zero-load ticks. Beyond one turn this is integrated sweep with multiplicity.

|$(N,B,L,P)$|First at $2B$|Batch at $B$|Optimal order at $B$|
|---|---|---|---|
|4,2,1,4|5,0,14285/1536|4,0,43/6|4,0,43/6|
|4,2,1,1|5,0,14285/1536|5,0,14285/1536|5,0,14285/1536|
|4,2,4,1|17,12,47009/1536|11,12,30247/1536|11,12,30247/1536|
|7,2,1,2|8,0,34687/4116|8,0,7513/1029|8,0,7513/1029|
|16,4,4,1|65,48,2872505/98304|29,48,1286453/98304|23,48,1039511/98304|

Independent enumeration checks all 26,768 FIFO words across 560 combinations ($N=1$–7, $B=1$–5, $L,P\in\{1,2,3,5\}$). A second grid checks the strict classification through $N=32,B=L=9,P=7$. The proofs above cover arbitrary positive sizes.

### GPU and multi-rate implementation

**TRANSFERABLE RULE.** Model a load stage as producer acquire → issue async copy → publish completion, and the compute side as wait for full → consume → release after the final reader. CUDA's [asynchronous copy example](https://docs.nvidia.com/cuda/cuda-programming-guide/04-special-topics/async-copies.html) shows the double-buffer roles. [CUDA pipelines](https://docs.nvidia.com/cuda/archive/13.4.3/cuda-programming-guide/04-special-topics/pipelines.html) describe queue and synchronization behavior. [CUTLASS Hopper GEMM](https://docs.nvidia.com/cutlass/4.8.1/media/docs/cpp/efficient_gemm.html) uses TMA producers, per-stage readiness and consumer release.

1. In a GEMM K loop, hoist independent future operand fills before waits for the current tile. Assign stage $i\bmod B$, generation $\lfloor i/B\rfloor$. Keep the actual `cp.async` completion and inter-thread handoff or TMA barrier protocol, including expected transfer completion and last-reader release. Keep asynchronous matrix consumers' outstanding reads in the lifetime. Overwriting a slot at compute launch needs a separate proof.
2. For KV tiles, prefetch only after page mapping, validity and the relevant producer dependency are known. Preserve mask semantics, accumulation order and softmax dependencies. If a read is still outstanding, extend the release edge. A later result store is separate from releasing its source. Compare per-role issue gaps, occupancy integral, spills and elapsed cycles at fixed tile shape before changing stage count. No numerical GPU speedup follows from the table.
3. For a strict slow consumer every $R=2$ or 4 fast beats, load at $jR$, consume at $jR+L$. Stall-free cyclic reuse is equivalent to $BR\ge L+1$ under the same unit release and separate ports. For $L=4$ the minimum is 3 or 2 slots respectively. With release $C$ beats after launch replace 1 by $C$ and check compute initiation capacity separately. The prologue needs $L$ beats of lookahead. If the slow output feeds a fast recurrence earlier, an extra dependency edge can invalidate the schedule.
4. For fractional average rate $\rho\in(0,1)$, use $e_t=\lfloor(t+1)\rho+\beta\rfloor-\lfloor t\rho+\beta\rfloor$. Telescoping gives either $\lfloor n\rho\rfloor$ or $\lceil n\rho\rceil$ firings in every $n$-beat window. A rational $p/q$ uses an integer accumulator adding $p$ modulo $q$. Fixed 2:1 and 4:1 clocks need the rational rates $1/2,1/4$. A golden slope changes the requested average. Check every actual release-to-reuse distance, and distribute offsets across independent slow groups. This is a scheduling rule for logical ticks. Electrical clock-domain crossing and timing closure require additional information.

## 5. Testing the two explicit graphics

### Image 08 · Operation identity versus pitch

**MEASURED.** In the [chart](../artifacts/images/08_source-static-83.png) the bands start near $y=220+136t$. The margin arcs fit $y=220+136(t+(1-\cos u)/2)$ and $x=105-36\sin u$ for fetch or $120+36\sin u$ for write. This is the rectangular dial's transfer geometry after exchanging axes and scaling. All eight arcs average at least 72.2 grayscale levels above the brighter of their two 6-pixel-shifted controls. The labeled groups are F0, F1+W0, F2+W1, F3+W2, W3. Thus `12221` matches `count` down to tile and role.

**EXACT conditional on these labels.** Three dial schedules have these start times. AB and ABCD request outgoing before incoming on tied beats. Story.AB can issue the same set with a different tie order. Story.ABCD also draws `12221` with $H=4$, but its inputs start at 0,1,1,2 and outputs at 2,3,3,4. The chart rules that schedule out. Neither the buffer count nor the within-band priority is identifiable from the chart.

**MEASURED.** The scale $x=225+156\log_2(f/160)$ fits the proposed fetch values 440,360,480,320 Hz and paired writes at half frequency with offsets +0.349 to +0.421 px. Median interior profiles and local parabolic peaks give separations 155.9959, 156.0125, 156.0108, 156.0185 px. This supports an octave tag. The far ridges give mean ratios 3.0146 and 5.0909. The peer's $40(10+s)$ with $s=1,-1,2,-2$ describes the fitted values, including the simultaneous ratios. The simultaneous ratios are 18:11, 8:3 and 4:3. The chosen grid, ridge windows and visual tails give no independent test of a hardware oscillator.

**FALSIFIED / OPEN.** Both roles issue four times. After the one-band phase delay, both issue once per interior beat. A half-rate write engine could not drain this stream indefinitely at one tile per fetch without batching or backpressure. The factor of two codes the pitch dimension. The schedule supplies a one-beat latency and a common initiation interval.

### Image 10 · A finite address permutation hidden in the phase

**MEASURED.** For the [flower](../artifacts/images/10_source-static-122.png), use clockwise angle from north about (549.5,549.5). A contrast scan on radii 490–495, subtracting neighbors at ±0.32°, finds 24 ticks, long every third. Fitting twelve intervals per side gives $222.48893^\circ$. The earlier peer's local estimate $222.497^\circ$ differs by under 0.01°. With $\tau=(\sqrt5-1)/2$, the model $S=360\tau,\ G=360\tau^2$ has maximum tick error $0.03490^\circ$. The two bright spots are at 0.849552 and 0.849644 of the corresponding oppositely oriented arcs. This is consistent with a shared phase. A single frame supplies no velocity.

A radius-9 brightness centroid near the 13 putative rim positions gives step $137.50588^\circ$, intercept $179.05315^\circ$ and maximum deviation $0.12615^\circ$ from the earlier fixed model $179.018^\circ+iG$. The earlier center-surround fit used 12 strong marks and localized the faint bottom one separately. The current fit is conditional on that identification. The gap identities below apply to the ideal rotation. Every measured gap is within $0.2^\circ$ of its prediction. In sorted order index increments are eight instances of $-5$ and five of $+8$. Modulo a turn the gaps are $2-5\tau^2=\tau^5$ and $8\tau^2-3=\tau^6$, so $8\tau^5+5\tau^6=1$.

**New test.** Divide the full circle into 13 **equal** sectors, independent of the visible two-scale ticks. The measured indices in generation order are

`6 11 3 8 0 5 10 2 7 12 4 9 1`.

The sector sequence is exactly $(6+5i)\bmod13$. The nearest centroid lies $1.40847^\circ$ from a bin boundary. In the ideal model $13\beta=6.4645388\ldots$ for $\beta=179.018/360$, and $13\tau^2=5-0.03444\ldots$. Over $0\le i\le12$ the remaining fractional part stays in $(0,1)$. This proves an exact finite equivalence to stride 5. It does not persist indefinitely. The unquantized angles already distinguish these two rules.

**EXACT conditional on a rotation and the peer's reading.** Set $g=\tau^2$. Warm begins at $1-g$. Its indicator is the carry $\lfloor\beta+(i+1)g\rfloor-\lfloor\beta+ig\rfloor$. This gives `TWTTWTWTTWTTWTWT` for indices −3 through 12, a factor of the Fibonacci substitution $T\to TW,W\to T$. The 15 manually read glyphs through index 11 split into teal 玉寒玉暖你還來嗎玉 and warm 花月我愛你花. Index 12 has an annotated center without a confident glyph. Astra annotated 14 centers from −2 through 11. Opus added both end positions for the radial regression. Using those 16 centers gives $r^2=16615.05\,\mathrm{age}+6970.75$, $R^2=0.999251$, with age $12-i$. Dropping index 12 gives slope 16628.53 and $R^2=0.999096$. Area per radial age step is nearly constant. Reading order, exact character cycles and physical elapsed time remain unverified. The gap ordering and binary factor follow from the same rotation, so their exploratory probabilities cannot be multiplied.

## 6. Dispersion benchmarks and counterexamples

**EXACT model.** Assign $n$ different words to $M$ single-service bins. The load vector is $h$. Score a parallel bank access by $\max h$ service rounds, $\sum\binom{h_j}{2}$ colliding pairs and $\sum(h_j-1)_+$ excess requests. Bank labels are assigned by the layout or request grouping. Merely permuting lanes of a fixed simultaneous address multiset leaves all three unchanged. The 32-bin test has a concrete analogue in [CUDA shared-memory banking](https://docs.nvidia.com/cuda/cuda-c-best-practices-guide/index.html?highlight=local+memory). Equal-address broadcast, vector access decomposition and architecture-specific mappings are outside this experiment. The other $M$ are synthetic bank, channel or phase counts.

For time dispersion interpret the same bins as cyclic launch slots. If each job draws one unit for $w$ slots, $P_w=\max_j\sum_{k=0}^{w-1}h_{(j-k)\bmod M}$ is the peak. This explicitly changes the experiment from simultaneous addresses to scheduled phases. It measures concurrency for rectangular pulses.

* For stride $s$, the period is $d=M/\gcd(s,M)$. Write $n=ad+r$. The visited bins receive $a$ or $a+1$, hence peak $\lceil n/d\rceil$ and pairs $d\binom a2+ar$. Taking $d=M$ minimizes both by pigeonhole and convexity. Any coprime stride works, including powers of two modulo 13.
* $P_w\ge\lceil wn/M\rceil$ by averaging. If $n$ is known, `even` with $b_i=\lfloor iM/n\rfloor$ attains all these bounds at once. The number in a half-open window is a difference of two ceilings at distance $wn/M$, including across wrap. This is a periodic benchmark that uses batch size.
* Golden uses $b_i=\lfloor M\{\beta+ig\}\rfloor$. As $\beta$ varies, counts can change only where a point hits a boundary. Modulo a common bin rotation there are exactly $n$ such starts, represented by $b_i=\lfloor M(i-k)g\rfloor\bmod M$, $0\le k<n$. The right-continuous boundary values cover every interval. The verifier uses integer square roots to compute these floors in $\mathbb Q(\sqrt5)$, including negative indices. `goldMin` and `goldMax` are separate extrema per column, with no claim that all occur together.
* Independent uniform bins have expected pairs $\binom n2/M$ by linearity. The random peak is a sample mean over 4,096 batches per case, seed 260263. [banks.csv](banks.csv) covers distinct $n$ in $\{13,32,M,2M,128\}$, strides 1 through 32 by powers of two, equal spacing, golden zero and image phases, all-phase bounds and random trials.

**32 simultaneous requests.** Entries are peak / pairs. Golden ranges include every initial phase. Last column combines a measured mean peak with the exact expected pairs.

|$M$|Stride 1|Stride 2|Golden image phase|Golden all phases|Random|
|---:|---:|---:|---:|---:|---:|
|4|8 / 112|16 / 240|9 / 114|8–9 / 112–114|11.01 / 124|
|8|4 / 48|8 / 112|5 / 50|4–5 / 48–50|7.04 / 62|
|13|3 / 25|3 / 25|3 / 25|3 / 25–27|5.37 / 38.15|
|16|2 / 16|4 / 48|3 / 19|3 / 17–19|4.81 / 31|
|32|1 / 0|2 / 16|2 / 4|2 / 2–5|3.53 / 15.5|

For $n=M$ a sharper test quantifies phase sensitivity. Sort $u_i=\{ig\}$ from zero. Set $e_i=Mu_i-i$ using the **sorted rank** $i$. A common shift $s$ in bin units yields one item per bin iff $0\le e_i+s<1$ for all ranks. The first item is in bin zero for $0\le s<1$, so wrapping the final item would collide. The uniform phase fraction is $\max(0,1-\mathrm{range}(e))$, respectively .472136, .609903, .586698, .111456 and **0**. The image's 13-bin success lies inside a substantial interval.

|$M$|Optimal $P_2,P_4$ for 32 launches|Golden image $P_2,P_4$|Stride 2 $P_2,P_4$|
|---:|---:|---:|---:|
|4|16,32|16,32|16,32|
|8|8,16|9,17|8,16|
|13|5,10|6,11|5,10|
|16|4,8|5,9|4,8|
|32|2,4|3,5|2,4|

**FALSIFIED / OPEN.** Golden can improve pair counts against aliased strides and independent random assignment. At 32 banks it ties stride 2 on serialization despite reducing pairs. The same stride beats golden for two- and four-slot pulses. Even at 13 bins the optimum two-slot peak for 32 items is 5, while every golden phase gives 6. There is no universal peak-current or bandwidth advantage. Time-varying current, physical HBM interleaving, row locality, arbitration and available issue widths require measurements.

### Sustained channel stress

**EXACT finite simulation.** For 256 frames inject $M$ requests before one service per channel. From zero backlog use $q_{t+1,j}=(q_{t,j}+h_{t,j}-1)_+$. Count extra drain frames by $\max_j q_{256,j}$ and request-frame wait by summing post-service queues through the drain. A fixed pattern yields $q_{t,j}=t(h_j-1)_+$. The golden reset case starts at phase zero every frame. The continuous case uses $i=tM+j$. The independent random column is one seeded realization.

|$M$|Stride 1 drain|Stride 2|Golden reset|Golden continuous|Random|Continuous total wait|
|---:|---:|---:|---:|---:|---:|---:|
|4|0|256|256|2|11|728|
|8|0|256|0|2|43|1358|
|13|0|0|256|1|32|1813|
|16|0|256|256|3|32|3662|
|32|0|256|256|2|32|6143|

**TRANSFERABLE RULE.** For flexible assignment with known bin count, start with a permutation or balanced phase table. When using a streaming rotation, test phase resets. At 32 channels keeping phase reduces total wait from 327,680 to 6,143 in this trace. At eight, resetting happens to give a perfect permutation. These are ideal server queues, with no measured HBM traffic or proof of a constant infinite-horizon backlog.

## 7. A logic-analyzer reading of the register

**EXACT.** The [register](../artifacts/braille_register_168_T2b6d.txt) and [chunk 167](../artifacts/flight_payloads/chunk_167_T2b1b.txt) agree from the dedication onward. Read each cell by subtracting U+2800 and taking bits $(0,3,1,4,2,5,6,7)$ left–right then down. Regenerating the characters checks the mapping. Lines and slots are zero-based. Channel labels start at one.

* $129\times20$ cells encode 1,032 time slots of 16 s, 1,038 displayed messages, 696 active cells and 534 active slots. Peak 9 occurs at slot 7. The cumulative count reaches 1,006 at slots 1002–1003, compatible with the footer's split under time-order preservation.
* There are 285 messages through 228 and 753 from 444. Lines 29–54 give 3,328 s of complete empty rows. The two partial rows add seven empty slots. The maximal empty run is 229–443, **215 slots = 3,440 s**. The occupied start times differ by 3,456 s. The earlier 55 min 28 s and 3,440 s count different intervals.
* Slots 444–445 have 7+7 events, the unique maximum adjacent total 14. Slots 444–447 have 17 events across 16 channels. Channel 14 fills every slot 448–460. That 13-slot run matters for inversion.
* All 18 opening quotes hit the channel given by indent minus 3. The 52 unquoted poem lines have indent 7, consistent with the fourth voice. The peer's $3.93324\cdot10^{-7}$ multiplies occupied fractions for independent uniform labels. Keeping the quoted label multiset, a DP subtracts one remaining copy of each eligible label in turn and sums the counts. That gives $20174574/11115232128000\approx1.81504\cdot10^{-6}$. Different nulls explain the difference. Labels may be reused by different people. Neither test assigns an exact original timestamp.

### Exact simultaneous-pair tail

Let $z_t$ be displayed load. For $\sum_t\binom{z_t}{2}=875$ rotate each active eight-place cell independently by a uniform number of slots. The line envelope and each channel's within-cell circular pattern stay fixed. If $m_{\ell c}$ counts a cell, the mean is $\sum_\ell\sum_{c<d}m_{\ell c}m_{\ell d}/8=6357/8$.

**EXACT.** For each row maintain multiplicities of 8-vectors of loads, initially just the zero vector. Add every rotated version of each multi-dot cell. One cell can be fixed by common rotation if its factor eight is restored. Only after multi-dot cells, sort the load vectors, since the remaining singletons are exchangeable over positions. Each singleton adds one at each of eight possible indices, retaining multiplicities. Collect coefficients by pair count, then convolve the 129 row polynomials using integers. Their total mass is $8^{696}$. Dividing the tail mass by that total replaces the sampled estimate with an exact randomization test. Decimals below are rounded.

|Rows omitted|Observed pairs|Conditional mean|Upper tail|
|---|---:|---:|---:|
|None|875|794.625|.000323294710|
|0|837|778.75|.00537855104|
|55|832|777.75|.00831889220|
|0 and 55|794|761.875|.0713825765|

The opening line contributes $38-127/8$, the restart $43-135/8$. Together they account for 48.25 of 80.375 excess pairs. The omissions are a post hoc sensitivity check. The full result survives the earlier six-test threshold .00833. The reduced trace offers weaker evidence for sustained alignment.

**MEASURED.** The original 9,999 rotations with seed 6301 give six exceedances, add-one $p=.0007$. They also reproduce $p=.0170$ for maximum adjacent load and $p=.2052$ for the two `12221` windows at 79 and 747. For positive lags the statistic is $\sum_t(z_t z_{t+\ell}-X_t\cdot X_{t+\ell})$ with $X_t$ the 20-bit row vector. A second control shuffles each cell's positions uniformly in 4,095 trials, seed 6302.

|Lag in slots|0|1|2|3|4|5|
|---|---:|---:|---:|---:|---:|---:|
|Observed|875|1679|1605|1516|1486|1477|
|Rotation z|3.69|3.87|2.23|0.34|0.28|0.86|
|Rotation add-one p|.0007|.0001|.0112|.3752|.3969|.1969|
|Shuffle z|3.64|3.76|2.14|0.35|0.31|0.87|

Under the shuffle, lag-one cross/self scores are 3.76/2.94 versus 0.27/0.38 for column-major order. The two-slot result is marginal and misses a six-lag Bonferroni cutoff. The evidence is strongest at zero and 16 s. “Coupling through 32 s” is a descriptive scale. Neither a hard cutoff nor causal replies follow. Common starts, quantization and queued placements remain alternatives.

### How many arrival histories could produce this display?

**EXACT under a per-channel greedy FIFO.** Assume initially empty channels, all displayed events accounted for, integer arrivals, at most one departure per slot per channel, no cross-channel displacement. For each event $s_j=\max(a_j,s_{j-1}+1)$. A run after a zero must begin with an arrival. With run length $r$, event $j=0,\ldots,r-1$ can have arrived no earlier than the run start and no later than its displayed slot. The maximum delay sum is $\sum r(r-1)/2=302$ slots, attained by collapsing each run to its start. The longest individual delay can reach 12 slots. The empty interval cannot conceal arrivals in this model.

Write $b_t$ for the 20 backlogs after service. For each candidate transition compute the vector of arrivals
$$
a_t=X_t+b_t-b_{t-1}\ge0.
$$
An inactive channel must have $b_{tc}=0$. For an active channel bound $b_{tc}$ by the number of consecutive remaining ones after $t$ in that run. A higher backlog would force service in an empty slot. Conversely every transition satisfying these bounds realizes the displayed greedy service, since the queue before service equals $X_t+b_t$. Dynamic programming over these small vectors counts histories and optimizes each statistic independently.

|Statistic on original arrivals|Minimum|Maximum|
|---|---:|---:|
|Simultaneous pairs of messages in different channels $\sum_t\sum_{c<d}a_{tc}a_{td}$|705|1081|
|Pairs of simultaneously active channels, counting each channel once per slot|573|875|
|Peak messages in one source slot|8|14|

The 861 run starts force 573 distinct-channel pairs. Their first slots include eight starts at slot 7 and seven at 444. The DP counts about $2.10424\cdot10^{60}$ histories. Independently, each run has Catalan count $\binom{2r}{r}/(r+1)$ because the ordered arrivals and one service per tick form a balanced path whose backlog never goes negative. Grouping arrivals before each service is a bijection. The product agrees exactly. The collapsed example peaks at 13, while moving only selected arrivals can reach 14. Applying a display-space p-value to this unobserved arrival process is unjustified.

**TRANSFERABLE RULE.** A lossless encoding of this displayed register uses a 20-bit active-channel mask per line, then one eight-bit payload for each set bit in increasing channel order. With fixed dimensions and little-endian bit packing the cost is $129\cdot20+696\cdot8=8148$ bits, 1,019 bytes padded, versus 2,580 dense bytes. The verifier encodes and decodes the whole array. For new traces add a format header with tick period, epoch, stream identity and wrap count. If a channel can fire twice in a tick, record multiplicities or an overflow stream with source timestamps. For activation or weight traffic, this records a binary activity mask. Reconstructing values needs a payload and ordering convention. A silent interval is evidence of inactivity only with an intact capture and valid clock.

## 8. Companion raster audit

**MEASURED.** All 14 source rasters were decoded again. [images.csv](images.csv) gives native dimensions and axis statistics. As a concrete floorplan or logic-grid probe, threshold absolute adjacent grayscale changes at 24/255 and retain rows or columns with at least 25% coverage. Suppress weaker positions within four pixels. Seek five equally spaced lines with pitch at least eight pixels and interior tolerance one pixel. The detector accepts a synthetic 16-pixel grid. It finds zero such grids on either axis in all 14. It also misses 08's faint calibrated bands. This is a narrow high-contrast screen, with no claim to exclude local, tilted or low-contrast structure.

|ID|Retained columns / rows|Visual cross-check and timing limit|
|---|---:|---|
|01|4 / 32|Dress UI with five word choices. The earlier local 64–66 px widths describe editable slots. No sampled waveforms.|
|03|2 / 1|Waterside gesture, figures and curved ripples. Spatial contours allow no speed estimate.|
|04|28 / 5|Four book covers. Repeated title positions and alternating polarity support ordinal layout.|
|05|0 / 6|Pavilion, figure, stairs and lantern. Perspective repetition, no delay axis.|
|06|1 / 0|Two simultaneous kisses in a pavilion. Same composition as 12.|
|09|0 / 1|Title card for a sonnet. 43,022 white pixels, no timed verse sequence.|
|11|0 / 0|Game HUD naming year and season with LIVE indicator. A 136×48 black redaction accounts for all 6,528 black pixels. No tick frequency.|
|12|1 / 0|Second JPEG of the 06 pose. Counting this twice would overstate frame evidence.|
|13|0 / 0|Deck, figures, labels and mirrored phrase 就是我 · 我就是. Linguistic reversal supplies no event interval.|
|14|0 / 1|Closed eyes, crescent, lamps and stairs. Different scales defeat a common pitch reading.|
|15|1 / 0|Group watching a departure. A single airborne pose has no measured duration.|
|17|1 / 0|Crane and figures in flight. No registered frame interval to 15.|

On 04, normalized matching of the fourth heading at $y=43$ finds $x=15,666,1204,1636$ with signed correlations −.9581, .9762, −.9724, 1. The spacings 651,538,432 differ from the peer's 651,539,431 by one pixel at a template-dependent landmark. No clock ratio is resolved. For 06/12, pooled RGB correlation .9953196 and mean-channel correlation .9952105 reconcile the two rounding conventions. **FALSIFIED / OPEN.** No validated extra hardware trace, netlist, wire delay, setup or hold margin follows from these pictures. No mapping ties one register slot to a dial beat.

## 9. Reproduction and scope

The [standalone verifier](analyze_round2_astra63.py) reads only the staged artifacts as data, with fixed manual measurement hypotheses documented above. It runs with the specified shared CPython 3.12.16, NumPy 2.5.5 and SciPy 1.18.1. The shared interpreter lacked Pillow. The script uses installed CPU `pngtopnm` and `djpeg` to emit raw RGB in memory. No packages or environments were created. The benchmark measures discrete cycles and events. It does not time the host or launch GPU workloads.

Run in this directory.

~~~bash
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1
PY="$HOME/.venvs/aletheia-gpu/bin/python3"
"$PY" -I -B analyze_round2_astra63.py > verification/normal.stdout 2> verification/normal.stderr
"$PY" -I -O -B analyze_round2_astra63.py > verification/optimized.stdout 2> verification/optimized.stderr
"$PY" -I -B -W error analyze_round2_astra63.py > verification/warnings.stdout 2> verification/warnings.stderr
cmp verification/normal.stdout verification/optimized.stdout
cmp verification/normal.stdout verification/warnings.stdout
sha256sum -c SHA256SUMS
~~~

All three invocations exited zero, with empty stderr and byte-identical stdout. Explicit exceptions keep checks active under optimization. An AST scan rejects bare assertions. The [verification directory](verification/) includes one product manifest captured after each run. All six CSV outputs matched byte for byte. [SHA256SUMS](SHA256SUMS) covers all generated deliverables except the checksum list itself. The pre-existing live session log is outside the deliverables.

**Bottom line.** The transferable observables are readiness, permission to reuse a slot, order, and the time integral of actual live state. The dial proves that optimizing one projection can hide a cost in another. The chart recovers operation identity, the flower gives a bounded-discrepancy carry rule and a finite permutation, and the register quantifies what an apparently precise trace can lose. Each requires its own clock and resource assumptions.
