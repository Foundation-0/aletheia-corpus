# What a dot can carry on a wire

**Verdict.** The useful design is an ordinary unordered code optimized for a wiring constraint. The queue's spectral rate, the clock's word growth and the pipeline's throughput have different denominators. None raises the noiseless binary ceiling of one bit per observed wire-slot. The Laver calculation gives a precise restriction on routing masks.

**A concrete choice.** With nine parallel rails, a zero spacer, no adjacent asserted rails, uniform four-bit messages and monotone delivery, the minimum mean number of assertions is **29/16**. Fixed-weight pairs use 2. This saves **3/32 of assertion energy** at equal payload, peak weight and completion discipline. Section 5 proves optimality even allowing larger supports. Changing to a clocked sampler changes the frontier.

## 1. The evidence and receiver contracts

Paths are relative to [the sprint directory](../). The independent [verifier](verify_eim1_bare_chip_binary.py) reads four frozen files as data with SHA-256 pins. It imports no prior project code.

| Primary evidence, Stage A | Exact object used, Stage B | Limit |
|---|---|---|
| [Register](../eim1_visual_timing/artifacts/braille_register_168_T2b6d.txt), [timing audit §5](../eim1_visual_timing/round1_astra63/ROUND1_ASTRA63_REPORT.md) | Decode 129 lines × 20 cells in bit order 0,3,1,4,2,5,6,7. There are 1,038 dots in 1,032 time rows, 498 empty rows, longest silence 215 rows, peak 9 and 875 within-row pairs. | One place is 16 seconds in the text. Pre-queue arrivals and electrical costs are unknown. Column 14 has 13 straight ones at slots 448–460. |
| [Dial JSON](../eim1_visual_timing/artifacts/bronze_dial_full.json), first, imagine and story | Nonempty beats in order, each buffer at most once per beat. AAAAAAAA, AABBAABB, AABBCCDD, ABABABAB, ABCDABCD give 1,8,8,34,108 legal cuts. The generated keys match all 159 Rhythm pages of 926. | Equal beat loads need not identify addresses or holding times. |
| [Image 08](../eim1_visual_timing/artifacts/images/08_source-static-83.png), [Image 10](../eim1_visual_timing/artifacts/images/10_source-static-122.png), [B1–B2](../eim1_visual_timing/remaining_artifacts_blitz/EIM1_REMAINING_ARTIFACTS_BREAKTHROUGHS.md) | Read the fetch/write indices on the left of 08. Test an ideal rotation for 10 following the [landmark audit](../eim1_visual_timing/round1_astra63/ROUND1_ASTRA63_REPORT.md). | No pitch-to-bit inference. The faint thirteenth mark and irrational angle are model choices. Finite pixels cannot certify irrationality. |
| [Raw capture](../eim1_portal_raw.md#L3585) lines 3585–3605, 2320–2332, 2340–2437 | Hume durations 1,2 at equal precision by age. Lear has fourth-symbol recovery. Vow supplies three parity sets and a radix-7 tag. | Bitwise even line parity is an extra Lear hypothesis. Remapping Vow changes the encoder. |
| [Stage 1B](../retro_eim1/ASTRA_STAGE1B_BEYOND_CORPUS.md) Q2, Q5, Bronze, Q7 | Return divisors, drained observation fibres, cut language, detection graphs. | Each theorem keeps its original observation rule. |

**S, sampled.** A binary vector of length $n$ has agreed origin and end. It may occupy one wire for $n$ slots. An acknowledged opportunity still needs a valid/empty indication or timing bound to convey zero. Charge guards or enforce a common boundary state when concatenating. With worst timing error $J$, stable half-window $H$ and aperture half-width $a$, the sufficient condition $J+a<H$ follows by interval inclusion. Equality depends on endpoint stability.

**A, asynchronous.** From an acknowledged all-zero spacer each selected rail rises once in arbitrary order, remains high until acknowledgment and falls once on reset. Every delay is finite with no common upper bound. Completion must be recognizable from the rail set alone, with reset acknowledged before reuse. No end strobe or timeout is implicit. Completion logic, latches, fanout, the return path and storage require separate budgets. An adjacency ban here is spatial. The same binary predicate in S is temporal.

On one unclocked pulse wire with only event order observable, all histories of $w$ identical pulses coincide. Even granting an end marker, at most $n+1$ counts survive from $n$ possible places, so the asymptotic rate per place is zero. Without a marker the next pulse can always arrive after a proposed silence decision. A prefix-free unary event code has at most one word.

**Metrics.** For $K$ distinct words in $S$, let $w(x)$ count ones, $t(x)$ count serial level changes including zero at both exterior ends, $W=\sum_S w$, $\bar w=W/K$, $\bar t=\sum_S t/K$. For $K=2^b$ use
\[
 R=b/n,\quad D=1-\frac{2e(S)}{nK},\quad
 P=\frac{\bar w}{b},\quad
 J_b=\frac{nE_0+(E_1-E_0)\bar w+E_T\bar t+H_f}{b}.
\]
Here $e$ counts unordered distance-one pairs. Uniform messages, one uniformly selected **sampled** flip and rejection outside the book give the formula since each edge gives two silent directions. Perfect detection means $D=1$. Correcting one arbitrary flip needs distance at least three. Zero-error signalling on a noiseless constrained channel only requires distinct observable outputs.

Slot costs satisfy $E_1\ge E_0\ge0$, $E_T\ge0$ is an optional edge cost and $H_f$ further frame overhead. For independently reset parallel rails use $2\bar w$ transitions. At $E_0=E_T=H_f=0$, bits per pulse are $1/P$ and bits per joule $1/(P E_1)$ for positive costs. For other sizes report $K$ and $\log_2 K$ exactly or explicitly change to a binary subbook. Rounding the payload while retaining the parent distribution can change detection.

## 2. Capacity and hidden information

### 2.1 Full binary output image

With $q_0=0$, $a_i\in\{0,\ldots,B\}$, put $d_i=q_{i-1}+a_i-1$, $q_i=\max(d_i,0)$, $o_i=[d_i\ge0]$, $b_i=|d_i|$. Drain at the known end. One positive **arrival slot** counts as one source burst. Conservation gives $\sum o_i=\sum a_i$. Every binary word occurs using $a_i=o_i$, for every $B\ge1$. Thus the largest lossless message set on the dots alone has exactly $2^n$ words, or exactly the size of any imposed feasible output language. A cap on arrivals imposes no run cap on the wire.

Inputs $(2,0),(1,1)$ share dots 11. Inputs $(2,0),(0,1)$ share magnitudes $(1,0)$. Joint logs give $d_i=(2o_i-1)b_i$ and $a_i=d_i+1-q_{i-1}$. The **residual** label costs zero. Sending the extra log consumes resources. For $B>1$ the magnitude has no fixed bound over all horizons.

### 2.2 Sharp reconstruction prices

For each observed log allow a separate prefix code identifying its input. The sharp slope bounds length by $\lceil Rk\rceil$ for $k$ positive arrivals and cannot be lowered even with uniform $o(k)$ slack. At $B=1$ the drained records are individually invertible. For $B\ge2$ the Stage 1B results are

| Retained record | Bits per positive arrival |
|---|---|
| Dots, or nonzero-magnitude timestamps, or those two together | $\log_2\lambda_B$ |
| Magnitudes | $\log_2((3+\sqrt5)/2)=2\log_2\varphi$ |
| Dots and actual magnitudes | $0$ |

Let $g=\sum_{i=1}^B x^i$, $H=(x-1)g'-g$. Since $H(1)<0$ and $H'=(x-1)g''>0$ above one, there is exactly one root $x_*>1$. Set $\lambda_B=g'(x_*)=\min_{x>1}g(x)/(x-1)$. Give arrival $a$ probability $\lambda_B^{-[a>0]}x_*^{a-1}$. These sum to one. On a fixed busy run the exponents of $x_*$ telescope to zero. Idle slots are fixed, so the fibre Kraft sum is at most one. For timestamps cut after every zero magnitude. Each block consists of idle places followed by a primitive busy run ending at its first queue return. Such primitive runs, including the singleton 1, form a prefix code under the arrival law. Their lengths determine the idle prefixes. A drained terminal nonzero tail is idle.

Let $c_k$ count all drained all-dot runs of $k$ bursts, including the empty run. Appending a zero gives a preorder tree since the pending count starts at one and changes by $a-1$ until first hitting zero. Thus $T=\sum c_k y^k=1+yg(T)$. For positive $k$ the fixed-length bound gives $c_k\le Bk\lambda_B^k$, and a finite value at $y>1/\lambda_B$ contradicts the minimum. The root test and pigeonholing lengths $k,\ldots,Bk$ give the sharp exponential slope along a subsequence. Wrapping a chosen length's runs in 2 and 0 keeps the queue positive up to the last slot and fixes both binary records at one extra burst.

For magnitudes, starting from reset $1^\ell 0$ has burst polynomial $y+\sum_{j=1}^{\ell}y^j$ by choosing the length of its busy suffix. For $1^\ell h$ with $h\ge2$ the polynomial is $y([h<B]+[h\le B]\sum_{j=1}^{\ell}y^j)$, then subsequent steps are forced until reset. At $y=(3-\sqrt5)/2$ each factor is at most one by $y+y/(1-y)=1$. At any larger $y<1$ a finite reset factor exceeds one and repeated blocks violate Kraft even with sublinear slack. This accounts for the square of the golden root.

**Matrix certificate.** $A$ has superdiagonal ones and final row $(1,2,\ldots,2)/(B-1)$, other entries zero. Its positive eigenvector $(1,x_*,\ldots,x_*^{B-1})^T$ gives $M=g'(A)$ Perron root $\lambda_B$ by diagonal scaling to constant row sums. In general $M$ is rational. With $s=(B-1)^{B-1}$ the integer matrix
\[
 D_B=sM=\sum_{j=0}^{B-1}(j+1)(B-1)^{B-1-j}((B-1)A)^j
\]
has root $s\lambda_B$. Divide out that scale. The verifier computes $P_B(z)=s\det(zI-M)$ by Newton sums on $D_B$, brackets $x_*$ by rational bisection and checks the signs of $P_B$ at the derivative endpoints.

| $B$ | Descending coefficients of $P_B$ | Open interval for $1000\lambda_B$ |
|---|---|---|
|2|1, −6, 1|(5828,5829)|
|3|4, −56, 24, −3|(13561,13562)|
|4|27, −680, 540, −160, 16|(24374,24375)|
|5|256, −10128, 12800, −6600, 1500, −125|(38273,38274)|
|6|3125, −178542, 328125, −257040, 98280, −18144, 1296|(55260,55261)|

At $B=2$, $M=\left(\begin{smallmatrix}1&2\\2&5\end{smallmatrix}\right)$ and $\lambda_2=3+2\sqrt2$. Already this exceeds two. At $B=3$, $P_3$ is primitive with no rational root by the rational root test, hence irreducible. Its root cannot be an algebraic integer, ruling out even a different integer matrix with that unscaled Perron root.


## 3. The serial language

### 3.1 Renewal, runs and framing

For $d\le$ intervening zeros $\le k$, take the integer matrix on $0,\ldots,k$ with edges $i\to i+1$ for $i<k$ (zero) and $i\to0$ for $i\ge d$ (one). The characteristic polynomial by first returns is
\[
 z^{k+1}-\sum_{j=d}^k z^{k-j}.
\]
The root $\rho\ge1$ solves $\sum_{j=d}^k\rho^{-j-1}=1$. For $k=\infty$ saturate the counter at $d$, giving $z^{d+1}-z^d-1$. From a prescribed state a word gives one path. Arbitrary paths grow at exponent $\log_2\rho$ by positive row scaling, with fixed boundaries taken on admissible lengths in the periodic case. Ranking legal paths and inverting by suffix counts attain the exponent. Any code whose entire output obeys those constraints satisfies the bound.

Round-robin Bronze cuts of length $j\le b$ become $0^{j-1}1$. These are $(0,b-1)$ gaps with a final pulse. Complement each slot to obtain the clock letters $1^{j-1}0$. At $b=2$ the latter are Hume's $0,10$, with equal age-$n$ cylinder widths $\varphi^{-n}$ from $\varphi^{-1}+\varphi^{-2}=1$. Complementation swaps pulse and silence costs. The uncomplemented dial bans 00, the clock bans 11. Repeated addresses in the first program have a different cut set.

For no 11 put $Q=\left(\begin{smallmatrix}1&1\\1&0\end{smallmatrix}\right)$, $\varphi=(1+\sqrt5)/2$, $F_0=0,F_1=1$. There are $F_{n+2}$ open words, $F_{n+1}$ ending at a letter boundary (last digit zero), and $\operatorname{tr}Q^n=F_{n-1}+F_{n+1}$ indexed cyclic words by first-bit splitting and closed walks. The polynomials for $Q,Q^2$ are $z^2-z-1,z^2-3z+1$. The rate obeys
\[
 69424/100000<\log_2\varphi<69425/100000.
\]
Indeed the Lucas trace at even age 100000 is the ceiling of $\varphi^{100000}$. Compare its predecessor with the two integer powers of two. Cyclic legality alone need not allow concatenation to a different cyclic word. Use a guard or a common boundary state.

For a maximum **output** run $L$ of ones, track run length $0,\ldots,L$, resetting on zero. Its polynomial is $z^{L+1}-\sum_{i=0}^L z^i$. For alternating positive one-runs $a\in I$ and zero-runs $j\in J$ from finite sets, the root solves $(\sum_I\rho^{-a})(\sum_J\rho^{-j})=1$ by first return to a rising edge. A symmetric run cap of five gives $\sum_{i=1}^5\rho^{-i}=1$ and capacity above $4/5$, since $\rho>7/4$ and $(7/4)^5>16$. This ignores additional disparity constraints.

### 3.2 Exact activity and switching limits

An open $n$-word of weight $w>0$ in $r$ runs costs $2r$ edges with zero padding. Its type has multiplicity
\[
 \binom{w-1}{r-1}\binom{n-w+1}{r}.
\]
Compose the ones positively, reserve $r-1$ separating zeros and distribute the rest. Include the all-zero word separately. A run cap $L$ replaces the first factor by $[z^w](z+\cdots+z^L)^r$. Internal zero gaps from $J$ replace the second by $[z^{n-w}](1-z)^{-2}(\sum_{j\in J}z^j)^{r-1}$ with free ends. Summing feasible coefficients counts the finite noiseless channel under hard pulse and edge budgets. At fixed weight all single flips and all nonempty one-direction errors are detected.

For limiting densities $p=w/n$, $u=r/n$, $0\le u\le\min(p,1-p)$, the unrestricted type exponent is
\[
 f(p,u)=pH_2(u/p)+(1-p)H_2(u/(1-p)).
\]
Here $H_2$ is binary entropy with continuous endpoint conventions. The bounds $2^{aH_2(j/a)}/(a+1)\le\binom aj\le2^{aH_2(j/a)}$ follow by taking a mode of the binomial law with parameter $j/a$. Only polynomially many types occur. Maximize $f$ over the feasible region, for example $p\le p_{\max},2u\le\tau$ and $E_0+(E_1-E_0)p+2E_Tu\le e$. This gives the exact capacity for limiting per-slot budgets, attained by a sequence of types approaching the maximizer. At fixed $p$ and an edge cap alone, $u=\min(p(1-p),\tau/2)$ by differentiation. Fixed weight retains the whole exponent with sampled unidirectional detection. Even correction of one arbitrary flip costs at most a polynomial factor by greedily deleting each radius-two neighborhood after selecting a word. This concerns one error in the entire block.

**Weighted certificate.** Track the previous bit and any run counters. On a legal edge appending $y$ after $x$ sum the weights $v^y z^{[x\ne y]}$ in its matrix entry. For upper budgets use $0<v,z\le1$. The unrestricted matrix is $\left(\begin{smallmatrix}1&vz\\z&v\end{smallmatrix}\right)$ with polynomial $\lambda^2-(1+v)\lambda+v(1-z^2)$. Under no 11 delete the lower-right entry, giving $\lambda^2-\lambda-vz^2$. Bounding each admissible weight below by $v^{np_{\max}}z^{n\tau}$ gives the upper certificate $\log_2\rho-p_{\max}\log_2 v-\tau\log_2 z$ up to boundary terms. For broader RLL results see [Kovačević and Vukobratović](https://arxiv.org/pdf/2105.04617).

**Isolated pulses.** Under no 11, $r=w$ and the open layer has $\binom{n-w+1}w$ words. For cyclic words mark one pulse, count positive circular zero gaps and divide by $w$, giving $\frac n{n-w}\binom{n-w}w$ for $w>0$. With upper density $\alpha$ including any edge limit $\tau/2$, the exact capacity is
\[
 C=(1-p)H_2\left(\frac p{1-p}\right),\qquad
 p=\min\left(\alpha,\frac{5-\sqrt5}{10}\right).
\]
The derivative is $\log_2((1-2p)^2/(p(1-p)))$. In the active interior take $vz^2=p(1-p)/(1-2p)^2$ and $\rho=(1-p)/(1-2p)$. This realizes the weighted upper bound by putting the multiplier on the binding budget. At $p=1/4$, $C=\frac34\log_2 3-\frac12>1/2$ since $27>16$. At saturation $C=\log_2\varphi$. The cost per bit at the selected density is $(E_0+p(E_1-E_0+2E_T))/C$ for positive $C$ before overhead. With free silence and no overhead, one pulse in $2^b$ places carries $b$ bits at rate $b/2^b$. There is no finite maximum bits per pulse when latency can diverge. At $E_0>0$ that family's cost grows at least as $(2^b-1)E_0/b$.

## 4. Same-budget comparisons and the finite frontier

### 4.1 Aligned books

Every serial row uses S, known start state, uniform data, one frame, and exact membership rejection. $T$ counts transitions with the two exterior zeros. The last column counts words surviving the same **open no-11 filter**. If this count is below $2^b$, the original book is infeasible for that constraint. Re-encoding is necessary, and an output filter also changes $D$. No serial row includes a free guard, sync pattern or control alphabet.

| Serial book | $b/n$ | $\bar w$ | $P$ | $D$ | $T$ | Survive |
|---|---:|---:|---:|---:|---:|---:|
| NRZ-I, 4 slots, initial zero | 1 | 2 | 1/2 | 0 | 5/2 | 8/16 |
| Manchester, 4 pairs | 1/2 | 4 | 1 | 1 | 13/2 | 5/16 |
| 4B/5B data | 4/5 | 49/16 | 49/64 | 2/5 | 29/8 | 5/16 |
| 8B/10B data, RD− | 4/5 | 701/128 | 701/1024 | 827/1280 | 857/128 | 6/256 |
| 8B/10B data, RD+ | 4/5 | 579/128 | 579/1024 | 827/1280 | 415/64 | 40/256 |
| even parity, 8 | 7/8 | 4 | 4/7 | 1 | 9/2 | 27/128 |
| cyclic Hamming or CRC-3, 7 | 4/7 | 7/2 | 7/8 | 1 | 4 | 2/16 |
| extended Hamming SECDED, 8 | 1/2 | 4 | 1 | 1 | 9/2 | 1/16 |
| Berger, 4 data + 3 checks | 4/7 | 51/16 | 51/64 | 1 | 35/8 | 4/16 |

NRZ-I is a bijection by successive XOR given the initial level. Manchester maps to 01 or 10. The [4B/5B data table](https://teaching.dahahm.de/assets/compnet-ws22-03.pdf#page=43) is measured at the binary output, before any differential stage. For 8B/10B use the [5B/6B and 3B/4B data rules including alternate 7](https://github.com/bensampson5/libsv/blob/main/docs/source/decoder_8b10b.rst), in transmitted order. The test checks all legal data pairs for the [IBM run bound](https://research.ibm.com/publications/transmission-code-for-high-speed-fibre-optic-data-networks). No test of a future disparity violation enters $D$. The signed disparity telescopes across a continuous stream, giving limiting mean 5 ones per symbol and $5/8$ pulses per bit. Reset-frame edge counts cannot simply be concatenated for that stream.

The cyclic generator $x^3+x+1$ on four data bits has distance three by enumeration, or by its seven distinct nonzero powers modulo the generator through degree six. Appending overall parity gives distance four. A CRC with monic degree $h>0$ and nonzero constant detects any nonzero burst of span at most $h$, since after removing the leading power of $x$ the residual degree is below $h$. A shifted generator gives a missed span $h+1$ if it fits. Correcting before testing membership changes the channel. In particular perfect Hamming decoding without a rejection flag accepts every received word. [Berger's zero-count check](https://piurilabs.di.unimi.it/Papers/wsi_1990.pdf#page=2) appends the binary number of zero data bits. Increasing any data set strictly decreases that number, preventing inclusion of whole codewords. Parity alone allows 0000 to 0011.

| Parallel data phase | Rails | Payload | Bits per rail-phase | Assertions or changes | Completion |
|---|---:|---:|---:|---|---|
| 1-of-2 dual rail | 2 | 1 | 1/2 | 1 rise + 1 reset fall | any one selected |
| 1-of-4 | 4 | 2 | 1/2 | 1 rise + 1 reset fall | any one selected |
| $m$-of-$n$ | $n$ | $\lfloor\log_2\binom nm\rfloor$ | $b/n$ | $m$ rises + $m$ falls | weight $m$, then membership |
| LEDR | 2 | 1 | 1/2 | 1 change per transfer | next XOR phase |

The first three are [return-to-zero codes](https://apt.cs.manchester.ac.uk/ftp/pub/apt/papers/async03_wjb_ieee.pdf). Count an equally long spacer phase and those rates halve. [LEDR](https://www.cs.columbia.edu/~pmcgee/papers/async08.pdf) sends $(x,x\oplus p)$ for alternating phase $p$, so precisely one rail changes. A sampled flip violates the expected phase. During a wait, a spurious edge can itself look like the next phase. These rates exclude the acknowledgment path. One-of-four is distinct from two dual-rail pairs, which use two assertions for those two bits.

### 4.2 Exact Pareto rule for any finite feasible language

Let $V$ contain precisely the observable words permitted by the timing, run, energy and boundary rules. Form the induced cube graph on $V$. Enumerate
\[
 \mathcal P(X,Y,Z,U)=\sum_{S\subseteq V}
 X^{|S|}Y^{\sum_S w}Z^{\sum_S t}U^{e(S)}.
\]
For fixed $K,W,T$ take the least $U$ exponent with nonzero coefficient. Compute $R,D,J_b$ and discard dominated tuples. Requiring an antichain restricts the sum to subsets with no comparable pair. Peak limits may be imposed on $V$ first. This formula is exact since every coefficient counts realizable books and all terms are positive. It need not be efficient.

The verifier computes the full minimum-edge table at each $(K,W)$ in two independent ways. For a fixed subset of the even class the odd vertices add their individual weights and degrees into the chosen subset. A subset dynamic program minimizes their sum. A second traversal toggles one word at a time through **all** $2^{16}$ and $2^{21}$ books, independently maintaining edges and inclusions. The resulting tables agree even at nonbinary sizes.

Below is the **entire nondominated set** for binary payloads, increasing $R,D$ and decreasing $P$, with $E_0=E_T=H_f=0$. Each cell lists $(P,D)$. At no 11, $T=2\bar w$, so adding an edge cost alone gives the same order.

| Feasible language | $R$ | Nondominated pairs |
|---|---:|---|
| 4 open unrestricted slots | 1/2 | (3/8,5/8), (1/2,1) |
| same | 3/4 | (5/12,3/8), (11/24,1/2), (1/2,5/8), (13/24,3/4), (5/8,13/16), (2/3,1) |
| same | 1 | (1/2,0) |
| 6 open no-11 slots | 1/2 | (1/3,2/3), (3/8,3/4), (5/12,5/6), (11/24,11/12), (1/2,1) |
| same | 2/3 | (3/8,1/2), (25/64,9/16), (13/32,7/12), (27/64,29/48), (29/64,5/8), (15/32,31/48), (33/64,2/3) |

**All lengths at perfect detection.** On the full cube the optimum size is $2^{n-1}$ by matching along one coordinate and retaining one parity. Under no 11 it is exactly $\lceil F_{n+2}/2\rceil$. Pair by toggling the first bit whenever the second is zero, including a missing second bit. Unpaired words start 010, with the third zero implicit at length two. Recurse on the suffix. This leaves at most one unmatched vertex, giving the upper bound. A larger parity class attains it. For six slots this yields 11, so four bits with perfect detection are impossible. The distinction from 10 admissible weight-two words matters for arbitrary book sizes.


## 5. Sharp sparse synthesis

### 5.1 Completion and worst-case cost

Identify a word with its set of high rails. Under A with at least two messages, the admissible books are exactly **antichains**. If $X\subsetneq Y$, the sender of $Y$ can present $X$ for arbitrarily long. A receiver that must complete on $X$ alone can then be fooled. Conversely no proper partial arrival of a valid word equals a codeword of an antichain. Test full membership, latch once, then wait for zero. The same condition is equivalent to detecting all nonempty unidirectional substitutions at a stable sample. It does not ensure a finite error alarm on a missing rail.

Without adjacency restrictions, a uniform random permutation's chain of prefixes hits at most one member, giving $\sum_{X\in S}1/\binom n{|X|}\le1$. With peak $m$ this proves the sharp size $\binom n{\min(m,\lfloor n/2\rfloor)}$, attained by the corresponding fixed layer. For no 11 the sharp peak-two size for $n\ge5$ is $\binom{n-1}2$ as also follows below. In general sparse layers, if $n\ge4m-3$ the sharp size with no 11 and weight at most $m$ is $\binom{n-m+1}m$. At rank $j<m$ each support has at least $n-3j\ge j+1$ extensions by one site, and each next support has $j+1$ parents. Double counting gives Hall's condition for every subset. Replace a lowest rank by distinct matched extensions. No extension can be below an existing larger member, by original incomparability. Iterate to rank $m$. This is a sufficient range. No general Sperner claim about all constrained layers is needed.

### 5.2 Minimum mean theorem for all books up to the pair layer

Let $g=0$ allow every pair, $g=1$ forbid neighboring sites on an open line. Fix uniform size $K$, $n<K\le\binom{n-g}2$. Put
\[
 A_g(r)=\binom r2-g\max(0,2r-n-1),\quad
 f_g(r)=n-r+A_g(r),\quad
 r_*=\min\{r\ge4:f_g(r)\ge K,\ r\le n\}.
\]
Then the **minimum total number of assertions** over all antichains, including those using triples and larger words, is
\[
 W_A=2K-n+r_*.
\]
The formula uses only a quadratic threshold. Equivalently solve $r^2-3r+2n-2K\ge0$ before the adjacency penalty, and $r^2-7r+4n+2-2K\ge0$ when the penalty is active. Take the first admissible integer on the applicable branches. For $2\le K\le n$ singletons give $W_A=K$ since the empty word is impossible.

**Proof.** Write $n-r$ for the number of singleton codewords. All other supports avoid them. A set of $r$ sites has at most $\min(r,n-r+1)$ runs, hence at least $\max(0,2r-n-1)$ adjacent pairs. Equality holds by placing sites at positions $0,2,4,\ldots$ first, then the odd positions in **decreasing** order. Thus $A_g(r)$ is the exact largest number of available pairs. With $r\le3$ an antichain on the remaining sites has at most $r$ nonempty sets, impossible for $K>n$. With $r\ge4$ at least $(K-f_g(r))_+$ words cost at least three. Therefore
\[
 W\ge 2K-n+r+(K-f_g(r))_+.
\]
For $r\ge5$, $f_g(r)-f_g(r-1)\ge r-4\ge1$. For $4\le r<r_*$, integrality and $f_g(r_*-1)<K$ supply at least $r_*-r$ extra pulses. For $r\ge r_*$ the base term suffices. Use the extremal placement at $r_*$, take all complementary singletons and any $K-n+r_*$ allowed pairs on the remaining sites. This attains the lower bound. With peak two, $r\le3$ gives at most $n$ words, and $r\ge4$ gives at most $f_g(n)$, proving the stated peak result when $n\ge5$.

**Sampled one-flip variant.** In the same range with $n\ge7$ the exact minimum among all perfect single-flip detectors is
\[
 W_S=\min(W_A,\ 2K-2,\ 3K-2n).
\]
If zero is present, singletons are excluded and zero plus $K-1$ pairs attains $2K-2$. Otherwise the singleton/pair exclusion still holds because inclusion at successive ranks is a one-bit edge. For $r\ge4$ the same lower bound applies. For $r\le3$, $A_g(r)\le r$ gives $W\ge3K-2n$ by the previous counting inequality. All singletons plus $K-n$ triples attain this last value whenever it is minimal. Indeed then $K-n\le n$ and $\binom{n-2g}3\ge n$ for $n\ge7$. This separates completion from one-error protection exactly.

For related classical extremal work see [Griggs et al. on flat antichains](https://arxiv.org/pdf/1704.00067). Here the path constraint changes the available pair count. The lower bound explicitly permits nonflat competitors.

### 5.3 Encoder, decoder and energy

For $K=16$ the table gives sharp A costs. $P=W_A/64$ is pulses per data bit. The same row used serially needs a timed frame and, if arbitrary blocks follow under no 11, a zero guard or a boundary convention.

| $n$ | $g$ | $r_*$ | $R$ | $W_A$ | $W_S$ | $P$ |
|---:|---:|---:|---:|---:|---:|---:|
|7|0|6|4/7|31|30|31/64|
|8|0|6|1/2|30|30|15/32|
|8|1|7|1/2|31|30|31/64|
|9|0 or 1|6|4/9|29|29|29/64|
|10|0 or 1|6|2/5|28|28|7/16|

Use the ordered placement above for $r_*$, emit complementary singleton sites in increasing order, then eligible pairs sorted by increasing first index and then second index. Truncate the list to $K$. For $n=9,g=1$ this maps nibbles 0 through F in order to these masks, in hexadecimal with bit zero at site zero.

~~~text
002 008 020 005 011 041 081 101 014 044 084 104 050 090 110 140
~~~

Lookup returns the list index for a member. In S reject everything else. In A wait for a match, capture and acknowledge it exactly once, require reset to zero and release the acknowledgment before accepting another transfer. On a fault, missing matches can stall. A timeout needs a new delay assumption. In a fault-free transaction no proper prefix matches. A false isolated pulse on rail 1 can itself produce 002, a swap of two rails can exchange valid singletons, and dropping bit 2 of 005 while raising bit 4 of the next 050 gives the spurious member 011. These are explicit limits of the skew guarantee.

Under A let $E_T$ be edge energy and $E_1-E_0$ the additional full data-phase holding cost per asserted rail. For equal charged phase lengths, with $H_f$ including reset baseline and controls,
\[
 J_b=\frac{nE_0+H_f+(E_1-E_0+2E_T)(2K-n+r_*)/K}{\log_2 K}.
\]
Use the same expression in S under no 11 with padded transitions, charging guards in $H_f$. The reciprocal gives bits per joule when positive. At nine rails the four-bit code has $64/29$ bits per assertion against 2 for fixed pairs. It strictly improves energy if extra decoder/control cost per frame is below $3(E_1-E_0+2E_T)/16$. Compared with the eight-rail $g=1$ design and equal overhead, the ninth rail pays for itself in energy precisely when $E_1-E_0+2E_T>8E_0$. The rate falls from $1/2$ to $4/9$. Leakage during unbounded waits cannot be inferred from assertion counts.

**Pareto certificate at nine sites, $g=1$.** For 32 antichain words let $s$ be singletons and $p$ pairs. Total cost at most 72 requires $p\ge24-2s$ since all other words cost at least three. But $p\le A_1(9-s)$. For $s\ge2$ these conflict. At $s=1$ all 22 available pairs are needed, excluding every larger support. At $s=0$ at most four of the 28 pairs are missing. A four-set would require six missing pairs. At most $\binom43=4$ triples can be made of the missing pairs, whereas at least eight are needed. Thus $P\ge73/160>29/64$. And 64 words exceed even the one-flip bound $\lceil89/2\rceil=45$. This proves nondominance among binary payloads under A. Under S, zero plus all 28 pairs and any three legal weight-four words give 32 words with $D=1$ and $P=68/160<29/64$. That book cannot self-complete.

### 5.4 Pipeline interlock

The left margin of 08 reads $F_0$, $(F_1,W_0)$, $(F_2,W_1)$, $(F_3,W_2)$, $W_3$. For $N$ tiles use bank $i\bmod2$. Each bank proceeds empty → filling → full → draining → empty. Publish full only after receipt and validation, release only after the last reader and required reset acknowledgment. Maintain ordered fetch and write counters $f,w$. A step $(i,j)\in\{(1,0),(0,1),(1,1)\}$ is legal when $f+i\le N,\ w+j\le f,\ f-w+i\le2$. These inequalities forbid reading a new arrival and reusing a draining bank on that beat. They inductively give occupancy $0\le f-w\le2$ and protect alternating bank ownership.

With unit operations, one fetch port and one write port, $N$ fetches and a final dependent write need at least $N+1$ beats. Overlap fetch $i$ with write $i-1$ to attain it. One bank needs $2N$. For $N=4$ the two-bank load is 12221. With asynchronous operations the invariants survive waits, but a beat count no longer gives elapsed time. The pipeline permits at most $Nb/(N+1)$ payload bits per ideal beat for this batch when each operation handles one book symbol. It adds no symbols to either link. A single shared half-duplex port restores the $2N$ bound.


## 6. What the Lear and Vow tags buy

### 6.1 Lear's two distinct spaces

Work on a single bit plane, $V=\mathbb F_2^4$, $U=\ker\mathbf1^T$. Even line parity gives $C=U^{\otimes3}$. Free values on the inner $3^3$ positions determine all others successively by their number of boundary coordinates. Tensor products of the three vectors $e_i+e_3$ supply a basis. Each nonzero slice is a smaller product word and at least two slices are nonzero. Induction gives distance eight, attained on the $2\times2\times2$ boxes. The dual $C^\perp$ is the span of the 48 axis lines, equivalently the sum of the three tensor spaces with one factor $\langle\mathbf1\rangle$ and the others $V$. This follows by orthogonal complementation of the common check kernel. Its dimension is 37. All lines are even and a box can separate any two sites, ruling out weight two. A line realizes distance four. The verifier independently obtains ranks and counts weight-four words by equal two-column syndromes, dividing complementary pair decompositions by three.

For either parent $L$, deliberately send $c+e_i$ for $c\in L$ and one of 64 sites. Find the unique center at distance one or reject. Disjointness follows from distance at least three. The site is the six-bit tag. All transmitted words are odd, so one further flip is detected. Distance is exactly two by changing tag at fixed center. The dual used as a check space for $C$ does not automatically give a second payload. Using it **as** the transmitted parent is a separate experiment.

Both parents contain the all-ones vector, and each is balanced coordinatewise under uniform messages. Independent fixed-mask translations preserve balance. Thus all four rows have mean 32 pulses.

| Book, 64 sampled slots | $R$ | $P$ | $D$ | Distance | Guaranteed correction |
|---|---:|---:|---:|---:|---:|
| $C$ | 27/64 | 32/27 | 1 | 8 | 3 |
| $C$ + site | 33/64 | 32/33 | 1 | 2 | 0 |
| $C^\perp$ | 37/64 | 32/37 | 1 | 4 | 1 |
| $C^\perp$ + site | 43/64 | 32/43 | 1 | 2 | 0 |

For the $C$ parent alone one may instead allow nonempty tags through weight three. The 43,744 syndromes are distinct by distance. Of these, $O=64+\binom{64}3=41728$ are odd. For a menu of size $m$ per center, optimal $D=1-2(m-O)_+/m$. Different balls have distance at least two. Within one ball each even tag has 64 odd neighbors and removing an odd one destroys at most 64 edges. Taking odds first attains the lower edge bound. The extension fails already at two-error uniqueness for the dual, since halves of a line share a syndrome.

**Dominance on the declared axes.** With unrestricted sampled binary levels, uniform bits, no edge charge and only $R,D,P$ in view, both tagged books strictly improve $R,P$ over Manchester at equal $D$. They sacrifice its guaranteed mid-bit transitions. Even parity on 64 slots then beats both at $R=63/64,P=32/63,D=1$. At exactly the two tagged payloads, 9-of-64 and 13-of-64 suffice respectively since $\binom{64}9=27540584512>2^{33}$ and $\binom{64}{13}=13136858812224>2^{43}$. They use fewer pulses and are unordered. They do not preserve the original tensors.

Neither full tagged book obeys no 11, since the all-ones center is allowed. Under this restriction a weight-ten layer has $\binom{55}{10}=29248649430$ words, sufficient for 33 bits. For 43 sampled bits take the $2^{43}$ lightest legal even words, breaking ties lexicographically through weight 18. Their total weight is 144610871562788 by summing the layer sizes to truncation. They detect every single flip and consume fewer than 18 pulses on average. This latter construction does require a sampling boundary.

### 6.2 Vow changes the error graph

Use the parity sets 1345, 2456, 3567 in one-based notation. The columns of $H$ are all nonzero three-bit vectors, once each. A center has four free bits. The deliberate flip $i$ gives syndrome $H_i$. A further flip $j=i$ reaches zero and is rejected. The other six destinations run once over the six other site labels and each changes the decoded center. All 112 transmitted words therefore give $112/784=1/7$ detection locally. An ordinary Hamming code with a membership check has $D=1$ at the smaller primary-only payload.

At length $\ell=11$ let $q=7$, $N=28^6=481890304$, with the same allowed tag set for every sequence of 44 primary bits. A fixed coordinate line holding $s$ accepted digits contributes $s(s-1)$ silent directed flips. Write $N=tq^{\ell-1}+r$. Convexity minimizes each direction at line sizes $t,t+1$. Choose $t$ complete digit-sum classes modulo $q$ and any $r$ words from the next. Every line meets each class once. Rank by class then by the first ten digits, solving the last digit for the sum. Inversion recovers the integer rank, rejecting unused ranks. This gives exactly
\[
 D^*=1-\frac{2(q^{\ell-1}\binom t2+rt)}{qN}
 =\frac{12641}{14336},\qquad (t,r)=(1,199415055).
\]
For the ordinary cutoff at $N$, at place $f=7^i$ let $N\bmod(7f)=af+b$. There are $b$ partial lines with $a+1$ choices and $f-b$ with $a$. Extra rejections are $b(a+1)(6-a)+(f-b)a(7-a)$. Adding the 11 immediate rejections per message gives $2185/9856$ after division by $77N$. The actual integer 422106915 has one-based sites 24424675367 and 18/77 detection under that cutoff. The verifier enumerates its 77 changes, counts accepted directed pairs for the population, and exhausts smaller clique products to check optimality.

| 77-slot contract | Messages | Mean pulses | $D$ |
|---|---:|---:|---:|
| Full common six-character tags, ordinary cutoff | $2^{44}N$ | 77/2 | 2185/9856 |
| Same, optimized remap | $2^{44}N$ | 77/2 | 12641/14336 |
| Any $2^{44}N$ weight-35 words | $2^{44}N$ | 35 | 1 |
| 44 primary bits + 28 tag bits in one sum class | $2^{72}$ | 77/2 | 1 |
| Binary 72-bit payload in weight 33 | $2^{72}$ | 33 | 1 |

The full rate is $(44+\log_2 N)/77$, strictly between $72/77$ and $73/77$. Pulse cost is the indicated mean divided by the exact payload in bits. Uniform centers give mean $77/2$ by coordinate balance. For the third row $\binom{77}{34}<2^{44}N\le\binom{77}{35}$. For the last two, $2^{28}\le7^{10}$ and $\binom{77}{32}<2^{72}\le\binom{77}{33}$. Fixed-weight enumerative coding ranks the selected subsets lexicographically. At each bit, count zero-prefix completions by a binomial coefficient, subtract and emit one when the rank reaches that count. The inverse adds those skipped counts. No length-77 no-11 book carries the full payload because $F_{79}=14472334024676221<2^{44}N$.

The remap strictly dominates the cutoff at fixed common-tag interface. The unrestricted weight-35 rival strictly improves both detection and pulse count at fixed cardinality. It discards independent Hamming-center recovery. A primary-dependent tag design has a different graph and is outside the common-tag optimum.

## 7. Three clocks and one obstruction

The conventions are those of [Portal 830](../portal_mira_laver/EXCAVATION_830.md), its [witness](../portal_mira_laver/verify_laver_830.py) and [independent derivation](../portal_mira_laver/WHY_PEEL_830.md). The verifier here builds first-terminal row orbits in classical coordinates before converting to residues, recovers composites by matching whole translations, then checks every triple through width seven. The universal statements below use proofs and the cited Laver row structure.

### 7.1 A positive dyadic factor

Let $\beta^2=m\beta+1$, $U_0=0,U_1=1,U_{j+2}=mU_{j+1}+U_j$. Then $\beta^n=U_n\beta+U_{n-1}$, so
\[
 g_n=\gcd(U_n,U_{n-1}-1)
\]
is the largest modulus on which the power equals one in the free order. At $m=1$, $U=F$ and $q\mid g_n$ iff $Q^n=I\bmod q$. This is exactly Hume's period-dividing-$n$ grid for reduced $x=p/q\in[0,1)$.

For completeness, iterate the greedy map $y\mapsto\varphi y-\lfloor\varphi y\rfloor$ starting at $x$. The conjugate $y'$ stays in $(-\varphi,1)$ by the maps $u\mapsto-u/\varphi-d$ for $d=0,1$. A return requires the modular identity by reduction of $q y$. At any such power $y-x=a+b\varphi$ with integers $a,b$. Then $b=(y-y')/\sqrt5$ is zero or one. For $b=1$ the possibilities $a=-2,-1$ give respectively $y'<-\varphi$ or $y'<1-\varphi$, the latter forcing preceding digit one, inconsistent with $y=x+1/\varphi\ge1/\varphi$. Thus $y=x$ and $y'=x\ge0$ rules out a last one. This is a letter boundary. The coefficient formula also gives $g_{24}=144$. More generally at $n=2r$ removing the unit $\beta^r$ preserves content and leaves $\beta^r-\beta^{-r}$, equal to $U_{r-1}+U_{r+1}$ for odd $r$ and $(2\beta-m)U_r$ for even $r$.

Write $M_2=I+2A$ with $A=\left(\begin{smallmatrix}0&1\\1&2\end{smallmatrix}\right)$. For every $h\ge1$,
\[
 \operatorname{ord}_{2^h} Q=3\cdot2^{h-1},\qquad
 \operatorname{ord}_{2^h} Q^3=\operatorname{ord}_{2^h} M_2=2^{h-1}.
\]
Indeed $Q$ has order three modulo two and $Q^3=I+2Q$. For $D=Q,A$ the square of $I+2D$ is $I+4(D+D^2)$, with some odd entry in the parenthesis. For $a\ge2$ another squaring of $I+2^aD'$ preserves a nonzero residue of the normalized increment modulo two. An odd power preserves it too by binomial expansion. This proves exact order and gives $v_2(g_n)=0$ for $3\nmid n$ and $1+v_2(n)$ otherwise in the golden case.

In $A_h$ take residue zero for the terminal and let $S_h(x)=x*1=x+1\bmod 2^h$. With **one extra bit** of matrix precision there are compatible cyclic group isomorphisms
\[
 \langle Q^3\bmod 2^{h+1}\rangle
 \ \longleftrightarrow\ \langle M_2\bmod 2^{h+1}\rangle
 \ \longleftrightarrow\ \langle S_h\rangle,\qquad
 Q^{3j}\longleftrightarrow M_2^j\longleftrightarrow S_h^j .
\]
Equal orders give well-defined bijections and addition of exponents, and reduction commutes with each map. Their inverse limit is the additive dyadic clock. Equivalently quotient the full $Q$ time by its order-three subgroup. This isomorphism is on powers, not a change of matrix basis. Traces 4 and 6 differ modulo four. It uses carries, since $1+1=2\bmod4$ whereas $1\oplus1=0$. The **first row** periods at widths 1–7 are $1,2,4,4,8,8,8$, already distinct from the successor-cycle lengths. No assumption of unbounded first-row periods enters.

### 7.2 Collapse of the whole product

Every map $f$ from finite $(A_h,*)$ to any associative semigroup with $f(a*b)=f(a)f(b)$ is constant with idempotent value. Put $t=f(1)$ and $N=2^h$. The successor column forces $f(j)=t^j$ for $1\le j\le N$ and $t^{N+1}=t$. These powers form a cyclic group with identity $t^N$. In the image, left distributivity gives $abc=abac$. Cancellation gives $a=1$ in that group. Conversely every constant idempotent works. This is stronger than exhibiting a nonassociative triple, and excludes even a nontrivial quotient into transfer multiplication. On the inverse limit continuous maps into finite discrete semigroups factor through a finite level by compactness and the cylinder basis. Projecting gives the same obstruction for continuous maps to profinite semigroups.

Composition $L_a L_b=L_{a\circ b}$ of left translations is a different operation. Indeed they are endomorphisms by left distributivity, the successor column distinguishes them and 1 generates the algebra, so $(a\circ b)=a*(b*1)-1$ in residues. The constant terminal translation $L_{-1}$ is a two-sided zero since all translations preserve the terminal. Any map of this composition monoid into a group is trivial by cancellation at zero. This does not prohibit its own action by noninvertible matrices.

### 7.3 The exact intersection with gap masks

In complemented coordinates $u=-1-a\bmod 2^h$, the elements $e_j=-2^j$ have
$e_j\circ a=-2^j+(a\bmod 2^j)$ in residues, by the power-of-two row formula. Comparing $j$ and $j+1$ probes bit $j$ of $u$. Reduction truncates the mask. For a maximal row every submask occurs, and the complemented action deposits input bits into the selected sites in increasing position order. These are the reflected row results in [Biane `3–5 and §9](https://arxiv.org/pdf/1810.00548#page=21).

More precisely, by Corollary 9.3, after leading zeros a nonempty maximal mask begins with one distinguished 1, then an arbitrary zero gap, then blocks of ones of **strictly increasing power-of-two** lengths, each followed by a zero gap divisible by its length, allowing zero gaps. The empty mask also works. For two desired positive ranks $i,j$, place one site of each color first at the high end. Append monochrome blocks for the binary expansions of $i-1,j-1$ in nondecreasing size, breaking ties either way. Later opposite blocks have length divisible by the preceding block size. Thus each color is maximal. A zero rank uses the empty set and a full initial segment. Conversely a disjoint maximal cover gives $i+j$ by popcount, since each maximal row's image has size $2^{\text{popcount}}$. Dropping disjointness introduces carries. Even the disjoint contiguous split $1,14$ of 15 fails maximality.

**Intersection theorem.** Among no-11 words the maximal masks are exactly the empty word, singletons and separated pairs. Every later one-block must have length one, which the strict increase permits only once. Every separated pair conversely has the required form. Thus 10101 is the shortest excluded isolated triple. Two disjoint maximal no-11 tracks can cover a line of length $h$ iff $h\le4$, by the bound of two sites each and the alternating construction. At width nine each word in §5.3 is individually a maximal mask. A single fixed such row can deposit at most two independent bits. Selecting among sixteen rows still requires encoding the selection. For a fixed row, deposits preserve XOR on their input coordinates but do not turn time addition into XOR. This is a routing fact with no increase in channel capacity.


## 8. Rotation gaps, equilibrium and return times

### 8.1 Geometry with an exact hypothesis

Write $t=\varphi^{-1}$ and $\alpha=t^2=1-t$. Sort $\{j\alpha\bmod1:0\le j<N\}$ around a unit circle. For $N=F_m+s$, $m\ge3$, $0\le s<F_{m-1}$, the full gap law is

| Length | Multiplicity |
|---|---:|
| $t^{m-2}$ | $F_{m-1}-s$ |
| $t^{m-1}$ | $F_{m-2}+s$ |
| $t^m$ | $s$ |

**Proof.** The recurrence gives $F_m\alpha-F_{m-2}=(-1)^m t^m$. At $F_m$ points orient the circle by $(-1)^m$. The long outgoing gaps start at indices $0,\ldots,F_{m-1}-1$, all other outgoing gaps are short. This holds directly at $m=3$. The next $F_{m-1}$ points each split a distinct long gap, cutting off $t^m$ at its start and leaving $t^{m-1}$ by $t+t^2=1$. After all splits, reverse orientation. Every old endpoint now starts a gap of length $t^{m-1}$ and each new point starts one of length $t^m$, proving the induction and the intermediate counts.

At $N=13$ the exact closure is $8t^5+5t^6=1$. At 14 the counts are 7,6,1. The verifier orders points by exact signs of $a+bt$ and computes floors with integer square roots. Reversing rotation preserves the gap multiset. The two-gap count update from one Fibonacci stage to the next is $(L,S)\mapsto(L+S,L)=Q(L,S)$. This is a genuine shared integer operator with the two-duration clock, after changing what a state counts. A fixed rotation with a fixed seed carries one schedule. Even with a variable intercept and a fixed interval threshold the $N$ iterates have at most $2N$ distinct boundary locations in intercept space, hence at most $4N$ possible binary words including endpoints. The entropy rate is zero. The 13-site uniform grid strictly minimizes maximum gap at $1/13$ by averaging. Golden insertion has the advantage that it preserves old sites as it refines.

### 8.2 A discrete-to-continuous invariant and its boundary

The local [Continuum audit](../eim1_continuum_audit/FINDINGS.md) and [Wick note](../wick_continuum_phi_theorem/FINDINGS.md) discuss uniform Steklov scaling and equilibrium. Two concrete comparison targets in the local Continuum checkout are [the defect-ratio hypothesis](../../../../continuum/packages/schur-steklov-galois/SchurSteklov/SteklovEnvelope.lean#L344) and [the D1Q3 equilibrium](../../../../continuum/packages/kinetic-phase-continuum-lean/KineticPhaseContinuum.lean#L786). We use the following explicit one-dimensional variational model. No theorem about a different physical equilibrium is imported.

On gaps $h_i>0$, $\sum h_i=1$, give consecutive nodes real increments $d_i$ with $\sum d_i=1$ (one lifted turn). For any absolutely continuous interpolation with these values, interval Cauchy–Schwarz yields
\[
 \int_0^1 |u'|^2\ \ge\ \sum_i d_i^2/h_i
 =1+\sum_i(d_i-h_i)^2/h_i.
\]
Linear interpolation on each interval attains the first bound. The unique minimizing increments are $d_i=h_i$, giving constant flux and energy one. Eliminating the node introduced by splitting $h=a+b$ preserves the boundary quadratic form **exactly** since
\[
 \min_x\{x^2/a+(d-x)^2/b\}=d^2/(a+b),\qquad x=ad/(a+b).
\]
Thus each golden insertion is an exact series-conductance refinement. Every positive subdivision has this property. No uniquely golden equilibrium follows. For any Lipschitz $v$, left-endpoint quadrature weighted by $h_i$ has error at most $\operatorname{Lip}(v)\sum h_i^2/2\le\operatorname{Lip}(v)\max h_i/2$, which tends to zero by the gap law.

**Matched controls.** Imposing equal increments $1/13$ on the golden mesh gives energy $(8\varphi^5+5\varphi^6)/169=(129+80t)/169>1$. The uniform mesh gives one. The conductance matrix on a cycle of at least three nodes has neighboring entries $-1/h_i$. Unequal gaps destroy circulant symmetry, so a uniform Fourier multiplier and its one-angle Steklov correction cannot be transferred by site relabeling alone. The continuum checkout's rational bound $1+z/3\le z/s\le1+z/(3-z)$ assumes $0<z<3$ and a particular sine-square sandwich on $s$. Gap cardinality supplies neither premise. Similarly the rest D1Q3 weights are $(1,4,1)/6$ at velocities $(-1,0,1)$, with vanishing first moment and second moment $1/3$. The 13-point gap count has two lengths and masses $8/13,5/13$. Even interpreting the three lengths at 14 as velocities via any permutation cannot give equal outer masses. Mass conservation alone is weaker than matching equilibrium moments.

### 8.3 The arithmetic shadow of the MLC hypotheses

Read [the MLC peel](../portals_827_828/mlc_astra_audit/SOP27_WHY_PEEL_MLC.md) against [WdH.lean lines 36–77](../portals_827_828/mlc_astra_audit/src/lean/MLC/WdH.lean#L36). For the bounded satellite levels in that argument the **entire** period list has $n_0=1$, strict growth, divisibility and $n_{j+1}\le b n_j$. Thus ratios are integers in $[2,b]$ and $2^k n_j\le n_{j+k}\le b^k n_j$. The sequence $1,3,6,12,\ldots$ of golden matrix orders modulo $1,2,4,8,\ldots$ satisfies the arithmetic conditions with $b=3$. The exponent-clock subgroup in §7 has ratios two. A tower of cyclic reductions follows in each case.

In contrast consecutive Fibonacci counts $5,8$ already fail divisibility. **No infinite strictly increasing subsequence of Fibonacci numbers can be both nested by divisibility and bounded in successive ratio.** The addition identity $F_{a+b}=F_{a-1}F_b+F_aF_{b+1}$ and coprimality of neighboring terms implement Euclid's algorithm, giving $\gcd(F_a,F_b)=F_{\gcd(a,b)}$. For $3\le a<b$, $F_a\mid F_b$ therefore forces $a\mid b$. The ratio is at least $F_{2a}/F_a=F_{a-1}+F_{a+1}$, unbounded. The angle itself has no positive exact rotation period because $\alpha$ is irrational. First-row Laver periods also have plateaus and fail strict level growth as listed.

The surviving map forgets everything except integer periods and reduction. In particular it gives no parameter in the Mandelbrot set, no chain of renormalizations, no widths or lift estimates, and no same-copy rigidity. The [wave estimate](../portals_827_828/mlc_astra_audit/src/lean/MLC/WdH.lean#L165) even quantifies its constant before the level and requires actual geometric data. This analysis uses its stated hypotheses and makes no independent kernel-verification claim.

## 9. Scope, attribution and reproducibility

| Accounting | Disposition |
|---|---|
| N0, established or already in the supplied corpus | Constrained path counts, queue prices, coding and antichain principles, Vow common-menu optimum, Lear product model, Laver row facts, rotation splitting, series elimination and the cited MLC premises. |
| Local deductions, possible N1 candidates | The path-restricted total-weight formulas, exact nine-rail example and sampler reversal, maximal/no-11 intersection, cyclic power identification and subsequence obstruction are proved here under their stated premises. They receive **N0 priority credit** pending a full literature and peer-PR comparison. |
| N2 | None claimed. No empirical silicon advantage, publication priority, new proof of MLC or recovered author intent. |

The application-level decision is to use enumerative RLL shaping when the receiver really has slots, and unordered monotone transfers with reset when it must recognize completion from arbitrary arrival order. The queue supplies an observation audit. The dial supplies a schedule with a dependency bound. Neither substitutes for a channel measurement. To turn the 3/32 assertion saving into a silicon result one needs equal-payload measurements including encoder, receiver, wiring, synchronization, worst-case latency, leakage and fault traces.

The [why-peel](SOP27_WHY_PEEL_BARE_CHIP_LAVER.md) separates universal arguments from finite witnesses. Run from this directory with Python 3 and the sibling visual inputs present. The verifier uses only the standard library. The saved stdout is the byte comparison target.

~~~sh
python3 -I -B verify_eim1_bare_chip_binary.py > r4_normal.out
python3 -I -O -B verify_eim1_bare_chip_binary.py > r4_optimized.out
python3 -I -B -W error verify_eim1_bare_chip_binary.py > r4_warnings.out
cmp r4_normal.out r4_optimized.out
cmp r4_normal.out r4_warnings.out
sha256sum -c SHA256SUMS
~~~

