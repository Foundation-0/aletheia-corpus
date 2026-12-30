# Door 19 · What can a dot buy on a wire?

**PI Request 5 · EIM-1 · 29 December 2026**  
Exact noiseless digital models, with a separate accounting for electrical cost. The executable is [verify_door19_eim1_chip_signal.py](verify_door19_eim1_chip_signal.py). [Full rational results](verification.out) and [checksums](SHA256SUMS) accompany this report.

## Decision

**Raw binary density cannot improve.** With a fixed clock, one binary wire and $n$ resolved slots, there are $2^n$ observable strings. Decoding $k$ arbitrary bits without error requires $2^k\le 2^n$. Randomization cannot create disjoint decoding sets beyond that count. Variable length needs its stopping information charged, and compressing a nonuniform source changes the number of information bits offered. This is the elementary noiseless case of [Shannon's discrete channel](https://web.mit.edu/6.441/spring05/reading/shannon1948.pdf).

**Two narrower wins survive.** The strongest engineering case is a heavily loaded wire with known frame boundaries, a clock already present, and enough buffering for block codes. In the table below a win means no loss in payload rate or wire count and a strict reduction in the indicated switching or pulse cost against the named comparator. Rates are per resolved binary slot. The comparisons use uniform payloads and exclude logic, clock, framing and receiver power.

| Decision | Matched comparison | Verified gain | Price or failure |
|---|---|---|---|
| Use bounded runs for a balanced link | Bronze 48→60 vs six 8b/10b data characters, both 0.8 bit/slot, run ≤5, digital sum within ±3 | 0.633346 vs 0.764435 edges/bit, **17.1484% less** wire switching. Even the 32-edge block ceiling is below the baseline **mean** of 36.69 edges per 48 bits | 60-slot decoding block, frame sync supplied, no commas or control characters |
| Use a sparse, clocked pulse alphabet | Q5-derived 12→32 vs four 8-PPM symbols, both 3/8 bit/slot | 11791/49152 vs 1/3 pulses/bit, **28.0334% less**. At most three pulses for every 12 bits vs four | Up to 61 silent slots, larger blocks and minimum Hamming distance 1 vs 2 |
| Compare with ordinary NRZ | 12→32 RZ vs fair NRZ | Wire loss is 11791/12288 of NRZ, **4.0446% less**, or 11791/24576 with differential transitions | Only 3/8 of NRZ throughput. Sparse or constant NRZ can win outright |
| Reorder SRAM access | 16 simultaneous requests, stride 9 on a 144-word ring | The wheel takes one service cycle vs XOR's mean 23/9. Simple low bits also take one | At stride 55 the wheel averages 80/9 cycles vs one for low bits |
| Overlap read and write | 16 tiles of 64 words each, two 1RW banks vs one serialized 1RW | 2048 operations in 1088 issue cycles, speedup 32/17 | Second bank and tile delay. No throughput gain over a suitable 1R1W |

**Raw electrical and timing signals can trade resources.** A pulse in one of 16 resolvable positions conveys four bits with one pulse. That is 1/4 bit per fine slot. Silence only has a value if the receiver knows when to stop waiting. Nothing here establishes a new delay-insensitive protocol, lower measured chip energy or a new information-theoretic limit.

The verdict certifies **pairwise operating points** under the stated objectives. Adding latency, error detection, synchronization or implementation cost to the objective vector can remove the dominance. Classical constrained coding can reproduce both codes. There is no claim of priority over that design space.

## 1. Evidence boundary and physical interpretation

Read-only local anchors are relative to this directory.

* [Stage 1A receipt](../../../retro_eim1/STAGE1A_RECEIPT.md) and [gap audit](../../../retro_eim1/EIM1_RETRO_GAP_AUDIT.md), E02, E04, E07, E15–18, E30, E46–47. The bounded transcript hits at lines 27, 119 and 1517 describe the dot register, bronze programs and 8:5 interleave.
* [Stage 1B](../../../retro_eim1/ASTRA_STAGE1B_BEYOND_CORPUS.md), lines 31–37, 111–127, 156–214, 312–344, 365–376 and 421–440. SHA-256 `ebb662dca4c881f801ba9cc8b9bc9bc1e848ee2efd9a8b183674cc2961798eb1`.
* [Door 10B classification, §1](../door10b_classification_ext_lean/DOOR10B_CLASSIFICATION_AND_EXT_BLINDNESS_REPORT.md), SHA-256 `45d5a210975df048a87b70a408cbde13fafae3e2a6a20f5cb4d189143b456253`.

| Artifact or prompt label | Physical implementation chosen here | What must be supplied |
|---|---|---|
| Dots register | Slotted on/off driver, or a sign and magnitude queue monitor | Slot reference, queue bound, reset and overload policy |
| Bronze dial | A counter of consecutive distinct round-robin buffer visits. Reuse its legal beat lengths as wire run lengths | A block ranker, bit serializer and aligned receiver |
| Fetch-write sonogram | Write one tile bank while reading the previous bank | Separate read and write paths, bank select and ready/valid discipline |
| Phyllotaxis and return grid | Modular address multiplier and high-part bank select, or phase selector | Finite modulus, workload, clock resolution |
| Hume clock | Local timing, acknowledged tokens, optional timestamps and witness log | Causal handshakes, timebase assumptions and finite capacities |

The bounded sources give queue, scheduler, arithmetic and log theorems. The sonogram wiring, identification of a return grid with a rotation, one-cell cap and both payload codebooks are design decisions in this study. No chip schematic, routed capacitance, measured activation distribution or timing characterization was recovered from those slices.

## 2. Q5 has three different rates

### 2.1 Conditional reconstruction in Stage 1B

Start empty, take arrivals $a_t\in\{0,\ldots,B\}$ and require a drained known horizon. Define

$$d_t=q_{t-1}+a_t-1,\quad q_t=\max(0,d_t),\quad D_t=[d_t\ge0],\quad m_t=|d_t|,\quad Z_t=[m_t>0].$$

In the source theorem a burst is **one slot with $a_t>0$**. It can create multiple service dots, and an idle slot has $(D,m)=(0,1)$. A nonzero beat timestamp $Z$ is therefore not a transmitted one. The table gives **additional prefix-code bits per positive arrival slot** given the whole observation at both ends. These are sharp uniform slopes, not mean entropies. The source permits a different code for each log.

| Freely retained | Additional bits per positive arrival for $B\ge2$ |
|---|---|
| $D$, or $Z$, or $(D,Z)$ | $R_B=\log_2\lambda_B$. At $B=2$, $\log_2(3+2\sqrt2)=2.543106606327223945287224\ldots$ |
| Timestamped magnitudes including implied zeros | $\log_2((3+\sqrt5)/2)=2\log_2\varphi=1.388483827261234603477580\ldots$ |
| $(D,m)$ | Exactly 0 |

Indeed $d=m$ if $D=1$ and $d=-1$ otherwise, with $m=1$ required in the latter case. Recover $a=1+d-q_{\rm old}$ and advance the queue. The arrival words `01` and `20` both give magnitudes $(1,0)$, but different dots. Even fixing three positive arrivals, `21200` and `22010` have identical dots and $Z$, with different magnitudes. For $B=1$ the empty queue stays empty and the individual logs suffice.

For clarity about the Perron root, put $g(x)=\sum_{a=1}^B x^a$. At the unique $x_*>1$ solving $(x-1)g'(x)-g(x)=0$, $\lambda_B=g'(x_*)=\min_{x>1}g(x)/(x-1)$. The derivative of the left side is $(x-1)g''(x)>0$. With shift matrix $A$ having superdiagonal ones and last row $(1,2,\ldots,2)/(B-1)$, $g'(A)$ has positive eigenvector $(1,x_*,\ldots,x_*^{B-1})$. At $B=2$ this gives $I+2A$ with rows $(1,2),(2,5)$. **This finite matrix counts growth per arrival. Its states are not queue depths.**

A short check on sharpness explains why charging the observation matters.

* The product weights $\lambda_B^{-[a>0]}x_*^{a-1}$ sum to one. On a drained busy run the exponents telescope. For timestamps, cut at zero magnitude. Each block consists of idles then one primitive busy period. The primitive words are prefix-free and the block length fixes the idle count. This gives the Kraft upper bound.
* The actual unbounded run transfer is $K_{ij}=\#\{1\le a\le B:i+a-1\ge j\}$. A positive slot and enough zeros end at $j$. Appending a final zero identifies drained runs with ordered trees. Thus $T=1+yg(T)$ for $[y^k]T=(K^k)_{00}$, with radius $1/\lambda_B$ by the positive fixed-point equation. There are at most $Bk$ lengths for $k$ bursts. Choose the largest fiber and wrap every word by arrival 2 and final 0. This preserves exponential growth and fixes both binary observations.
* For magnitudes the ambiguous block $1^\ell0$ has weight $y+\sum_{j=1}^{\ell}y^j$. At $y_0=(3-\sqrt5)/2$ its limiting value is one. The corresponding jump to $h\ge2$ weighs $y([h<B]+[h\le B]\sum_{j=1}^{\ell}y^j)$, at most one there. The positive continuation is forced. Repeating a long reset block violates Kraft for any larger $y<1$. This is the second rate. The verifier cross-checks $K$ against the tree recurrence through $k=64$ and tests the inverse on 26,640 drained inputs through length 10. The all-length arguments come from Stage 1B.

### 2.2 Actual finite-state channel and duty cycle

An unbounded queue can reach arbitrary depth on repeated 2s. A physical finite-state encoder needs a cap or a protocol for overflow. Choose $B=2$, cap $H$, and **forbid** overflow. There is no silent saturation. The joint log distinguishes every path from known reset. Its adjacency with multiplicities is
$$T_{ij}=\#\{a\in\{0,1,2\}:\max(0,i+a-1)=j\},\qquad 0\le i,j\le H.$$
This is tridiagonal, with off-diagonals 1, diagonal 1 except $T_{00}=2$. The positive vector $\cos((i+1/2)\theta)$ with $\theta=\pi/(2H+3)$ satisfies reflecting left and zero right boundary conditions, giving $\rho_H=1+2\cos\theta$. Counts from reset back to reset have rate $\log_2\rho_H$ per **joint beat** by primitivity. The unrestricted drained rate is $\log_2 3$ by taking $H\to\infty$ and using $3^n$ as an upper bound. There is no prescribed duty distribution for that unrestricted model. On the dot-only wire every binary word is available via $a=D$, so the noiseless capacity is exactly 1, with arbitrarily long silence.

Take $H=1$. The five legal edges are all the hardware needs. The last column is a recoding of the joint signal using two serial slots. A mark can be an electrical burst.

| Old $q$ | $a$ | $(D,m)$ | New $q$ | Wire pair |
|---:|---:|---|---:|---|
| 0 | 0 | 0,1 | 0 | 00 |
| 0 | 1 | 1,0 | 0 | 10 |
| 0 | 2 | 1,1 | 1 | 01 |
| 1 | 0 | 1,0 | 0 | 00 |
| 1 | 1 | 1,1 | 1 | 01 |

The second wire bit is the next queue state. A previous 1 forbids a leading 1. Conversely **every** even-length word without adjacent ones ending in 0 parses uniquely. In matrix form

$$T=\begin{pmatrix}2&1\\1&1\end{pmatrix}
=\begin{pmatrix}1&1\\1&0\end{pmatrix}^{\!2}=F^2.$$

Hence $\rho_1=\varphi^2$ and the serial capacity is $\log_2\varphi=0.694241913630617301738790\ldots$ bit/slot. The equality of $\rho_1$ with the magnitude-side growth base in §2.1 is a numerical identity across two different problems.

For the maximum entropy process use the positive eigenvector $(\varphi,1)$ of the symmetric $F$. Transition probabilities are $F_{ij}v_j/(\varphi v_i)$ and stationary weights are proportional to $v_i^2$. Set $u=1/(\varphi^2+1)=(5-\sqrt5)/10$ and $c=\log_2\varphi$.

| Quantity in the stationary limit | Exact expression | Value |
|---|---|---:|
| Serial marks per slot | $u$ | 0.276393202250 |
| Serial pulses per payload bit | $u/c$ | 0.398122321374 |
| Serial RZ or isolated level edges per bit | $2u/c$ | 0.796244642749 |
| Literal service dots per beat | $1-u$ | 0.723606797750 |
| Literal service dots per joint information bit | $(1-u)/(2c)$ | 0.521148884519 |
| Literal dot rail NRZ edges per joint bit | $u(1-\varphi^{-2})/c$ | 0.246053126289 |
| Literal magnitude rail NRZ edges per joint bit | $u\varphi^{-2}/c$ | 0.152069195085 |

The idle transition has mass $(1-u)/\varphi^2=u$. After an idle the next idle probability is $\varphi^{-2}$. The magnitude is the next state and a transition from state 1 to 0 has probability $\varphi^{-2}$ given state 1. Counting both edge polarities gives the last two rows. The **two** NRZ rails together cost $u/c$ edges per bit, use two conductors and may hold a level indefinitely. All-zero arrivals give unlimited dot and serial silence. Neither this Markov law nor any finite maximum run proves a metastability bound.

### 2.3 Sparse logs and payloads

For 16 drained beats there are $(T^{16})_{00}=F_{33}=3,524,578$ joint records, with Fibonacci convention $F_0=0,F_1=1$ here. A fixed-width record needs **22 bits**, vs 32 for two explicit binary fields per beat. `pack_log` and `unpack_log` lexicographically rank all legal serial words with final zero. The suffix count is $C(0,p)=[p=0]$, $C(n,p)=C(n-1,0)+(1-p)C(n-1,1)$. At each 1 add the size of the skipped zero branch. The decoder reverses the comparison and rejects unused ranks. A direct rank of the constrained arrivals achieves exactly the same 22 bits.

On a neuromorphic or KV-cache trace with the very same dot and magnitude metadata already delivered, the missing arrival stream costs zero **additional** bits. If a pulse must also identify one of $A$ addresses and one of $V$ independent values, $k$ events still admit $(AV)^k$ possibilities given fixed timings. Fixed-width payload information costs at least $\lceil k\log_2(AV)\rceil$ bits. For example, one arbitrary 8-bit address and 8-bit value still need 16 bits. Silence is not a free timestamp on an unclocked bus. Real sparse workloads call for an explicit comparison to address lists, bitmaps and predictive or run coding. No AI workload speedup is inferred here.

## 3. Two reversible channel codecs

### 3.1 Q12 · 12 data bits, 32 slots, one wire

1. Use the one-cell serial language above. Positions are numbered 0 through 31 in transmission order. Reserve position 31 as a final zero and require at least one mark. The receiver has the block epoch.
2. List nonadjacent subsets of positions 0 through 30, in increasing weight 1, 2, 3, then lexicographic order of increasing position tuples. Keep the first 4096. The unsigned 12-bit word is the zero-based index, most significant bit first.
3. Emit one isolated pulse at each selected position. Read 32 slots and invert the table. Reject every other word. The software ROM contains 4096 32-bit words, or 16 KiB of forward entries. A reverse trie, comparison against that ROM, or combinatorial ranking implements the inverse. The Python dictionary is a functional model. No $2^{32}$-entry store is required.
4. Optional toggle output emits $L_i=L_{i-1}\mathbin{\rm XOR}w_i$ with initially low level, carried across blocks. Receive by comparing consecutive levels. The duty of the held voltage differs from the duty of the mark stream. The receiver must know the initial state.

Removing the mandatory spaces gives $\binom{32-j}{j}$ choices of weight $j$. The three classes contain 31, 435 and 3654 words. We use 31, 435 and 3630. The remaining 24 triples are reserved. Exhaustive testing gives

$$P=\frac{31+2(435)+3(3630)}{4096\cdot12}=\frac{11791}{49152},\qquad
\text{marks/slot}=\frac{11791}{131072},\quad \text{bits/pulse}=\frac{49152}{11791}=4.168603\ldots$$

A full-slot isolated high has duty 8.9958% on average. A pulse of width $\tau$ in a slot $\Delta$ scales that duty by $\tau/\Delta$. The average edges/bit are $2P$ with RZ and $P$ with toggles. The first singleton followed by the last singleton attains $31+30=61$ empty slots. A toggle waveform can therefore hold one level for 62 slots. The decoder cannot infer alignment from this bound alone. The code has distance 1 because a singleton can be extended to a legal doubleton. No error correction is promised.

**Optimality and control.** For this length, terminal zero, nonempty and no-adjacent constraint, any omitted lighter word could replace a heavier one. Thus the pulse sum is minimal under uniform indexing. This is classical limited-weight coding. Removing separation and the terminal restriction allows an ordinary nonempty 32-slot code to spend just 11,728 marks across 4096 words, beating 11,791. Constant-weight three gives $\binom{32}{3}=4960$ choices with distance at least two and three marks per word, if adjacent pulses can be resolved. The queue construction has no unique advantage over [multiple-pulse PPM](https://barry.ece.gatech.edu/group/hall/hyuncheol.pdf) and [limited-weight bus methods](https://www.cs.ucr.edu/~vahid/pubs/isss98_bus_html/).

The parent language capacity is $c$, giving gap $c-3/8=0.3192419136306173\ldots$ bit/slot and fractional excess slots $c/(3/8)-1=0.8513117696816461\ldots$. For the narrower 4120-word repeated block alphabet it is exactly $\log_2(4120)/32$, with loss $\log_2(4120/4096)/32$. For the selected book itself it is exactly $3/8$. These comparisons charge all 32 slots. This is a **channel** encoder of arbitrary 12-bit payloads, not a compressor for every possible 16-beat log.

### 3.2 Bronze B48 · 48 data bits, 60 slots, one wire

A round-robin word on five buffers can be cut into beats of any lengths 1 through 5. Interpret a beat as a constant-level run, flipping at each cut. The dial supplies the allowed lengths. The balancing and selection rules below are added here. The five **original** eight-transfer programs `AAAAAAAA`, `AABBAABB`, `AABBCCDD`, `ABABABAB` and `ABCDABCD` have respectively 1, 8, 8, 34 and 108 legal partitions, a sum of 159. Enumerating all 128 masks per program gives minimum beat counts 8, 5, 5, 4 and 2. This explains the order constraint even with four buffers.

Use 60-slot words starting at 0 and ending at 1, with 30 ones, run lengths 1 through 5 and every prefix sum of $+1$ for 1 and $-1$ for 0 in $[-3,3]$. Concatenation always creates a transition at the boundary, so edges charged to a block equal its number of runs $k$. Count from previous level 1, or adjust the first boundary once at link start. Reset the prefix sum to zero by construction.

Reflect the running sum into the direction of the next run. For remaining length $n$, reflected sum $d$ and remaining runs $k$ use

$$W(n,d,k)=\sum_{j=1}^{\min(5,3-d,n)} W(n-j,-d-j,k-1),\qquad W(n,d,0)=[n=d=0].$$

The end of a monotone run is its extreme, so the one endpoint test is sufficient. From $(60,0)$ order bins by increasing even $k$, then order the run-length tuples lexicographically. Keep the first $2^{48}$ ranks. At each step subtract complete smaller bin or branch counts until the requested rank lies in the chosen branch. Emit its length, reflect and repeat. The inverse counts all skipped branches while validating length, polarity, run bound, prefix sum, terminal balance and rank. This is a finite-state machine with bounded counters, remaining rank, run polarity and a constant suffix table. The full counts fit in 61 unsigned bits since no suffix exceeds $2^{60}$. A serial ranker need not meet a one-slot clock without a faster internal clock, parallel lookup or staging.

| Count from independent forward bit DP and reflected run DP | Exact result |
|---|---:|
| All legal words | 1,139,947,710,267,932 |
| Used with 14 through 30 runs, even | 159,328,037,218,568 |
| Used with 32 runs | 122,146,939,492,088 |
| Used with more runs | 0 |
| Sum of edges over all selected words | 8,557,013,749,721,468 |

Thus $e_B=2139253437430367/3377699720527872$ edges/bit. The maximum is $32/48$, the minimum $14/48$. Exchange of a heavier for a lighter word proves optimality within these endpoint and block constraints. Every single-bit corruption violates balance. The code does not implement an 8b/10b receiver's comma search, disparity diagnostics or control alphabet. An arbitrary bit slip can destroy block alignment. A first block takes 60 line slots to collect vs 10 for the first byte of 8b/10b, ignoring decoder computation.

**Parent-channel capacity.** At a run boundary $d=i-3$ for $i=0,\ldots,5$. After reflection, successor $j$ requires length $\ell=6-i-j$. Define $G_{ij}(x)=x^{-\ell}$ for $1\le\ell\le5$ and zero elsewhere. The largest eigenvalue strictly decreases through one at $\lambda=1.844419190758531297586150\ldots$. Indeed the irreducible run graph has generating series $\sum_k G(x)^k$ for concatenations weighted by inverse length powers. Its convergence threshold gives the exponential growth rate. Even run count and returns to the starting sum have the same exponent by the even-power series of the symmetric matrix. Fixed block resets still cost rate.

The unconstrained-length capacity is $\log_2\lambda=0.883166581851487045557178\ldots$, so B48 loses $0.0831665818514870\ldots$ bit/slot, or $10.3958227\ldots\%$ extra slots relative to that limit. The aligned full book has capacity $\log_2(1139947710267932)/60$. Subtract $4/5$ for its exact indexing gap. Prior methods include [Cover's enumerative coding](https://ieeexplore.ieee.org/abstract/document/1054929) and [balanced run-length enumeration](https://repository.up.ac.za/server/api/core/bitstreams/3762a0ff-da09-4cf3-9cc3-153311c0295a/content). The useful result is the particular certified book and comparison.

## 4. What a pulse costs

Two models answer different engineering questions.

* **Burst source.** With a fixed energy $E_p$ per independently generated return-to-zero pulse and negligible silence cost, energy per information bit is marks/bit times $E_p$. For fair binary on-off pulses the cost is $E_p/2$. Q12 costs $11791E_p/49152$, a reduction factor $24576/11791$. If five eighths of a mark per bit for 8b/10b are independently pulsed, the factor is $30720/11791$. Such a driver changes the waveform from ordinary held-level NRZ. One data pulse per bit on dual-rail RTZ gives $49152/11791$ before ACK costs. These counts may describe ideal optical intensity pulses. They do not predict laser bias, photon budget at equal error rate or termination loss.
* **Capacitive wire.** For identical effective $C$ and full swing $V$ on each conductor, count dissipated energy $CV^2/2$ per full edge, or $CV^2$ per complete excursion. The steady supply energy agrees up to endpoint stored charge. A held 1 does not recharge the line each slot. Thus fair NRZ costs $CV^2/4$ per payload bit. For four equally spaced PAM levels use $C(\Delta V)^2/2$ for each change, which models passive settling loss only. See [TI's CMOS power note](https://www.ti.com/lit/an/scaa035b/scaa035b.pdf). PHY electronics, coupling, leakage, equalization, clocks, strobes, retries and framing are outside this comparison.

For example B48 can afford at most $(25049/65536-e_B/2)CV^2=0.06554428\ldots CV^2$ extra overhead per payload bit before its wire saving vs 8b/10b disappears. Q12 RZ has only $497CV^2/49152$ of margin vs NRZ. A timing or energy win on a particular chip requires evaluating those costs and equal reliability.

### 4.1 Head-to-head table

**E/N, E/8 and E/D** are row energy divided respectively by NRZ, 8b/10b data and four-phase dual-rail including ACK. Smaller is cheaper. Decimal entries below are truncated to six places. The [exact model rows](verification.out) also give, for **every** reference, $r_Q/r_{\rm ref},E_{\rm ref}/E_Q,r_B/r_{\rm ref},E_{\rm ref}/E_B$. Thus a speed or reduction multiplier above one favors the proposed code. For Q12 toggle, use the same Q12 speed and twice its energy-reduction multiplier. Rows marked † use an explicit illustrative one-way phase duration of one slot. This is only a common time normalization. Asynchronous logic has no intrinsic bit/slot rate. Rates there are aggregate, not per conductor. Divide by the wire count for lane-normalized rates.

Marks are **high slots** for level binary formats, independent pulses for RZ, toggle commands for NRZI, nonzero symbols for unipolar PAM and forward request events for AER. These columns cannot be interchanged as energy laws. Edges include the reverse ACK in handshake rows. Wires count logical signal conductors including ACK, excluding a common clock, ground, power, differential doubling and local logging storage.

| Scheme | Bits/slot | Marks/bit | Edges/bit | E/N | E/8 | E/D | Clock recovery or completion | Wires | Tag |
|---|---:|---:|---:|---:|---:|---:|---|---:|---|
| NRZ | 1 | 1/2 | 1/2 | 1 | .654078 | .125000 | No bound | 1 | N0 |
| Binary pulsed RZ | 1 | 1/2 | 1 | 2 | 1.308156 | .250000 | No bound | 1 | N0 |
| Manchester | 1/2 | 1 | 3/2 | 3 | 1.962234 | .375000 | Mid-bit edge | 1 | N0 |
| Differential Manchester | 1/2 | 1 | 3/2 | 3 | 1.962234 | .375000 | Mid-bit edge | 1 | N0 |
| 8b/10b data | 4/5 | 5/8 | 25049/32768 | 1.528869 | 1 | .191108 | Run ≤5 | 1 | N0 |
| 64b/66b data | 32/33 | 33/64 | 67/128 | 1.046875 | .684737 | .130859 | Header edge, run ≤66 | 1 | N0 |
| RLL(1,7) pulses | 2/3 | 73/160 | 73/80 | 1.825000 | 1.193692 | .228125 | ≤7 blank slots | 1 | N0 |
| RLL(1,7) NRZI | 2/3 | 73/160 | 73/160 | .912500 | .596846 | .114062 | Level run ≤8 | 1 | N0 |
| RLL(2,7) pulses | 1/2 | 19/42 | 19/21 | 1.809523 | 1.183569 | .226190 | ≤7 blank slots | 1 | N0 |
| RLL(2,7) NRZI | 1/2 | 19/42 | 19/42 | .904761 | .591784 | .113095 | Level run ≤8 | 1 | N0 |
| PAM-4, ideal swing | 2 | 3/8 | 3/8 | .277777 | .181688 | .034722 | No bound | 1 | N0 |
| 4-PPM RZ | 1/2 | 1/2 | 1 | 2 | 1.308156 | .250000 | Frame clock | 1 | N0 |
| 8-PPM RZ | 3/8 | 1/3 | 2/3 | 1.333333 | .872104 | .166666 | Frame clock | 1 | N0 |
| 16-PPM RZ | 1/4 | 1/4 | 1/2 | 1 | .654078 | .125000 | Frame clock | 1 | N0 |
| 32-PPM RZ | 5/32 | 1/5 | 2/5 | .800000 | .523262 | .100000 | Frame clock | 1 | N0 |
| Dual-rail 1-of-2 RTZ † | 1/4 | 1 | 4 | 8 | 5.232624 | 1 | Indication + ACK | 3 | N0 |
| 1-of-4 RTZ † | 1/2 | 1/2 | 2 | 4 | 2.616312 | .500000 | Indication + ACK | 5 | N0 |
| LEDR, 2-phase † | 1/2 | — | 2 | 4 | 2.616312 | .500000 | Phase + ACK | 3 | N0 |
| AER, 8-bit address † | 2 | 1/8 | 1 | 2 | 1.308156 | .250000 | Bundled req/ACK | 10 | N0 |
| **Q12 RZ** | **3/8** | $P$ | .479777 | .959554 | .627623 | .119944 | 61 blanks, frame clock | 1 | N1 |
| **Q12 toggle** | **3/8** | $P$ | .239888 | .479777 | .313811 | .059972 | Level run ≤62, frame clock | 1 | N1 |
| **B48 balanced** | **4/5** | 5/8 | .633346 | 1.266692 | .828515 | .158336 | Run ≤5, aligned blocks | 1 | N1 |

A gap bound gives an opportunity for clock recovery. It does not guarantee lock, a comma or a safe synchronizer. When the clock needs its own routed conductor and power, add both. A direct comparison to a DI link loses the ordering and completion guarantee. Excluding the ACK makes the dual-rail reference two edges per bit and one $CV^2$, halving that reference energy.


### 4.2 How the reference numbers were obtained

* **Binary and biphase.** Independent fair bits give a half probability of change. [Manchester](https://ww1.microchip.com/downloads/aemDocuments/documents/OTH/ApplicationNotes/ApplicationNotes/Atmel-9164-Manchester-Coding-Basics_Application-Note.pdf) has a mandatory middle transition and a boundary transition half the time. Differential Manchester encodes the bit by the boundary decision and gives the same average.
* **8b/10b.** Use [IBM's balanced code](https://research.ibm.com/publications/transmission-code-for-high-speed-fibre-optic-data-networks) and [TI data tables 1–2](https://www.ti.com/lit/an/sgla001a/sgla001a.pdf), including the [alternate .7 conditions](https://en.wikipedia.org/wiki/8b/10b_encoding#3b/4b_code_(fghj)). Send `abcdei fghj`. Alternate .7 is used for 17,18,20 at negative intermediate disparity and 11,13,14 at positive. The verifier checks distinct encodings for each incoming disparity, sum excursions, all run boundaries and equiprobable stationary disparity under independent uniform octets. Across $2\cdot256^2$ adjacent pairs, charging the boundary and the second word, there are 801,568 transitions for 1,048,576 payload bits. This excludes link idles and control characters.
* **64b/66b.** The [IEEE PCS design](https://grouper.ieee.org/groups/802/3/ae/public/may00/walker_1_0500.pdf) places a complementary two-bit header before 64 scrambled bits. Assuming independent fair payload after scrambling, one fixed edge and 65 half-probability edges per block give $67/128$ per bit. The header limits the worst identical-level run to 66 with mixed headers, 65 with repeated data headers. A scrambler alone gives no deterministic bound or exact DC balance.
* **RLL.** The positive solution of $\sum_{j=d+1}^{k+1}\lambda^{-j}=1$ counts successive mark-to-mark spacings by renewal. Capacities for (1,7) and (2,7) are respectively 0.679286263747264090166434 and 0.517369576197842314338286 bits/slot, above the implemented rates by 0.012619597080597423499767 and 0.017369576197842314338286. See the [IBM capacity note](https://research.ibm.com/publications/note-on-the-shannon-capacity-of-run-length-limited-codes) and [explicit example encoder tables](https://en.wikipedia.org/wiki/Run-length_limited#(1,7)_RLL). Rate and $(d,k)$ alone do not determine pulse cost. For (1,7) map 00,01,10,11 respectively to 101,100,001,010, greedily replacing `x0 0y` by the code for `xy` and 000. The pending pair states 00,01,10,11,empty have stationary masses $(3,3,5,5,4)/20$. Expected marks per input pair are $73/80$. For the Western Digital (2,7) table, mean input length is $21/8$ and mean marks $19/16$ per phrase. The code checks gaps and stationary or prefix weights. NRZI records one transition per mark. Pulsing gives two.
* **PAM-4.** Four equiprobable levels $0,V/3,2V/3,V$ carry two bits per symbol. The change probability is $3/4$ and the mean squared change $5V^2/18$. The ideal dissipated cost is $5CV^2/72$ per bit. The minimum separation is only one third of binary at fixed span. Restoring that separation by tripling the span multiplies this ideal loss by nine. [Keysight's level-spacing discussion](https://edadownload.software.keysight.com/eedl/ads/pdf/Canada_Workshop_2022_Oct.pdf) explains the signal-quality trade. The table makes no claim of lower practical transceiver power.
* **Pulse timing.** For $M=2^b$, one pulse in $M$ positions gives $b/M$ bit/slot, $1/b$ pulse/bit, $2/b$ edges/bit for within-slot RZ, and up to $2M-2$ blanks. Even adjacent frames with consecutive marks must return to baseline. An aligned $M$-way 1-hot spatial code uses $M$ forward wires instead of $M$ time positions. See [NASA's 8-PPM example](https://ntrs.nasa.gov/api/citations/20205008340/downloads/HKN%202020%20Space%20Communications%20and%20Navigation%20Technology%20Revised.pdf).
* **Handshake competitors.** [Sparsø's asynchronous design text](https://backend.orbit.dtu.dk/ws/portalfiles/portal/215895041/JSPA_async_book_2020_PDF.pdf) describes two- and four-phase, bundled and indicated signaling. A four-phase 1-of-$M$ token has one data rise and fall, one ACK rise and fall, carrying $\log_2 M$ bits. Dual-rail is 1-of-2. 1-of-4 is a distinct four-rail symbol. In [LEDR](https://webee.technion.ac.il/~ran/papers/Fast%20Asynchronous%20Shift%20Register%20for%20Bit-Serial%20Communication.pdf) use a level bit and a rail whose XOR with it is alternating phase. One forward transition and one ACK transition convey one bit. For [address-event representation](https://isn.ucsd.edu/courses/beng216/lectures/week4.pdf) choose a held random 8-bit address plus four-phase request and ACK. Mean four address changes plus four control changes yield one edge/bit. Address locality, arbitration and traffic can change this. AER sends nothing when idle. Arbitrary protocol-independent rates or idle-energy ratios would be misleading.

**Sub-clock test.** Let $T$ be the old clock period, $\Delta$ a resolvable bin, $G$ the number of guard bins and $J$ a bound on total center uncertainty. Choose $M$ positions and require $(M+G)\Delta\le T$. A sufficient containment condition for a centered pulse of width $\tau$ is $\tau+2J<\Delta$. For $M=16$, $G=0$, $\Delta=T/16$, $\tau=T/32$, $J<T/64$ suffices. Four bits per old cycle then require 16 fine positions plus frame phase. NRZ sampled at that same fine resolution carries up to 16 bits per old cycle. With $G$ guards the PPM rate becomes $b/(M+G)$. A measured inter-pulse interval drawn uniformly from 1 through $M$ bins carries $b$ bits in $(M+1)/2$ bins on average, rate $2b/(M+1)$ after a reference pulse. For 16 this is $8/17$ bit/bin. The uncertainty in the **difference** of two detections must fit the bin budget. Missing a pulse can merge intervals. The models omit time-to-digital conversion, drift correction and reacquisition, so these are timing budgets, not a PHY demonstration.

### 4.3 Identical input traces

The table reports **actual total edge counts** on shared 48-bit frames. Divide by the payload column for edges per bit. Q12 RZ pulses are exactly half its edges, equal to Q12 toggle edges. B48 always has 30 high slots per frame. Further high-slot counts and an encoded stream digest appear in [verification.out](verification.out). States carry through the sequence of groups. The initial levels for NRZ and 8b/10b are low, B48 starts after a high, and the 8b/10b initial disparity is negative.

| Group | Frames | Payload bits | NRZ | 8b/10b | Q12 RZ | B48 |
|---|---:|---:|---:|---:|---:|---:|
| All zero | 128 | 6,144 | 0 | 4,608 | 1,024 | 1,792 |
| All one | 128 | 6,144 | 1 | 4,609 | 3,072 | 4,096 |
| Six periodic patterns | 384 | 18,432 | 12,161 | 15,615 | 8,960 | 11,520 |
| One hot, rotating through 48 positions | 768 | 36,864 | 1,536 | 27,840 | 7,424 | 14,624 |
| Deterministic dense payloads | 12,288 | 589,824 | 295,365 | 450,667 | 283,212 | 373,420 |

A one-hot frame costs exactly two NRZ edges on average here, against $29/3$ Q12 RZ edges. The fixed nonempty code can waste energy on sparse inputs. The uniform averages in the main table come from exact counting or stated source models, independent of the dense trace. On this trace each B48 frame and all four Q12 subframes are decoded. The full 22-bit source index and Q12 toggle reversibility are also checked. These zero-error tests inject no analog noise.

## 5. Sonogram, banks and phase

### 5.1 Ping-pong timing and port budget

Use two independent single-port banks of $W$ words. For $K$ tiles at issue time $t=iW+j$, $0\le j<W$, write word $j$ of tile $i$ in bank $i\bmod2$ if $i<K$. Read word $j$ of tile $i-1$ from the other bank if $i>0$. Run $i=0,\ldots,K$. The overlapped phases use distinct banks deterministically. Assuming both interfaces sustain a word per cycle and a swap costs no issue cycle,

$$\Pr[\text{conflict}\mid\text{overlap}]=0,\qquad
T_{\rm issue}=(K+1)W,\quad \text{ops/cycle}=\frac{2K}{K+1},
\quad \text{completed words/cycle}=\frac K{K+1}.$$

The steady state is one read plus one write per cycle, and a completed tile every $W$ cycles. With $K=16,W=64$ there are 960 overlaps, zero conflicts, 1088 issue cycles and $16/17$ completed words/cycle. A single serialized port spends $2KW$ cycles. Independent uniform read and write bank choices on two single ports conflict with probability $1/2$. A true 1R1W already supports both issues without that collision, subject to same-address semantics.

A word written at $t$ is read at $t+W$. For synchronous read latency $L$ its result appears at $t+W+L$. Relative to a legal read at $t+1$ this adds $W-1$ cycles. Relative to another tile-barrier design it adds zero. The final read issues at $(K+1)W-1$. Inserted stalls, CDC handshakes or a dead cycle at each swap must be added. Incorrect ownership during a stall invalidates the proof.

**Port limit.** Two 1RW banks contain $2W$ words, each with one access port. They replace a 1R1W requirement only for the separated phases and may double storage vs a single $W$-word store. They sustain two operations, never three distinct operations in one cycle. A genuine 2R1W demand requires another port, banking with an access invariant, replication with a write plan, faster time multiplexing, or read reuse/broadcast. The original dial order trap is a reminder that adding banks alone need not improve issue rate. Compare [AMD's ping-pong channel description](https://docs.amd.com/api/khub/documents/2NcCLBa~7pjFRxAZzvkp3Q/content). No SRAM area or energy saving follows from the port count alone.

### 5.2 The return grid is not a bank theorem

Stage 1B Q1 concerns letter-boundary return for durations 1, 2, 3. The first failing denominator 27 and the bound $\gamma_3<26/27$ do not define an SRAM permutation. Q2 gives $U_0=0$, $U_1=1$, $U_{n+2}=mU_{n+1}+U_n$. For $\beta^2=m\beta+1$, $\beta^n=U_n\beta+U_{n-1}$, so the rational return grid has denominator $\gcd(U_n,U_{n-1}-1)$. At $m=1$, $\gcd(46368,28656)=144$. This is a grid of periods **dividing** 24. The rotation below has period 144 addresses. The two periods have different meanings.

We choose $55/144$ as a rational approximation to $\varphi^{-2}$ turns, exactly $137.5^\circ$, following the [Fibonacci approximation of the golden angle](https://www.science.smith.edu/phyllo/About/fibogolden.html). For 144 logical words and 16 banks the wheel first permutes $i\mapsto55i\bmod144$, then takes bank $\lfloor (55i\bmod144)/9\rfloor$. Since $55^2\equiv1\bmod144$, it is its own inverse before bank slicing. Row is the residue mod 9. Other maps can use the address's ordinal within its bank for an injective row. The controls are

* Low bits $i\bmod16$ and XOR $(i\mathbin{\rm XOR}(i\gg4))\bmod16$.
* Matched Fibonacci $(89i\bmod144)\mathbin{\rm div}9$, using the complementary rotation. It is the wheel read backwards around the ring.
* Multiply-high Fibonacci `((2654435769*i) mod 2^32) >> 28`, following [multiplicative hashing](https://courses.cs.umbc.edu/undergraduate/341/fall13/section3/lectures/13-Hashing.pdf). This version needs a maximum bank depth 10 vs 9. Its high bits alone would lose the row.

A group requests $(a+js)\bmod144$, $0\le j<16$. Test every starting address and every $1\le s<144$ with $144/\gcd(s,144)\ge16$. This excludes duplicate words and broadcast. There are **122 strides and 17,568 groups**. With one read per bank per cycle, independent bank queues, no overlap across groups and no other traffic, the maximum occupancy $L$ is the exact minimum service cycles. See [the standard bank-conflict model](https://docs.nvidia.com/cuda/cuda-c-best-practices-guide/index.html#shared-memory-and-memory-banks). Prefix error is $\max_{b,t}|\#\{i<t:b(i)=b\}-t/16|$ for the sequential prefix starting at zero.

| Bank map | Depth | Prefix error | Worst $L$ | $\Pr(L>1)$ | Mean $L$ | Mean at $s=1$ | $s=9$ | $s=20$ | $s=55$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Low | 9 | 15/16 | 8 | 25/61 | 116/61 | 1 | 1 | 4 | 1 |
| XOR | 9 | 15/16 | 9 | 60/61 | 24709/8784 | 61/36 | 23/9 | 7/3 | 287/72 |
| Wheel | 9 | 13/8 | 9 | 506/549 | 144/61 | 17/9 | 1 | 2 | 80/9 |
| Fibonacci 89 | 9 | 25/16 | 9 | 506/549 | 144/61 | 17/9 | 1 | 2 | 80/9 |
| Fibonacci 32-bit | 10 | 13/8 | 10 | 8161/8784 | 1300/549 | 17/9 | 10/9 | 2 | 80/9 |

At stride 20 the wheel needs exactly 2 cycles for all starts, vs peaks 4 for low and 3 for XOR. Its average speedups there are 2 and $7/6$, tied with both Fibonacci controls. Across this entire sweep the wheel beats XOR by $24709/20736$ in aggregate service throughput, but attains only $29/36$ of low-bit throughput. At stride 55 the wheel turns the request into consecutive permuted addresses, piling up to nine in one bank. Mirroring a stride's starting point preserves its occupancy histogram for the complementary multiplier. The verifier confirms this for every stride. There is no universal minimum-aliasing claim.


### 5.3 Exact digital spectral peaks

A bank sequence alone is insufficient to define radiated EMI. Here are two reproducible proxies for **sequential** addresses $t=0,\ldots,143$ repeated periodically, separate from the concurrent-stride experiment. Put $z=e^{2\pi i/144}$ and let $b_t$ be the selected bank.

* A bank enable is a unit impulse each time the bank is used. Compare $\max_{b,\,1\le k<144}|\sum_{t:b_t=b}z^{-kt}|^2/81$. Exclude DC and normalize to the coherent power of nine pulses even for the imbalanced 32-bit hash.
* For an ideal 16-phase selector, model the complex envelope of the fundamental by $z^{9b_t}$. Compare $\max_{0\le k<144}|\sum_t z^{9b_t-kt}|^2/144^2$. Include the carrier at $k=0$. Constant phase has peak 1. Pure periodic phase rotation can simply translate the line. This is a discrete phase-modulation model, with no assertion that clock edges can safely be moved this far.

| Map | Largest bank line / 81 | One maximizing bank, bin | Largest phase line / $144^2$ | One maximizing bin |
|---|---:|---|---:|---:|
| Low | 1 | 0, 9 | 1 | 9 |
| XOR | 1 | 15, 48 | 0.133165616749829216 | 135 |
| Wheel | 0.987371472153834176 | 0, 55 | 0.987371472153834176 | 55 |
| Fibonacci 89 | 0.987371472153834176 | 0, 55 | 0.987371472153834176 | 89 |
| Fibonacci 32-bit | 1.215297557870230360 | 0, 55 | 0.987261344162675736 | 89 |

For the wheel both normalized maxima are exactly
$$\frac{1}{81}\left|\sum_{j=0}^8 z^j\right|^2=\frac{\sin^2(9\pi/144)}{81\sin^2(\pi/144)}.$$
At bin 55 write $55t\bmod144=9b_t+j$ to see the residual phases. The exact sweep proves maximality. Only about **1.263%** of the largest line power is suppressed vs low bits. XOR suppresses about **86.683%** in the phase experiment but none in the worst bank-enable experiment. Forcing a conclusion by checking just the original carrier would miss this distinction.

**Certificate for the comparison.** For each bin the verifier forms the integer histogram of exponents, multiplies the polynomial by its conjugate and reduces modulo $\Phi_{144}(X)=X^{48}-X^{24}+1$. It checks Parseval exactly. Equal coefficient vectors give exact ties. To order unequal powers it brackets $\cos20^\circ$ by the root of $8x^3-6x-1$ in $[3/4,1]$, takes three positive half angles by integer square roots, and propagates cosine recurrence errors. At scale $10^{100}$ the seed error is at most 3 units and $E_{n+1}\le2E_n+E_{n-1}+7$ suffices. Any ambiguous ordering fails the run. The output provides the winning integer coefficient vectors and denominators as well as certified 18-place decimal floors. No floating FFT is used. Actual EMI depends on edge shape, path currents, coupling, harmonics and the measurement bandwidth.

## 6. Hume clock, local timing and logs

### 6.1 A concrete protocol

Each island has a local clock. For an 8-bit bundled-data link, drive and hold eight data wires, then request. The receiver accepts once into free storage and acknowledges. The sender drops request, the receiver drops ACK, then the source may reuse the link. This uses **10 logical wires** per directed link including the reverse ACK. It requires data stability and a bound on data relative to the control path, plus suitable local synchronization. Two independent inputs to a join use 20 wires and a similar output adds 10. A shared four-phase 8-bit dual-rail word with indicated valid and spacer uses **17** wires including one ACK, or **17** for four 1-of-4 groups with a common ACK. The table in section 4 instead counts unaggregated single-symbol transactions. Completion detection, storage, a common initial phase and suitable CDC implementation are required.

A join waits for all required valid inputs before committing. A Muller C-element goes high when all inputs are high, low when all are low and otherwise retains state. Such logic can combine completion signals. A mutually exclusive choice among competing requests needs arbitration. C-elements alone do not resolve that choice. No synchronizer depth, failure rate or analog settling time follows from any log count.

A local diagnostic log can use $w$ bits each for maximum and absolute beat per binary meeting, plus the witness bits below, with range and node order fixed. For example four meetings with 8-bit maxima and beats in a known cycle graph need $4\cdot16+1=65$ bits in that fixed-field representation when one component is free. This is storage, with zero mandatory extra data wires. Streaming it costs serialization time or extra lanes. Across independent clocks, comparable physical timestamps require calibration, a local observing timer or an explicit logical time convention. A causal handshake by itself gives no absolute delay or global timestamp.

### 6.2 Hidden orders and choices

For known edge costs and times satisfying $t_v=\max_{u\to v}(t_u+c_{uv})$, let $P_v$ be the tight incoming edges. Discard roots from the coordinates. Form the row at $v$ of $L$ by summing $\mathbf e_v-\mathbf e_u$ over $P_v$, with root coordinates zero. Given a feasible rooted schedule and tight reachability, the number of policies choosing one tight incoming parent per nonroot and reaching a root is $\det L$. Expanding by rows, a choice containing a cycle contributes zero and a rooted choice contributes one by triangular ordering. On a DAG this reduces to the product of tight indegrees. A public tie rule removes the need to report an arbitrary choice.

A four-vertex example with root 0 and all alternative zero-delay edges tight has diagonal 3 and off-diagonal $-1$ on the three nonroots. There are 16 rooted choices, needing 4 fixed-width witness bits, vs 27 unconstrained choices. The verifier compares determinants to enumeration on all $7^3=343$ choices of nonempty parent sets on these vertices, including disconnected cases. Zero-slack cycles are a log model, not permission to build zero-delay combinational loops.

For the separate shared-beat model, a binary meeting records maximum $M$ and beat $b$. A parent with known delay $c$ has candidate raw times $M-b-c$ and $M-c$. At positive beat the two parents take opposite choices. Equal lists on shared occurrences impose parity, singleton intersections pin, disjoint lists or inconsistent cycles reject, and ties pin both. With all meeting outputs recorded and $f$ unpinned consistent parity components, there are exactly **$2^f$ orders**. A reference bit for each free component is necessary and sufficient. This counts candidate orders, not metastable decisions, rooted policies or arbitrary real arrival histories.

With zero delays and $(M,b)=(1,1)$ throughout, a triangle gives 0 orders, a four-cycle 2, two disjoint pairs 4, a four-cycle with one pinned vertex 1, and an adjacent conflicting pin pair 0. Independent brute force confirms all five. No product of $\det L$ and $2^f$ is justified without independence.

### 6.3 Lift is a time bound first

For a feasible baseline set $s_{uv}=t_v-t_u-c_{uv}\ge0$. Add a reverse edge of length zero for each tight edge required to remain tight. Take shortest distances $d_v$ from the lifted vertex $r$, with infinity for unreachable vertices. For a lift $h\ge0$ and no decreases the minimum simultaneous displacement is
$$p_v=\max(0,h-d_v).$$
Every edge forces $p_v\ge p_u-s_{uv}$. Summing on a shortest path gives the lower bound, and the distance triangle inequalities prove feasibility. A pinned vertex is possible only when $d_v\ge h$. New slack is $s_{uv}+p_v-p_u$.

Only under an explicit traffic model does this size a FIFO. For an otherwise empty reserve, no backpressure, a complete service pause of $p_v$ ticks, arrivals separated by at least $T$ ticks, arbitrary arrival phase and a half-open pause, the necessary and sufficient worst-case extra slots are $\lceil p_v/T\rceil$. The earliest possible arrival at pause start attains it. Add standing occupancy, in-flight traffic and any other blocking separately. If the sender also shifts or throttles, a local time lift need not imply any extra occupancy.

For vertices 0 through 4 use edges $(u,v,s)$ equal to $(0,1,0),(0,2,4),(1,2,2),(2,3,1),(0,3,6),(4,2,0)$. At $r=0,h=5$ the distances are $(0,0,2,3,\infty)$, the lifts $(5,5,3,2,0)$ and the extra slots at $T=2$ are $(3,3,2,1,0)$. Freezing $4\to2$ changes the last entries to distance 2, lift 3 and two slots. Exhaustive feasible-vector checks cover lifts 0 through 7 with and without the freeze. Searching coordinates only up to $h$ suffices because truncation at $h$ preserves all these inequalities.

## 7. Law 5 · Door 10B

**T2 / NO_NEW_HARDWARE_GAIN.** The [Door 10B result](../door10b_classification_ext_lean/DOOR10B_CLASSIFICATION_AND_EXT_BLINDNESS_REPORT.md) assumes a densely ordered Archimedean multiplicative scale, a dense subgroup of small dilations, finiteness, separation, left constancy, specified modifications and base behavior outside the cuts. Under those conditions `shtukaCondition_iff_chain` classifies a path constant on the bands. A cut takes its left value. Changing the dense subgroup or moving the ordered cuts preserves the chain data under the stated transport. The no-leg and dropped-left-constancy cases delimit that assertion.

An ideal trace of held logic levels can be **represented** this way after choosing compatible geometry and endpoints. An isolated physical pulse needs two edges or an event abstraction. Reordering, deleting or coalescing edges falls outside the transport. Even an order-preserving retiming can move a PPM pulse from bin 2 to bin 7 and change its payload, or shorten a high interval below a receiver's capture width. Independent wire delays can change which input arrives first. Neither a shared tick nor a known absence follows from invariance of the vertex list.

In particular, at any finite observation time an indefinitely delayed event and no event have identical silent prefixes. A DI receiver cannot use a timeout to distinguish them without a timing premise. Positive indication, completion, acknowledgement, and where applicable the isochronic-fork assumptions of quasi-delay-insensitive circuits supply independent engineering conditions. [Asynchronous circuit theory](https://backend.orbit.dtu.dk/ws/portalfiles/portal/215895041/JSPA_async_book_2020_PDF.pdf) and AER already provide the relevant abstractions. The classification gives no extra bandwidth, skew tolerance, clock recovery or delay-insensitivity theorem.

## 8. Law 4 and R4

### Novelty ledger

| Level | Scope assigned here |
|---|---|
| N0 · established | Noiseless counting, finite-state capacity, golden-mean shift, enumerative and low-weight coding, PPM, NRZI, balanced run constraints, bank scheduling, Fibonacci hashing, handshake and log primitives, and the cited Stage 1B results taken as inputs |
| N1 · local synthesis and checked instance | The explicit one-cell pair map, source ranker, Q12 and B48 selections and their matched numerical certificates, and the finite 144-entry comparison. These are results relative to this study. Their methods are classical |
| N2 · independent new theory or hardware advantage beyond classical methods | **None established.** The source audit and focused comparison are not a comprehensive prior-art or patent search |

The decisive controls are that a direct constrained ranker ties the joint-log source code, a relaxed classical weight code undercuts Q12's pulse count, standard NRZI can beat Q12 RZ on both rate and edges, and a matched Fibonacci multiplier ties the wheel. B48 beats a specified legacy line code on a specified vector. It is itself a balanced enumerative code. A sensible follow-up hardware test would measure ranker and receiver energy against the break-even margins in section 4 and recover frame alignment under injected errors.

### Verification receipt

The receipt records execution with CPython 3.14.8. The session exposes no independent attestation of the requested model and reasoning preset. The verifier uses standard-library integer and `fractions.Fraction` checks only. No floating-point arithmetic, bare assertions, Lean, GPU, external simulator, network input or cloned repository in the verifier. The Stage 1B and Door 10B proofs are read-only inputs. Exact log enclosures use integer square roots, rational bisection at scale $10^{65}$ and 100 positive terms of $2\operatorname{atanh}((x-1)/(x+1))$ after binary normalization. Each rounded term loses under one scale unit and the remaining tail is bounded by one more. For the bronze root, $I-G(x)$ is positive definite precisely above the Perron crossing. Fraction-free leading minors certify the bisection. Displayed `floor24` and `floor18` values require matching floors at both enclosure endpoints.

The tests cover 4096/4096 Q12 payloads, all 24 omitted triples, malformed examples, all B48 run-bin endpoints used, a second full codebook count, **13,696 shared frames, 657,408 payload bits per codec, zero bit errors**, and all 131,072 data-character pairs in the 8b/10b model. Full B48 correctness follows by disjoint branch sizes and inverse ranking. The tests do not iterate $2^{48}$ messages. The source rank check also uses all Q12 paths and a valid source index per shared frame. The complete counts and simulator records are saved verbatim.

Run from this directory.

```sh
python3 -I -B verify_door19_eim1_chip_signal.py > verification.out
python3 -I -O -B verify_door19_eim1_chip_signal.py > verification_opt.out
python3 -I -B -W error verify_door19_eim1_chip_signal.py > verification_warn.out
cmp verification.out verification_opt.out
cmp verification.out verification_warn.out
sha256sum --check SHA256SUMS
```

| Receipt entry | Result |
|---|---|
| [Verifier](verify_door19_eim1_chip_signal.py) SHA-256 | `6551dc595fad49102f4bc230c660abfad6244643ded579786fa8c9d6d701d9a2` |
| [Normal](verification.out), [optimized](verification_opt.out), [warnings as errors](verification_warn.out) | All exit 0, both byte comparisons pass, **R4 3/3** |
| All three stdout SHA-256 | `9e945b322af6be67f6f50acd7cdd6e3d93a0cf135e0ffa7c8ea3b58ca483ab48` |
| [SHA256SUMS](SHA256SUMS) | Covers this report, the verifier and the three outputs. Excludes itself and the pre-existing session log |

The certificate concerns these noiseless, matched signal and scheduling models. It does not certify a faster binary alphabet, fabricated silicon, measured EMI or a new asynchronous safety guarantee.

# VERDICT: DOOR19_EIM1_SIGNAL_PARETO_CERTIFIED
