# Round 2 (Opus 5.6): the EIM-1 artifacts as hardware timing

Tags: **PROVED** (proof given, and checked by enumeration), **EXACT** (exhaustive check over the stated range, no general proof), **MEASURED** (pixels or simulation), **RULE** (constructive hardware rule), **FALSIFIED**, **OPEN**. Codes such as [D1] name checks in `analyze_round2_opus56.py`: 56 checks, about 6 s, no code shared with Round 1.

## 0. Main results

1. **"Order beats resources" is half of a law.** With read latency a and write latency b there is a critical buffer count **B_c = 1 + b/a**. Above it, extra buffers are worthless until you reorder. Below it, buffers pay and order hardly matters. The dial (a = b) has B_c = 2, so its two-buffer program sits exactly on the boundary.
2. **Ports can reverse the result.** With one read port and one write port, the *first* program is already optimal (N+1 beats) and the reordered one is slower. Reordering helps only if two transfers in the same direction can overlap.
3. **In-order issue turns any number of buffers into two.** With a serial write port this is an identity, start time by start time. It is also the exact bridge to Marionettes.
4. **H is not lost.** The dial drops it, but the 499 lights draw it: on all 761 play pages, each light's flat dwell is that tile's holding time.
5. **A/π measures backlog, not buffer energy.** It reads the sum of the transfer times. H reads their difference.
6. **Image 10's 8:5 colouring is an optimal arbitration frame.** As a remedy for bank conflicts or current spikes, the golden angle loses to simpler schemes.

## 1. The machine

The artifact states it outright [A1]: "To copy four pieces of memory, four 'tiles'"; "Each buffer can hold just one tile"; "Each transfer takes exactly one beat"; several asks may share a beat "if they're all for different buffers"; "If you can't ask for the next one yet, you can't ask for any of the ones after that either."

| Dial | Hardware reading |
|---|---|
| in_k / out_k | asynchronous read into, and write out of, on-chip buffer (k−1) mod B |
| Ask | issue the next transfer in program order |
| Ask greyed out | head-of-line stall: that buffer is still busy |
| Wait | advance one beat; every transfer in flight completes |
| A, AB, ABCD | one tile finished before the next, B = 1, 2, 4 |
| story.AB, story.ABCD | the loop unrolled by B and jammed: all reads, then all writes |

This is a **multi-issue, in-order copy engine with single-ported tile buffers and no limit on ports**. It has no compute stage. Nothing in it identifies a product. NVIDIA's asynchronous-copy documentation describes the same issue-then-wait-at-a-barrier pattern [1], but that comparison is mine.

`schedules_159.csv` maps every schedule to (T, B, H, peak live, peak ports, R/W trace, S_in, S_out, W₁, W₂, A/π, blocked Ask, blocked Wait).

| Program | n | T | H | Peak live | A/π | Best play (T, H, A/π) |
|---|---|---|---|---|---|---|
| A | 1 | 8 | 0 | 1 | 43/3 | 1⁸ (8, 0, 43/3) |
| AB, ABCD | 8 each | 5–8 | 0 | 1–2 | 14285/1536 – 43/3 | 12221 (5, 0, 14285/1536) |
| story.AB | 34 | 4–8 | 0–4 | 2 | 43/6 – 43/3 | 2222 (4, 0, 43/6) |
| story.ABCD | 108 | 2–8 | 0–12 | 4 | 43/12 – 43/3 | 44 (2, 0, 43/12) |

**The Pareto front is a single point per program** [A3]. *PROVED for T, W₁, W₂, A/π:* any part of a legal beat is legal, so asking for as much as possible keeps the work left, ρ(t), lowest at every beat. All four increase with ρ. H = 0 at that play is EXACT for these five programs. The artifact asks the same thing: "did you ask for as much as you could?"

**Buffer-time product, PROVED** [A4]: B·T ≥ 2N, because each buffer performs one transfer per beat. The best plays of A, story.AB and story.ABCD all give exactly 8. The first program on four buffers spends 20. So order does not replace buffers; it lets you *use* them.

## 2. Residency H and area A/π

Let S_in, S_out be the sums of issue beats, ρ(t) the transfers left, W₁ = ∫ρ dt, W₂ = ∫ρ² dt.

**PROVED** [B1–B4, B8]
- **S_in + S_out = W₁ − N** and **S_out − S_in = H + N**
- **A/π = T/8 + (5/32)·W₁ + (25/512)·W₂**
- Little's law: live tiles summed over beats = **H + 2N**
- Parity: H ≡ Σ j·d_j − N (mod 2)
- A/π(v) − A/π(reversed v) = (35/32)(W₁ − 4T)

*Proof.* The dial radius is r = 1 + 5ρ/8 and A/π = (1/8)∫r² dt; expand. W₁ = Σ over transfers of (beat + ½) gives the sum. The definition of h_i gives the difference; sum and difference have equal parity. Reversal sends ρ to 8 − ρ. ∎

**Why 2222 has two H values.** Its loads are the same, but its directions are not:

| Buffers | Trace | S_in, S_out | H |
|---|---|---|---|
| 2 | RR WW RR WW | 4, 8 | 0 |
| 4 | RR RR WW WW | 2, 10 | 4 |

The sum is 12 both times, so A/π cannot differ. Four buffers read tiles 3 and 4 early and then store them.
- **PROVED** [B5]: for the same rhythm, H(4 buffers) − H(2 buffers) = 2[3∈C] + 4[4∈C] + 2[5∈C], where C is the set of cut positions. Parts of at most 2 must cut at 4, or at both 3 and 5. So four buffers cost **at least 4 extra** on all 34 shared rhythms.
- **PROVED** [B6]: H is hidden only from a probe that ignores direction. The R/W trace fixes it, since H + N = Σ over cuts of (reads − writes).

**What A/π means.** It is a convex delay cost on work not yet issued. The weights come from the drawing's radii, 1 and 6.
- **FALSIFIED as buffer energy** [B10]: at fixed T, its correlation with H is about −0.15. Residency cost is H + 2N.
- **FALSIFIED as a fingerprint** [B9]: 106 of 108 is an accident of eight transfers. At nine, four clashes are not reversals, e.g. 113112 and 121131.
- The two collisions, 2141/1412 and 13112/21131, are the non-palindromic reversal pairs with W₁ = 4T, i.e. average backlog exactly half the job.

## 3. Order against buffers

N tiles, B buffers, read latency a, write latency b, free ports.

**Theorem 1, PROVED** [D1, D2]
- First program: **T_first = max( N·a + b, ⌈N/B⌉(a+b) + ((N−1) mod B)·a )**
- Reordered: **T_story = ⌈N/B⌉(a+b)**, optimal for any order.

*Proof.* In the first program, read i starts at I_i = max(I_{i−1} + a, I_{i−B} + a + b): in-order issue, or the buffer coming free. A longest path using j buffer hops costs (N−1−jB)a + j(a+b) before the last tile. This is linear in j, so an endpoint wins. For the lower bound, some buffer must carry ⌈N/B⌉ tiles, each holding it for a + b. ∎

**Corollaries, PROVED** [D3–D5]
- More buffers never help the first order iff N ≤ B or **B ≥ 1 + b/a**.
- Reordering at the same B strictly wins iff (N−1) mod B ≠ 0, or N > B and **B > 1 + b/a**.
- Reordering at B beats *every* buffer count in the first order iff ⌈N/B⌉(a+b) < N·a + b. For a = b and N, B ≥ 2 this always holds except at **B = 2 with N odd**, a tie.

So the dial's 5 → 4 at two buffers is an edge effect worth one beat at any even N. The 5 → 2 at four buffers is a real rate gain, tending to B/2.

**Doubling can win** [D6]: N = 16, B = 2, a = 1, b = 8 gives 72 beats reordered against 39 with doubled buffers; doing both gives 36. Over 2,160 small cases, reordering at B against the first order at 2B wins 1,527, ties 98 and loses 535.

**One issue per cycle, latency L, EXACT** [D7]: the first order takes (N−1)(L+1) + 2L. The reordered one takes (2N/B − 1)·max(B,L) + B − 1 + L when B divides N. **B = L reaches the absolute bound 2N − 1 + L.** For N = 64, L = 8: 583 against 135 cycles, and B = 16 gains nothing over B = 8.

### Ports

| N = 16 | Ports | First, B | First, 2B | Reordered, B | Optimum |
|---|---|---:|---:|---:|---:|
| B = 4 | 1 read + 1 write | 17 | 17 | **25** | 17 |
| B = 4 | 2 shared | 17 | 17 | 16 | 16 |
| B = 4 | 4 shared | 17 | 17 | 8 | 8 |
| B = 8 | 1 read + 1 write | 17 | 17 | **29** | 17 |
| B = 8 | free | 17 | 17 | 4 | 4 |

- **PROVED** [E2]: one read and one write port need N + 1 beats in any order (N separate reads, then a last write). The first program achieves this for B ≥ 2.
- **EXACT** [E3]: there the reordered program takes 2N − 2⌈N/B⌉ + 1 + [N mod B = 1], strictly worse for N, B ≥ 3.
- **EXACT** [E1]: with P shared ports the optimum is max(2⌈N/B⌉, ⌈2N/P⌉) for N ≤ 20 and B, P ≤ 8. The lower bound is proved.
- **EXACT** [E4]: unrolling past the ports gives **H = N(B/P − 1)** at unchanged T. The dial's 2222 on four buffers is P = 2, B = 4, H = 4.

### Ask/Wait duality

**Theorem 2, PROVED** [C4]: over all histories, **#blocked Ask − #blocked Wait = #bubbles**, where a bubble is a state in which an empty beat is legal.

*Proof.* Each Ask leads to a different state with a non-empty beat, and every such state arises this way. So states with Ask blocked equal states with an empty beat. Wait is blocked exactly at the empty-beat states that are not bubbles. Subtract. ∎

- The dial has no bubbles, hence 224 = 224. This needs unit latency or enough hiding: 13 of the tested machines with L ≥ 2 are also bubble-free [C5].
- **Correction to my Round 1:** this is not conservation of stalls during a run. On one run, blocked Wait = T, and blocked Wait − blocked Ask = the number of waits taken too early [C2]. That slack is zero only for the greedy play [C3].

## 4. Dial and Marionettes

**Theorem 3, PROVED** [F1, F2]. Take two stations, read (cost a_i) and write (cost b_i), each serial:

    I_i = max( I_{i−1}+a_{i−1},  O_{i−B}+b_{i−B},  O_{i−1} )      O_i = max( I_i+a_i,  O_{i−1}+b_{i−1} )
               read station       buffer free      program order

- Drop the second and third terms of I_i: this is Marionettes, F = w + max(previous tile, previous station).
- Keep all three: this is the first program with a write port, a *blocking* flow shop, the standard zero-storage model [2].
- **In-order issue at any B ≥ 2 equals free issue with exactly two buffers.** *Proof.* O_{i−1} = max(I_{i−1}+a_{i−1}, O_{i−2}+b_{i−2}), which is the free recurrence for I_i at B = 2. For larger B, O_{i−B}+b_{i−B} ≤ O_{i−1}, so that term is idle. ∎

So Dial and Marionettes are one event graph with different edges switched on. With unit costs they give identical start times, the `count` schedule 12221 [F4].

- **Cost of blocking** [F3]: over all 6,561 cost matrices in {1,2,3}, mean makespan is 11.333 in-order, 11.030 with three free buffers, 11.029 unlimited. One extra buffer *plus* freed order recovers over 99% of the loss.
- **OBSTRUCTION** [F5]: they are not the same problem. The reordered dial runs up to four reads at once; a serial station cannot, so T ≥ 5. Marionettes in turn has no buffer limit.

**Marionettes, second movement** [F6, F7]. The bells leave 63 cost sets open. In **all 63**, making the tight strings rigid moves the stations by (A, B, C) = ((δ−1)⁺, δ, (δ−2)⁺). That reproduces the script: +1 only your thumb, +2 "A2 has to follow you", +3 "it would take all three". The missing costs therefore do not affect the scene.
In hardware terms this compares an elastic (ready/valid) pipeline with a rigid (statically locked) one. Lateness δ delays the end by (δ−4)⁺ if elastic and (δ−1)⁺ if rigid. **Rigidity throws away exactly 3 beats of slack.**

## 5. The 499 lights

**EXACT** [G1, G2]
- On all 602 waiting and 159 finished pages there are four tracks, one per tile. Start = the read's beat; the flat dwell between the arcs = h_i; `time` = the current beat. All 499 tracks are covered. Dwells 0, 1, 2, 3 occur 221, 132, 59, 87 times.
- Transfers not yet asked for are drawn one per beat, so a dwell can be provisional.
- A light is lit exactly while its tile is moving or stored. The number lit is a live-buffer meter: 0–4 lights on 27, 265, 177, 68, 65 pages.
- A wavefront reading works only loosely: each light is one tile's path (rise, hold, sink), not a clock-skew front.

## 6. Image 08

**MEASURED** [H1, H2]
- The trace is R, RW, RW, RW, W: one read port and one write port, the case where 12221 is optimal for *any* order.
- **The pitch lanes show residency.** Fetch k's lane glows in exactly bands k and k+1. A write one octave down has its second harmonic on that lane, so the tile's note continues until the tile leaves. Every lane lasts two bands, so H = 0. Whether this was intended is OPEN.

**FALSIFIED** [H3]: half-rate or double-pumped writeback. Each write lasts as long as its fetch, four go out for four in, and the title says COPY. The octave marks the role, not a clock ratio.

**OPEN** [H4]: tiles alternate above and below 400 Hz (440, 360, 480, 320), as an A/B double buffer would. Chance is 1/3.

## 7. Image 10

**What is optimal: the colouring** [I1, I2]. Read from pixels, the 13 disks give TWTWTTWTTWTWT, a frame of 8 teal and 5 warm slots.
**Theorem 4, PROVED**: for coprime p:m, the cumulative service error of a frame ranges over at least (m−1)/m, and only the m rotations of the balanced word attain it. *Proof.* The partial sums m·(count) − p·n hit every residue mod m, so their range is at least m − 1. Equality forces m consecutive values, which fixes the sequence up to rotation. ∎
The picture's word attains 12/13, as do 13 of 1,287 possible frames. Running all eight teal slots first gives 40/13. This agrees with known results on balanced sequences in queueing and routing [3, 4]. The theorem holds for *any* ratio; the golden ratio is not special here.

**What is not optimal: the golden angle** [I3–I8]

| Test | Golden angle | Alternative | Verdict |
|---|---|---|---|
| Bank reuse distance, unit stride, 8 / 16 / 32 banks | 5 / 8 / 21 | round-robin 8 / 16 / 32 (the maximum) | loses |
| Stalls per access, strides 1–256 in powers of 2, 8 / 16 / 32 banks | 1.18 / 0.96 / 1.32 | low bits 5.11 / 9.54 / 16.64; XOR fold 0.64 / 0.17 / 0.11 | beats low bits, loses to XOR |
| Stalls, Fibonacci strides | 4.26 / 7.45 / 11.69 | low bits 1.33 / 2.00 / 1.99 | loses badly |
| Stalls, all strides 1–256 | 1.46 / 2.02 / 2.59 | low bits 1.50 / 2.00 / 2.49 | tie, within 5% |
| Peak overlap above ⌈n·d⌉, number of jobs unknown | mean 0.72, max 2 | bit-reversal mean 0.51, max 2 | loses |
| Peak overlap, number of jobs known | ≥ 0 | equal spacing 0 | never better |
| Supply ripple, harmonics below M | 34–57% of coherent | equal spacing 0% | loses |

The golden angle moves the bad strides from powers of two to Fibonacci numbers; it does not remove them. My reading: the two-stream interleave is sound scheduling, and the golden angle is **aesthetic**, a tidy way to draw it. That both poems finish together every 13 slots is still OPEN; only one wrap is visible.

## 8. Braille register and the other images

**Register, MEASURED** [J1–J3]: 20 channels, 5.03% duty, peak load 9, variance/mean 1.68.
- The 875 coincidences are **collective**. No channel pair stands out at lags 0–2 (p = .32, .62, .18, max-statistic), so the data support shared bursts, not point-to-point handshakes.
- No polling period is established. The best lag has p = .027, above the .01 threshold for five tests.
- Same-voice runs number 125 (p = .015), leaning the way the "next free place" rule predicts, but not significant after correction.
- The two silence figures agree: 26 blank lines (55 min 28 s) lie inside 215 empty slots (57 min 20 s).

**Other images** (01, 03, 04, 05, 06/12, 09, 11, 13, 14, 15, 17): **null**. I looked at each again for timing diagrams, floorplans, routing, skew and wavefronts. They are interface panels, a title card, book covers and game scenes; regular lines are railings, planks and roofs. I also tried an automatic test for axis-aligned edges. It scores the known chart (08) at .169 and the painted covers (04) at .171, so it cannot detect diagrams [J4]. This null therefore rests on inspection, and the three JPEGs were only viewed.

## 9. Reconciling the Round 1 reports

| Point | Resolution |
|---|---|
| "Order beats resources" (mine) | Needs B > 1 + b/a *and* overlapping same-direction transfers |
| "Conservation of stalls" (mine) | A count over the choice tree, not over a run |
| "The dial forgets how long each tile waited" (peer) | True of the dial; the lights keep it |
| Restoring the program name would resolve H (peer) | R/W direction alone is enough |
| 55 m 28 s against 3,440 s | Both right: blank lines against empty slots |
| Glyph for the newest flower (index 12) | There is a bud there but no glyph; the peer is right |
| Coupling at ≤ 32 s (mine), synchrony (peer) | Both real; neither identifies a pair |

## 10. Rules

1. **Compute B_c = 1 + write latency / read latency first.** Below it, buy buffers. Above it, change the order.
2. **Unroll to what the machine can overlap, no further:** U = P transfers per beat, or U = L at one issue per cycle. Beyond that, each tile waits B/P − 1 extra beats and speed is unchanged.
3. **With one read and one write channel, keep tiles in simple order with two buffers.** Batching all reads first is slower.
4. **If costs vary, split the read and write queues before adding a third buffer.** Under in-order issue the third buffer does nothing.
5. **Log direction with every transfer.** Counts per beat cannot reveal buffer residency; reads minus writes can.
6. **Lock only what must be locked.** Freezing critical edges turns slack into delay.
7. **Share a port p:q with the balanced word.** Use equal phases when the number of agents is known, bit-reversal when it is not, and an XOR fold for power-of-two strides.

## 11. Limits

- The model has unit or uniform latencies, no compute stage, no bandwidth sharing and no arbitration cost. No real hardware was timed.
- "EXACT" results hold for the ranges in the script.
- Register p-values use 400 shuffles and Round 1 had already explored that data.
- The brief lists PIL and matplotlib as available, but the shared environment has neither. I installed nothing; the script decodes PNG with zlib and numpy.
- All three modes (`-I -B`, `-I -O -B`, `-I -B -W error`) exit 0 with byte-identical stdout (`r4/`), empty stderr and no `assert` statements.

## Sources

1. [NVIDIA CUDA programming guide, Asynchronous Data Copies](https://docs.nvidia.com/cuda/cuda-programming-guide/04-special-topics/async-copies.html.md)
2. [Tabu search for the blocking flow shop](https://scitepress.org/Papers/2005/11609/pdf/index.html), for the blocking recurrence
3. [Hajek, Extremal Splittings of Point Processes](https://experts.illinois.edu/en/publications/extremal-splittings-of-point-processes/)
4. [Altman, Gaujal, Hordijk, Balanced Sequences and Optimal Routing](https://core.ac.uk/download/50488142.pdf)

I read these as search summaries, not in full; no proof here depends on them.
