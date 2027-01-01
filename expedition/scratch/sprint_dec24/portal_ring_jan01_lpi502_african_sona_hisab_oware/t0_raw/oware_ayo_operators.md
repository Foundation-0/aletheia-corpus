# Oware / Ayò sowing operators — phase-1 measurements

Script: `t0_raw/oware_sowing_lab.py`. Every integer identity below is an assertion in that script or a line of its stdout. Float ratios are float64 and are labeled as such.

## Sources actually used

- Romein & Bal, ICGA Journal note (2002) and IEEE Computer (2003), plus the parallel-retrograde slides. Awari, two rows of six, four seeds, sow counterclockwise, skip the emptied pit when more than 11 stones are sown, capture a backward run of 2 or 3 on the opponent's side, must leave a countermove when one exists. They determined scores for **889,063,398,406** positions. With perfect play the game is a draw.
- Broline & Loeb, *The combinatorics of Mancala-type games: Ayo, Tchoukaillon, and 1/π*, arXiv:math/9502225 (1995). Yoruba Ayò: a pit with at least \(2n\) stones on a \(2n\)-pit board is an **odu**, and an odu is skipped on each circuit. Capture is a backward run of 2 or 3. Tchoukaillon is the solitaire in which pit \(i\) may be harvested if and only if it holds exactly \(i\) stones, with no wrap.
- Yoshihara, Yura, Tokihiro, arXiv:nlin/0208042. Periodic box-ball evolution by layered non-crossing `10`-arcs. The layer sizes \((p_k)\) are conserved when the number of balls is strictly less than half the number of boxes.
- OEIS A002491, the first 18 terms, used only as a checksum.

Zaslavsky and Erickson are the ethnomathematical and sowing-game shelf the brief names. This file does not quote a page of either. No theorem is attributed to them from memory.

**Odu** is Broline–Loeb's word for the pit that triggers the skip. **Kroo** does not occur in Romein–Bal or in Broline–Loeb. It is not used as an operator below.

**Attested Ayò already skips on an odu.** The modulus is \(2n-1\) exactly when the chosen pit holds at least \(2n\) stones, and it is irrelevant when the pit holds fewer, because the sow never returns home. A sow that drops a seed back into the origin is a control map. It is not a second attested ruleset.

Small boards \(2\times 3\) and \(2\times 4\) are the same rules with \(n\in\{3,4\}\), including odu threshold \(2n\). They are mathematical restrictions, not separately attested games.

## 1. The sow

Board of \(N=2n\) pits. South owns \(0,\ldots,n-1\), North owns \(n,\ldots,2n-1\). Direction is \(+1 \bmod N\).

Lift \(s=s_i>0\) from pit \(i\), set that pit to 0, then drop one seed into each next pit.

- If \(s<N\), the origin is not reached. Skip and no-skip agree.
- If \(s\ge N\) and the odu rule is on, the origin is skipped on every pass. The other \(N-1\) pits are the only recipients: write \(s=q(N-1)+r\) with \(0\le r<N-1\). Each of those pits gains \(q\), and the first \(r\) pits after the origin gain one more. The origin stays 0.
- If \(s\ge N\) and the control (no skip) is on, the origin is a normal pit. Write \(s=qN+r\). Every pit gains \(q\), and the next \(r\) pits after the origin gain one more, the origin included in that arithmetic.

Checked: 12 seeds in pit 0 of an otherwise empty 12-pit board.

- Skip: `(0,2,1,1,1,1,1,1,1,1,1,1)`, last pit 1.
- No skip: `(1,1,1,1,1,1,1,1,1,1,1,1)`, last pit 0.

Capture, after the sow: if the last pit is an opposing pit and holds 2 or 3, take it and walk with step \(-1\) while the pit is still opposing and still holds 2 or 3. Own pits are never captured.

Abapa grand slam, as coded: if that capture would leave the opponent with zero seeds, the capture is cancelled and the sow stands. A move is legal only when the opponent still has a seed afterwards, whenever any such move exists. If every sow leaves the opponent empty, the position is terminal. That is Romein–Bal's countermove rule together with the forfeit used by the international Abapa reading. Broline–Loeb's prose ends the game and awards the remaining stones when no feeding move exists; the dynamical map records the same positions as terminals.

Hand check, \(n=6\). South pit 5 holds 2, North pits 6 and 7 hold 1. The sow makes both North pits hold 2 and finishes in pit 7, so both would be captured. The opponent would be empty, the capture is forfeited, and the board stays `(…, 0, 2, 2)` on those three pits. Adding 4 seeds in pit 8 makes the same chain a legal capture of 4, and pit 8 remains.

Among the compositions of 48 into 12 pits, inclusion-exclusion with each part at most 11 gives

\[
\#\{\text{odu-free}\} = 98{,}105{,}618{,}326, \qquad \#\{\text{some pit}\ge 12\} = 181{,}766{,}150{,}669.
\]

The odu-present fraction is \(0.649462\). At the real stone count the skip is the typical composition, not a corner case. The opening \(4^{12}\) is odu-free, so the two maps agree on the first ply of a standard game and diverge once a pit reaches 12.

On 2000 uniform compositions of 24 into 12 pits, 86 had an odu. Sowing the heaviest pit, skip and no-skip disagreed on all 86.

## 2. Non-abelian sow, abelian sandpile, periodic box-ball

### Sow does not commute, and sometimes does

Capture-free `Sow_i` then `Sow_j` reads the post-`Sow_i` count. On the six-pit board `(1,1,0,0,0,0)`:

- pit 0 then pit 1 yields `(0,0,1,1,0,0)`
- pit 1 then pit 0 yields `(0,1,1,0,0,0)`

Monte Carlo, both pits nonempty in the original board, seed 502:

| board | stones | pairs | commuting | rate |
| --- | ---: | ---: | ---: | ---: |
| 6 pits | 8 | 398 | 70 | 0.1759 |
| 8 pits | 10 | 399 | 140 | 0.3509 |
| 12 pits | 24 | 400 | 194 | 0.4850 |

A fresh sample of the same sizes had zero pairs in which the second sow was illegal. Commutation happens when the two supports do not interfere. The rate rises with the number of pits because random live pits are farther apart. One explicit failure on 12 pits: board `(0,4,3,2,0,2,0,0,1,1,11,0)`, pits 2 then 3 versus 3 then 2, results `(0,4,0,0,2,4,1,0,1,1,11,0)` and `(0,4,0,1,2,4,0,0,1,1,11,0)`.

### Chip-firing on \(C_{12}\) is abelian, and the critical group has order 12

The cycle \(C_N\) has Laplacian cofactor \(\tau(C_N)=N\). The reduced Laplacian, sink at vertex \(N-1\), is the \((N-1)\times(N-1)\) tridiagonal with 2 on the diagonal and \(-1\) on the off-diagonals. Exact fraction Gaussian elimination:

\[
\det L'(C_3)=3,\ \det L'(C_4)=4,\ \det L'(C_6)=6,\ \det L'(C_{12})=12.
\]

Dhar burning on the 11 non-sink vertices of \(C_{12}\), chips restricted to the stable alphabet \(\{0,1\}\), finds **12** recurrent configurations. So

\[
|\mathrm{Sand}(C_{12})| = \tau(C_{12}) = \det L'(C_{12}) = 12.
\]

Firing rule used for the abelian test: a non-sink vertex with at least 2 chips fires, loses 2, and sends one chip to each graph neighbor. A chip sent to the sink leaves the system. This is the sink realization of the reduced Laplacian. (The sink-free cycle does not stabilize once the total exceeds \(N\), because every firing preserves the total and a stable configuration holds at most one chip per vertex.)

On 200 random chip vectors in \(\{0,\ldots,6\}^{11}\), forward vertex order and reverse vertex order produced the same stable configuration and the same odometer, 200 times out of 200.

The same cofactor on grid graphs, which is the operator a sona medial / spanning-tree count uses:

| graph | \(\tau=\det L'\) |
| --- | ---: |
| \(2\times 2\) grid | 4 |
| \(2\times 3\) grid | 15 |
| \(2\times 4\) grid | 56 |
| \(2\times 6\) grid | 780 |
| \(3\times 3\) grid | 192 |
| \(3\times 4\) grid | 2415 |

The integer 12 is \(\tau\) of the 12-pit ring. It is not \(\tau\) of these grids. The shared object is Kirchhoff's theorem. A numeric collision with a lusona requires a lusona whose graph has exactly 12 spanning trees.

### Periodic box-ball keeps its soliton content; the greedy mancala carrier does not

Periodic box-ball, \(M<N/2\): repeatedly pair adjacent `10` junctions on the circle (wrapping, and treating already paired cells as deleted), record the number of pairs per layer, then swap every paired `1` with its `0`. The layer-size vector \((p_k)\) is the Yoshihara–Yura–Tokihiro invariant.

On 100 random states of length 12 with 1 to 5 balls, the \(p\)-vector was unchanged along the orbit in all 100 trials, and every orbit closed inside 80 steps. Mean observed period 16.98.

Linear Takahashi–Satsuma carrier, left to right, empty carrier at the left edge, on `(1,1,1,0,1,0,0,0)`:

- step 0 runs `(3,1)`
- step 1 runs `(1,3)` — the blocks have passed through each other
- step 2 runs `(1,3)`, now separated by a longer gap

Raw run lengths are not constant during the overlap. The sorted soliton content is.

Capture-free circular mancala carrier: sow the lowest-index nonempty pit, no capture. Total mass is conserved by construction. On 80 random orbits of length 24:

| slice | mass breaks | other candidates (parity, gcd, center mod \(N\), sorted tuple, quadratic moment) |
| --- | ---: | --- |
| 6 pits, 8 stones | 0 | 80/80 each |
| 8 pits, 8 stones | 0 | 80/80 each |
| 12 pits, 6 stones | 0 | parity, center, sorted tuple, quadratic 80/80; gcd 76/80 |

Full enumeration of the functional graph, no-skip (and therefore also skip, because every part is \(<N\)):

| pits | stones | states | attractors | attractor length |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 3 | 10 | 1 | 5 |
| 3 | 4 | 15 | 1 | 5 |
| 4 | 4 | 35 | 1 | 7 |
| 5 | 4 | 70 | 1 | 13 |
| 6 | 4 | 126 | 1 | 15 |
| 6 | 5 | 252 | 1 | 20 |
| 6 | 8 | 1287 | 1 | 24 |
| 7 | 4 | 210 | 1 | 13 |
| 8 | 4 | 330 | 1 | 15 |
| 8 | 8 | 6435 | 1 | 28 |
| 12 | 4 | 1365 | 1 | 33 |
| 12 | 6 | 12376 | 1 | 44 |

On every slice that was fully enumerated, the greedy circular carrier has a single attractor. Asymptotically the configuration forgets everything except the stone total. Modular wrap plus "always the lowest index" does not preserve a soliton vector. The periodic box-ball system on the same circle does. Integrability here is a property of the arc rule, not of circular sowing in general.

Tchoukaillon, which forbids wrap and harvests pit \(i\) only at height exactly \(i\), is integrable in a stronger sense: there is exactly one winning position per stone total, the winning move is the smallest harvestable pit, and the reverse step is a bijection on those positions (Broline–Loeb, Theorem 5). The circular carrier above has no such unique normal form inside a mass slice; it has one attractor and a large transient tree.

### Cycles of the two-player policy

Deterministic policy: the player to move sows the lowest-index legal pit. Fixed points of this map are terminals (no legal feed). Longer cycles are repeated positions. Romein–Bal score a repeated position by splitting the remaining stones. The cycle lengths below are those repetition loops, measured, not solved game values.

| board | max stones | rule | states | terminal cycles | nontrivial cycles | max length | states whose attractor has length \(\ge 2\) | basin entropy (bits) | length entropy (bits) | mean \(\log_2(\#\text{legal})\) |
| --- | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| \(2\times 3\) | 12 | odu skip | 37128 | 920 | 5 | 14 | 18516 | 3.542 | 1.675 | 0.927 |
| \(2\times 3\) | 12 | no-skip control | 37128 | 920 | 5 | 14 | 20022 | 3.056 | 1.615 | 0.927 |
| \(2\times 4\) | 8 | odu skip | 25740 | 1036 | 7 | 18 | 14768 | 4.211 | 1.699 | 0.903 |
| \(2\times 4\) | 8 | no-skip control | 25740 | 1036 | 7 | 18 | 14770 | 4.211 | 1.699 | 0.903 |
| \(2\times 6\) | 6 | either | 37128 | 2364 | 7 | 26 | 13094 | 6.221 | 1.428 | 0.879 |

Nontrivial lengths, odu-skip, as `(length, number of cycles, basin)`:

- \(2\times 3\): `(14,1,1934)`, `(12,2,6686)`, `(6,2,9896)`
- \(2\times 4\): `(18,1,844)`, `(16,2,5984)`, `(8,4,7940)`
- \(2\times 6\): `(26,1,1660)`, `(24,2,6900)`, `(12,4,4534)`

On \(2\times 6\) with at most 6 stones the odu threshold is 12, so skip and no-skip are the same map. The spectra match exactly. On \(2\times 3\) the threshold is 6 and the sum goes to 12, and the basins move: the length-14 basin is 1934 under the odu rule and 534 under the control. No nontrivial cycle in the \(2\times 3\), sum \(\le 12\), odu-skip graph contains a pit with 6 or more seeds. The measured loops are feeding cycles, not odu circuits.

One length-6 cycle, hand-checked, two stones, no capture. Rows are `(player, board)` with South = player 0 and pits `(s0,s1,s2,n0,n1,n2)`:

```
(0, (1,0,0, 0,1,0))
(1, (0,1,0, 0,1,0))
(0, (0,1,0, 0,0,1))
(1, (0,0,1, 0,0,1))
(0, (1,0,1, 0,0,0))
(1, (1,0,0, 1,0,0))
```

At the fifth state South's lowest nonempty pit would leave North empty, so it is illegal; the legal sow is pit 2, which feeds North. The countermove constraint is what closes the loop.

Legal-move histogram on \(2\times 6\), sums \(\le 6\), both sides to move (37128 states): 2364 with 0 moves, 10510 with 1, 14650 with 2, 8002 with 3, 1530 with 4, 72 with 5. The large mass of exactly one legal move is the "determined" endgame Broline–Loeb reduce to Tchoukaillon. Mean choice entropy is under 1 bit.

Finite-horizon separation, 200 pairs, one seed moved to a neighboring pit, same policy, odu-skip. Mean L1 (board L1 plus 1 if the side-to-move differs):

| board | t=1 | t=2 | t=4 | t=8 | fraction with L1 increased at t=1 |
| --- | ---: | ---: | ---: | ---: | ---: |
| \(2\times 3\) | 2.59 | 3.61 | 4.125 | 4.905 | 0.975 |
| \(2\times 4\) | 2.55 | 3.07 | 3.67 | 4.45 | 0.970 |
| \(2\times 6\) | 2.38 | 2.625 | 2.72 | 3.365 | 0.980 |

A classical Lyapunov exponent on a finite set is 0, because distances are bounded and every orbit is eventually periodic. The table is a short-horizon separation rate. It says a one-seed perturbation usually grows for a few plies. It does not say the map is chaotic.

## 3. Tchoukaillon \(b(n)\) and the sieve

Pit \(i\) (the \(i\)-th pit after the store) is harvestable exactly when it holds \(i\) stones. The harvest sets it to 0 and adds one stone to each earlier pit; the last stone falls in the store. The reverse step, which is Broline–Loeb's `ayo` with initial carry 1: walk from pit 1, decrementing every positive pit and carrying \(+1\), and drop the carry on the first empty pit (or in a new pit past the end). There is exactly one winning position with \(s\) stones.

\(b(n)\) is the least \(s\) whose winning position uses pit \(n\). Three constructions agree for every \(n\le 200\):

1. The reverse-step positions, recording the first \(s\) whose length is \(n\).
2. The round-up: start at \(n\), replace \(x\) by the least multiple of \(m\) that is \(\ge x\), for \(m=n-1,n-2,\ldots,1\). This is the OEIS A002491 construction. The last nontrivial step rounds to a multiple of 2, so \(b(n)\) is even for every \(n>1\), and \(b(1)=1\).
3. Broline–Loeb's sieve (their Figure 8): the successive first surviving integers, where stage \(n\) strikes the 1st and every \((n+1)\)-st survivor. The output of the sieve is \(b(n)\) itself, not the pit-index sequence \(h_s\).

Prefix: `1,2,4,6,10,12,18,22,30,34,42,48,58,60,78,82,102,108,118,132,150,154,174,192,210,214,240,258,274,282` for \(n=1,\ldots,30\).

\(b(200)=12732\).

Positions checked against Broline–Loeb's table: \(s=1,2,3,4,5,6,10,12\). OEIS checksum: the first 18 terms.

### Where \(\pi\) enters, and where it does not

The recurrence and the sieve are integer. They contain no \(\pi\). Broline–Loeb, Theorem 9, prove

\[
b(n)=\frac{n^2}{\pi}+O(n).
\]

The constant is produced in the proof by the Wallis ratio

\[
\frac{1\cdot 3\cdot 5\cdots(2M-1)}{2\cdot 4\cdot 6\cdots 2M}=\frac{\Gamma(M+\tfrac12)}{M!\,\sqrt{\pi}},
\]

summed as a hypergeometric \({}_2F_1(\tfrac12,\tfrac12;2;1)\) which Gauss's theorem evaluates to 4. So \(\pi\) arrives as \(\Gamma(1/2)=\sqrt{\pi}\). That is the circle constant, reached through analysis of an integer recurrence. It is not a circle drawn on the board, and it is not an identity that avoids analysis. Calling it "\(\pi\) from sowing with zero trigonometry" overstates the proof.

Float64 check, not a proof: \(b(200)/(200^2/\pi)=0.999969\), so \(200^2/b(200)=3.14169086\), about \(9.8\times 10^{-5}\) above \(\pi\). Over \(1\le n\le 200\) the ratio \(b(n)\pi/n^2\) ranges from \(0.9617\) to \(\pi\), and the upper end is \(n=1\) because \(b(1)=1\). The normalized error satisfies \(|b(n)-n^2/\pi|/n\le 0.976\) on this range, which is consistent with the \(O(n)\) theorem and does not improve it.

### Period of pit prefixes

Broline–Loeb, Proposition 6: the \(i\)-tuple of the first \(i\) pits, as a function of the stone total \(s\), is periodic of period \(\mathrm{lcm}(1,2,\ldots,i+1)\).

\[
\begin{align*}
i=1&\colon 2, & i=2&\colon 6, & i=3&\colon 12, & i=4&\colon 60, & i=5&\colon 60,\\
i=6&\colon 420, & i=7&\colon 840, & i=8&\colon 2520, & i=9&\colon 2520, & i=10&\colon 27720.
\end{align*}
\]

For \(i=6\), period 420, the 6-tuples at \(s\) and \(s+420\) were compared for every \(s\) where both positions already have six pits (408 pairs). Zero mismatches.

These moduli are \(\mathrm{lcm}(1..k)\), which 30 divides only from \(k\ge 5\) (period 60 and above). They are not the Ethiopian computus modulus 30, and they are not a primorial wheel.

### Wheel, Lucas SNF, domain-wall polynomial

Wheel residues mod 30, the units: \(\{1,7,11,13,17,19,23,29\}\). Among \(b(1),\ldots,b(200)\), one value lands on that set: \(b(1)=1\). The other 199 are even, so each shares a factor 2 with 30. Residue histogram mod 30: `{0:43, 1:1, 2:1, 4:31, 6:1, 10:1, 12:46, 18:29, 22:25, 24:8, 28:14}`. The Tchoukaillon sieve and a mod-30 wheel sieve output disjoint integers for every \(n>1\).

Lucas \(L_0=2,L_1=1,L_n=L_{n-1}+L_{n-2}\). The values \(b(n)\) for \(n\le 40\) that happen to be Lucas numbers are \(n\in\{1,2,3,7,31\}\) giving \(1,2,4,18,322\). Five hits, no identity.

The \(6\times 6\) Hankel matrix \(A_{ij}=L_{i+j+1}\) has Smith form \((1,5,0,0,0,0)\): entry gcd 1, gcd of the \(2\times 2\) minors 5, rank 2 because of the Lucas recurrence. The window \(b(1),\ldots,b(6)=(1,2,4,6,10,12)\) is not that invariant-factor list.

The \(h=0\) domain-wall polynomial of the 12-cycle, \(c_{2j}=2\binom{12}{2j}\), is

\[
(2,0,132,0,990,0,1848,0,990,0,132,0,2).
\]

It is reciprocal on the even powers. It is the Ising generating function of the same graph whose sandpile group has order 12. Its coefficients are not \(b(n)\). A Lee–Yang quotient \(\mathrm{Pal}_n^G(x)\) is a polynomial attached to a weighted ferromagnetic graph. Nothing measured here identifies its coefficients with \(b(n)\).

## 4. Combinadic ranking, the 889,063,398,406, and the two compressions it is not

The number of nonnegative solutions of \(s_0+\cdots+s_{11}=S\) is \(\binom{S+11}{11}\). Lex rank with \(s_0\) most significant, \((0,\ldots,0,S)\) at rank 0:

\[
\mathrm{rank}(s)=\sum_{i=0}^{10}\sum_{v=0}^{s_i-1}\binom{(S_i-v)+(11-i)-1}{(11-i)-1},
\]

where \(S_i=s_i+\cdots+s_{11}\). This is a bijection onto \(\{0,1,\ldots,\binom{S+11}{11}-1\}\).

Checked: every composition of 6 into 6 pits round-trips; 200 random compositions with \(S\le 48\) into 12 pits round-trip; the rank of \((0^{11},48)\) is 0 and the rank of the last word in lex order is \(\binom{59}{11}-1\).

Hockey-stick:

\[
\sum_{S=0}^{48}\binom{S+11}{11}=\binom{60}{12}=1{,}399{,}358{,}844{,}975.
\]

That is the number of 12-pit boards with at most 48 stones, ignoring side to move. \(\binom{59}{11}=279{,}871{,}768{,}995\) is the number of boards with exactly 48 stones. The index width of one such board is \(\log_2\binom{59}{11}=38.026\) bits.

Romein–Bal's \(889{,}063{,}398{,}406\) is the number of positions whose scores they determined, the positions that can occur. The ratio to \(\binom{60}{12}\) is \(0.635336\). The combinadic injects occurring boards into the composition simplex. It does not, by itself, equal the reachable count. This lab did not re-enumerate reachability; 889,063,398,406 is their published cardinality.

Their large-database pass stores **2 bits per entry in RAM** (win / draw / loss / unknown) inside a widening window. A separate description of the algorithm uses 10 bits (7 for the numeric score in \([-S,S]\), 3 for the number of unknown children). The 2-bit figure is the value width of the windowed pass. It is not the address width.

Packed 2-bit payload of exactly 889,063,398,406 entries:

\[
889{,}063{,}398{,}406\times 2 = 1{,}778{,}126{,}796{,}812 \text{ bits} = 222{,}265{,}849{,}601.5 \text{ bytes}.
\]

The half byte is real: the count is \(2\bmod 4\). A packed table needs per-slice padding. This is not a claim about their file size. Their score database, as released, is described as several times larger than the 2-bit RAM image.

### Buckmaster `SignedTree` (LPI-492 U-1)

Alpöge–Buckmaster's multifrontal `Certificate.SignedTree` is a DAG of rational Schur-complement coercivity witnesses for a PDE inequality. Compression is sharing of subderivations. There is no map from a weak composition to an address, no 2-bit game value, and no modulus in common with \(\binom{S+11}{11}\). The two schemes both avoid storing a redundant intermediate, and the similarity stops there.

### Vũ Hữu *Lập Thành* LUT (LPI-499)

Uniform table for \(1/x\) on \([1,2)\), linear interpolation, \(k\)-bit address, error scale \(2^{-(2k+2)}\), as recorded in the LPI-499 Pareto:

| \(k\) | bytes | correct bits | error scale |
| ---: | ---: | ---: | --- |
| 4 | 32 | 10 | \(2^{-10}\) |
| 8 | 512 | 18 | \(2^{-18}\) |
| 12 | 8192 | 26 | \(2^{-26}\) |

The combinadic address of a 48-stone board is exact (error 0) and about 38 bits wide; the stored game code in the 2-bit pass is 2 bits. The LUT spends address bits to approximate a smooth real function. The ranking spends address bits to name an integer composition exactly. Neither table is a substitute for the other.

## 5. What the measurements refuse

- Kroo is not an attested operator in the two rule sources used here.
- Ayò is not a no-skip mod-12 sow. The no-skip map is a control. It differs from the odu rule on every odu sow that was tried, and most 48-stone compositions contain an odu.
- \(889{,}063{,}398{,}406\) is not \(\binom{60}{12}\), and 2 bits is not the index width.
- \(\det L'(C_{12})=12\) is not a grid-sona tree count for the grids computed above.
- The greedy circular carrier is not a box-ball system. One keeps only the mass, on the slices tested. The other keeps the full \(p\)-vector.
- \(b(n)\) does not land on the mod-30 wheel, does not match the Lucas Hankel invariant factors, and does not match the domain-wall coefficients of \(C_{12}\).
- The short-horizon L1 growth is not a Lyapunov exponent.
- \(\pi\) in \(b(n)\sim n^2/\pi\) is Broline–Loeb's asymptotic constant, via \(\Gamma(1/2)\). The recurrence itself is an integer sieve.
