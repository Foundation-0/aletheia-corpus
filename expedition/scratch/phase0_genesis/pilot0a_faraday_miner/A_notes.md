# Territory A · A one-site defect and one exceptionally slow initial word

## Reproduce

```sh
gcc -std=c11 -O3 -Wall -Wextra faraday_dynamics.c -o faraday_dynamics
./faraday_dynamics > A_scan.log
gcc -O3 A_audit.c -o A_audit
./A_audit < A_scan.log > A_audit.log
gcc -O3 A_repro.c -o A_repro
./A_repro > A_repro.log
```

Each digit word specifies the nine entries of the ternary operation f in row-major order, starting with f(0,0). Site i outputs f(x_i,x_{i+1}) synchronously, with indices modulo L. At site 0 only, apply p to that output. The three digits of p give p(0), p(1), p(2). The base sweep enumerates all 19,683 tables per twist, retaining minimal base-three codes up to simultaneous color relabeling commuting with p and also reflection in the homogeneous case. This gives 1,734 homogeneous tables at L=4..12, 9,882 with p=021 and 6,579 with p=120 at L=4..8. All initial words are examined.

The measured production run used 11.984511 CPU seconds. There were 97,911 base graphs and 1,543,542,075 vertices. Six selected rules were evaluated again at L=4..15. For each, all 18 one-entry changes and five other permutations were examined at L=4..12. The total was 99,225 graph evaluations with 1,782,684,693 vertices, including repeated checks. A separate exact integer audit using direct digit evaluation and indegree peeling verified every metric on the 144 CHECK and NEIGHBOR rows, 1,314 graphs and 239,142,618 vertices in 10.718702 CPU seconds. The 53-line standalone check took 1.128767 CPU seconds to verify 21,523,320 vertices and exited 0. These are exact counts over the integers, a subring of the rationals. No modular hashes or floating point comparisons were used. Budgets refer to the reproducible production runs, excluding exploratory versions and compiler time.

SCAN and NEIGHBOR log cells list maximum period, LCM of all periods, recurrent words, cycles, and maximum time to reach a cycle. A zero in the LCM column means above 10^9 and never qualifies. CHECK adds the count reaching fixed points, number of maximizers, and one maximizing word. The detector requires the LCM to equal the maximum period and grow linearly with positive slope, a constant positive second difference in the longest transient, and more than 200 recurrent states at L=8. This exploratory filter was chosen after viewing trial sweeps. The exact count, unique maximizing seed and numerical formulas were not input to this filter.

A descriptive secondary screen tests 728 edge densities w per map. The conserved quantity is the sum of w(x_i,x_{i+1}) around the ring. This includes weighted symbol counts and any ternary lookup can be interpolated by a rational polynomial. Fix w(0,y)=0 to remove constants and telescoping differences. The remaining six entries are the six least-significant-first base-three digits of each logged rho index minus one. This is a restricted family of integer densities. Among 13,245,960 map-density pairs, 2,534 survived exhaustive tests at L=4..8, comprising 1,670 on 218 homogeneous maps and 864 on 216 maps with p=021. None survived with p=120. The density list is diagnostic and does not trigger an anomaly flag independently.

## Six flags

Five KILLED_TRIVIAL rows have p=021 and f in 010012012, 011112012, 021112012, 012112012, 022112012. On symbols 1,2 each is exactly the right-neighbor shift with one binary flip at the seam. All 2^L binary words plus the all-zero fixed point exhaust the recurrent count at every tested size. Their period law 2L follows directly. This kills the period anomaly even if the transient itself deserves study.

The remaining case has p=120 and f=221110110, equivalently

```
f(x,y) = 1 + [x=0] - [y=2]
T_i = (f(x_i,x_(i+1)) + [i=0]) mod 3.
```

This is noncommutative since f(0,1)=2 and f(1,0)=1. It is nonassociative since (0*0)*2=0 and 0*(0*2)=2. Interior 02 merges with 11 when embedded in a word of ones. The map is many-to-one and cannot be a permutation or a nondegenerate distance-preserving map. Its row dependence has repeated values and then changes, excluding an affine operation over the three-element field. The twist breaks translation symmetry. A binary subalphabet cannot be stable under the three-cycle twist and also realize a direct shift. There is nevertheless a simple pulse description of the recurrent dynamics below.

| L | Recurrent | Maximum = LCM | Cycles | Longest transient | Unique maximizer | Fixed basin |
|---:|---:|---:|---:|---:|:---|---:|
| 4 | 17 | 6 | 5 | 10 | 1220 | 3 |
| 5 | 33 | 8 | 7 | 17 | 12200 | 5 |
| 6 | 65 | 10 | 9 | 26 | 122200 | 8 |
| 7 | 129 | 12 | 15 | 37 | 1222000 | 13 |
| 8 | 257 | 14 | 21 | 50 | 12222000 | 21 |
| 9 | 513 | 16 | 37 | 65 | 122220000 | 34 |
| 10 | 1025 | 18 | 61 | 82 | 1222220000 | 55 |
| 11 | 2049 | 20 | 109 | 101 | 12222200000 | 89 |
| 12 | 4097 | 22 | 189 | 122 | 122222200000 | 144 |
| 13 | 8193 | 24 | 353 | 145 | 1222222000000 | 233 |
| 14 | 16385 | 26 | 633 | 170 | 12222222000000 | 377 |
| 15 | 32769 | 28 | 1183 | 197 | 122222220000000 | 610 |

The complete four-metric signature changed for 23 out of 23 neighbors over L=4..12, meaning at least one metric differed at some size. At L=12, changing only f(1,0) from 1 to 2 gives maximum 94, LCM 44,650, 162 recurrent states, and transient 68. Taking the seam permutation to be the identity gives 24, 24, 103682, 1. Changing only f(0,2) from 1 to 0 keeps the period metrics 22 and 22 but gives 39604 recurrent states and transient 24.

## What remains unexplained

A partial reduction is important. Write A_i=[x_i=0], B_i=[x_i=2]. Outside the seam, an A becomes B at its own site and a B becomes A one site to the left unless an adjacent A,B pair annihilates. A_0 can only decrease. To reach the fixed point 01...1 one needs A_0 initially and only disjoint 02 pairs and single 1s in the interior, giving the simple tiling count 3,5,8,... . Otherwise an unmatched pulse eventually reaches site 0.

With A_0=0, let b_t=B_0(t), d_t=B_1(t), e_t=A_(L−1)(t+1). After the first step no interior A_i,B_(i+1) can collide because that would require both symbols at the same previous site. The seam is exceptional. Hence b_(t+1)=1−d_t, e_t=b_t(1−e_(t−1)), and d_(t+2L−2)=e_t d_t after initialization. Thus each lap can only delete pulses. In a recurrent nonempty train every surviving pulse resets e to 1 and the next pulse must be an even distance away. This suggests the recurrent counts via two parity classes of nonempty subsets of L−1 slots, two empty-train phases, and one fixed point. The simple pulse picture makes the observed period and count substantially less mysterious.

**Phase-0 question.** Is the exact maximum entry time into the recurrent set always (L−1)^2+1 for L≥4, uniquely attained at the word 1 followed by floor(L/2) twos and then zeros? Which initial pulse arrangements saturate a sharp bound on successive deletions, including the delay before A_0 dies? The lap monotonicity alone gives no such sharp bound or uniqueness result. The honest verdict is PROMISING_SIGNAL. The recurrent period on its own is too close to a shift to call a miracle.

## Holdout of larger rings

```sh
gcc -O3 A_holdout.c -o A_holdout
./A_holdout > A_holdout.log
```

An independent representation stores zeros and twos as two 64-bit masks. For each L=16..64 it checks the designated slow word and all 2L Hamming-distance-one neighbors. For each word x it compares the trajectory with a copy advanced by 2(L−1) steps, recording their first equality. Finding equality certifies a cycle whose period divides this lag, and its first occurrence gives the exact transient. All 49 slow words reached M=(L−1)^2+1. The maximum neighbor transient was M−(L−1) on even sizes and M−L on odd sizes. At L=64 the times were 3970 and 3907. These are lower bounds on global maxima beyond L=15. The measured cost was 0.025450 CPU seconds for 3,969 words and 16,220,992 updates.
