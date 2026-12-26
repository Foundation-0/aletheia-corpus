# Bronze Dial v2: copy-queue law, bank theorem and branchless schedule synthesizer (sm_86)

2026-12-26. CPU only. No GPU run, no `lake build`, no push. All timings are the recorded Step-0 and Step-0B samples from one RTX 3080 Laptop GPU.

## Result

| Preregistered gate (primary: Law S, fitted on the original 36 rows) | Result | Verdict |
|---|---|---|
| G1. Static holdout H, median error < 2 % (186 probes, unseen N) | **0.938 %** (Step-0B planner: 6.896 %) | **PASS** |
| G2. H, zero reversals | **2 / 404** (Step-0B planner: 1 / 404) | **FAIL** |
| G3. Sweep W, median < 2 % and zero reversals (843 kernels, N != 64) | 2.354 %, 0 / 829 | **FAIL** (median) |

The error target is met and the zero-reversal target is not. Primary worst case on H: 6.394 % at N=120, B=6, lag 6.

| Predictor | H static: median / p90 / max | H reversals | F fence holdout: median, rev. | W sweep: median, rev. | I isolation: median, rev. |
|---|---|---|---|---|---|
| Law S, primary (36 rows) | 0.938 / 3.729 / 6.394 | 2/404 | 1.542, 2/408 | 2.354, 0/829 | 2.402, 0/91 |
| Law S, secondary (36 rows + N=64 depth runs) | 0.964 / 3.240 / 6.407 | 1/404 | 0.903, 0/409 | 1.098, 0/829 | 0.485, 6/91 |
| Law T, closed form, three constants | 0.706 / 4.903 / 6.690 | 0/384 | 2.058, 20/346 | 2.900, 0/785 | not applied |

- **Law T's 0/384 needs a caveat.** It ties lag 5 with lag 6 at B=6 for all six holdout sizes, where lag 6 is really 3 to 7 % faster. A tie is not counted as a reversal.
- **Permutation nulls** for the primary on H: best of 2,000 is 33.7 % within equal N and 24.1 % within equal (N,B). p = 0.0005 for both, the smallest value 2,000 draws allow.
- **Leave one N out** over all 222 static probes: Law S median 0.954 %, max 6.300 %. Law T 1.169 %, max 16.234 % (N=1, where nothing else fixes its offset).

**What "held out" means here.** H was never used in a fit. It was not blind: its raw medians had been printed on screen, and Step 0B's analysis of it had been read, before the law was designed. W is the confirmatory set. Only its N=64 rows (scored separately) and four N=16 rows had been seen. `PREREGISTRATION.md` was written, with the hash of the frozen fit, before any H, F, W or I residual was computed. Nothing was refitted afterwards. The secondary fit and Law T were named in advance, but calling either one the winner now would be selection after the fact.

## Theorem 1: the saturated copy queue

Let f_i be the finish time of copy i after copy 0, g the drain interval per tile, L the time a slot is held (issue, copy, sink), b the slots.

> f_(i+1) >= f_i + g and f_(i+b) >= f_i + L.

1. **Exact optimum.** The least solution, for every i at once, is F_b(i) = L floor(i/b) + g (i mod b) if b g <= L, and F_b(i) = g i otherwise.
   *Lower bound:* chain floor(i/b) hold steps and i mod b drain steps, or i drain steps. *Attained:* F_b satisfies both constraints.
2. **Little's law and the drain floor.** F_b(b j) >= L j and F_b(i) >= g i. The rate is at most min(b/L, 1/g).
3. **Monotone.** b <= b' gives F_b'(i) <= F_b(i), because a timeline feasible for b is feasible for b'.
4. **Exact knee.** F_b(i) = g i for all i **iff** b >= B_sat = ceil(L/g). Below it copy b itself is late, since F_b(b) = L > g b.

Then T(N,b) = c0 + F_b(N-1) for the depth-b interleave. For any other FIFO order, Law T runs f_i = max(f_(i-1) + g, f_dep(i) + L), where dep(i) is the last tile that a wait before read i forces to finish.

**Constants read off training rows.** Round trip 322.69 cycles, drain 64.15 cycles per 2 KiB tile (**31.93 bytes per cycle**), ratio 5.03, so **B_sat = 6**. With these and the 386-cycle one-tile time, and no optimizer at all, Law T scores 1.536 % median on H with 1/390 reversals (post hoc).

**B_sat is a bandwidth-delay product, not evidence of a six-entry queue.** With 512-byte tiles the same sweep keeps improving to depth 8 (2,980 / 2,631 / 2,315 cycles at depth 6 / 7 / 8). A cap of six groups would have stopped it at 6. A cap of about 20 or more 512-byte requests would look the same as a bandwidth limit here. No hardware counters were recorded, so this data cannot name an MSHR limit. The ratio sits just above 5, so the integer is sensitive: Law T's fitted ratio is 4.72 and puts the knee at 5.

**Law S** replaces the fitted issue cost by the machine code. `extract_tapes.py` reads each instruction's stall count, scoreboard barriers and `DEPBAR` depth from the sm_86 binary. Four constants remain:

| Constant | Primary fit | Independent reference |
|---|---|---|
| LDGSTS.128 drain interval | 16.500 cycles | 16 = 512 B at 32 B/cycle |
| LDS result latency | 23.625 | 23.096, Step-0 dependent load |
| LDS.128 pipe occupancy | 10.500 | none |
| LDGSTS.128 unloaded latency | 229.875 | none |

### Where it fails
- **Both G2 reversals are near ties at the knee.** N=96 and N=120, B=6: Law S puts lag 5 ahead of lag 6 by 0.02 % and 0.14 %. Silicon puts lag 6 ahead by 3.09 % and 3.23 %. The smallest failing case is N=96.
- **G3 fails on full-drain batches.** Primary medians on the 294-cell sweep: naive 0.72 %, linear 2.19 %, batched 5.83 %. The 36 fit rows contain no full-drain batch larger than one tile. Adding the N=64 depth runs brings batched to 1.34 %.
- **Static batches run slower than predicted**, by 5.7 % at batch 8. The cause was not isolated. An SRAM port-contention term was tried on training data and dropped because it did not help.
- **Law T has no sink cost**, so it breaks on full-drain batches (up to 20.4 %) and does not apply to other tile sizes.

## Theorem 2: conflict-free banks

A layout sends row m, lane w to bank f(m,w) mod 2^k. Its conflict degree is the largest number of lanes on one bank.

1. **Characterization.** f is conflict-free iff every row map is injective, so W <= 2^k. There are ((2^k)!/(2^k-W)!)^M such maps.
2. **Affine case.** The degree of w -> s w + c is ceil(W gcd(s,2^k) / 2^k). A full warp is conflict-free **iff s is odd**, and then every bank is hit exactly once.
   *Proof:* s w = s w' mod 2^k iff 2^k/gcd(s,2^k) divides w - w'.
3. **Zero-ALU maps.** An access `[register + immediate]` adds a lane-independent constant, so it reaches exactly the maps u(w) + v(m) mod 2^k. For XOR swizzles, bank(w xor h) has this form iff h is 0 or 2^(k-1), because (w xor h) - w = h - 2(w and h). Any other mask costs an ALU instruction or another address register.
4. **Compact storage needs an ALU instruction** when each lane keeps one address register. Let the pitch P be even, with no padding, so address = w P + pi_w(j) with each pi_w a permutation of the row. Zero ALU makes pi_w(j) - pi_0(j) independent of j. It sums to zero over j, so pi_w = pi_0, and column j has stride P with degree gcd(P,2^k) > 1.
5. **Exact frontier**, even P, full warp, one address register per lane. All three points are attained:

| Padding per row | Extra ALU per access | Conflict degree |
|---|---|---|
| 0 | 0 | gcd(P, 2^k) |
| **1 word** (P+1 is odd) | **0** | **1** |
| 0 | 1 (`(wP \| w) xor j`, for P = 2^m >= 2^k) | 1 |

An odd pitch therefore strictly beats XOR in issue slots, at a cost of one word per row (a fraction 1/P). The one-XOR point has not been timed.

**Correction: 23.096 against 85.201 is not an issue-slot measurement.** In `bank_walk` the XOR is computed *before* the clock starts, and the timed loop is 1,024 `ld.shared` instructions in both modes. The 3.689x is 32-way bank serialization, because that particular fold sends every lane to one bank at strides 31 and 33. At stride 32 the order flips: XOR takes 23.096 and native takes 85.201. All 18 recorded cells follow 23.096 + 2 (degree - 1) cycles to within 0.124 %. The issue-slot advantage is real, but it rests on items 3 to 5 and not on this ratio.

## Deliverable 3: `branchless_ptx_synth.hpp`

- `Lag<N,B,TileBytes,BSat>` emits the depth-min(B, B_sat, 8) interleave. `Lowered<"RRWW...",B>` lowers any FIFO order with the loosest sufficient waits. Every K is a template argument. `static_assert` checks liveness, slot reuse, immediates and live slots <= min(B, B_sat) with a separately written verifier.
- **Host suite** (`g++ -std=c++20 -O2 -Wall -Wextra -Werror`): **1,518 / 1,518** recorded programs reproduced exactly, orders and wait literals. 576 / 576 mutants rejected, 448 template schedules replayed on an adversarial ring.
- **sm_86 compile check** (nvcc, not executed): N=64 at depths 6 and 8 gives 64 commits, 64 literal `DEPBAR.LE`, and no branch except the existing trap guard of `warp.cuh`.
- **"Optimal" means optimal under Theorem 1**, among FIFO schedules with B slots. On silicon, the synthesized depth was measured in 34 of the 48 static (N,B) cells. It was the best measured order in 29, and at worst 1.78 % behind (N=96, B=12).
- The 3.602x in the brief is fixed waits against *full-drain waits* in Step 0. Against naive copies the Step-0B figure is 3.123x.

## Lean

`BronzeDialQueueTheorem.lean` (core only, no `sorry`, no axiom declarations) states (a) items 1 to 4 of Theorem 1, (b) the odd-stride and gcd bijection with its converse, and (c) liveness and slot safety of the emitted sequence. **It has not been elaborated.** Lean was not run in any form, as the brief defers that step, so treat it as unverified until `lean BronzeDialQueueTheorem.lean` (v4.36.0) exits 0 and the axiom printout is checked. Theorem 2 items 1, 3, 4 and 5 are proved above and checked exhaustively on small cases, not in Lean.

## Replay

`./r4.sh` reruns the fit, validation, bank checks, post-hoc checks and leave-one-out in three Python modes, each in a scratch copy, plus the C++ suite. Regenerated files must equal the shipped ones byte for byte. Tapes come from `cuobjdump -sass` on the recorded binaries (sha256 `5b6cd0c5...` and `d4ba12f6...`, both matching the Step-0B manifest).
