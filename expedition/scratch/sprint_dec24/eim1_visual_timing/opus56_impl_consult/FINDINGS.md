# Implementation consult findings (Opus 5.6): 61/61 checks, 3 R4 modes byte-identical
**Recommendation:** build a certifying schedule compiler that emits ordinary in-order programs. Leave RTL until real latency traces justify it.
All results are about an exact model. No hardware was timed.

## What decides the design
- **The 2.83x (65 -> 23 cycles; N=16, B=4, L=4, 1R+1W) needs no split queues.** Sorting the retimed schedule by issue time gives an in-order program at the same speed (6,048/6,048 machines).
- **23 is optimal.** Lean 4 proves no legal tile-order schedule for that machine is faster; exhaustive search confirms the X_m law on 252 small machines.
- **Buffer rule:** B = P(a+b) reaches the port limit. In the example a fifth buffer gives 20 cycles and a sixth gives nothing.
- **Split-queue RTL gains at most about 11%** under simulated latency jitter, once the fixed order is planned for worst-case latency.
- The compiler is certified optimal on 4,032/4,032 machines with separate ports and 1,849/2,016 with shared ports (the rest are "not proven").

## Supplied invariants that need correcting
- "Below B_c, doubling beats reordering" is false in 199 of 810 cases. It holds when N > B and 2B <= B_c.
- blkAsk - blkWait = J holds over the choice tree, not a run. Per run: early waits = blkWait - blkAsk + bubbles.
- The prefetch margin >= 0 is necessary, not sufficient (542 of 5,000 random streams still stall). Use the full forward plan.
- Signed #I-#O is not lossless (9 clashes in the 159); log the pair (#I, #O). Box + extremum first fails at 13 transfers.
- Rings do not always break total unimodularity (C_4 is fine). The exact ring algorithm needs no LP.
- With latency L the useful batch cap is P*L, not P.
- The register has 129 rows, not 168. The codec's 1,019 B is confirmed (1,031 B framed), but zlib gives 918 B.
- XOR fold is not a safe default: strides 31, 33, 62, 66 cost about 15.3 stalls per access. Measure the declared strides.

## Build order (leverage for effort)
1. Python compiler, barrier placement and linearizer. 2. C++20 verifier and prefetch sizer in CI. 3. (#I, #O) counters.
4. Lean certificates for release tables. 5. Bank-stride lint. 6. Mask codec, if trace bandwidth is a limit.
7. Credit arbiter RTL, for two clients at a fixed ratio. 8. Split-queue RTL, only if replayed real traces gain 10% or more.

**First gate:** predicted against measured cycles on one real copy engine. Over 5% median error stops the project until the model is fixed.

## Verification
- `dial_scheduler_ref.py`: no `assert` statements; modes -I -B, -I -O -B and -I -B -W error exit 0 with empty stderr.
- The blueprint's C++20 and Lean 4.37.1 listings compile; C++ matches Python on 115,200 values. **The SystemVerilog arbiter was not simulated** (no tool here).
- SHA-256 stdout, all 3 modes: 6a010ef824c5f1e0ddc273e2734057ccce8a4a61906204695f1e6ed7bdb02ba2
- SHA-256 script: b81e14ad6183497efe47f898dd7c5bc7d687cbfb85fb895f677e4742c1480b5c
- SHA-256 blueprint: 6d4be50acc27c43680b474fd5b80346a95e52f5002996b8e3a07b7d3af6064e1
- SHA256SUMS covers every file except itself and `opus56_impl.log`, the live session log.
