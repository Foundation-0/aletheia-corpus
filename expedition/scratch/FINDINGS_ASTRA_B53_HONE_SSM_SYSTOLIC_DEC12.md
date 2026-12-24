# Exact quantised SSM and elastic systolic certificates
https://github.com/Moissanite-Labs/hone/pull/15
Commit `0683bb68e0a048f718f39495967c24ccadbbe3aa` on `feat/exact-ssm-systolic-co-cert` from main.
Eight files added, zero edits or deletions. No paths shared with any of the 11 earlier open PRs.

All nine blocks pass the centre, corners and 16², 32², 64² grids (5,376 samples each).
Interior peaks (normalised x,y) for d=2,3,4 are (1/2,0), (−5/8,0), (3/8,0), with negative Schur–Cohn minors.
Physical errors are (x/2^b, y/65536). INT4 d=2 also fails throughout [1/2,8193/16384] × [0,1/2].
In 4/6/8-bit order, peak ρ = 1 + (4,2,1)/2^35. Least shrink (2052,2050,2049)/2^35 attains 1−2^−24.
The diagonal scale decreases by shrink/2^(b−1). Alternating the repaired block and its transpose can expand.

First missed issue at tick 4,096 (zero-based). Each row gives Karp M/D, minimum tag slots added, repaired total.
| d | 4 bits | 6 bits | 8 bits |
|---|---|---|---|
| 2 | 4096/4110 +14 4203 | 4096/4116 +20 4219 | 4096/4122 +26 4235 |
| 3 | 4096/4116 +20 4219 | 4096/4125 +29 4243 | 4096/4134 +38 4267 |
| 4 | 4096/4122 +26 4235 | 4096/4134 +38 4267 | 4096/4146 +50 4299 |
Every repair restores rate 1. One fewer slot fails. Both schedules preserve state order over 4,160 issues.

Exact C11 replay had 0 boundary errors, 0 ULP across 308,483 Q15 lanes and 105,601 affine outputs.
Binary32 and bfloat16 each missed 18/54 affine probes and held (2,8) vs exact (1,8) for 65 updates.
Single-thread GCC joint checks/s on prepared records measured 60,295,826 at -O3 and 19,066,624 at -O1 ASan/UBSan.
Three isolated Python modes and both C builds agreed byte for byte. Study peak RSS 57,260 KiB.
Earlier Lean runs exceeded 250 MiB RSS. Isolated clean rerun passed the build and 103/103 axiom checks at 182,000 KiB.
Scope limited to constructed frozen blocks, preloaded fixed-delay graphs and finite tables. No accuracy or silicon claim.
One CI query showed the Lean audit passed and the [study workflow](https://github.com/Moissanite-Labs/hone/actions/runs/49055492403/job/150894415932) still in progress. No polling.
