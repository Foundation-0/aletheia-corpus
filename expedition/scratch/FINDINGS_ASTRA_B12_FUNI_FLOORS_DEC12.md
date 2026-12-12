# Alternating vault bays and fabrication orders

[PR #12](https://github.com/aska-physical/funi-floors/pull/12) targets `aska-physical/funi-floors` main with one commit.
Head `b117b3e3deffe6e5bc5f80cdd0846f27feb24a86` on `feat/multispan-snapthrough-and-fabrication`.
[GitHub Actions](https://github.com/aska-physical/funi-floors/actions/runs/49014986042) passed the verify job.

## Slabs
All 500 passed the isolated bay. It missed 327/500 (65.4%) across both phases of 2–4 bays.
322 escaped the kern, 45 had negative modes, 40 had both. Five failed by tangent alone.
The exact checker had 0/500 false safes. Independent full-matrix eigensolves agreed on 3,500/3,500 inertia triples.
56 failed only at three bays. One failed only at four, with pattern 1010, inertia (3,0,1) and all kern checks passing.
For that slab, v = (1,−2,2,−1) gives vᵀKv = −12920477999104/464080276125.
Local median/p95 for all seven exact checks per slab was 1,918.6/2,021.5 µs.

## Orders
500 orders, 717,534 settings, 0/500 false releases. All 266/266 invariant orders released (53.2% overall).
234 holds had adjacent one-millimetre witnesses. Tie SKUs changed in 55 boxes and rail counts in 48.
Detected 161/161 kerf-only stock jumps. Two 5,998 mm cuts fit a 12 m bar at 4 mm kerf and fail at 5 mm.
500 mixed kits matched the partition oracle. C11 delivered 174,300 plans/s and Python 4,591 plans/s.

## Verification
47/47 tests and both existing certificates passed in each of `-I -B`, `-I -O -B` and `-I -B -W error`.
C11 `-O3 -Wall -Wextra -Werror` and ASan/UBSan passed. CPU only, 16.044 s, 162.8 MiB peak, zero swap.
`aletheia audit-check --safety-scan .` PASS. Zero secrets, host paths, bare asserts or bytecode caches. WEIGHTS=0.
Synthetic screening only. Fixed abutments, one crown mode per bay and inner stirrup purchases exclude nonlinear collapse and complete detailing.
