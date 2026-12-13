# Exact transport boxes

PR https://github.com/Foundation-0/continuum/pull/51
Commit 2640ebcfa3fdde995dd339d14d9cd58c884817cf
Branch feat/exact-torax-transport-boxes from main at 54c63b44ab907c9a72f3df696d4fcb01c4f0bdb4.
One commit, 18 added files, zero edits or deletions. No overlap with 373 paths in 18 open PRs.

At h=3/4 both families pass the centre, 128 corners and endpoint-inclusive 16², 32², 64² grids.
Interior witnesses in order (x,y,θ,νe,νi,γ,β)
A = (1/4,3/4,3/16,3/16,5/16,3/32,9/8)
B = (23/128,109/128,3/16,3/16,5/16,3/32,9/8)
Mode 3 has p(−1)=−6583/524288 and both Schur minors negative. Each ±1 tick neighbourhood fails.
Sharp N≥0 step 64/231 gives ρ(G)<31/32 everywhere. Sharp G≥0 ceiling lies in (4935158,4935159)/2²⁴.

L→H at 7√(7/3)/2 in (5606042,5606043)/2²⁰. H→L at 16/3 in (16/3−2⁻²¹,16/3+2⁻²¹).
C¹ join loads 16/3 ± 2⁻⁵⁴ share one binary64 value. Exact counts are 3 above and 1 below.
Sturm and Krawczyk certify 66 simple profiles across 30 sweeps plus the shared lower fold.
Core mixing gives gap 1, contraction 7/8. At h=2/5 a separate frozen pair −1/5,−3/5 gives mixed −7/5.

Pre-push strict C11 -O3 sweep measured 15,048,018 boxes/s single-thread, peak check RSS 71,252 KiB.
Clean commit export passed again at 17,371,171 boxes/s and peak RSS 71,312 KiB.
Of 1,048,576 boxes, 911,804 passed, 224 failed spectrally, 136,548 unresolved. All repaired boxes passed.
R4 PASS. Python -I -B, -I -O -B, -I -B -W error matched -O3 and -O1 -g ASan/UBSan byte for byte.
Existing seven Python suites, six standalone verifiers and 18 site tests passed. No Lean builds.
Reduced rational 1D finite-volume examples inspired by TORAX v2.0.0 only. No reactor forecast or JAX benchmark.
The sole gh pr checks query showed all 25 checks QUEUED, including the new replay. CI green remains unconfirmed.
