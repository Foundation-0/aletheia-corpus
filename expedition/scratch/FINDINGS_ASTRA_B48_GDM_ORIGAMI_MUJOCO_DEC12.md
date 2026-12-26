# Exact origami and contact study · 12 December
PR https://github.com/Foundation-0/rigid-realizations/pull/25
Commit 6d8a569cdba020400486797c0d66e26f5aef79d4 on feat/exact-origami-sdf-krawczyk
Base main 1fedb11997c5ea7ce2df17a2fad9e4c40f7266a2. One commit, 20 added files, zero deletions.
Checked all open PRs (#8, #23, #24) twice. No path overlap.
CI replay QUEUED on the single gh pr checks query. No remote pass claimed.
https://github.com/Foundation-0/rigid-realizations/actions/runs/49052245795/job/150883810580

- Kawasaki slopes −2, 1/7. Miura slopes 0, 5/3. General fold polynomial 2704−4576z−2339z².
- At b=1/4, u=11/36 and defect half-tangent 2⁻⁵² → 2⁻⁵⁴, binary64 flips z negative with zero residual. Exact z stays positive.
- Six rays with e=c, f=b/2 have four modes for 0<b≤1/4. At b=f=0 the additional folded pair has c²=281/279.
- All four split pairings pass local crimping. Only −++−++ passes after recombination.
- Ray tolerances ±1/64, ±1/4096 in half-angle coordinates. Four corners pass. Centre locks at (−17/28,56/33,28/17,∞).
- At interior offsets (0,1/8192) the same drive has zero real solutions.
- Quartic m=1+19·2⁻³¹, H=1+76·2⁻³¹+2⁻⁵¹. Exact m⁴−H=544179009092793269521/2¹²⁴, rounded −2⁻⁵².
- Plane L=8118979690322419/2⁵⁰, Newton swaps L and L+2⁻⁵⁰. Ellipsoid offsets ±2⁻⁶¹ and 0 round to tangency.

Run sh studies/exact-origami-sdf-krawczyk/check.sh. Clean export passed.
R4 passed under -I -B, -I -O -B, -I -B -W error. C11 replay byte-identical, 51 brackets and 27 counts.
Single-thread GCC 16.2, two-root closure solves/s and single contact bracket checks/s respectively.
-O3 measured 12,810,633 and 5,156,291. -O1 -g ASan/UBSan clean at 4,067,495 and 677,199.
Study check peak child RSS 57,764 KiB. All 24 existing tests and both checksum manifests passed.
Claimed, awaiting human review. Restricted linkage and analytic signed gaps only. No global layering or engine benchmark.
MuJoCo #4060 concerns constraint line search. Its endpoint tie motivates the examples.
