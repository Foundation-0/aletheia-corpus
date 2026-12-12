# Exact funicular shell and frame study
Checkout [REDACTED_SECRET:unix_home_path]/Projects/astra-w4a-funi-frame
Local feat/exact-shell-envelope-cert at 8828d2e2bf981082f53d3ddb9eb8dc25aed511d0, parent main 17d05bb376d0763db22d591431c7394af7a80097.
Reviewed all 3 branch tips, all files, issues 1–3 and PR 5. Collar demand focus. CPU only. No pushes, new PRs or Lean/Lake builds.
Study shell/STUDY.md, 23 named certificates. Rerun python3 -I -B shell/replay.py from the checkout.
24 m bay, assumed limits. Column K in [6890180/729, 2099856250/95499] kN/m, tie → base at 119875/6 kN/m.
Upper rise roots (m), divide each bracket by 10^12. Tie (1242948823931,1242948823932), shear (1244269095233,1244269095234).
At K=20000 kN/m on the centimetre grid 125–600 pass. Half-span snow, wind and rack cases fail bending. Uniform suction passes uplift, fails shear.
6 m control. At w=7 kN/m, uniform peak 315/106 passes. (14,0) gives 250047/24592 >10 kN m at x/L=63/232.
First integer half-load mean failure is 7 kN/m. Euler passes at uniform fold w=16, z=3/10 m. 1599/100 passes.
Skew |d|/w at snap → bending lies in (246418564148,246418564149)/10^12.
Tie 60 kN binds at w=53/4, fails first at 14. At w=8 and base limit 60, drift binds at |S|=3380/53 kN, fails first at 64.
With h=3 m, tie limit 60, drift → tie at EA=6 MN. Means at 5,6,7 MN are 143/12,53/4,25/2 kN/m.
Python Fraction and standalone C11 checked __int128 each accepted 1111/1111 valid and rejected 893/893 distinct bad records.
Each verifier detected 129/129 isolated mutations of all 43 witness equalities. Separate parser, range and overflow tests.
gcc -std=c11 -O3 -Wall -Wextra -Werror clean. ASan+UBSan clean. Original 14/14 controls and 5 tests passed in all modes.
-I -B, -I -O -B, -I -B -W error. Three complete runs byte-identical, stdout SHA-256 2c75ec48fd1c2c8b1f0a84a3bedc6994e169488ba9da8045050e8291407b54ac.
Peak RSS final replay 67420 KiB, earlier development replay 163080 KiB. Both below 250 MiB.
sha256sum -c SHA256SUMS passed 32/32. Manifest SHA-256 2170b697c1d1a12374729b98c577357bcb236ab25272e0cdd4a88ae5bca3682b.
Exact within stated strip, local Euler and one-coordinate fold screens. No full shell, connection or site safety validation.
