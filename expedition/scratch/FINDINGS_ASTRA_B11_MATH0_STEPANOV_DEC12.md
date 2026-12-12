# Exact Stepanov and Padé results
[PR #90](https://github.com/Foundation-0/math0/pull/90) · `99e9d3191824c3b68e01867bd40636ca1ac0052a` · [all witnesses and tables](https://github.com/Foundation-0/math0/tree/99e9d3191824c3b68e01867bd40636ca1ac0052a/studies/stepanov)
[GitHub CI](https://github.com/Foundation-0/math0/pull/90/checks) passed all 17 checks in seven workflows on this commit.

H denotes y²=x^(2g+1)−x and A denotes y^p−y=x² over F_(p²). Gain is width saved against the unshifted interval.

|Curve q,g|Exact|Raw|Optimized|HW|Serre|Gain|Width/HW, Width/Serre|
|---|---|---|---|---|---|---|---|
|H 7,3|8|[8,36]|[8,8]|[−7,23]|[−7,23]|0|0, 0|
|H 89,2|54|[6,230]|[54,74]|[53,127]|[54,126]|148|10/37, 5/18|
|H 101,1|104|[48,156]|[84,120]|[82,122]|[82,122]|160|9/10, 9/10|
|H 101,3|104|[4,360]|[50,154]|[42,162]|[42,162]|92|13/15, 13/15|
|A 9,1|16|[1,19]|[16,16]|[4,16]|[4,16]|27|0, 0|
|A 25,2|6|[1,51]|[6,6]|[6,46]|[6,46]|125|0, 0|
|A 49,3|92|[1,99]|[92,92]|[8,92]|[8,92]|343|0, 0|

All 72 intervals improved on raw width, 60 on unshifted and 65 on both reference widths. Ihara/Oesterlé cuts H 7,3 to 22. For X^p ordinary differentiation gives 0, Hasse D^(p) gives 1. H 89,2 loses two negative specializations to zero. The positive degree budget falls from 682 to 376 at M=11. No universal genus loss follows.

|Target|Certified μ for error > C/q^μ|Seed or N|
|---|---|---|
|∛2, ∛17|609/250, 2201/1000|5/4, 18/7|
|(1−1/N)^(1/3)|1369/500, 2571/1000, 2533/1000, 2397/1000, 469/200|8, 16, 20, 64, 128|
|(1+1/N)^(1/4)|3627/1000, 3213/1000, 78/25, 2797/1000, 2679/1000|8, 16, 20, 64, 128|

[Exact C and W per seed](https://github.com/Foundation-0/math0/blob/99e9d3191824c3b68e01867bd40636ca1ac0052a/studies/stepanov/RESULTS.md) use Voutier’s estimates. Seed 22/23 improves ∛(7/8) to 1337/500. W and Δ are nonzero in all 15 order-four checks. Joint W = −23168683200000000000000000.
Unit-seed Ncrit below 3 is 5 cubic and 29 quartic (below 4 at 6). Below 5/2 the exact and thousandth-grid cutoffs are 25 then 26 for cubes and 678 then 686 for fourth roots. ∛(19/20) misses 5/2.
Failure of E^(t−1)>Q blocks this estimate alone. At bidegree (6,2) ranks 20→21 exclude index 5/6 after 2/3, with Dyson volume 25/18 > 4/3. No general Roth obstruction follows.
All 23 study tests, exhaustive fibres, jets and 64 convergents per row passed in three isolated modes with identical JSON, 14.667 s and 22,508 KiB peak RSS. CPU only, WEIGHTS=0.
Existing suites passed 184/186 invocations across batches. Two reject -O by design. The combined run timed out at 59 s.
Study and all 15 PR files passed audit-check --safety-scan with 0 secrets, host paths, bare assertions or safety findings. Root failed identically on origin/main (2 paths, 82 assertions, 44 safety findings).
