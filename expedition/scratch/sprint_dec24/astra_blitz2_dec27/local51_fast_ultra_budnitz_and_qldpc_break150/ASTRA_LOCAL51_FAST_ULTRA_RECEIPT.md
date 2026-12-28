# Exact code and archive checks

[Budnitz audit](deliverable/BUDNITZ_PORTAL_AUDIT.md) covers 626 results, 104 fields and 1,221 verified source ranges. All 661 direct URLs returned 200. Of 4,256 total, 158 had other outcomes and one success was empty. Five audits checked 17 Cayley graphs, 26 arrays over 435,969,758 tests, 12 Ramsey graphs and six-point homometry.

Equal Gram matrices and ranks gave distances 2 and 8. Fourfold intersections separated Paley and Peisert. The design covers 38,781 pairs in 147 blocks. The [13 replays and eight additions](deliverable/QLDPC_RECTANGULAR_BREAKTHROUGH.md) include the four-shift optimum 16928/279. Both score targets fell above 1,600 qubits. Only the 990-qubit file fits schema 0.8.

Lean 4.37.1 passed the build and four `--fresh` checks for 95 theorem declarations including helpers. All 21 witness pairs have formal proofs. Distance exclusions use exact computation. All 288 differential decisions agreed. Tests rejected 288 invalid witnesses, 124 altered certificates and an unsafe pruning rule.

The strict apros gate with duplicate checks found zero failures and zero warnings. The [manifest](deliverable/SHA256SUMS) verified 99 files. Its SHA256 digest is `01c49b48824a9e9bdc4468c3c7fc0f81bf21ddd0e93331721845696cdf7b364a`. A failed redirection briefly created an empty `c62` in the project root. It was moved into scratch. No existing file changed.

| Case | w | n | k | Rank each | dX = dZ | Exact score | Score |
|---|---:|---:|---:|---:|---:|---:|---:|
| input | 6 | 990 | 110 | 440 | 22 | 484/9 | 53.77778 |
| input | 6 | 1512 | 168 | 672 | 23 | 529/9 | 58.77778 |
| input | 8 | 1512 | 382 | 565 | 24 | 3056/21 | 145.52381 |
| input | 6 | 1530 | 170 | 680 | 23 | 529/9 | 58.77778 |
| input | 8 | 1544 | 390 | 577 | 24 | 28080/193 | 145.49223 |
| input | 6 | 1548 | 172 | 688 | 23 | 529/9 | 58.77778 |
| input | 8 | 1552 | 392 | 580 | 24 | 14112/97 | 145.48454 |
| input | 6 | 1566 | 174 | 696 | 23 | 529/9 | 58.77778 |
| input | 8 | 1568 | 396 | 586 | 24 | 7128/49 | 145.46939 |
| input | 8 | 1576 | 398 | 589 | 24 | 28656/197 | 145.46193 |
| input | 6 | 1584 | 176 | 704 | 23 | 529/9 | 58.77778 |
| input | 8 | 1584 | 400 | 592 | 24 | 1600/11 | 145.45455 |
| input | 8 | 1600 | 404 | 598 | 24 | 3636/25 | 145.44000 |
| exceptional | 6 | 2790 | 320 | 1235 | 23 | 16928/279 | 60.67384 |
| signed | 8 | 6448 | 1616 | 2416 | 26 | 5252/31 | 169.41935 |
| signed-A | 6 | 6660 | 740 | 2960 | 25 | 625/9 | 69.44444 |
| signed-B | 6 | 6660 | 740 | 2960 | 25 | 625/9 | 69.44444 |
| product | 6 | 192200 | 1800 | 95200 | 84 | 63504/961 | 66.08117 |
| product | 6 | 329672 | 1568 | 164052 | 132 | 69696/841 | 82.87277 |
| product | 8 | 887112 | 2738 | 442187 | 224 | 12544/81 | 154.86420 |
| product | 8 | 887112 | 2738 | 442187 | 236 | 13924/81 | 171.90123 |
