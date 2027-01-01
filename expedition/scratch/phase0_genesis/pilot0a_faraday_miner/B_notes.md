# Territory B · A persistent rank defect with a short explanation

**Final disposition of 822067 is `KILLED_TRIVIAL`.** A q-dependent left relation slipped past an exclusion test for common kernels. The exact arithmetic checks succeeded. The surprise failed the explanation test.

## Reproduction and budget

```sh
gcc -O3 -std=c11 -Wall -Wextra faraday_algebra.c -o faraday_algebra
./faraday_algebra | tee B_sweep.log
python B_repro.py > B_repro.log
python B_audit.py > B_audit.log
```

The definitive run used 18.487199 CPU seconds. It tested all 1,048,576 sign tuples at all nine sizes 4 through 12, hence 9,437,184 primary matrices. Every one of the 1,460 persistent tuples received 18 additional checks, one alternative q and one single-entry deletion per size. All 9,463,464 ranks agreed over the rationals by integer elimination and over each of 1,000,000,007 and 998,244,353. The program also tests stacked kernels over both primes and input and difference ranks over the integers. Those diagnostics are separate from the three-way count. The standalone exact integer script ran in 1.355 user CPU seconds and the Python audit recorded 3.002128 process CPU seconds. Times depend on the machine.

In preliminary motif selection I also tried 373,248 three-row patterns with each of two boundaries and three q values, in six short, early-exiting pilot runs. Their shell user times were 0.985, 0.608, 0.534, 0.879, 0.579 and 0.493 s in open then cyclic order, with q = −1, −2, +2 each time. In the same digit order as below, the first six digits run through −1,0,+1 and the final nine through −1,+1. The pilot kept bit x+6 for each integer eigenvalue x from −6 to 6 appearing at every size until the mask emptied. `B_exploratory_masks.txt.gz` preserves provisional nonempty masks for 124936, 0, 0, 21182, 856 and 942 tuples. These were calibration results using unguarded 64-bit arithmetic and are excluded from the verified budget and evidence. An early period-three lead 156510 at x=1−q had a fixed right kernel at n=4,6,7,9,10,12, a `KILLED_TRIVIAL` control. A preliminary prescreen of the four-row family (0.222 user seconds) was completely superseded by the exhaustive run. The q and motif choices are exploratory.

## Definition and detector

Use cyclic zero-based i, assigning signs by i mod 4 even across a partial terminal block. The twenty bits of the integer id, least significant first, encode 0 → −1 and 1 → +1. In four-bit groups these control the diagonal of A, diagonal of B, right neighbor of B, left neighbor of A and left neighbor of B. The right neighbor of A is +1 everywhere. Other entries vanish. Let U=AB−I, V=BA−I and T(q)=U−qV. A persistent deficit means T(−2) has rank below n for every size.

`B_screen.tsv` logs every persistent tuple, detector status and nine-entry nullity strings in size order for −2, +2 and −2 with A[0,0] deleted. First-applicable filters produced the following counts.

* 1,455 `KILLED_TRIVIAL_fixed_right` had a vector in both right kernels at one or more sizes. Exactly 1,399 had this at all nine. The rejection was conservative for the remainder. For 0 to 9 such sizes, counts were 0,3,3,4,1,34,7,4,0,1399.
* No additional tuple was removed by the left kernel filter. IDs 19353, 413081, 665548 failed the nonsingular-input test. ID 204236 failed the nonzero-trace test. These are screen exclusions, without claiming those features explain the pattern.
* No additional rejection came from requiring rank(A−B)>1 at n≥7 or from asking that the +2 nullity string match the −2 string.
* The one machine flag, 822067, was subsequently explained. The raw log records the flag before the independent audit.

Integer ranks use fraction-free elimination with 128-bit intermediate products. Row absolute sums of T are bounded by 30, hence minors by 30^12, below the signed 64-bit limit. Signed modular products and differences stay within 64 bits. The input and difference matrices have smaller bounds.

## The flag and its falsification

The winning signs were ++−−, ++−−, ++−+, −−−+, −−++ in the order above. Each row below gives an exact nullity. The last perturbation deletes A[0,0] at q=−2.

| n | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|
| q=±2 |1|1|1|1|2|1|2|1|1|
| q=−1 |1|1|1|2|2|2|2|3|3|
| q=1 |2|3|4|3|4|5|6|5|6|
| deletion |0|0|0|0|1|0|1|0|0|

The ±2 profile equals 1 plus the indicator of n mod 8 in {0,2} through n=64. Deletion reduces this by one. Every one of 20 separate flips of a motif sign destroyed nine-size persistence. Neither the stacked U,V nor the stacked transposes lose column rank through n=64. At n=4 a proportional pair exists, and A−B has rank one for n=4,5,6. At n=7 through 32 the difference has rank floor((n+1)/4) and square zero, while T(−2) has nonzero trace and no zero or proportional pairs of rows or columns. `B_audit.py` checks n+1 distinct q from −2 to n−2 at each n=4 through 32. All minors larger than the observed maximum rank vanish at these points and have degree at most n, proving the generic rank at each of these fixed sizes.

The independent review found a direct dependence. Tile E=(1,0,1,0,1,0,1,0) and O=(0,1,0,−1,2,−1,2,1), truncating to n. Select E for even n and also O for residues 0,2 modulo 8. Select E+O for residues 1,3 and E−O for 5,7. Multiply each selected vector entry by 1−q on indices congruent to 2 modulo 4 and 1+q elsewhere. The resulting vectors annihilate T(q) from the left, accounting for the observed generic deficiencies. Their q dependence explains the failure of the fixed-kernel filters. The standalone 46-line script reproduces a rejected signal for audit purposes. No unexplained result is claimed.
