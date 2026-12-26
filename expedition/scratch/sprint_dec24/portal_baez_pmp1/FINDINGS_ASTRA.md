# Baez PMP1 — Astra findings
Counting solutions over larger finite fields reveals how Frobenius moves points. Its traces can recover a whole local polynomial.  
Matching these local records to one global family and locating that family’s zeros are two separate problems.

## Exact findings
- The two counters agree on 648 counts for 162 smooth monic quintic models over F₃. The first two counts predict all 324 held-out counts.
- All 162 Gram matrices have rank 4. Squaring Frobenius preserves purity and gives ranks 2, 3, 4 in 30, 12, 120 cases.
- On 697 reciprocal quartics, 63 pass both full tests. The leading 3×3 block accepts 119, including 56 false positives.
- At (q,a,b) = (3,2,0), det G = −84672 and X³−4 gives −36. Separate elimination gives Schur pivot −84672/1344 = −63. This is a polynomial control.
- For unbounded degree, X^(2m) − cX^m + q^m with c = 0 or 2q^m+1 shares the first m−1 power sums but flips purity (§5.1).
- Of 914 multiplicity histograms, 56 attain equality. With M₂/N ≤ 1651/1250, the sharp single-or-double mass floor is 2099/2500, attained by 6297 singles and 401 triples.
- Pairwise additivity fails for (0,p,2p), p odd. Smith exponents (0,1,2) give losses 2 then 3 versus pair sums 3 then 3. Separate enumeration at p = 3 gives indices 9 and 27.

## SOP-27 recursive Why peel
T1 checks tooling, T2 changes coordinates or weights, T3 reverses the inference, and T4 isolates the following limits.
1. Why full rank? The sample avoids collisions until base change. Rank counts distinct roots.
2. Why a complete finite test? Interpolation detects each off-circle pair. No fixed initial moment cutoff works across arbitrary degrees.
3. Why do summaries fail? A matching extremizer exhausts one moment. Dependent congruences invalidate the pair sum before saturation.
4. Why stop? The window transform proves conditional zero exclusion. Uniform signed cancellation and general automorphic matching remain open.
**Future-back inversion** starts from the completed match for each motive and all-test positivity for every target family. Work backwards to the missing construction and estimate. Finite checks settle neither the Millennium problem nor Baez’s two assertions.

## Ranked Foundation-0/math0 strikes in pure Init Lean 4 (proposed)
1. Certify quartic elimination over ℤ with positive pivots. Reject (3,2,0) and accept the rank-two square.
2. Prove the list slack identity and sharp rational bound by cross multiplication. A lone double must contribute slack 2.
3. Verify invertible differences and the image indices modulo 3 and 9. Separated points (0,1,2) must give 1 at both depths.

## R4 and SHA-256
Python 3.14.8 with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1` passed 3/3 in `-I -B`, `-I -O -B`, `-I -B -W error`. All exited 0 with identical stdout, reproduced in §8.
- `ASTRA_BAEZ_PMP1_ANALYSIS.md` — `a06eb0ef77f7f484f8b8b519d5ff1c2afc9011a0d231bf1e5a343eb70de0f496`
- `astra_pmp1_exact.py` — `ec35cf4fee56c459cdc8d79a493f5048626c776e1c98082bdbc7d7ec1b0a5460`
- Stdout — `a2e2e23dd904c6014532a1a054d75774ac3f3db52c14c7a70f0cfb1e24da3009`
- Model rows — `990cd08d2e5198ab71e1ad6aa87f609b2e765ce08fbe962f71dd41dc4317380d`
