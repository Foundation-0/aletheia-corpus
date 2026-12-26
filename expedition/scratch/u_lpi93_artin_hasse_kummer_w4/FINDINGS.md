# Wave 4 — exact finite checks, not an all-parameter theorem
## First wall (verify_artin_hasse_kummer_w4.py lines 169, 226–353)
Write S_r = Σ_k binom(x,k)(−4)^(x−k) binom(2k,k) binom(mx+sk,sk), x=np^r, 0≤k≤x (signed tops).
At step a=np^(r−1), multiply cumulatively by C^(−(p−1)a) (Cure 1b) or exp(Σ_{i≥1}(−a log_p C)^(p^i)/p^i) (Cure 2).
K=p−1. With forward shift E, Dℓ=∏_{j=ℓ}^K(E−p^j), Q=∏_{t∈T,j=1..K}(E²−tp^j E+p^(2j+1)). Index by last level r.
B=(K+1)r−binom(K−1,2)−|T|K². Let R_r=QD3(E−1)S / p^(B−1) mod p at r=K−1+2K|T| through K+1+2K|T|.
Cure 2 gives R_r+hA mod p, h=q_p(C)=(C^(p−1)−1)/p mod p, A=n S_0 ∏_{t∈T}(1−t). All h checked in 42 rows.
Thus h=−R_r/A must agree across depths for A≠0. Take C=1+p((−h) mod p) by binomial expansion. If A=0 all R must vanish.
For s=1,2 (T empty), Cure 1b with D1 at the last depth has identical sampled roots for target B−2K+1. Central m=0,n=1 admits C=4.
In (m,n) order (0,1),(−1−p²,1),(−1,1),(−1,2),(2,1), unique h vectors for s=1 / s=2 are
p=5 [1,4,4,2,3]/[1,1,1,2,1], p=7 [4,6,6,5,5]/[4,0,0,0,1], p=11 [10,4,4,10,8]/[10,3,3,7,0].
At (p,m,n,K)=(5,−26,1,4), s=1,2 use C=6,4 respectively. Raw [11,16,21] → Cure 2 [13,17,22],[12,17,22] for sums and ratios.
Cure 1b D3 gives [3,4,5] for both. D1 at r=5 gives sums 15,15 and ratios 16,15 (raw ratios 14,14).
CM traces for s=3,4,6 respectively are [0],[−2],[0] at 5, [−4],[0],[−4,4] at 7 and [0],[0],[0] at 11.
CM n=1, m=−1 plus m=1 at 5. Only (p,s,m)=(5,3,−1),(5,4,1) admit common h=4,2. No universal C_s.
Example (7,6,−1) has R=[4,0,5], A=4. At (5,6,1), R=[4,0,0], A=0 and even the single D1 sample has no rational root among representatives.
## Central square wall (lines 354–480, C=4, both ratio T and sum S)
At p=5 the d=25 coefficient orders raw / Cure 1b / Cure 2 are 19/25/27 (d=24 gives 21/24/26).
For (K,r)=(23,22),(23,23),(24,23), floors [293,317,317], raw D3 [292,317,316] → Cure 2 [299,323,323].
Cure 1b D3 [22,23,23] retains degree 1. Removing degrees 1,2 gives [297,321,322]. D1 at r+2 gives [300,324,325].
## Kummer selection (lines 425 onward, r=K−1,K,K+1)
d=K+1=p−2k selects K=p−2k−1 via [x^d]log T / p^d ≡ −(2^d−2)B_(p−d)/d² mod p. Only the log consistently gains one.
(37,32)→4, (59,44)→14, (67,58)→8 have log orders 6,16,10 and filtered logs [13,18,23], [118,133,148], [43,52,61].
Central T,S give [13,18,23], [117,132,147], [42,51,60]. Products of lower odd terms restore scaled T residues 24 mod 59 and 26 mod 67.
At K=4 all primes 7..71 except 37 give central [12,17,22]. At 67 the tests K=4,6,7,8 all hit baseline for T.
Signed (m,n)=(−1,1), first D3 orders in s=1,2,3,4,6 order at selected K are [13,12,3,3,3], [117,117,19,19,19], [42,42,7,10,7].
Regular 11 also gives signed s=1 [13,18] at K=4. A signed gain alone cannot diagnose irregularity.
## SHA-256
64d5dfcce041557f97436e7a920ff6718d71b67a39248f9f23c8aa1fdfc50310  verify_artin_hasse_kummer_w4.py
eceb0e9484544d2abb3c445ce9700b1c6a79a7d3891c612bcdbd8ae24ea5a61c  CERT.json
