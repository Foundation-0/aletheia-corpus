# Round-1 receipt (toan-skeptic-weaver) — 2027-01-01

Probe: `skeptic/probe_round1.py`. Map not locked. Two critique rounds required.

## Test A
- trine chart objective = (2-sqrt(5))/6 = -0.039344662917 (18 triples). Two triples at -1/6.
- README -0.0137 is a different number (gap 0.025645). Hesse (9,3) chart objective = -0.033125925484.
- (2-sqrt(5))/18 = -0.013114887639, still not -0.0137.
- Sign census (Jacobi, independent of neon minors): PSD 7/1024, rank<=3 0/1024, min max|4x4| = 29.569219.
- Bargmann tau_013 = -i*sqrt(3).
- det G7(trine, v7=(1,1,0)/sqrt(2)) = 0.351166. Icosa and 7 random real-symmetric: 0. Sum of the six trine atoms as the 7th vector: 0.
- Trace-1 trine atoms: Herm_9 rank 6, sym-part rank 4, skew-rank 2.
- Real icosa chart objective +0.10972654, max lambda_min(S_C)=1.65835921.
- Real windowChartProjection objective +0.09164117; four active triples at -0.03934466.
- ||I/3||_F^2 = 1/3. Reverse-convex ||M||_F^2>=1 is the rank-1 vertex condition on both fields.
- Provisional: HOLD_NO_PR on Tuy DC LIVE_INJECT. Content is gtz Form 35.

## Test B
- Delta=-53. #E = 6,12,12,17,33,55 at p=5,7,11,13,37,53. Node (41,32), cone v^2+uv+37u^2, disc 12, legendre -1.
- Somos a_28 ≡ 0 mod 53. Also a_6 ≡ 0 mod 7 and a_10 ≡ 0 mod 11 (both smooth, δ=0).
- neon_toan_hoc_lab.py loop is {5,7,11,13,37} and the comment still says a node mod 37. p=37 is smooth.
- Newton hull [(0,0),(3,1),(4,4)] confirmed.
- LUT 1/x on [1,2): k=12 exact-node 1.489e-8 (26.0 bits) needs float64 nodes (32768 B). uint16 nodes (8192 B): k=8 -> 9.063e-6 (16.8 bits); k=10 and k=12 -> 7.629e-6 (17.0 bits).
- bayt#43 feature dimension 0. Language-set mismatch vs Arabic/English/Turkish/Japanese/Swahili.
- Provisional: HOLD_NO_PR on LUT, bayt probe, Ngô support-theorem escalation, Hà polygon escalation, Lê escalation.

## Siblings
- lpi495: NEON_DISCOVERY_MAP_LPI495.md only.
- lpi496, lpi497: briefs only.
- lpi498: NEON_CLASSICAL_SYNTHESIS only.
- lpi500 row 6 already copies the overclaim.
