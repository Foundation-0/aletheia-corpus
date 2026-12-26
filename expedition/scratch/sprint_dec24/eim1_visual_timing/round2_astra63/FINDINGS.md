# EIM-1 Round 2 · Astra63
- EXACT · 926 pages, 1,241 enabled edges, 6,533 vertices at binary64 residual 0. Reachability b≤k≤4b gives 72/208 arcs, 33/72 dots.
- EXACT · schedules.csv maps all 159 paths (1,8,8,34,108) to 108 rhythms. Global minima (T,B,H,A/π) are A 11111111 (8,1,0,43/3), story.AB 2222 (4,2,0,43/6), story.ABCD 44 (2,4,0,43/12).
- EXACT · H=Σ(oᵢ−iᵢ−1), Σq=H+N on cuts, Σp=H+2N during transfers. In 2222, II OO II OO vs II II OO OO gives H=0 vs 4, peak 2 vs 4, reserved slot-beats 8 vs 12.
- EXACT · 8A/π=∫(1+5R/8)²dt for unfinished work R. A/π=Σ(rⱼ²+rⱼrⱼ₊₁+rⱼ₊₁²)/24. 34/106 areas admit multiple H values.
- EXACT · Only 2141↔1412 and 13112↔21131 collide. Interior z=4−k sets reduce to equal-moment triples {−3,1,2}, {−2,−1,3} and complements.
- EXACT · 224 Ask blocks = 159 end + 65 lane reuse. 224 Wait blocks = empty starts. Path totals 308 vs 833. J exposed forced idle ticks add J to the tree imbalance.
- EXACT · 766 timeline pages reuse 499 trajectories, 206 luminous. Ask lights inputs, Wait retires outputs. Count quiet occupied tiles immediately before each Wait to recover H.
- EXACT · For independent P ports each way, m=N−1, Xₘ=max_{0≤j≤⌊m/B⌋}[j(L+1)+⌊(m−jB)/P⌋]. Topt=Xₘ+L+1 beats Tfirst(2B)=NL+1 iff Xₘ<mL.
- FALSIFIED / OPEN · No universal reordering win. At (N,B,L,P)=(4,2,1,1) both take 5 beats. At (16,4,4,1) doubling/batching/retiming take 65/29/23.
- EXACT · Fixed issue order plus cuts gives a longest-path graph. Marionettes F=w+max(previous tile,previous station). Strict switches give 63 cost sets for C₃=1 or 378 for C₃=1…6.
- MEASURED · 08 fits 156 px/octave, write=fetch/2, common one-beat initiation, 12221. Three branches match the labeled starts. Pitch halving does not halve throughput.
- MEASURED · 10 fits S=360τ°, G=360τ²°, τ=(√5−1)/2. The 13 dots occupy bins (6+5i) mod 13, ≥1.40° from boundaries. Phase fractions .849552/.849644.
- EXACT · 32 requests, 32 banks. Unit stride peak/pairs 1/0, stride 2 gives 2/16, golden over all phases gives 2/2–5. Reset vs continuous golden drain after 256 frames is 256 vs 2.
- TRANSFERABLE RULE · Check last reader before slot reuse. Fixed slow period R needs BR≥L+1 for unit release. A mechanical carry gives window error <1 event. Balance known bins first.
- EXACT · 1,038 dots, 3,440 s empty, slots 444–445 sum to 14. Quote p=20174574/11115232128000. Exact rotation p=.000323294710 for 875 pairs, .0713825765 without lines 0 and 55.
- FALSIFIED / OPEN · The 32 s lag misses six-test correction. FIFO inversion allows 705–1,081 cross-channel message pairs and peak 8–14. No measured chip power, HBM performance or extra waveform in 12 companion images.
- TRANSFERABLE RULE · 20-bit line masks plus active bytes round-trip in 1,019 bytes vs 2,580 dense. Record overflow and source times separately.
- CPU R4 · Zero bare assertions, all 3 modes passed with identical stdout and six CSVs, empty stderr.
## SHA-256
~~~
027c11142681b34ea8f2f3ca0522071ce0455f454ac71b48a0c870358b9ecc7c  analyze_round2_astra63.py
9b9144717e6d8752ef791862b5441beaef4e87d4f94f1650f0344a6e5ad6d601  ROUND2_ASTRA63_REPORT.md
2887baf758c00efcd0a63e62fcc4a851812bab0d948c5573a63725ef99b65743  schedules.csv
30d37e3e582a65458f1d1c11633e1b0d57b1b963f87c64ff5bb41cac55b79edf  verification/normal.stdout
10204d22a2bfde0f6b8c5dd49a2abc260a5c0e1e5381cf6f2e6dab7817e54431  verification/normal.products
~~~
