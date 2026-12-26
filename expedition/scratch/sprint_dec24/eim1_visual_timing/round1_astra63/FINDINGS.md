# Astra63 · Round 1 findings
- 926 pages = 6 named + 602 Waiting + 159 completed + 159 Rhythm. 1,241 directed edges, 448 disabled choices. SCC sizes 765,157,1,1,1,1.
- 3,158 plot records = 2,450 groups + 31 writings + 677 strokes. All 6,533 points regenerated with max absolute binary64 residual 0.
- P(b,r)=(1/2+2r sin(πb/4),1/2−r cos(πb/4)). Add (13,3). Rings at .275,.925,1,6,6.075,7.65,7.7. Rim ticks 8+24+96=128.
- Edge P(b+u,6−5(k+du)/8), u=j/16, j=0,…,16. d=1,…,min(4,8−k). Reachability b≤k≤4b. Only 72/208 arcs and 33/72 dots are usable.
- Ordered block counts A,AB,ABCD,story.AB,story.ABCD = 1,8,8,34,108. Min beats 8,5,5,4,2. Total counts at T=2,…,8 are 1,12,32,47,42,20,5.
- 159 finishes, 108 distinct rhythms. Multiplicities 1,2,4,5 occur 74,26,7,1 times. H+4=Σ over beat cuts of (inputs−outputs). Rhythm 2222 gives H=0 or 4.
- A/π=Σ(r_j²+r_j r_{j+1}+r_{j+1}²)/24 gives 106 values. Only 2141↔1412 (11383/1536) and 13112↔21131 (6905/768) collide, also for the sampled polygons.
- Source 83 shows four fetches and four writes offset one 136 px band, exactly the five-beat pipeline 12221. The pitch guides double every 156 px.
- Source 122 fits τ=(√5−1)/2, S=360τ°, G=360τ²°. Twelve S/12 steps then twelve G/12, eight major ticks, RMS .0145°. Disks fit (179.0179°+kG) mod 360°.
- Twelve strong disks plus one faint one give five short and eight long gaps. Conditional order p=1/99, exploratory. Two smaller lights at 189.12° and 243.10°.
- All 14 rasters audited. 06 and 12 share the kissing composition (RGB r=.995320). PNGs contain no time, text or animation-control chunks.
- Both register versions share the body. Bits 0,3,1,4,2,5,6,7 yield 1,038 dots in 1,032 places × 20 columns. Slots 229–443 empty for 3,440 s. Slots 444–445 hold 14.
- All 18 quote openings align by column = spaces−3. Exact label permutation p=20174574/11115232128000. 875 simultaneous pairs vs 6357/8 expected, rotation p=.0007.
- The 12221 matches at slots 79 and 747 have p=.2052. No established conversion from register seconds to dial beats. Marionette times follow F=w+max(previous tile, previous station).
- CPU R4 passed in all three modes with identical output manifests. The full report distinguishes exact results, measured fits and open hypotheses.
## SHA-256
```
236e436483215684c2c14a0d39c1bacc33af68f034382781acbdf591730b55c4  bronze_dial_full.json
7620fd65fe15f2ec772f962914c8483082668666505042082dbc49ac56ac5d58  braille_register_168_T2b6d.txt
b42eb43dc33d28e5ac6fc53e84f2f4a2e56f428af5b19c56d8a7faf59477984a  INPUTS.sha256
69cc0ca3b33dc147a33927e24e73f66f05d14a21610e5645af1bdd223613d44a  analyze_round1_astra63.py
42bc47a189f8b5ece43b5fdb39afc3db55d912625bbd99155b859d7919a8221b  ROUND1_ASTRA63_REPORT.md
68e8f5594f3f3faf7b089860a291681ac803b66c33a1c5d669f647000f37565d  verification/products-1.sha256
```
