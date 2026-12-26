# Braid B verification receipt

* Clebsch `3/64 -> 1/32` by conditioning on induced `2K2`. All 480 ordered tuples leave 8 of 40 edges.
* Variance rejects the old mixture. A stable cut survives at `3/64` and the original fixed-density square relaxation reaches `135/2816`.
* Conditioned six-point lower bound `11671/250000 = 0.046684` exceeds `1/25` and lies below `3/64`.
* Five rules and 33 squares give the upper bound `1439239867102465721211261/30829263991528490352508928 < 0.046684212`.
* The 74-orbit ghost fails disjoint-edge independence. No new graph is certified. The graph lower bound stays `1/25`.
* Clebsch flag blocks are CP. A separate 52-orbit LP law has a rank-3 `DNN \ CP` block with unnormalized Horn pairing `-1`.
* Its entrywise square is CP. The witness fails degree variance and gives no equivalence between pricing and copositivity.
* R4 used `/usr/bin/python3` (CPython 3.14.8) with `PYTHONDONTWRITEBYTECODE=1` and the standard library.
* `-I -B`, `-I -O -B` and `-I -B -W error` each returned 0 with empty stderr and byte-identical stdout (1,730 bytes).
* All 19 tamper checks rejected across 16 distinct modes. No bare assertions or bytecode caches.

## SHA-256
* stdout `91835c9494e5c598af83f3d639022733a83a97f4dc513f97ca24ae5b99ef85d8`
* `verify_braid_b_exact.py`  `fda2b1f802610e3323d4727d95e64f0abfe3c01bf3ce21127a0b734447a2b86c`
* `six_flag_squares.json`  `a0411f79b066b7f20e1ae5886fa832f9ceb7d608864a3799a9832231813db816`
* `BRAID_B_PRICING_CLEBSCH_CONE.md`  `398f403ae7a1aefe1adc8e45f97bc944cf477909a81128950d9b041380b30ba9`
