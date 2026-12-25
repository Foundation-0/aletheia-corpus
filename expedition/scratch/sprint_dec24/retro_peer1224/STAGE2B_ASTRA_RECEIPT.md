# LPI-345 · Stage 2B ASTRA receipt

**PASS** — 14 groups / 20,769 checks / 0 failures per run. CPU only, `CUDA_VISIBLE_DEVICES=""`, Python 3.12.16, NumPy 2.5.5.
3× `python3 -I -B`, 1× `python3 -I -O -B`, 1× `python3 -I -B -W error`. All five exited 0, zero warnings, empty stderr, byte-identical to saved stdout. Optional live L6 excluded.

## SHA-256
- [ASTRA_STAGE2B_FRONTIER_SYNTHESIS.md](ASTRA_STAGE2B_FRONTIER_SYNTHESIS.md) `952842cb9904fe249f7b7a774eeecf9fca634db9b7e1809cc0edf208a9c8faa3`
- [verify_peer1224_astra_stage2b.py](verify_peer1224_astra_stage2b.py) `d6ac998359759648b4cdce0c421f3909f26954c8874e35987a2475abba90ec25`
- [verify_peer1224_astra_stage2b.out](verify_peer1224_astra_stage2b.out) `2dac6a62debaba3130e2be97620b3f33b3d0ce7b58e28dcf09ec8aef873569fd`
- 3× `-I -B` parity and both alternate modes `2dac6a62debaba3130e2be97620b3f33b3d0ce7b58e28dcf09ec8aef873569fd`

## Six new findings relative to the reviewed corpus and peer notes · zero N2 claims
1. A3 · Initialized L6 global scales changed 1,536 W8A8 and 892 Q1.15 prefix logits. Row scales changed zero on that fixture.
2. B1 · Unit-ball corner interpolation forces balanced gates in this family. Hard writes retain 80.66% of eight bindings in expectation with 16 uniform orthogonal labels.
3. D1 · Exact axial recovery from the zero-padded 4:1 stencil requires degree 20 on 6×6 and 35 on 8×8.
4. E1 · Reversing the replay pole at fixed magnitude moves optimal ridge from 5/7 to 5/3. Matched correlations give 1.
5. E2 · Two-coordinate complex conjugation preserves real orientation yet costs 8 under a fixed complex structure versus 0 unrestricted.
6. E3 · Five signed views give a clipped proxy of 2, pooled optimum 8/5 and first-view error 0.

## Top five next builds in order · Stage-1 gates in section 8
1. CrystalSpinor v2 / SiliQuant — isolate activation scales and rescore causal prefixes.
2. CrystalSpinor v2 — test balanced writes against amplitude-scaled delta on repeated labels.
3. Dory-2.0 / CrystalSpec v7 — schedule proposals with Fisher tension, residual sampling and target-state replay.
4. Dory-2.0 / kernels — benchmark matched-weight GDP affine WY against virtual 3T with exact rollback.
5. SiliQuant — calibrate ridge on transported covariance and test held-out replay risk.
