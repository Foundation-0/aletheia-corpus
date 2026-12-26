# Bronze Dial v2.1 receipt (claude-opus-5-6, 2026-12-26)

**Outcome: the 36-row Law S2 passes G1, G2 and G3, but it does not solve full drains. That gap is proved unidentifiable from 36 rows; one extra constant closes it.**

| Gate | v2 | S2, 36 rows | S2 + w |
|---|---|---|---|
| G1, H median (186) | 0.938 % | **0.923 %** | same |
| G2, H reversals | 2/404 | **0/414** | same |
| G3, W median (843), reversals | 2.354 %, 0/829 | **1.665 %, 0/829** | 1.014 %, 0/829 |
| G3b, full-drain rows of W (288) | 5.821 % | **7.815 % FAIL** | **1.175 %** |

- Leave one N out 0.470 % median. Permutation nulls: best of 2,000 is 24.5 %, p = 0.0005. H and W were unfitted but not blind.
- G2 cause: each load delays the copies in flight by 2.25 cycles; depth 5 has no slack for it, depth 6 does. S2 overstates that gap (10 % against 3 %).
- G3 cause: a sustained sink rate, not a drain restart. Loads run at 8.5 cycles, not 4, when nothing is in flight.
- Obstruction: that event occurs in 0 of 36 rows, so Fisher I_ww = 0. No 36-row method can guarantee better than 3.57 % (median row). Minimal constant: w = 4.5 cycles per load, 18 per tile, from N=64 full drains.
- Lean: 4.37.1, **70/70 theorems, 0 warnings, 0 `sorry`**, standard axioms only, `leanchecker --fresh` exit 0. Theorems 3, 4 and 5 included.
- Header: 1,518/1,518 programs, 576/576 mutants, 64/64 tile warps conflict-free, `-Werror` clean, sm_86 compile has literal waits only.

**Corrections to the brief**
- The knee of 6 belongs to 2048-byte tiles. It is 11 at 1024 bytes and 21 at 512; both are capped at 8 by group credits.
- The XOR swizzle is conflict-free at power-of-two strides only up to 32. It needs 2 passes at stride 64 and 32 at 1024.

R4 3/3 modes identical, stdout sha256 `28799f9c788a27492352f20bc5510b6165e54415b5587fdfab6ef8c2df56876d`. GPU runs 0, pushes 0, v2 files unchanged.
