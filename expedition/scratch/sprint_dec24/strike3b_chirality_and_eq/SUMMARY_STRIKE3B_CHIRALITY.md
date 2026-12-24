# Strike 3b | Exact obstruction PASS · Cold learning FAIL · Strict signed-path gains FAIL
Every S₅→SO(4) homomorphism kills A₅, including in fixed block products. Both faithful 4D irreps reverse orientation on odd tokens. SO(4) image size ≤2.
PASS A₅→SO(4) 60/60, S₅→O(4) 120/120 (60 each sign), both SO(5) constructions 120/120. Exact mode parity PASS and 5/5 faults caught.
Seeds 17/29/43. Each entry gives correct of 2,048 at L16 → L64 after 1,600 steps. PASS requires >95% for every seed at both lengths. ★ means 2048/2048/2048 → 2048/2048/2048.
One head, 64 words/update, 26 parameters/class. SO(5) reads its 4×4 block except exploratory “full” rows with 35 parameters/class. S₅ SO(4) uses an invalid parity-stripped control.

| Primary | Cold prefix | Cold final | Curriculum | Oracle |
|---|---|---|---|---|
| A₅ SO(4) | FAIL 41/681/29 → 40/71/34 | FAIL 42/36/40 → 36/48/28 | FAIL 36/23/36 → 37/32/45 | PASS ★ |
| A₅ O(4) | FAIL 40/36/41 → 34/43/37 | FAIL 38/37/34 → 22/30/39 | FAIL 40/30/33 → 33/38/31 | PASS ★ |
| A₅ SO(5) | FAIL 35/53/788 → 41/32/48 | FAIL 43/33/35 → 43/30/31 | FAIL 2004/305/469 → 642/41/40 | PASS ★ |
| S₅ SO(4) | FAIL 16/16/20 → 18/21/14 | FAIL 15/20/21 → 21/18/15 | FAIL 25/21/10 → 15/19/18 | FAIL 44/45/51 → 19/13/21 |
| S₅ O(4) | FAIL 27/15/14 → 22/24/19 | FAIL 15/25/22 → 9/15/21 | FAIL 12/15/12 → 23/18/18 | PASS ★ |
| S₅ SO(5) | FAIL 22/13/17 → 16/24/16 | FAIL 16/27/19 → 12/10/14 | FAIL 17/17/17 → 16/18/15 | PASS ★ |
| A₅ SO(5) full | FAIL 36/437/27 → 31/34/37 | FAIL 32/33/28 → 29/35/44 | FAIL 647/1169/2001 → 38/85/790 | PASS ★ |
| S₅ SO(5) full | FAIL 20/16/15 → 19/14/26 | FAIL 20/20/13 → 20/22/13 | FAIL 23/21/17 → 16/19/14 | PASS ★ |

| Exploratory squared Cayley | Cold σ=.12 | Cold σ=.50 | Oracle + noise | Oracle |
|---|---|---|---|---|
| A₅ SO(4) | FAIL 32/36/2048 → 43/43/2043 | FAIL 34/32/42 → 38/32/25 | PASS ★ | PASS ★ |
| A₅ O(4) | FAIL 36/1765/30 → 45/782/31 | FAIL 33/34/45 → 38/46/28 | PASS ★ | PASS ★ |
| A₅ SO(5) | FAIL 35/1608/32 → 42/308/39 | FAIL 34/42/30 → 42/37/35 | PASS ★ | PASS ★ |
| S₅ SO(4) | FAIL 19/29/13 → 24/12/21 | FAIL 21/12/22 → 19/10/11 | FAIL 35/20/31 → 16/19/17 | FAIL 29/30/27 → 14/26/26 |
| S₅ O(4) | FAIL 15/24/26 → 21/12/14 | FAIL 17/16/16 → 24/24/14 | PASS ★ | PASS ★ |
| S₅ SO(5) | FAIL 13/13/13 → 12/19/22 | FAIL 14/16/21 → 20/18/17 | PASS ★ | PASS ★ |

Four-layer SO(4) S₅ replay FAIL. L32 → L128 per 2,048 at 400 steps was 19/16/23 → 17/17/12, after a 1,200-step restart 21/9/22 → 24/23/15.
Cold S₅ O(4) got 51/61/59 token signs wrong. S₅ SO(5) group-law RMS was 3.067/3.067/3.057 cold vs 0.014/0.013/0.013 oracle. Initial code gradients were nonzero.
Valid oracle starts passed by step 400. Only seed 43 solved cold A₅ SO(4) with squared Cayley. Optimization also limits learning. The theorem alone cannot explain the original collapse.

## Equilibrium · 512 formulas per seed · K = 8, 16, 32, 64
FP32 signed paths and cycles N64/128 at α=1 solved every case at every K. No signed setting passed all three strict increases.
Path N64 at α=.05 scored 0/0/0 → 0/0/0 → 6/6/5 → 512/512/512. Many early logits rounded to zero. FP64 signed minimum across all K, α, N and seeds was 512/512.
Planted cyclic 2-CNF, 3N clauses, separate ridge relaxation. Strict PASS at α=.05 for N64 13/5/22 → 44/49/59 → 91/84/95 → 111/102/108 and N128 0/0/1 → 3/4/4 → 17/16/14 → 18/20/20.
Path-trained Eq transfer at α=.05 passed N64 and failed N128. N64 29/26/40 → 63/56/72 → 79/75/87 → 87/78/88 and N128 0/1/1 → 3/11/7 → 12/18/16 → 14/20/16. Direct ridge solved N64 111/101/110 and N128 20/19/20. Direct Eq solved N64 87/79/88 and N128 14/20/17.
PyTorch profiler recorded CUDA events. ncu and nsys absent. Driver counters admin-only. No DRAM claim.
## Local RTX 3080 Laptop · K-06 · WEIGHTS=0
Guarded seconds in scan / hard / depth / chart / precision / full order were 65.637, 11.360, 174.432, 34.516, 17.999, 13.723.
NVML energy J 3049.633, 391.684, 13284.798, 2271.991, 815.443, 759.451 and mean W 47.71, 32.42, 76.06, 66.25, 46.26, 55.88.
Sampled peak 1123.19 MiB. Last release 2 MiB. Guarded total 317.667 s. See METHODS.md and raw JSON for all steps.
