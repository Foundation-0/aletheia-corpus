# Pair-partition search replay

The six JSON files here are intermediate CSS matrices. Their filenames use the search target and omit any upstream slug suffix. Only entries under `candidates/` are staged. Use those files for distance claims, X and Z witnesses and exact proofs.

The replay searches the six successful combinations of seed pattern and group. It does not attempt to enumerate all pair partitions. Each line of `selected.txt` gives a seed slug, an optional group decomposition, the order of the group, n, k, the target distance, w and the number of block rows per side. The remaining blocks list column and shift pairs. The exact indexing convention is included in every JSON file.

1. Recover block supports and edge pairings from the upstream seeds listed in `templates.py`. The shared columns of an X/Z block-row pair are matched in pairs with the same relative shift. Hence for each pair of columns a and b require `X_a - X_b - Z_a + Z_b = 0`. Every intersection then contributes even parity for every translated check pair.
2. Set shifts to zero on a spanning forest using row and column translations. Eliminate unit pivots over the integers and check each resulting vector against every equation. The construction works componentwise over the chosen product of cyclic groups. In particular, the order-16 lift of `110-22-8` uses the noncyclic group of orders 2 and 8 and permutation blocks for its translations.
3. Enumerate normalized coefficients until the first survivor for each pattern. The search filters repeated same-side differences and computes the CSS dimension. Targets use the frozen CSS frontier at the given length and weight caps. Shuffled elimination with seed 20261229 can reject only with a shorter logical. For each survivor a complete search below the target branches from one representative per block column using simultaneous group translation. The two final certifiers work directly on expanded matrices.
4. Each stderr line in `replay.log` records seed, order, free dimension, assignments through the cycle filter, assignments reaching a rank target and survivors selected.

Run in the Door 57 directory with the pinned checkout at `$UPSTREAM` or `.work/main`. The C11 implementation uses GCC or Clang's 128-bit scalar extension and one CPU thread.

```sh
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
mkdir -p .work
cc -O3 -std=c11 -Wall -Wextra cpm/lift.c -o .work/lift
python3 cpm/templates.py > .work/lift.jobs
.work/lift < .work/lift.jobs > .work/lift.out 2> .work/lift.log
cmp cpm/selected.txt .work/lift.out
cmp cpm/replay.log .work/lift.log
python3 cpm/export.py < .work/lift.out
```

The export step independently expands each assignment, checks commutation and requires byte equality with any existing intermediate matrix file.
