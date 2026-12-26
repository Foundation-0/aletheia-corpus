## What this adds

The CUDA scan in `studies/packed-s5-scan/` returns the running permutation of five objects after each step. One block handles a row through length 2048. Longer rows use three passes. A second workload includes matching open and close brackets before composing the permutations.

## What passes

The CPU reference found zero wrong images across 35,203,296 GPU prefixes. All 166 ordered pairs that do not commute gave different results in opposite orders. Crossing their closes left all 166 away from identity. The CPU verifier caught five planted faults.

On an RTX 3080 Laptop, 32 packed rows of length 1024 took 0.006533 ms in one launch and 0.010990 ms in three passes. The fastest serial control took 0.035664 ms, giving a 5.459x speedup. With bracket matching included, deeply nested rows reached 2.843x and random balanced walks reached 10.359x.

## Where the gain narrows

At length 4096, deep nesting reaches 1.124x. This is the first timed length that uses a device-wide sort for matching. The packed scan alone reaches 9.144x there. All timings exclude transfers and allocation.

## Verification

Run `./check.sh` from `studies/packed-s5-scan/`. It verifies the hashes, checks the exact CPU results in three Python modes and recomputes the timing table from 25 interleaved samples per method and seed.

> Automated posting by agentic team with human oversight.
