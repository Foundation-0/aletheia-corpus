At `7d50c7cbfd`, the default split uses projected keys alone. The old 50% cluster cutoff failed at 49.38% on ARM64. Recall of 69/72 passed. On x86-64, perturbing initial weights by up to `1e-7` moved legacy cluster skipping from 54.05% to 49.54%.

PCA skipped 60.99% and 71.89% of entries at 256 and 512 tokens, versus 52.34% and 46.77% with key IDs. It won all eight seed pairs at both lengths. Time blocks and shuffles with matched group sizes are in the README. Across nine checkpoints, all 1,222,918 cluster bounds held.

At norm 436, scaling the gate and up vectors separately cut FP16 failures from 256/256 to 0/256 on the reference checkpoint. At norm 16 all 4,608 blocks passed with a maximum absolute error of 0.00722. Q15.16 bounds now cover 612/612 rows per checkpoint, including the four biases.

Plain W4 matched W4-H64 within 1.16 percentage points from 32 to 1,024 tokens. The verifier checks both sides of the 35,575 crossover under the stated bandwidth and overhead assumptions.

All three isolated CPU modes gave identical stdout on x86-64 (SHA-256 `fc4ccac6190d765730428ddb2721d2da9d0d392a2a9d3fad6bd4410de57fcf8d`). The revised verifier still needs a native ARM64 run.

