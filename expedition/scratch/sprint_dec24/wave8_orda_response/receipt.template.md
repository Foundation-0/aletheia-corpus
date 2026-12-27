# Holosphere PR 31 R2
- Pushed `COMMIT` to `feat/cdqi-post-transformer-v4`. Temporary worktree removed.
- x86-64 CPU, CUDA disabled, WEIGHTS=0. R4 `-I -B`, `-I -O -B`, `-I -B -W error` all exited 0.

- Identical stdout SHA-256 `DIGEST` (3/3). SHA256SUMS 4/4. Zero bare asserts or hygiene hits.
- 512 legacy cluster skip 54.05% to 49.54% under ±1e-7. Prior ARM64 49.38%, recall 69/72 passed. No native ARM64 rerun.

- Q15.16 612/612 per checkpoint including 4 biases, 5,508/5,508 total. Worst integer bound 16587224875/536870912, 1,060.55x headroom.
- Eight fresh seeds, 256 then 512 tokens. Cluster / entry skip rates follow.
- Time blocks 0.04% / 0.04%, 0.06% / 0.06%. Legacy 76.55% / 52.34%, 65.74% / 46.77%.

- Shuffled ID 41.50% / 13.69%, 29.07% / 4.75%. Shuffled PCA 5.11% / 5.08%, 6.03% / 6.01%.
- PCA ≤5 entries 61.04% / 60.99%, 71.91% / 71.89%. Entry wins 8/8 at both lengths. Sparse and dense 377/384, 375/384.
- Zero violations across 1,222,918 cluster checks on nine checkpoints and 256 exact trials.

- FP16 norm 436 reference 243 silent zeros + 13 NaNs to 0/256. Max absolute / relative L2 error 0.005621147262937498 / 0.0006148067963984288.
- Norm 436 all nine 2,304/2,304 to 0/2,304. Max errors 0.0065602929979498015 / 0.0006685978702470199.

- Norm 16 naive 6 overflowing sums, 1 failed output. Fixed 0/4,608. Max errors 0.0072159898725452365 / 0.0006891609374321154.
- W4 vs W4-H64 correct per 432 at 32/64/128/256/512/1024 tokens, 430/430, 430/429, 427/426, 423/424, 424/420, 420/415. No clear rotation benefit.

- Width 128, skip 1/2, efficiency 17/20, 25 µs, 300,000 B/µs. Equality 3984375/112, first win 35,575. Dense minus sparse at 35,574/35,575 equals -29/53125 and 1/6375 µs.

- [Live reply](COMMENT) matched the staged body. Disclosure already in PR body. Strict apros with duplicate checks passed 0/0 on docs, reply and live readback.
