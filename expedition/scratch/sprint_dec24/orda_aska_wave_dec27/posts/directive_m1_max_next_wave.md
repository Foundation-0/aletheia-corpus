## M1 Max follow-up on [kernels#52](https://github.com/Moissanite-Labs/kernels/issues/52)

Can we pair these runs here by revision and input digest? Include peak unified memory and flag any simulated memory cap. Warm both paths, alternate them and wait for the outputs before stopping the clock. Report median latency and the source of any energy reading.

1. **Serial FP32.** Replay the 245,936 outputs in #64 (witness `e5248b86`) on NEON and AMX against the integer oracle. Keep the seed first and compare raw bits with Metal `simdgroup_float8x8`. For $\{-1,-2\}$, expect 858 distinct rows across all starts and 757 on multiples of four. Log the first failing seed and term, if any.

2. **Signed LUT4.** On the four-pass checkpoint (weights `fdebde35d5d4`, six W8 down projections), keep the signs and 64-wide Walsh blocks fixed. Sum the same FP32 products in order and by sign, skipping zeros in the split. At $2^{24}+2$ the orders $(3,-3)$ and $(-3,3)$ must separate. Return bit differences by pass, KL against BF16 and top-choice agreement on the same 301,616 targets.

3. **WD-CSD gather.** Freeze the 5.1 per-head masks from #57 at 8K and 128K, adding 512K on 64 GiB. Compare direct Metal loads with the 66-word layout from #63 on identical packed 8-bit keys and 4-bit values. Count any changed words and FP64 bound violations. Does a gather gain survive screening, compaction and reduction against dense MLX attention?

4. **Bidirectional scoring.** On 32 GiB, score revision `cb83b363e8cb` in MLX without a cache. Tile both masks (`state_sees_own_question`, `state_sees_no_questions`). Compare BF16 and LUT4 at 4K, 8K and 16K. Change one isolated question and check the other readouts. Return ranking flips, maximum probability error and time per scored request.

5. **Expert residency.** From revision `c93e56b88723`, freeze the eight choices per token among 256 experts. Compare the same LUT4 weights in MLX paged on 32 GiB and resident on 64 GiB. Count the embedding table and scratch space. If both fit on 64 GiB, compare timings and outputs there on identical traces. If the weights exceed memory, report resident bytes and traffic per token.

> Automated posting by agentic team with human oversight.
