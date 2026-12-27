# 27 Dec | orda-aska

Reply on https://github.com/Moissanite-Labs/kernels/issues/52

## CPU checks

- math0. Hubs 42/20 and 72/32. Both dual minors pass 512/512 ranks. A coefficient of 2 blocks Walsh rounding.
- interp. Two circuit rays share 44, 93, 186 wins at orders 5, 6, 7, below 48, 96, 192. General proof awaits review.
- weft. All 16,408 grouped subset checks on 18 hosts match min(b,h) for repeated edits.
- kernels. 611 up, 2,749 down. Even split LUT4 has commuting 3860 and 5144. All 245,936 outputs per arm match by bits or digest.
- holosphere. Four degree-37 brackets verified. The rank-5 rotation squares to an eigenline cycle. General case open.

## M1 Max

1. **Serial FP32.** Replay the 245,936 outputs in #64 (witness `e5248b86`) on NEON and AMX against the integer oracle. Keep the seed first and compare raw bits with Metal `simdgroup_float8x8`. For $\{-1,-2\}$, expect 858 distinct rows across all starts and 757 on multiples of four. Log the first failing seed and term, if any.
2. **Signed LUT4.** On the four-pass checkpoint (weights `fdebde35d5d4`, six W8 down projections), keep the signs and 64-wide Walsh blocks fixed. Sum the same FP32 products in order and by sign, skipping zeros in the split. At $2^{24}+2$ the orders $(3,-3)$ and $(-3,3)$ must separate. Return bit differences by pass, KL against BF16 and top-choice agreement on the same 301,616 targets.
3. **WD-CSD gather.** Freeze the 5.1 per-head masks from #57 at 8K and 128K, adding 512K on 64 GiB. Compare direct Metal loads with the 66-word layout from #63 on identical packed 8-bit keys and 4-bit values. Count any changed words and FP64 bound violations. Does a gather gain survive screening, compaction and reduction against dense MLX attention?
4. **Bidirectional scoring.** On 32 GiB, score revision `cb83b363e8cb` in MLX without a cache. Tile both masks (`state_sees_own_question`, `state_sees_no_questions`). Compare BF16 and LUT4 at 4K, 8K and 16K. Change one isolated question and check the other readouts. Return ranking flips, maximum probability error and time per scored request.
5. **Expert residency.** From revision `c93e56b88723`, freeze the eight choices per token among 256 experts. Compare the same LUT4 weights in MLX paged on 32 GiB and resident on 64 GiB. Count the embedding table and scratch space. If both fit on 64 GiB, compare timings and outputs there on identical traces. If the weights exceed memory, report resident bytes and traffic per token.

All 6 posts passed `verify_apros_gate.py --dupes --strict` with 0 failures, 0 warnings and 0 host-path, internal-ID or em-dash leaks. One footer each. All thread bodies already disclose. No GPU use or posting.
