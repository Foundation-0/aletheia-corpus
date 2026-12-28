# Packed projections and cached decoding

## Projection grid

Design {best} won on the geometric mean of the ratios to the faster dense API across the 50 primary cells. A scored {sel[ratios][A]:.5f} and B scored {sel[ratios][B]:.5f}. Each method ran on all integer batches from 1 through 16. The selection and win counts use batches 1, 2, 4, 8 and 16.

The difference between A and B is under half a percent on this aggregate. The winner changes with shape. One sweep cannot resolve a stable advantage of that size. The decoder tables retain the first design alongside the selected design.

{grid}

{targets}

Each range spans five shapes. First loss means the smallest measured batch at which the method tied or lost to the faster dense API. A later win can occur. The shape order is 4096 × 4096, 4096 × 11008, 11008 × 4096, 4096 × 14336 and 14336 × 4096, in output by input order.

A warp processes one output row. Each lane loads 32 codes in a 128 bit transaction. A uses a 1,024 byte table of half precision pairs for scalar bytes and a second table for polar pairs. B shuffles the scalar levels from lanes 0 through 15. Incomplete warps supply zero contributions for unused lanes while keeping all sources available. Both designs accumulate in single precision.

The earlier lookup path uses a shared scalar table and global polar pairs. All three lookup paths use the same rounded panel entries. The scalar timing path fits the unrotated scalar levels alone. The dense paths use half precision weights reconstructed from the adaptive packet. The direct matrix API uses single precision accumulation. The other path invokes the framework linear operator.

The fixture repeats 64 rows and tiles a seeded 512 column Gaussian block across the input width. Activations use independent half precision normal draws. A separate CPU loop follows the lane order and reduction tree.

Each packed path matched every output bit. Maximum per-vector relative errors against double precision reconstruction and accumulation were {l2:.9g} in L2 and {linf:.9g} in the infinity norm. The precision gate applies to packed outputs before the half precision cast.

Times are medians of 96 device event pairs after 20 warmups. The input transform is timed. A 32 MiB read and write pass precedes each flushed observation on a device with 4 MiB of last level cache. Event time excludes eviction. Energy includes eviction. Effective bandwidth counts the payload, group headers, input and output once. Internal reads, workspace and cache traffic can differ.

The final build used 42 and 40 registers per thread at B1 for A and B, then 94 and 64 at B16. Neither spilled. Performance counter access failed with code 35 at B1 and B4. Timings do not distinguish instruction latency, shared memory conflicts or memory stalls. The first sweep stalled on a partial warp. Its data were discarded and the corrected grid ran in five separate processes.

## Decoder quality

{quality}

Eight disjoint 512 input token blocks predict 4,096 next tokens with a fresh context per block. The text covers river measurements, approximation, streaming statistics and interval search. It was written separately from the fitting fixtures. Training set membership is unknown. No chat template, padding or added special tokens enter the score.

The decoder uses 28 blocks, a width of 1,536, 12 query heads, two key and value heads and a tied vocabulary matrix. Both the input embedding and vocabulary projection stay in FP16. Packed runs replace all 196 query, key, value, output, gate, up and down matrices. Biases and normalisation weights stay in FP16.

The weights column counts the tied matrix once. Aux counts the shared tables and signs in bytes.

Each group has 64 weights and a 16 bit header for a total of 4.25 bits per weight. Adaptive fitting chooses scalar or polar coding with or without a signed Walsh transform. Three gain updates precede final assignment.

NF4 uses the standard 16 levels and an absolute maximum scale. Its scalar lookup retains full single precision levels. Uniform uses signed integers from −7 to 7 and a maximum divided by seven. Scales in these two baselines use half precision.

Perplexity exponentiates mean negative log likelihood. KL averages the full vocabulary divergence from the dense teacher in nats. Log probabilities are computed in double precision. Top 1 compares argmax tokens. Top 5 divides the total intersection count by 20,480. Hit measures teacher winners inside the candidate top five.

## Greedy generation

Design B beat the dense graph at batch one by 33% to 36% and lost about 4% at batch four. Eager B lost all four cases. Design A gave higher graph throughput on all four prompts and the same greedy tokens as B. For this decoder, A is the stronger graph choice despite B winning the projection aggregate.

At batch one and prompt length 128, B spent 10.03 ms of an instrumented eager step on transformer projections and 4.12 ms on attention and cache operations. The complete replayed step took about 8.59 ms. Eager event intervals include time waiting for work. They cannot be interpreted as pure kernel durations.

{decode_table}

Each run produces 64 new tokens per sequence with a real key and value cache. The prefix through the penultimate prompt token is outside the window. The last prompt token starts the timed loop. The loop records every output on the device and synchronises at the end. Rates count tokens across all sequences. Both speed and efficiency ratios use the same batch, prompt length and execution mode in FP16.

The cache reserves 28 × 2 × B × 2 × (prompt + 64) × 128 half values. It uses 5.25, 15.75, 21 and 63 MiB for the four cases in table order. The decode file includes exact byte counts, event milliseconds per token, wall time, power and energy, board memory and sequence digests. Eager and graph runs produced identical token sequences within each arm.

Projection shares come from four extra eager steps with device events around the seven projections in each block. Attention includes rotary encoding and cache updates. Other time includes normalisation, activation functions, residuals, token selection and launch gaps. The vocabulary head is separate.

Host submission overlaps device execution. The graph comparison measures the combined cost of replay and reduced dispatch, without assigning that difference entirely to the interpreter.

## Streaming fidelity

{family}

The larger checkpoint has 52 blocks with full attention, linear attention and feedforward layers. A 24 block recurrent region sits between 14 input and 14 output blocks. The sample takes the first, middle and last occurrence of each projection family, including adapters, and adds global loop matrices and the vocabulary head. Matrices stream in 128 row slices.

W and Y give relative Frobenius error in weights and outputs. Cosine averages over 128 input vectors, then over matrices. Each matrix has equal weight.

The input bank comes from normalised token embeddings of this checkpoint. Orthogonal row mixing preserves the uncentred second moment. Narrow inputs crop columns. Wide inputs concatenate shifted copies. These inputs approximate activation statistics. They cannot establish fidelity under recurrent decoding.

Adaptive coding had the lowest output error on 64 of 65 matrices. For the last adapter gate, NF4 reached 0.085495 against 0.087539 for adaptive coding. The blueprint records this exception and keeps embeddings, the head and small nonprojection parameters at source precision. The v3 reference uses rotated scalar groups with a half precision gain.

## Exit tests

{stop}

The first four prompts supply calibration and the last four supply evaluation. Each has 128 positions. The vocabulary head follows final normalisation at each block. The oracle requires the current top two margin to exceed twice the maximum absolute change to the final logits. This certificate uses the complete forward pass. Zero flips with zero blocks skipped provides no acceleration.

The calibrated rule multiplies relative residual norm by the largest observed ratio of logit drift to residual norm at that layer on calibration prompts. The residual and entropy rules require values strictly below the smallest calibration error value at that layer. All three are empirical. Every rule falls back to the final block. Savings divide skipped blocks by 14,336 possible blocks on the test split.

## Retrieval under a change of basis

{retrieval}

The final block supplied 4,096 residual vectors of width 1,536. The uncentred spectrum gives a participation ratio of 2.776 and needs 894 directions for 99% of squared singular value mass. After centring the values are 20.216 and 1,120. Both complete spectra are in the results.

Each of five random orthogonal transforms acts on the same 128 keys. Keys come from distinct token identities in positions 2048 through 4095. Cosine retrieval returns their associated indices. Queries use the same states after transformation. The test isolates alignment and does not assess paraphrase retrieval.

The paired probes occupy the first N positions. With noiseless orthogonal data, sign corrected complete QR bases give a zero residual Procrustes solution. Each probe count has a fresh completion. The unconstrained complement makes the small sample solution nonunique.

The shared frame assumes both peers know corresponding axes, including transport through the transform. Its zero probe count assumes prior coordination.

The first tested count with perfect top one retrieval was 1,024. At 512, all keys reached the top five but 13 missed the first position. The dominant direction alone says little about exact retrieval. The experiment leaves the interval between 512 and 1,024 unresolved.

## Measurement limits

Stage records include setup, fitting and cleanup. Each decoder stage also builds its dense teacher. The decode windows isolate generation. Board power excludes the processor and system memory.

Time weighted midpoint integration uses the board sensor at a requested 10 ms polling interval. Sensor averaging and warmup can bias short windows, especially the first method. Primary projection energy windows last at least 620 ms, with 120 ms for intermediate batches. Each decode cell has one timed sequence.

The power traces support independent integration. Stage units count measured vectors for projections, generated tokens for decoding, matrix and codec input vectors for fidelity, and input positions for hidden state analysis. Only generation windows measure decode efficiency. Board peaks are sampled, while the allocator reports its own high water mark in bytes.

{stage_table}

The unmarked adaptive and NF4 stages use A. The suffix B identifies the selected path. Numbered stages follow the shape order above, starting at zero. The two exit columns report live allocator bytes before process exit and board memory after exit. The interrupted trial left 2 MiB on the board. Its allocator reading and full power trace are unavailable.
