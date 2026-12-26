# Dory-2.0-4B CrystalSpec v7, Stage 2B

Run `bash verify.sh` for the isolated CPU tests. Run `bash run_stage2b.sh` for the full local experiment. A phase name such as `parallel` selects a single guarded rerun. After a partial rerun, rebuild the decisions with `python3 -I -B finalize.py`. The runner needs the local Stage-1B release, cached BF16 shards and C4, and the sibling Stage 2, Stage-1A, Stage-1B and fused engine sources. It never writes a checkpoint.

## Verification

Each cycle starts with one pending token. A1 finds a previous occurrence of the last two tokens, preferring the longest matching suffix. It copies successors and falls back to a one-token match or the mode. A2 probes the same pending token with two loops on a pair miss, discards that state and extends its first prediction with A1. Both policies incur real host overhead. The timed loop includes all drafting and rollback.

A single captured graph consumes the pending token followed by K proposals. Each row predicts the **next** token. The first rejection emits the corresponding target prediction. Accepting all K proposals earns one bonus prediction. A fixed generation cap may truncate either case. With N emitted tokens, the next state includes N inputs, so the zero-based snapshot is N−1. The last prediction remains pending. Only positions before the updated KV cursor are live. Every subsequent write overwrites stale rows before use.

A diagnostic run found different cuBLAS results for the BF16 adapter down and state-update matrix products. These auxiliary products use independent row launches within the same graph. The batched W4/W8 kernels share dense loads while retaining the sequential accumulation order. Compaction is independent per row so a future sparse activation cannot change an earlier summation order. Attention writes the new keys and values first, folds earlier rows into the same past splits as sequential decode and scores the current row separately. This specialization requires per-loop KV and committed writes. The prefix audit compares logits, FP32 GDP, convolution state and every live key and value byte after each of 3 + 4 + 5 steps.

Each prompt generates 48 IDs including the prefill prediction. Fixed throughput uses 188 timed decode tokens. Repeat/code adds a repeated code suffix to counting and Fibonacci. Diverse adds an 80-token WT2 excerpt to both reasoning prompts. Both groups use 141 timed tokens. The control comparison pools the opening and closing sequential runs. NVML energy includes prefill. The temperature and VRAM maxima are phase-wide.

## Compact quality

The reference uses the shipped adapted mixed-precision model. Fresh arms use the original BF16 snapshot. The optional W8 head is per output row and the embedding remains BF16. W4 groups use an integer zero point. The inverse channel transform is applied before the optional per-token activation rounding. Calibration includes each visit to the tied layers. The corpus digest identifies the sampled token sequences and every evaluation window is screened for 16-token overlaps.

The 164.7M conditioning, seam and state-update matrix parameters are distributed across several modules. The 24 repeated layers also contain 1.432B mixer matrix parameters. Q3 protects the first set at W8. The additional recurrent diagnostic protects both sets. Payload includes the exact safetensors header, scales and zero points. The serialized byte stream goes directly to SHA-256. Quality evaluation unpacks matrices into BF16 at runtime and has a different memory profile from fused decoding.

The verdict contains the individual 48-ID traces, proposal and target rows, timings, telemetry, precision ledgers, seven PPL measurements per mode, A3 differences, cleanup evidence and source hashes. Generation uses Stage-1B weights. No decode rate is attributed to a new quantization.
