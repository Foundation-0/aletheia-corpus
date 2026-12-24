# Test how correlated keys affect recall in Weft

The proposed change adds a benchmark under `tools/streaming-ridge-recall/` in [Moissanite-Labs/weft](https://github.com/Moissanite-Labs/weft). It compares ways to store and retrieve values when the keys look alike. It leaves the runtime and default models unchanged.

## What the test measures

Each sequence writes 48 independent values under 48 keys, then asks for those values in random order. At a cosine similarity of 0.80, ridge and causal attention each recovered 73,728 of 73,728 held-out values across three seeds. DeltaNet recovered 12.697%. The task supplies the keys and the write slots. Learning where to write from raw text is a separate problem.

The long-context test uses the [same CPython split as the earlier byte audit](https://github.com/Moissanite-Labs/weft/pull/527). At 2,048 bytes per block, windowed attention averaged 2.312 bits per byte. Replacing the middle layer with ridge raised the cost to 2.418. Using ridge in all three layers raised it to 3.171. The recall result did not carry over to code.

At 4,096 tokens, a forward and backward pass through the ridge layer took 14.90 ms. FlashAttention took 2.30 ms on the same GPU. These timings compare the tested PyTorch implementations, including the cost of the matrix solves.

## Changes in review order

1. Add the causal ridge and square-root reference implementations with the independent CPU solver. Include both chunk sizes and all six planted errors. Show why masking the final inverse can still expose later keys.

2. Add the stream, recall and language tests. Keep the split hashes and byte counts. Package the measurement scripts with a configurable path to the required single-slot guard. Keep training data and weights out of the patch.

3. Include the measured results, power samples and checksums. Show the near-zero penalty failures and distinguish unequal scaling from rotations. Separate complete-run energy from the interrupted trial.

## Review checks

Run `python3 -I -B verify.py` and `sha256sum -c SHA256SUMS` against the archived measurements. Run the CPU tests in CI. An optional `bash replay.sh` on the guarded host writes fresh results to a sibling directory. Check every seed and the GPU release reading. Compare wall time on the same device because kernel choice affects the result.
