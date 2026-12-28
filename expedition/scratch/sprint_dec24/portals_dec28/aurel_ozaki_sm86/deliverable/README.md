# Split half precision projections on SM 86

This research package measures three half precision products per dot product, a sparse residual added to packed four-bit projections and a small spatial model. [Results](RESULTS.md) gives the comparisons and limitations. The package contains source and measurement records. Supply checkpoints and reference codecs separately for GPU runs.

## Recheck the records on CPU

Use Python 3.11 or newer. Run `sha256sum -c SHA256SUMS` and `python3 -I -B verify.py` in this directory before building. The verifier uses the standard library. It checks grid coverage, integrates the saved power intervals, recomputes performance ratios and checks the manifest. It cannot authenticate device readings or rerun the model from saved logits.

Run `wave.py` and `span.py` with CPU PyTorch to retrain the four arms and compute the Gaussian upper bound. Save their standard output separately to preserve the recorded results.

## Repeat the GPU work

Use a disposable working copy, CUDA 13.4, cuBLAS, NVML, PyTorch 2.15.0+cu132, NumPy, safetensors and tokenizers. Run the build and each benchmark under a resource guard on an idle SM 86 device. Allow 10 GiB free host RAM. Monitor board use and keep it below 5 GiB. Each command expects the current directory to contain these sources.


* `bash build.sh` builds the independent CUDA kernels. Run `bench.py` on the default stream. Matrix dimensions and padding follow the constraints in projection.cu. The benchmark owns all input and output buffers.

* To include the model tests, pass two directories to the build script. The first is the [four-bit experiment](https://github.com/Moissanite-Labs/kernels/tree/bb632d68558014b473de08739d5ac84ce7bb77b8/experiments/sm86_lut4_v2_real_llm_and_gauge) with src and results.

The second is the v4_turbo directory in the packed Dory release. The original local reference input hashes are in inputs.sha256. The published reference includes minor path and integer cast edits.

* Run `transfer.py REF QWEN` and `real.py REF QWEN` with that first directory and a local Qwen/Qwen2.5-1.5B-Instruct snapshot at 989aa7980e4cf806f80c7fef2b1adb7bc71aa306. Supply the original evaluation text unchanged. The model stays offline.

* Run `dory.py PACKED ORIGINAL` with the local ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4 release at 38d42c50c71f0a4b56bd292f5ecb4bbe04f9fb3c and nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16 at d6a003a0790b0bf3b9b03a3b3f9e452b4b50d5be.

All measurement scripts emit JSON lines. The samples field holds elapsed seconds and the mean of adjacent NVML board power readings in watts. A reading can span multiple polls. Board energy excludes CPU and host memory. Short intervals can reflect the preceding kernel, especially after idle. Repeated weights can stay in cache.

## Attribution

The three-product formula and the direction-sharing idea come from [WissiW/aurel](https://github.com/WissiW/aurel/tree/2b9d852e83f026798c3397abb9b5dd516ca55122) by Wissam Gaaloul. See LICENSE.aurel for its MIT notice. The projection code and the four-step linear ablation here are independent implementations.

The shipped Othello evaluator uses nonlinear gates, rank-eight ray channels and two sets of recurrent weights. The rank-twelve experiment tests a separate hypothesis.

## Additional checks

Run windows.py with the transfer arguments to resolve quality by context. Run steady.py with the Dory arguments for longer power settling. The script repeats the packed Dory test and the large batches for one synthetic shape.

Run graph.py with the path to memory.py from the [typed graph experiment](https://github.com/Moissanite-Labs/weft-loom/pull/87). It checks the target neighbourhood for each square against both composition and shortest paths.
