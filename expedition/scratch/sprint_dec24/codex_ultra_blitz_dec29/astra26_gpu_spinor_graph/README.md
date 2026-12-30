# ASTRA-26-GPU

Start with [the report](ASTRA26_GPU_REPORT.md). All data files are relative to this directory. The table marked W in TRAIN.csv is the 8,192-byte Wiki training comparison. P and Q are separate short fits for phase and graph tasks. DECODE.csv has every timed seed, batch and arm. DECODE_POOLED.csv divides summed tokens by summed duration or joules. CAPACITY.csv records the bracketing experiment.

## CPU verification

Use an interpreter with Python 3.12 and NumPy 2.5 (the recorded versions are 3.12.16 and 2.5.5). No CUDA, model downloads, network, Torch or PyArrow are required for the audit. From the extracted root run

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify_audit.py
python3 -I -B mutations.py
python3 -I -B run_r4.py
sha256sum -c SHA256SUMS
```

The last two Python programs regenerate their evidence. In the original environment `./cpu.sh` selects the requested isolated Python with CUDA hidden. The recorded audit runs compare normal, optimized and warnings-as-errors modes. Files in raw/ include all worker results, attempt logs, source receipts, post-exit board memory and timestamped NVML samples. Raw logits in the causality check are represented by content digests and maximum absolute differences. The CPU audit verifies the evidence and recomputes decisions. It cannot independently authenticate the physical instrument or recompute dense predictions without GPU retraining.

## Optional reproduction

For a fresh experiment copy the Python and shell sources, the two preregistration files, CORPUS.json, PREFIXES.json and WIKI_CLASSES.npz to an empty directory. Keep the original results intact. The original GPU environment uses PyTorch 2.15.0 with CUDA 13.2, Triton 3.9.0, PyArrow 26.0.1 and the pynvml binding fingerprinted in each receipt. The guard and virtual environment locations in guard.sh are relative to the current user's home directory. Provide the offline raw v1 parquet files in the local hub cache or use WIKITEXT2_DIR. With the specified RTX 3080 Laptop GPU and host resource guard available run

```sh
mkdir -p raw weights r4
./cpu.sh fit.py
./queue.sh P24017 P24043 P24089 W24017 W24043 W24089 Q24017 Q24043 Q24089
./queue.sh D24017 D24043 D24089 L24017 L24043 L24089
./cpu.sh package.py receipts
./cpu.sh reduce.py
./cpu.sh plot.py
./cpu.sh mutations.py
./cpu.sh run_r4.py
```

Queue entries run serially. Each GPU process is subject to the 12 GiB available RAM, idle GPU and 900 second guard. The queue waits for headroom before attempting a run. W creates temporary Wiki checkpoints for D and L. Their parameter digests must match. The checkpoint transport files are excluded from the portable audit. The measured workload uses only the fit and architecture components in the inherited models.py. Its old eager benchmark entry point is unused.

Optional corpus verification uses `./cpu.sh check_corpus.py "$WIKITEXT2_DIR"`. Running `./cpu.sh wiki_features.py "$WIKITEXT2_DIR"` in a fresh copy regenerates the masked Wiki trigger inputs and prefix digests. These preserve operand bytes and coarse classes, suppressing literal text. The CPU fit uses only short training templates. The offline replay regenerates long inputs and independently checks both graph traversals and scrambled controls. Regenerated GPU times, power, allocation limits and learned results can vary.
