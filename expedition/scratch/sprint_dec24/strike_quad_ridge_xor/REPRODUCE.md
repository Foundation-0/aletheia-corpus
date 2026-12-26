# Reproduction

Run these commands in the experiment directory. The local scripts use Python's standard library and the HF CLI. They neither import PyTorch nor load a trained model.

```sh
export CUDA_VISIBLE_DEVICES="" WEIGHTS=0
sha256sum -c SHA256SUMS
python -B report.py
sha256sum -c SHA256SUMS
```

The report reads the recorded HF events. strike1b_reference.json contains the six shuffle digests and comparable full BPB baselines extracted from Strike 1b’s lm.json. These references are used only for replication checks. It checks the source hash, corpus digests, run grid, parameter tolerance, paired order hashes, target counts, byte arithmetic and coverage of the counterfactuals. Each prefix comparison mutates the entire suffix of a trained model's input at one cut and compares every earlier logit bit for bit. A changed suffix must change at least one downstream output. The planted faults compare defective mixers with an independent FP64 token-by-token solve.

To refresh the numerical record while the original HF job is accessible, run `python -B collect.py` before regenerating the report. Collection removes the per-head scalar diagnostics printed to HF stdout. The job writes no weight files or checkpoints. The submission metadata contains the machine handle for collection. The HF hourly rate is used for a prorated estimate, independent of queue time.

To repeat the paid run, use a fresh directory containing only the four Python scripts, the Markdown protocol and proof, and strike1b_reference.json. The local input must match the two CPython 3.14 file sets exactly. The launcher checks the hashes before submission and the runner checks them again inside the container. The CLI mounts only the compressed source corpus read-only. An authenticated CLI with HF Jobs credit is needed for launch.

```sh
export CUDA_VISIBLE_DEVICES="" WEIGHTS=0
python -B submit.py
python -B submit.py --launch
python -B collect.py --status
# Once HF reports completion
python -B collect.py
python -B report.py
sha256sum -c SHA256SUMS
```

The nominal timeout is 35 minutes. The process has an additional 885-second limit. One attempt runs one script. The three-block LM uses three heads, width 192, BF16 autocast, FP32 memory and no TF32. Query and key normalization precedes RoPE. Quad concatenates the rotated unit vector with its scaled neighbor products and renormalizes. Its trainable scale starts at √32 per head. FFN widths are 896 in baselines, 992 in Quad and 704 in the hybrid. The hybrid adds a separately projected prior-chunk Quad read through a zero-initialized gate. These parameter allocations mean the LM comparison includes both the lift and the changed projection width.

Each document starts with a zero input byte. Later tiles start with the previous real byte. Targets never cross file boundaries. Padding is excluded from all BPB denominators. Each epoch uses 8,192 input positions per update with identical shuffled tiles across arms at fixed seed and length. The 2,048 and 4,096 experiments train independently. BF16 results can vary slightly across runs.
