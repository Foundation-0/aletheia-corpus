# ASTRA-6 experiment bundle

Start with [the report](ASTRA06_BRAID23_LFM3_GPU_REPORT.md). The kernels handoff is under [kernel](kernel/README.md). The observer and compact birth experiments are in [receivers.py](receivers.py) and [birth.py](birth.py). This bundle contains no LFM3 checkpoint. Receiver files are independent fits on calibration activations. The study plans include the exact evaluation token IDs.

## Verify on CPU

Run from the bundle directory.

```bash
sha256sum -c SHA256SUMS
python3 -I -B verify_astra06_braid23.py
python3 -I -O -B verify_astra06_braid23.py
python3 -I -B -W error verify_astra06_braid23.py
```

The verifier checks the original sealed receipts. Replaying NVML measurements yields new hashes. To repeat work, keep the original bundle read-only and use a new working copy. The original raw data and models live outside the bundle. Paths in the preregistration are relative to the home directory. The provenance reconstruction and upstream gate replay also expect the sibling T⁰ directories under sprint_dec24. The stdlib certificate itself needs only the supplied bundle.

## Reproduce on the original host

Use a fresh working copy with an empty `receipts` directory and no `.cold` temporary files. Retain the frozen registration and plans. No registration rewrite is needed. Check available disk for at least 2 GB of temporary logits. The CUDA environment used PyTorch 2.15.0+cu132, Transformers 5.24.0 and Triton 3.9.0.

```bash
env CUDA_VISIBLE_DEVICES='' HF_HUB_OFFLINE=1 "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B prepare.py
./guard.sh bench_kernel.py > receipts/kernel.log 2>&1
./run_studies.sh python arabic wiki
./run_extra.sh
python3 -I -B lineage_receipt.py
python3 -I -B tables.py
```

The K-06 wrapper checks for lake and leanchecker before each admission. The Python harness repeats that check immediately before CUDA initialization. The wrapper sets the offline and allocator environment, passes the required idle and RAM checks to the host guard, and verifies post-exit memory. Raw power samples are integer triples of monotonic nanoseconds, milliwatts and used bytes. Study warm runs score test outputs and write temporary blocks. Cold runs reload separately and compare every logit. The launcher deletes the blocks only after matching digests and zero maximum error. To run the CPU patch checks on the original host, use `kernel/check_patch.sh`.

The script `register.py` documents the original one-time freeze and refuses to overwrite it. The grading script `run_r4.sh` records three verifier modes. `TELEMETRY.sha256` binds the nine GPU JSON receipts and `SHA256SUMS` covers the deliverable, excluding itself, temporary logits and the external live session log.

Only the absolute home-directory prefix in captured warning messages was replaced with `$HOME/` for portability. Raw GPU JSON receipts are unmodified. The handoff archive contains the payload and an internal checksum manifest. The workspace manifest also covers the archive.
