# Reproducing ASTRA-38

## Released evidence, no GPU

Run from the release directory. All verification dependencies are in this tree or the Python standard library. The two default entry points read files without modifying the release. The first checks the inventory, CPU reconstruction, derived tables, R4 digests, SVG and report. The second repeats the in-memory mutation campaign. A nonzero exit indicates an audit failure. The R4 launcher uses three isolated Python invocations per entry point and requires identical stdout and no stderr.

```bash
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1
py="$HOME/.venvs/aletheia-gpu/bin/python3"
sha256sum -c SHA256SUMS
"$py" -I -B verify_astra38_gpu.py
"$py" -I -B mutate_astra38_gpu.py
"$py" -I -B run_r4.py
```

The release includes the archived FP32 arrays and their metadata, three compressed WikiText-2 splits, archived grid fingerprints and outputs, the fitted heads, raw CPU/GPU evidence and detector tapes. File hashes provide integrity relative to this release. They are unsigned. The offline verifier does not rerun neural networks or physically remeasure the GPU.

## Regenerating the publication from the captured runs

Use a copy to preserve the original seal. Retain the raw evidence, inputs, weights, plan, lock, test-open receipt, sources and snapshots. From the copy, run the following CPU-only sequence.

```bash
set -e
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1
py="$HOME/.venvs/aletheia-gpu/bin/python3"
sha256sum -c PREREGISTRATION.sha256 LOCK.sha256
"$py" -I -B rebuild.py
"$py" -I -B mutate_astra38_gpu.py --collect
"$py" -I -B run_r4.py --collect
"$py" -I -B seal.py
"$py" -I -B run_r4.py
sha256sum -c SHA256SUMS
```

`rebuild.py` derives the CSVs and decisions. In `FP32_ROWS.csv`, each row represents a paired 32-step rollout. The row and differing step numbers are zero-based. Blank step lists mean exact agreement. The first R4 pass collects stdout from the core verifier and the full mutation campaign under all three modes. `seal.py` calls `publication.render()` and `chart.draw()` to write the Markdown and SVG before hashing the inventory. Both renderers are libraries. The second R4 pass runs the full verifier, including checks on the rendered files, manifest and recorded receipts. The verifier emits the same stdout in both passes.

## Measurement run

Use a fresh sibling of the reference archive on the same machine with the original GPU Python environment, host guard and CUDA toolchain. Never run a new experiment over this evidence. Copy only the root Python, CUDA and shell sources, the two PREREGISTRATION files, and the files named in the preregistration's inputs map under inputs/. Leave out the test split and PREDICTIONS.csv. They are transferred after the new validation lock from ../astra34_gpu_multiscale_eq_nl5/. Run ./reproduce.sh in that fresh copy. All GPU work goes through ./guard.sh, including profiling. No worker is launched by the CPU tools. The guard checks host memory, device idleness and the sealed plan before entry. Post-process NVIDIA memory must fall to 5 MiB or less.

Use the original preregistration. register.py records its original construction from ASTRA-36 metadata and intentionally refuses to replace it. The initial training and validation workers used the source versions recorded in their run receipts. snapshots/ preserves older sources while the later streaming path was under development. The updated long-vocabulary seed is used only by names() after selection. The later scan adds continuation for aligned inference slabs. Fresh timings, telemetry, receipt timestamps and hashes will vary. The registered release report describes this particular measurement and selection outcome.

Each raw/<worker>.run.json includes the source inventory at entry, device and release counters. The corresponding power file contains board readings and timed intervals. Files with the V, E, N, A, S, D and FP prefixes contain validation, Wiki/phase, archive, dense scaling, streaming scaling, decode and arithmetic-sensitivity records. All are gzip JSON. Raw tapes store nonzero decisions and a digest over the full dense byte sequence. Timing evidence is recorded separately from audits. calibration_audit.py, quality_audit.py, long_audit.py and service_audit.py implement the four reductions used by rebuild.py. The reconstruction will stop on incompatible measurement failures rather than impute scores.

The top-level session logs, both task briefs, caches and SHA256SUMS itself are outside the inventory. All worker logs, telemetry and run receipts under raw/ are sealed.
