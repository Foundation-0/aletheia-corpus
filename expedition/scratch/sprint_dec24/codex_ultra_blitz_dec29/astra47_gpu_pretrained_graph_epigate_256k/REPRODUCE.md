# Reproducing ASTRA-47

Keep the ASTRA-38 inputs and ASTRA-44 directory as siblings. Both model revisions in PREREGISTRATION.json must be in the local Hugging Face cache. The system interpreter here is CPython 3.14, with math.sumprod. The scripts import local standard-library modules explicitly under isolated mode.

## Checking the existing release

```bash
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1
sha256sum --check --strict --quiet SHA256SUMS
python3 -I -B verify_astra47_gpu.py
python3 -I -B mutate_astra47_gpu.py
```

The verifier checks the local SHA-256 inventory, reselection on validation, exact ASCII BPE lengths, source and checkpoint digests, regenerated historical prompts and inputs, paired results, transition traces, selected hidden features, and NVML integration. The mutation script injects corruptions in memory. Run each script again with `-I -O -B` and `-I -B -W error` to repeat the other modes in R4.json. The captured R4 outputs must match exactly. No CUDA driver call or third-party package is required by either script.

## New measurements

Create a fresh sibling directory with the root Python, CUDA and shell sources and BRIEF_ASTRA47_GPU.md. Preserve the sibling paths. Use the same RTX 3080 Laptop GPU, compiler, GPU virtual environment, resource guard and offline cache. Run `./reproduce.sh`. It creates new seals, measurements, derived tables, figure and offline checks. It does not regenerate the interpretive report. Do not copy the old report as evidence of new measurements. All GPU jobs are serial. Compilation and lengths47.py are CPU-only. The latter uses the local tokenizer runtime. The full-KV search intentionally catches CUDA allocation failures and can take several minutes. The host guard is never relaxed.

## Data layout

- Each checkpoint receipt hashes the sorted parameter names followed by a NUL separator and raw contiguous BF16 bytes. The independent reader strips the checkpoint's model prefix. Tied output weights occur once.
- The raw model and seed .pt files hold only learned probes, train standardization and the Smol pointer. The .val and .logits files are little-endian float32 in pooling, head, layer, clause and class order. The .ptr arrays store 24 by 6 logits per clause.
- The old seed JSON dictionaries index the exact pre-gate clauses in the gzip event files. Stream dictionaries hold token lengths. Event records are five little-endian int64 fields for source, reversed chain in two-bit relation codes, destination, float32 margin bits and gate decision. Trial records store paired hashes, pre-edit and final packed GPU tables and terminal actions. All policies consume the same detected events.
- Each parity capture contains 80 pairs of eight clauses. The first side includes selected hidden features, projection scores, pointer logits and the first 16 clauses of raw layer-8 word features per seed. The second side contains changed-suffix events and GPU actions. No full-prefix cache is needed for serving.
- Power records contain monotonic nanoseconds, board milliwatts and used bytes with synchronized boundary samples. CUDA peak allocation and reservation are separate. Local hashes and timestamps provide change detection, not independent timestamp attestation. Compiler caches and the live outer Codex transcript are outside the release.
