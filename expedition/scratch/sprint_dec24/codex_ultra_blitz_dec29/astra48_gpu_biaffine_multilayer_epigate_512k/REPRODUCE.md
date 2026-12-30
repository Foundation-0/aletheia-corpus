# ASTRA-48-GPU reproduction

## Verify the existing release

Use the system Python from this directory. The verifier and mutation harness run offline with the standard library. They import the local study modules and read the pinned sibling inputs and local checkpoint files. They do not import PyTorch, Transformers, GPU bindings or third-party Python packages. The GPU can remain hidden.

```bash
export CUDA_VISIBLE_DEVICES=""
export HF_HUB_OFFLINE=1
sha256sum --check --quiet SHA256SUMS
python3 -I -B verify_study48.py
python3 -I -O -B verify_study48.py
python3 -I -B -W error verify_study48.py
python3 -I -B mutate_study48.py
```

Keep this directory beside the following experiment directories. The current report describes this particular local release.

- `astra38_gpu_precast_pareto_64k/inputs` supplies the three compressed WikiText inputs.
- `astra44_gpu_epistemic_polarity_256k` supplies the original grammar, prose and split helper modules and corpus identities.
- `astra47_gpu_pretrained_graph_epigate_256k` supplies the report, manifest, archived SmolLM2 clause predictions, stream events and prompt-level results. The historical comparison verifies the referenced files against that manifest.
- The four revisions under `$HOME/.cache/huggingface/hub` and their file hashes are recorded in `PREREGISTRATION.json`. The verifier reads safetensors directly in chunks and checks every parameter name, type, extent and digest. It also reads the guard at `$HOME/Projects/expedition/scripts/host_resource_guard.py`.

CPU verification requires access to those files, disk bandwidth and Python 3.12 or later. It does not download missing models. Integrity checks reconstruct the selection, stimulus counts and hashes, action tapes, tables, telemetry integrals and publication artifacts. The checks assume the raw observations and the local root of trust. They cannot establish a remote trusted clock or independently measure past board power.

`run_r4.py` executes each script under all three flag sets in separate CPU-only processes. On initial recording the verifier can run before the receipt exists. The runner refuses failed subprocesses, stderr or non-identical outputs and includes the resulting receipt in the final manifest. The normal verifier requires the receipt. The mutation harness corrupts copies in memory and fails on any survivor. It never writes modified measurement files.

## New GPU experiment

A rerun allocates a real GPU and intentionally searches to a CUDA out-of-memory error. Keep all original receipts. From the release directory, make a fresh sibling with these commands.

```bash
dest="../astra48_replication_$(date +%s)"
mkdir "$dest"
cp -- *.py *.sh *.cu BRIEF_ASTRA48_GPU.md "$dest/"
cd "$dest"
./reproduce.sh
```

Use the original RTX 3080 Laptop GPU, the existing `$HOME/.venvs/aletheia-gpu/bin/python3` environment, the local model cache and an SM86-capable CUDA compiler. The release logs include the PyTorch and device identities. The optional LFM3 check reads the config with CUDA hidden, without loading weights or remote code. The CUDA ledger builds into `build/ledger48.so`. An offline NVML Python binding must be installed or available in the pinned local wheel cache.

All GPU calls go through `guard.sh`. The wrapper checks host headroom and an idle GPU, then calls the following guard with the isolated GPU interpreter as its child. The actual wrapper additionally pins the cache, GPU, thread settings and a stricter idle memory threshold. It records preflight, log, exit code, cleanup, power and fresh post-exit usage for each stage. Never launch worker modules directly or in parallel.

```bash
export HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1
export PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" \
  --exec --min-mem-gib 9 --require-gpu-idle --max-gpu-mib 6 --timeout-seconds 5400 -- \
  "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B -u worker48.py "$stage"
```

The wrapper supplies the additional environment and logging required for the illustrated command. An interrupted attempt is evidence. Keep its directory, resolve the problem and start a new replication directory. A complete clean-run verifier expects all 13 worker receipts and will reject missing or extra attempts.

1. `register48.py` hashes inputs, checks all split pairs and writes a read-only plan. The four fit workers operate in sequence. Each fit bundle contains the pointer and gate for one seed, including the Smol single-layer arm when applicable.
2. `lock48.py lock` computes validation-only selection. `lock48.py open` replays selection and records the opening. The four test workers score clauses and the two required stream grids. The generator allows structural split checks before opening. Held-out sample generation requires the opening file.
3. `live_winner` covers preregistered byte replay, unfinished cuts and capacity stress. `serve_winner` times the local and ledger paths. `full_winner` runs Flash SDPA with retained KV, catches OOM and repeats the adjacent endpoints. The post-lock `supplement_winner` worker covers the other two seeds at 512K, separately from the primary four-hop trial. It does not choose weights, modify the grid or make a new selection. The final diagnostic worker, `padding_winner`, replays the observed difference with crossed input widths. It depends on that discrepancy reproducing.
4. `publish48.py --record` regenerates canonical tables, runs the mutation harness, writes its inventory and builds the local report and figure. `run_r4.py` writes the CPU receipts and checksums. Wall times, board energy, attempt times, allocator boundaries and file hashes are run-specific. A new experiment can change scientific results. The publication script stops if central run-specific counts change. Review the interpretation in `paper48.py` and `figure48.py` before distributing a replication with different counts.

## Evidence map

- `raw/<model><seed>.pt` contains trained readouts, train statistics and layer weights. `.val.json` contains calibration logits and validation operands. `.id.json` and `.ood.json` hold scores, events and lengths. Matched octets follow the first 912 OOD rows per seed.
- `.events` contains little-endian five-int64 events in `fixtures48.textbank` order. The words encode source, packed relation chain, destination, FP32 priority bits and action. The order for actions is ASSERT, NON_ASSERT, RETRACT. A zero source means no proposal. A zero destination with a nonzero source means a query.
- `.trials.gz` stores length, trial, branch, input hash, clause count, pre-tail and final packed tables, full action hashes and explicit tail outputs for ungated and gated SPANCONF. `ledger48.py` replays a separate dictionary representation. `CROSSED.csv` is an additional CPU diagnostic using old and new Smol event streams.
- `raw/cuts.gz`, `raw/pressure.gz` and the three `raw/live*.gz` files retain separate parity evidence. Direct streams use one shared causal prefix per trial and re-encode every occurrence, including repeated filler. Each branch is counted in the direct comparison.
- `raw/*.power.json` stores monotonic nanoseconds, board milliwatts and memory bytes. Each completed interval has explicit synchronized endpoints. `SERVING.csv` reports seconds and joules per repetition. `OVERHEAD.csv` compares GATE and LOCAL on identical token sequences. `OOM.csv` includes every failed allocation attempt.
- The manifest covers source, reports, canonical tables, receipts, raw measurements, trained heads and the compiled ledger. It excludes itself, transient compiler caches and the enclosing session log.
