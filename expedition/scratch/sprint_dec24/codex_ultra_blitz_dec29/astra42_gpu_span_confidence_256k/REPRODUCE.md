# ASTRA-42-GPU reproduction

## Verify the sealed study on CPU

Use the study directory as the working directory. Keep the sibling ASTRA-38 and ASTRA-40 trees in place and unchanged. The offline scripts use the standard library and the local Python modules. They neither import PyTorch nor execute CUDA. The original audit used CPython 3.12 from the local GPU environment.

```bash
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1
py="$HOME/.venvs/aletheia-gpu/bin/python3"
sha256sum --check --strict --quiet SHA256SUMS
"$py" -I -B verify_astra42_gpu.py
"$py" -I -B mutate_astra42_gpu.py
"$py" -I -B run_r4.py
```

The verifier recomputes selection, post-lock split diagnostics, long prompt identities, discrete replay, archive and stress controls, board integrals, serving comparisons, table files, decisions, figure and report. The independent PyTorch detector outputs were captured by the original workers. The offline scalar diagnostic starts from recorded word logits. The raw training features and gate weights are available for inspection. Neural training and inference require the separate reproduction path below.

The mutation program applies negative controls in memory. Pristine records must pass first. Only an explicit verifier rejection counts as a kill. CSV edits use the verifier's canonical byte comparator. Manifest tests include malformed entries and changed file digests. The R4 driver checks both programs in isolated, isolated optimized and isolated warnings-as-errors modes. It compares actual stdout byte strings and checks exit codes, empty stderr and the stored hashes. The release manifest excludes itself, the outer session transcript, temporary compiler caches and Python bytecode. Receipts are local and unsigned.

## Rebuild or rerun

Use a fresh sibling copy when rebuilding. The current seal identifies the current evidence. Run `./publish.sh` to rebuild products from captured evidence. It first collects the stdout receipts, then invokes both full scripts in all three modes against the sealed release. The complete CPU check can take several minutes. Running it does not require an idle GPU.

For a new GPU experiment, copy only the root Python, shell and CUDA sources, the brief and this guide to a fresh sibling directory. Leave out all results and caches. Use the same venv, CUDA compiler, SM86 board and the specified host guard. Use `./reproduce.sh`. It writes a fresh registration and new timestamps, verifies transport, fits the three replacement heads, locks, opens the test phase, and runs serialized guarded workers. The fresh study repeats a fixed protocol. Timing and power are empirical. Review the original report's textual conclusions against the new results before publishing another study.

## Evidence map

- `PREREGISTRATION.json`, `LOCK.json`, their SHA-256 receipts and `TEST_OPEN.json` fix the study order. The two parent checksum transcripts are under `raw/`. The validation-time worker entry point is in `snapshots/`. The only subsequent change was a test-phase lock check.
- `raw/Train*.gz` and `raw/V*.gz` store candidate rows. Each begins with prompt index, byte offset, label, exact-operand flag, native action and write-shape flag, followed by 26 features and five candidate scores. The validation record also has prompt hashes, frozen signatures, fit history, and validation margins. `raw/gate*.f32` contains flat little-endian FP32 weights and biases in layer order.
- `raw/L*.gz` stores long event tapes, end tables, seven-byte outputs and gate candidates before thresholding. Each event gives offset, source, relation chain, destination, score and physical slot. Slot −1 means rejected after emission and −2 means a read. A separate independent detector pass covers the first prompt per suite, seed and length. `raw/X*.gz` adds diagnostic word logits from an instrumented build on those prompt identities.
- `raw/G*.gz` stores the archive runs, first-write and shuffle counterfactuals and suffix cuts. `raw/stress.gz` stores forced and text-level challenges. `raw/timing.gz` stores long prefill measurements.
- `raw/D*.gz` contains graph outputs, independent PyTorch events, replay evidence, peaks and CUPTI device operations. Worker power JSON stores board samples and individual timed spans. Sample timestamps are monotonic nanoseconds, power is in milliwatts, and sampled board memory is in bytes. Run JSON and pre/post records document setup, source hashes, process cleanup and fresh device usage.
- `LONG.csv` has filters for all prompts, each suite, queries with two or more hops, the first 16 pairs, and a post-lock sensitivity subset excluding all five repeated pool sentences. Metrics that do not apply to the two unlimited lookup rows are zero-filled. `LONG_SEEDS.csv` keeps prompt-pair outcomes by seed and suite. `SCORES.csv` separates all eligible score support from exact-versus-prose support and includes per-prompt tail counts. `PR.csv` gives grouped validation precision and recall at every distinct observed score.
