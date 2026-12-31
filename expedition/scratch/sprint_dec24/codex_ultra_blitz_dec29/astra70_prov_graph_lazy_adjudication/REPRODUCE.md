# Replaying the provenance experiment

## Verify this run on CPU

From this directory use the same offline CPython 3.12 environment. The archived studies, the local tokenizer and the guard source must still be present. The CPU audit uses no accelerator and loads no model weights.

```sh
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 RAYON_NUM_THREADS=2
py="$HOME/.venvs/aletheia-gpu/bin/python3"
sha256sum -c SHA256SUMS.txt
"$py" -I -B mutate_astra70.py
"$py" -I -B verify_astra70.py
```

The verifier checks the preregistered code and historical inputs, reconstructs the original sequences, rebuilds all candidate sets and model inputs, checks the exact selected-label log likelihoods against the saved logits and log normalizer, and derives the winners. It independently replays the annotated ledger effects, checks the historical controls, recomputes metrics and integrates the board trace. It cannot authenticate a physical sensor or recreate the neural computation from its saved outputs. The original GPU observations are the evidence for those steps.

The verifier reads the manifest directly and requires full coverage of top-level release files. The manifest excludes itself, the externally maintained session log and transient cache directories. The shell checksum command is a separate integrity check. The hash list is local and unsigned.

## Inputs

The resolved historical roots are relative to this directory.

- `../kernels103_graph_intelligence/astra67_sparse_nli_gate` supplies the T1, T2 and T3 generator, archived outputs and per-query baselines. Its imports point to the neighboring 64 and 66 studies.
- `../astra58_gpu_prompt_cascade_512k` supplies the locked OOD clean branch, original CPU ledger, token counts, extraction recipe, clause proposals, serving token hashes and model metadata. The per-query eager comparator is the hybrid probe and prompt system in the archived trial table.
- The frozen checkpoint is the local Instruct snapshot identified in `PREREGISTRATION.json`. The Python environment here provided torch 2.15.0, transformers 5.24.0, tokenizers 0.23.3 and numpy 2.5.5. The installed historical meter uses a local NVML binding. The recorded hashes and exact pointer reconstruction checks take precedence over version labels.

The real filler prose comes from the archived WikiText-2 test split, adapted from Wikipedia contributors by the WikiText curators and the original study. See [source notes](../astra58_gpu_prompt_cascade_512k/DATA.md) and [contributor history links](../astra58_gpu_prompt_cascade_512k/inputs/PROSE_SOURCES.csv). The new assignments and framing sentences are synthetic. No new external corpus was fetched.

## Rebuild procedure

Keep this release immutable. A fresh reproduction requires a separate clean working copy with the same relative historical layout. Copy the brief, Python sources, guard script and the existing three seal files into that copy. These are the exact seal files needed for this run.

- `PREREGISTRATION.json`
- `PREREGISTRATION.sha256`
- `LOCK.json`

The original preregistration command was `"$py" -I -B register70.py` before any GPU access. Running it again would generate a new timestamp and a different hash. The verifier pins the original design digest. The only GPU entry point is `./guard70.sh`. It will refuse to start over an already opened test. Its guard checks and all timeout and offline settings are part of the seal. Do not invoke the worker directly.

With a successful fresh run, or when rebuilding derived evidence in a copy that includes the raw outputs, run the following CPU steps.

```sh
"$py" -I -B results70.py
"$py" -I -B diagnose70.py
"$py" -I -B mutate_astra70.py --record
"$py" -I -B parity70.py
```

The parity driver executes the mutation replay and the independent core verifier in normal, optimized and warnings-as-errors modes. Core verification omits the final prose, parity receipt and manifest to avoid a self-reference. Once the report and draft reflect the new observations, `"$py" -I -B parity70.py --manifest` builds and checks the manifest. Run the full CPU audit above to close the release. Timing, energy, allocator peaks and wall-clock fields are run-specific.

## Audit map

- `OUTPUTS.json.gz` holds one record per stream. Query traces include the BPE input digest, offsets, choices, FP32 logits, FP64 full-vocabulary log normalizer, log probabilities, chosen output and lookup timing for each forward pass. The marker `[-4096]` identifies the raw suffix. No teacher-forced explanations or free generation are used.
- `DOC_*.json.gz` holds raw five-integer pointer records in the order of `doc_text(seed)`. Reconstruct the 36 pairs with `doc_cases(seed)`. The isolated last-hop diagnostic uses the true parent only in its own measurement.
- `LIVE.json` holds the five uncached stream identities and query traces. `NVML.json.gz` contains raw monotonic nanoseconds, milliwatts, board bytes and exact measurement intervals. `HARDWARE.csv` separates live ingest, live queries, grid queries and isolated diagnostic probes.
- `QUERIES.csv` is the scored population, including the two replayed controls where applicable. `BY_SUITE.csv`, `BY_HOP.csv` and `BY_CONDITION.csv` include a pooled short row. `BY_SEED.csv` also splits original input lengths. Avoid adding pooled and constituent rows.
- `CANDIDATE_AUDIT.csv` and `FRAME_AUDIT.csv` are descriptive checks made after the lock. The former records whether a target was even available, how many choices competed with it, and whether the lexical control retrieved all required clean facts. The latter pairs the framing decisions by seed and consecutive trial numbers. No diagnostic affects an inference decision.
