# ASTRA-40 reproduction

## Audit the sealed evidence

Use the study directory as the working directory. Keep the sibling ASTRA-38 archive in place for read-only transport, checkpoint metadata, text and historical controls. The CPU path uses only the Python standard library and local modules. The GPU environment's Python version also reproduces the exact floating-point formatting and deterministic prompt sampling.

```bash
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1
py="$HOME/.venvs/aletheia-gpu/bin/python3"
sha256sum --check --strict --quiet SHA256SUMS
"$py" -I -B verify_astra40_gpu.py
"$py" -I -B mutate_astra40_gpu.py
"$py" -I -B run_r4.py
```

The last command runs both programs in the three modes and checks that stdout is identical, stderr empty and the stored digests correct. The verifier rebuilds the tables from raw evidence, validates the manifest and renders the SVG and Markdown in memory. It does not run neural inference or sample power. The mutator tests raw semantic checks, exact CSV comparisons and the closed manifest in memory. Each original fixture has to pass before a mutation can count. The inventory covers sources, raw evidence, executable library, products, receipts and documentation. It excludes the manifest itself, the changing external session log and transient local compiler caches. These hashes are unsigned.

## Regenerate the release

In a fresh sibling copy with the same relative access to the archive, `./publish.sh` regenerates CPU products from captured evidence. Published hashes and receipts refer to a particular run. The script first collects R4 digests with the verifier's CPU reconstruction path, then checks the identical output again on the full sealed release. The GPU sources that produced these data are checked against worker receipts. The validation-time storage helper is kept in `snapshots/` because the read/check helpers were added after validation.

For a new GPU run, copy only the root Python and shell sources, CUDA source, brief, `REPRODUCE.md`, `SUPPLEMENT.md` and its checksum into a clean sibling study directory. Leave the original and the archive untouched. Run `./reproduce.sh`. It expects the specified GPU venv, host guard, CUDA compiler and an idle SM86 board with 8 GiB. It collects new timestamps, timings, output hashes and power samples. This is a repeat of a fixed study design. The publication text describes the original findings and needs editorial review if new decisions change. No job trains or updates any checkpoint.

## Evidence layout

- `raw/V*.gz` contains validation actions. `LOCK.json` contains all candidates and eligibility, and `TEST_OPEN.json` records the subsequent test mount.
- `raw/L*.gz` records the full prompt's nonzero tape, the dense tape hash, exact emitted operands with byte offsets, native margins, chosen slots, final table and seven output bytes for every reader. Slot −1 denotes a rejected write and −2 a read. The first prompt of every suite also carries independently detected PyTorch events.
- `raw/D*.gz` contains captured greedy bytes, copy/action traces, independent reference evidence, hashes and per-kernel CUPTI timings. The cell's NVML intervals reside in the corresponding worker power JSON. Timed graph operation counts exclude all profiling.
- `raw/G*.gz` covers archive prompts, events, first-write and shuffled counterfactuals, and suffix causality. `raw/stress.gz` contains text probes and interventions. `raw/A*.gz` holds the additional dense control. `raw/timing.gz` holds five synchronized samples per prefill cell.
- Worker JSON and pre/post receipts support independent quadrature and serial resource checks. The worker's allocator peak field refers to the last PyTorch reset interval. The sampled NVML peak covers the whole monitored worker. The timing and serving CSVs use individual measured live-allocation peaks. All energy is board energy during the specified intervals. It excludes CPU energy.
