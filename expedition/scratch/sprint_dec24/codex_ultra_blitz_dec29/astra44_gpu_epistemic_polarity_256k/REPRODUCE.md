# Reproducing ASTRA-44-GPU

## Offline audit

Run these commands in this directory. Preserve its read-only ASTRA-38 and ASTRA-42 sibling trees. The CPU scripts use local standard-library modules and require CPython 3.12 or newer for math.sumprod. The recorded audit uses the system python3. GPU inference uses the separate Aletheia environment.

```bash
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1
sha256sum --check --strict --quiet SHA256SUMS
python3 -I -B verify_astra44_gpu.py
python3 -I -B mutate_astra44_gpu.py
python3 -I -B run_r4.py
```

The verifier rechecks the entire ASTRA-42 release and ASTRA-38 inputs, reconstructs tensor hashes from NPZ, regenerates the corpora, recomputes validation selection and the published tables, and compares exact canonical report and SVG bytes. It replays captured GPU records on CPU. It does not retrain a model or reproduce physical power measurements. The separate mutation script uses in-memory corruptions and explicit rejections. Local SHA-256 receipts are not externally signed timestamps.

## New GPU run

Use a fresh sibling directory, leaving this release intact. Copy only root Python, shell and CUDA sources and BRIEF_ASTRA44_GPU.md. Use the same GPU, SM86 compiler, virtual environment, parent trees and resource guard. Run `./reproduce.sh`. Each GPU worker is a separate guarded process. A failed preflight requires waiting for the host resources to become available. Do not relax the memory or GPU checks. The script stops after generating the new result tables. Check the written conclusions, especially numbers in prose and figure annotations, against new results before running `./publish.sh` for another study.

Captured data can also be rebuilt in a scratch copy of the release with `python3 -I -B rebuild.py`. This operation replaces derived tables. It should never be run against a release whose original evidence you need to preserve without a copy.

## Evidence layout

* The preregistration pins clauses.py, both parent manifests, the brief, model configuration and selection rule. SPLITS.json contains the five quarantined hashes. V files retain full fit histories, development identities, validation logits and immutable signatures. LOCK.json pins features, parameters, model choices and thresholds. TEST_OPEN.json binds the lock. Worker files use start, end and post-exit Unix nanoseconds.
* Under raw, .gz files are gzip-compressed JSON. The features in train, validation, id and ood .f32 files are contiguous little-endian 640-vectors in generator order. Probe .f32 files contain row-major weights and biases in layer order, including folded standardization. The id and ood rows contain the prompt hash, both logits, bulk write operands, native terminal event, fused action and fused assertion logit when applicable.
* L files contain one clean and, except at 32K, one poisoned branch per task. Each native event stores the byte offset, source, ordered relation chain, destination, S5 score, EPIGATE-SPAN slot and assertion logit. An empty destination means a read. Slot −2 indicates a read or veto, −1 a capacity rejection. The frozen transition is replayed across policies. The tape digest covers every copy byte and action of the fused arm.
* G files bind archive answers and first-write and shuffle variants, plus the input and output hashes of suffix interventions. X files contain independent bulk events, update trials and sampled hidden traces beginning seven bytes before the clause. P files contain supplementary fixed-frame paired interventions. These diagnostic tests do not influence fitting.
* D files contain cached graph outputs, bulk evidence, peaks and CUPTI operation traces. The power records retain monotonic nanoseconds, milliwatts, device bytes and interval endpoints. A separate meter reconstruction integrates the captured trace. The compiler transcript records static block resources. Temporary compiler caches and the outer execution transcript are excluded from SHA256SUMS.
* Seed 0 in summary CSVs denotes pooling. Empty conditional rates indicate an empty risk set. The two overlapping archive grids share all 4K prompts. When counting unique archive prompts use ARCHIVE.csv once.
