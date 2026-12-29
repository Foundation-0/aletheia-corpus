# Gemma 4 E4B IT group-scale experiment

Run `bash run.sh` from a fresh copy of the code on the original host. This regenerates the corpus, receipts and local candidate. It does not publish or stage a model. Use `sha256sum -c SHA256SUMS` to check an existing run. Use `bash verify.sh` to recompute the audit and regenerate the tests and checksums.

The input files are the local SphereMap v3 LUT4 release, the offline Google checkpoint, cached WikiText-2, GSM8K and ARC-Challenge parquet files, and the local code corpus named in `corpus.py`. Model files, calibration tokens and intermediate activations stay under `~/.cache/strike17-gemma4`. A rerun replaces those scratch files. The Python environment is `~/.venvs/aletheia-gpu`.

## How to read the results


- `protocol.md` specifies the three calibration partitions, the grid search and the matched null.

- `results/inventory.json` maps the active scale slots. `results/overlap.json` identifies the source windows and records full test overlap checks.

- `results/B1_ridge.json` and `results/B2_ridge.json` contain held-out squared errors for each projection. A null penalty in the grid means that component is disabled.

- `results/readout_*.json` contain all rounded diagonal proposals and validation scores. `results/selection.json` fixes the winner before evaluation.

- `results/audit.json` retains all arm scores. `results/evaluate_reload.json` contains the fresh process logit hashes for blocks of 128 positions. Equality of the full byte streams implies a maximum absolute difference of zero.

- `results/decode_*.json` contain time-stamped NVML board samples. The sampler and energy integrator come from the original local Gemma benchmark. Each pair uses fresh processes under the resource guard.

## Release checks

`stage.py` accepts only a passing audit and an empty destination. It uses the winner's temporary logit files to build small verification fixtures. The included model card describes this run. Update the figures from fresh receipts before packaging a new experiment.

`check_stage.sh` runs the three isolated CPU checks and guarded GPU verification. `seal_stage.sh` checks the model card and verifies the file hashes. See `results/stage_*` for this run. The original run used separate guarded jobs for the first cascade and the remaining sequential processes. The full replay wraps the same sequence in one guard.
