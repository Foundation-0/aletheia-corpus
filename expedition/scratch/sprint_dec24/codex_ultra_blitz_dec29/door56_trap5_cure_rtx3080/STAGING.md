# Staging and reproducibility

The working directory is the record of this run. Use the manifest as an explicit allowlist. It excludes the environment's live conversation log, the local dependency cache, virtual environments, hardware identifiers beyond the model name, and copies of the source corpus. No weights are needed. No external publication or git operation is part of this experiment.

## Audit the record

From this directory, first run the following commands.

```bash
sha256sum -c PREREGISTRATION.sha256
sha256sum -c SHA256SUMS
```

The offline verification uses the pinned local corpus at `/usr/share/doc/rclone/MANUAL.txt` and the NVIDIA binding in `.deps` only for file hashes. It imports neither the binding nor the training code. On a clean staging host, restore the same manual from the local corpus archive and install the exact binding from the local uv cache if absent.

```bash
uv pip install --offline --no-deps --target .deps \
  --python "$HOME/.venvs/aletheia-gpu/bin/python3" nvidia-ml-py==13.620.70
./r4.sh
sha256sum -c SHA256SUMS
```

The manual SHA-256 is `e96d4d47227520cbde3e1d799ce562ba88a78866aa201ab37e0cf44a317cd4c9`. The sealed training code also checks the dependency hash. The guard and GPU Python environment are external host prerequisites. The SHA-256 seal records local consistency and chronology. It has no external timestamp authority.

The first R4 pass checks rational witnesses, raw records, raw NVML readings and mutation cases. It creates `results/validation_r4.txt`. The aggregator then derives all CSVs and the summary. A second three-mode pass checks those projections and rederives every gate independently, recording the comparison in `R4.txt`. This order avoids requiring a summary to validate its own verification receipt. The gate decisions can include KILL even when both verifiers pass.

## Prepare a clean copy

```bash
stage=$(mktemp -d)
awk '{print $2}' SHA256SUMS | tar -cf - -T - SHA256SUMS | tar -xf - -C "$stage"
(cd "$stage" && sha256sum -c SHA256SUMS)
```

## Optional fresh replication on the same hardware

Only a fresh working directory should receive a new run. Keep the original preregistration and its seal intact. A fixed wall clock does not reproduce the same step counts or exact measurements. The one-shot registration utility is included for provenance. Do not run it again for a replication.

```bash
replay=$(mktemp -d)
cp PREREGISTRATION.json PREREGISTRATION.sha256 *.py spec_?.json run_guarded.sh r4.sh "$replay/"
cd "$replay"
uv pip install --offline --no-deps --target .deps \
  --python "$HOME/.venvs/aletheia-gpu/bin/python3" nvidia-ml-py==13.620.70
./run_guarded.sh
./r4.sh
```

The launcher enforces the host guard, GPU idle check, 12 GiB host reserve, 900 s timeout, isolated GPU interpreter and post-exit memory check. It refuses an existing raw directory. Training uses CUDA device 0 and the 0.70 allocator limit. Review `results/guard.log`, `results/teardown.json`, `results/post_mib.txt` and the new summary before making any claims for a replication. Do not run Lean alongside the campaign.
