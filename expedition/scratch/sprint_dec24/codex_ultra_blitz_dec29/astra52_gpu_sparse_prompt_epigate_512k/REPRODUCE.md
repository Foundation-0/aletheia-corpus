# ASTRA-52 offline reproduction

Run from the study directory on the original host. The CPU verifier uses Python's standard library. It streams the local safetensors files and uses the original split sources. It does not import Torch, NVML, Transformers or a tokenizer library.

```bash
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C HF_HUB_OFFLINE=1
sha256sum --check --quiet SHA256SUMS
python3 -I -B verify_study52.py
python3 -I -B mutate_study52.py
```

Each script also runs with `-I -O -B` and `-I -B -W error`. The six subprocess receipts are in [R4_PARITY.json](R4_PARITY.json). The publisher first verifies the evidence and canonical tables before the parity receipt exists. It then adds the receipt, decisions, report, and plot, seals all release files and repeats all six runs on the complete bundle. The normal verifier requires all of them. Do not regenerate a manifest to verify a received release.

## Local dependencies

Keep the original layout beside these sibling directories.

- `astra38_gpu_precast_pareto_64k/inputs` supplies the compressed WikiText splits.
- `astra44_gpu_epistemic_polarity_256k` supplies the original grammar, prose, split generator, storage helpers and registration.
- `astra48_gpu_biaffine_multilayer_epigate_512k` supplies sealed split and model identities, the Full-KV archive, earlier linear logits and paired grid outcomes. The verifier checks the archived inputs against their manifest.
- The two Qwen snapshot directories under `$HOME/.cache/huggingface/hub` are identified by [PREREGISTRATION.json](PREREGISTRATION.json). The offline verifier reads their tokenizer JSON, model configuration and weight bytes. It also checks the original host resource guard at `$HOME/Projects/expedition/scripts/host_resource_guard.py`.

A matching system Python is recommended for deterministic CSV and random draws. The worker receipts identify the Torch build. The verifier can replay arithmetic, decisions, identities and energy integration. It cannot independently attest the physical GPU, wall clock or measured logits. The release excludes trained weights. [CLEANUP.json](CLEANUP.json) records the six digests checked against the lock before removal.

## Fresh GPU replication

A replication uses an idle RTX 3080 Laptop GPU, local CUDA compiler, NVML binding, offline model cache, and `$HOME/.venvs/aletheia-gpu/bin/python3`. Run in a fresh sibling directory to preserve these seals.

```bash
dest="../astra52_repeat_$(date +%s)"
mkdir "$dest"
cp -- *.py *.cu *.sh BRIEF_ASTRA52_GPU.md REPRODUCE.md "$dest/"
cd "$dest"
./reproduce.sh
```

The original run experienced an outer process termination during the direct byte check. The interrupted receipt and three compressed partial outputs are retained under `raw/`. That attempt failed the strict teardown test. The independently measured post-exit board usage was 2 MiB. The completed `live_retry` check uses the same lock and sources. The verifier compares every completed partial record to the corresponding retry record. A fresh replication should run `live_winner` once and requires no intentional interruption.

During the supplemental run, the launcher exited before the GPU worker. The continued log records both timed cells and a successful internal teardown. The verifier checks that record and the separate board reading. The worker process exit code is unavailable. The primary ladder ran under its launcher throughout.

Each GPU worker runs through `guard.sh` under the host resource guard with offline Hugging Face access, visible device 0 and expandable CUDA segments. The guard requires at least 9 GiB available host memory and an idle board. It records the starting and ending process memory and returns a nonzero status on failure.

The primary procedure registers, fits only on training rows, selects and locks using validation observations, then opens testing once. The optional direction classifier is an ablation even if validation disables it for serving. The post-lock 64-fact supplement pins the workload before timing. No Full-KV OOM is induced during replication. That comparison uses the archived adjacent endpoints. Timings, power, paths to external inputs and timestamps are local observations and will vary across releases.
