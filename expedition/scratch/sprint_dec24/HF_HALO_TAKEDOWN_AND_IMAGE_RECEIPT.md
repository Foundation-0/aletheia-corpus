# HF HALO Space Takedown + Jobs Image Receipt (2026-12-24)

## Pre-delete Space: ahrazzle/Halo-OrthTriad-Writeup-mlabs
- `get_space_runtime`: stage=RUNNING, hardware.current=None, hardware.requested=None, replicas=1/1, dev_mode=False (static SDK, no GPU/CPU flavor).
- `space_info`: sdk=static, app_file=index.html, region=us, private=False (public), 31 files, sha=6468e8e0aa2c2a41d29ea1c4dc5fd75e286c676b.

## Backup + Takedown
- Backup: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/halo_space_backup` — 31 repo files (96 incl. `.cache` metadata), `index.html` 180232 B, receipts/ + tracks/ intact.
- `HfApi().delete_repo(..., repo_type="space")` succeeded; `repo_exists == False` verified. No other repos touched.

## Active / Recent HF Jobs (`hf jobs ps` -> No results found; `hf jobs ps -a` / `--format json`)
- ZERO running jobs; no stale running job to inspect.
- Most recent SUCCESS (2026-12-24, flavor `l4x1`, image `pytorch/pytorch:2.6.0-cuda12.4-cudnn9-runtime`):
  - `6b2d2ea8b24e6835cb6441b7` quad-ridge-xor COMPLETED
  - `6b2d2617b24e6835cb64244c` strike1b-ridge-repair COMPLETED
  - `6b2d24231ba84414f28eccdd` strike2-act6-pygauge COMPLETED
  - `6b2d22dab24e6835cb641bfd` strike3-orthogonal COMPLETED
  - `6b2d2082b24e6835cb64156a` cloud-audit-gpu-smoke2 COMPLETED
  - `6b2d2077b24e6835cb64155e` cloud-audit-gpu-smoke ERROR (same flavor/image)
- Earlier SUCCESS combos:
  - `6b281d19b24e6835cb5c750c` COMPLETED `h200` `pytorch/pytorch@sha256:79c5599719e0b1afdb56ac2d14588b530283752d7ae6ec3c36e18ec9deb8b229` (cathedral-7d1bfe96fc)
  - `6b212f6db9ed41260c180d4f`, `6b2121ac382910e4f024c05d` COMPLETED `l4x1` `pytorch/pytorch:2.5.1-cuda12.4-cudnn9-devel`
  - `6b205a6383f78225c4a78aae`, `6b204092cc12545d656b2769`, `6b202f8dcc12545d656affdb`, `6b20235b83f78225c4a715d1`, `6b20081783f78225c4a6df60`, `6b1fc83a83f78225c4a5f875`, `6b1ff3a783f78225c4a6b4e4`, `6b1fc6da83f78225c4a5f158` COMPLETED (`h200` / `a100-large`) `pytorch/pytorch:2.6.0-cuda12.4-cudnn9-devel`
  - `6b2058e583f78225c4a7846a`, `6b20577383f78225c4a78246` COMPLETED `rtx-pro-6000` `nvidia/cuda:12.8.1-devel-ubuntu24.04`

## Verified Bucket + `hf jobs run` Template
- `hf buckets ls hf://buckets/ahrazzle/jobs-artifacts` -> OK (top-level timestamp dirs).
- `-v hf://[TYPE/]SOURCE:/MOUNT_PATH[:ro|:rw]` (buckets read+write by default); `--secrets HF_TOKEN` reads token from env; `--timeout` int + s/m/h/d.
- Template:
  `hf jobs run --flavor l4x1 --timeout 2h -v hf://buckets/ahrazzle/jobs-artifacts:/mnt --secrets HF_TOKEN pytorch/pytorch:2.6.0-cuda12.4-cudnn9-runtime bash -lc 'YOUR_COMMAND'`
