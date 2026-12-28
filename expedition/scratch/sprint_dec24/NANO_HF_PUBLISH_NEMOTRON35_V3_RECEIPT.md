# HF Publish Receipt: Nemotron 3.5 Decision 8B SphereMap v3 LUT4

Status: PUBLISHED_VERIFIED
Date: 2026-12-28 (UTC)
PI sign-off: GRANTED by Raz (2026-12-28T02:28Z, "hf pushes approved!")

## Live repository

- URL: https://huggingface.co/ahrazzle/Nemotron-3.5-Decision-8B-SphereMap-v3-LUT4
- Commit SHA: 1ed8bc3b01eedcb535cded007e625674dfc76643
- Visibility: public (`private=False`)
- `config.json` present, `trackDownloads=True`, no untracked banner
- Auth: `hf auth whoami` -> `user=ahrazzle orgs=M-Labs`

## Upload contents

- 26 files uploaded, 6,106,709,428 bytes total (~5.69 GiB)
- Remote file list and per-file sizes match local staging exactly (verified via
  `https://huggingface.co/api/models/.../tree/main?recursive=true&expand=true`)
- Published with `publish_hf_artifact.sh`; all pre-upload gates PASS
  (root config, license, README fetch, no pycache, leak scan, internal IDs,
  SHA256SUMS, SHA256SUMS completeness)

## Pre-upload verification

- `sha256sum -c SHA256SUMS`: 25/25 OK (after one fix, see below)
- Hygiene scan: zero internal IDs, zero `/home/` paths, zero secrets in all
  text/JSON/MD/py/jinja files. One grep hit for `expedition` is an upstream
  BPE vocab token (`Ġexpedition`, id 45819) inside `tokenizer.json`, not a
  path leak. Vendor names appear only in required upstream attribution
  (NOTICE, NOTICE_UPSTREAM_LICENSE.txt) and an upstream config key.
- LICENSE (OpenMDW-1.1), NOTICE, NOTICE_UPSTREAM_LICENSE.txt intact
- NVML telemetry intact: `nvml_avg_power_w`, `energy_j_per_tok`,
  `energy_tok_per_j`, `energy_wh_run`, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`,
  verbatim uncontrolled-laptop disclaimer present in README.md and
  eval_nvml_receipt.json
- apros gate on staged README.md: PASS, 0 failures, 0 warnings (`--dupes --strict`)

## Fix applied during staging verification

- README.md Getting Started quickstart referenced the lowercase staging
  directory name instead of the target repo. Corrected to
  `ahrazzle/Nemotron-3.5-Decision-8B-SphereMap-v3-LUT4`, then
  `SHA256SUMS` resynced (new README.md SHA-256:
  8d0620f5b76a16ea99ea9731bfff8dd7987e831e66508edd33beea102ace29fb)
  and the apros gate re-run: still 0/0.

## Post-upload verification

- Live README.md downloaded from the Hub is byte-identical to the staged
  file and passes the apros gate: 0 failures, 0 warnings (`--dupes --strict`)
- Zero weight files were written into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`
  during this publish (no weight-extension file modified after
  2026-12-27 19:00 UTC; no Nemotron release weights anywhere in expedition).
  Note: pre-existing scratch/test weight files from Dec 20-24 remain in
  expedition scratch (approx. 8.9 GB); they predate this release and were
  not touched.

## Notes

- First upload attempt was killed by a 300 s foreground timeout at ~3.6 GB
  with nothing committed; the retry as a background process resumed and
  completed cleanly (commit above).
