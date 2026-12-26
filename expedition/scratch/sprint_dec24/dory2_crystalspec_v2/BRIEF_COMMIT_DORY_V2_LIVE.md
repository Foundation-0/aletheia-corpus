# Publish Staged & Verified `ahrazzle/Dory-2.0-4B-CrystalSpec-v2` Live to Hugging Face

- **Strict `H4=0`:** Non-Claude worker (`gpt-6.2-sol`). CPU-only (`CUDA_VISIBLE_DEVICES=""`). ZERO GPU use, ZERO `lake build`.
- **Mandatory Skill Reads FIRST:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md`, `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md`, and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`.

## Context & Clarification of `WEIGHTS=0`
- The full release artifact (`V2_PARETO_W8_GAUGE`, 3.042 GiB, SHA-256 `7aebf7282e49a1d4a6a45824789180451a04009e474216f8baf4490edc226838`) is ALREADY fully staged, verified (`17/17` SHA256SUMS, `3/3` R4, `100.000 Hz` NVML, `GEN 12/12`, `8K` passkey hit/hit, `0/64` self-spec mismatch, local `apros --dupes 0/0`, `DRY_RUN_COMPLETE=PASS`) in `$HOME/hf-releases/Dory-2.0-4B-CrystalSpec-v2` (see `scratch/sprint_dec24/dory2_crystalspec_v2/PUBLISH_LIVE_RECEIPT.md`).
- PI explicitly approved LIVE public Hugging Face publication (`1) option 1`).
- The previous run held ONLY because unrelated pre-existing `2 KB - 189 KB` unit-test fixtures exist in `expedition/publish/mcproof-*` / `expedition/repos/mcproof` / `weft-loom` / `soko`. Confirm that ZERO Dory/HF-release weight files exist under `$HOME/Projects/expedition/scratch/sprint_dec24/dory2_crystalspec_v2/` and ZERO new/modified weight files were added anywhere in `$HOME/Projects/expedition/`.

## Exact Steps
1. Re-verify `$HOME/hf-releases/Dory-2.0-4B-CrystalSpec-v2` checksums (`sha256sum -c SHA256SUMS`), zero internal IDs (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#45xx`), zero `/home/` paths, root `config.json` present, upstream license (`OpenMDW-1.1` / `LICENSE`) intact, and `verify_apros_gate.py --dupes` `0/0` on `README.md`.
2. Push `$HOME/hf-releases/Dory-2.0-4B-CrystalSpec-v2` LIVE to public Hugging Face repo `ahrazzle/Dory-2.0-4B-CrystalSpec-v2` using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` or `hf` CLI (`aletheia-hf-publish` SOP-13 workflow).
3. Perform full post-upload LIVE audit against `https://huggingface.co/ahrazzle/Dory-2.0-4B-CrystalSpec-v2`:
   - Confirm `private=False`
   - Confirm root `config.json`, `model.safetensors` (matching `7aebf7282e49a1d4a6a45824789180451a04009e474216f8baf4490edc226838`), `README.md`, `LICENSE`, `SHA256SUMS`, tokenizer files are live
   - Confirm `trackDownloads` / downloads tracking metadata and card YAML tags are valid
   - Fetch the LIVE remote `README.md` from HF and run `verify_apros_gate.py --dupes` (`0/0` pass required!)
   - Confirm zero new weight files in `$HOME/Projects/expedition/`
4. Write a concise `<=25L` final receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/dory2_crystalspec_v2/PUBLISH_LIVE_FINAL_RECEIPT.md` with live URL, commit SHA, `private=False`, remote `README.md` `apros --dupes 0/0`, file count, and weight SHA-256.
