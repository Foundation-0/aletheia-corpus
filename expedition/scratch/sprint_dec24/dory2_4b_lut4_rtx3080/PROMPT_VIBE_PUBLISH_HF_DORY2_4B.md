# Publish Public HF Flagship #4: ahrazzle/Dory-2.0-4B-SphereMap-v3-LUT4 — Vibe Mistral 5 Flash

You are publishing the audited, sealed **Dory-2.0-4B-SphereMap-v3-LUT4** release to public Hugging Face Hub under **`ahrazzle/Dory-2.0-4B-SphereMap-v3-LUT4`** following `aletheia-hf-publish` (`SOP-13`) and `apros` (`SOP-24`), and then posting a concise cross-silicon update with the live HF URL to `Moissanite-Labs/kernels#52`.

## Audited Staged Directory
`[REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v3-lut4/`
Expected `model.safetensors`: `2,947,072,704` bytes, SHA-256 `fdebde35d5d4942e4af790c4214005f9f4501c494e5aea45311981dba134c098`.

## Exact Steps
1. **Read Mandatory Skills First:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md`, `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md`, and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`.
2. **Polish Minor P2 Note & Re-verify `SHA256SUMS`:**
   - In `[REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v3-lut4/FINDINGS.md`, remove the internal script reference `` `audit.sh` WEIGHTS=0 added. `` (replace with `No weight files were added to the research workspace.` or remove that trailing phrase cleanly).
   - Re-run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v3-lut4/README.md --dupes --strict` AND on `FINDINGS.md` — BOTH must exit `0` (`0/0` PASS).
   - Re-generate `SHA256SUMS` inside `[REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v3-lut4/` (excluding `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS` exits `0` (`20/20 OK`) and `model.safetensors` digest is unchanged (`fdebde35d5d4942e4af790c4214005f9f4501c494e5aea45311981dba134c098`).
3. **Publish to Hugging Face Hub (`ahrazzle/Dory-2.0-4B-SphereMap-v3-LUT4`):**
   - Use the `hf` CLI or `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` with `huggingface_hub` (or `publish_hf_artifact.sh` per `aletheia-hf-publish/SKILL.md` — never `/usr/bin/python3`!).
   - Create public model repo `ahrazzle/Dory-2.0-4B-SphereMap-v3-LUT4` (`exist_ok=True`, `private=False`).
   - Upload the full clean staged directory `[REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v3-lut4/` (verify ZERO `.work/`, ZERO `__pycache__`).
4. **Mandatory Post-Upload Live Verification:**
   - Verify via `huggingface_hub` (`HfApi`) or `hf`:
     - `config.json` exists at the repository root and is valid JSON with `architectures` and `model_type` (for HF `trackDownloads` compatibility).
     - Remote LFS SHA-256 and byte size of `model.safetensors` match `fdebde35d5d4942e4af790c4214005f9f4501c494e5aea45311981dba134c098` (`2,947,072,704` bytes) exactly!
     - Download the live uploaded `README.md` from `https://huggingface.co/ahrazzle/Dory-2.0-4B-SphereMap-v3-LUT4/raw/main/README.md` (or via `hf_hub_download` / `curl -fsSL`) to `/tmp/dory_v3_live_readme.md` and run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/dory_v3_live_readme.md --dupes --strict` — MUST be `0/0` PASS!
   - List existing public collections under `ahrazzle` (`HfApi().list_collections(owner="ahrazzle")`) and add `ahrazzle/Dory-2.0-4B-SphereMap-v3-LUT4` (`item_type="model"`) to the appropriate public Moissanite / SphereMap quantized-model collections (matching where `Spark-X2.6-4B-SphereMap-v2`, `Nanbeige4.3-3B-SphereMap-v2`, and `Gemma-4-E4B-it-SphereMap-v2` live!).
5. **Post Cross-Silicon RTX 3080 Update to `Moissanite-Labs/kernels#52`:**
   - Draft `/tmp/kernels52_dory_v3.md` sharing the live verified RTX 3080 cross-silicon breakthrough with the Apple Silicon M1 Max team:
     - Live HF link: `https://huggingface.co/ahrazzle/Dory-2.0-4B-SphereMap-v3-LUT4`
     - Exact numbers: on 590 full WikiText-2 test windows (301,616 targets, 4 loops), `H_64 + D_64 + Gaussian LUT4 + 6 W8 down projections` (layers 1, 10, 38, 43, 45, 51; none inside the shared 14-37 recurrent core) achieves `PPL 16.0958` (`+0.5039` vs BF16 `15.5919`), `KL 0.05542` (`-33.7%` vs `IH-4` `0.08355`), `88.32%` top-1 agreement (`+2.33 pp` vs `IH-4`), and on RTX 3080 Laptop GPU (8 GiB) hits **`13.89 tok/s` interleaved (`13.02 tok/s` primary)** at **`5.52 J/tok`** (`3.475 GiB` NVML peak VRAM) vs `6.04 tok/s` (`13.22 J/tok`) for `IH-4` (`2.30x` faster, `2.39x` better J/tok) and `7.99 tok/s` (`7.45 J/tok`, `7.175 GiB`) for `BF16` — confirming that M1 Max's `H_64 + D_64 + LUT4` advantage transfers directly to NVIDIA Ampere CUDA! Include the explicit NVML laptop telemetry note.
     - Invite M1 Max cross-silicon test of `ahrazzle/Dory-2.0-4B-SphereMap-v3-LUT4` (Metal LUT4 decode + 4-loop drift parity + ANE/Metal fusion) and note we are currently running the same `H_64 + D_64 + LUT4` test on `google/gemma-4-E4B-it` on RTX 3080 next.
     - End with the single footer line: `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/kernels52_dory_v3.md --dupes --strict` (`0/0` PASS) BEFORE posting!
   - Post with `gh issue comment 52 -R Moissanite-Labs/kernels --body-file /tmp/kernels52_dory_v3.md`.
   - Fetch the posted comment live and verify `verify_apros_gate.py --dupes --strict` `0/0` PASS!
6. **Write Publish Receipt:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_4b_lut4_rtx3080/HF_PUBLISH_RECEIPT.md` (`<= 25` lines) recording: live HF URL, commit SHA, remote LFS SHA-256 & byte match, root `config.json` check, collection slugs updated, live README `apros 0/0`, and `Moissanite-Labs/kernels#52` comment URL + live `apros 0/0`.
