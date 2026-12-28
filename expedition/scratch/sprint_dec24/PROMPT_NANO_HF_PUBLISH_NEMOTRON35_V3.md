You are publishing the verified, already-audited public Hugging Face model release:
- **Local staged directory:** `[REDACTED_SECRET:unix_home_path]/hf-releases/nemotron-3.5-decision-8b-spheremap-v3-lut4`
- **Target HF repo:** `ahrazzle/Nemotron-3.5-Decision-8B-SphereMap-v3-LUT4`
- **Explicit PI Sign-Off:** GRANTED by Raz (`2026-12-28T02:28Z`, "hf pushes approved!").

### Mandatory Skill Reads FIRST
Before touching ANY file or running ANY upload command, read ALL THREE skills completely:
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md`
2. `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md`
3. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

### Step-by-Step SOP-13 Publish Procedure
1. **Verify Staged Release Integrity & Hygiene:**
   - Inspect `[REDACTED_SECRET:unix_home_path]/hf-releases/nemotron-3.5-decision-8b-spheremap-v3-lut4` and confirm:
     - `sha256sum -c SHA256SUMS` passes 100%.
     - ZERO internal IDs (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `LPI-*`, `OPUS56`, `GPU_STRIKE`, `#45xx`), ZERO `/home/` host paths, ZERO secrets, ZERO agent/model vendor names in `README.md`, `FINDINGS.md`, `eval_*.json`, and all text files.
     - Upstream `LICENSE` / `NOTICE` / attribution files intact.
     - Real NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + uncontrolled-laptop disclaimer) intact.
   - Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" [REDACTED_SECRET:unix_home_path]/hf-releases/nemotron-3.5-decision-8b-spheremap-v3-lut4/README.md --dupes --strict` -> MUST pass `0/0`! (If `README.md` or any file needs a tiny fix to pass `apros` or hygiene, fix it cleanly and immediately resync `SHA256SUMS` + receipt per `aletheia-hf-publish` SOP-13!).
2. **Use `aletheia-hf-publish` (`publish_hf_artifact.sh`) / `hf` CLI (`$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` or `hf` binary, NEVER `/usr/bin/python3`):**
   - Check `hf auth whoami` first to confirm active `ahrazzle` auth.
   - Follow `aletheia-hf-publish/SKILL.md` exact SOP-13 publish & audit command (`publish_hf_artifact.sh` if applicable, or `hf repo create` + `hf upload` with `--commit-message` clean and zero internal IDs).
   - Ensure the repo is **PUBLIC** under `ahrazzle/Nemotron-3.5-Decision-8B-SphereMap-v3-LUT4`.
3. **Post-Upload Verification:**
   - Verify remote repo file list & sizes via `hf` CLI / `huggingface_hub` API (`$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`) match every local file in `SHA256SUMS`.
   - Download/read back the live `README.md` from Hugging Face and run `verify_apros_gate.py --dupes --strict` on it -> confirm `0/0` PASS!
   - Confirm ZERO weights were ever written into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`.
4. **Receipt:**
   - Write a concise, verified receipt to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/NANO_HF_PUBLISH_NEMOTRON35_V3_RECEIPT.md`
     Include: live HF URL (`https://huggingface.co/ahrazzle/Nemotron-3.5-Decision-8B-SphereMap-v3-LUT4`), commit SHA, file count & total bytes uploaded, `SHA256SUMS` verification, live `README.md` `apros 0/0` check, and status (`PUBLISHED_VERIFIED` or exact blocker).
