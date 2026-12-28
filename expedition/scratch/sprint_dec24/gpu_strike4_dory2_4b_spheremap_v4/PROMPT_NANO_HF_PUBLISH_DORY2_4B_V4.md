You are publishing the verified, already-audited public Hugging Face model release:
- **Local staged directory:** `[REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v4-lut4`
- **Target HF repo:** `ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4`
- **Explicit PI Sign-Off:** GRANTED by Raz (`2026-12-28T02:28Z`, "hf pushes approved!").
- **Audit Status:** Blinded 7-gate Flash audit (`AUDIT_FLASH_GPU_STRIKE4_VERDICT.md`) verified the staged HF release 100% CLEAN & PASS (zero internal IDs, zero `/home/` paths, `apros 0/0` on `README.md` & `FINDINGS.md`, `OpenMDW-1.1` + `Apache-2.0` licenses intact, raw JSON/NVML verified).

### Mandatory Skill Reads FIRST
Before running ANY upload command, read ALL THREE skills completely:
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md`
2. `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md`
3. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

### Step-by-Step SOP-13 Publish Procedure
1. **Final Pre-Upload Verification:**
   - Run `(cd [REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v4-lut4 && sha256sum -c SHA256SUMS)` -> MUST be 100% OK!
   - Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" [REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v4-lut4/README.md --dupes --strict` -> MUST pass `0/0`!
   - Verify ZERO internal IDs (`GPU_STRIKE*`, `LPI-*`, `SOP-*`, `Track S*`, `AUDIT-*`, `EXP-Q*`, `CS-*`, `#45xx`), ZERO `/home/` host paths, and ZERO agent/vendor names anywhere in the staged directory.
2. **Publish to Public Hugging Face (`ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4`):**
   - Check `hf auth whoami` first.
   - Follow `aletheia-hf-publish/SKILL.md` SOP-13 procedure (`publish_hf_artifact.sh` or `hf repo create` + `hf upload` via `hf` CLI / `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, NEVER `/usr/bin/python3`) with a clean commit message (zero internal IDs).
   - Ensure the repo is **PUBLIC** under `ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4`.
3. **Post-Upload Verification:**
   - Verify remote repo file list & sizes via `hf` CLI / `huggingface_hub` API match every file in `SHA256SUMS`.
   - Download/read back the live `README.md` from Hugging Face and run `verify_apros_gate.py --dupes --strict` -> confirm `0/0` PASS!
   - Confirm ZERO weights were written into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`.
4. **Receipt:**
   - Write a verified receipt to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike4_dory2_4b_spheremap_v4/NANO_HF_PUBLISH_DORY2_4B_V4_RECEIPT.md`
     Include: live HF URL (`https://huggingface.co/ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4`), commit SHA, file count & total bytes uploaded, `SHA256SUMS` verification, live `README.md` `apros 0/0` check, and status (`PUBLISHED_VERIFIED` or exact blocker).
