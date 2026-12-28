You are fixing the single `GATE_README_FETCH` dry-run blocker and publishing:
- **Local staged directory:** `[REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v4-lut4`
- **Target HF repo:** `ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4` (PUBLIC)
- **Explicit PI Sign-Off:** GRANTED by Raz (`2026-12-28T02:28Z`, "hf pushes approved!").

### Mandatory Skill Reads FIRST
Read:
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md`
2. `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md`
3. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

### Exact Fix & Publish Procedure
1. **Fix `GATE_README_FETCH` in `[REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v4-lut4/README.md`:**
   - The previous dry-run (`NANO_HF_PUBLISH_DORY2_4B_V4_RECEIPT.md`) passed every check EXCEPT `GATE_README_FETCH`: the custom-CUDA README needs an explicit full-repository download command (e.g., `hf download ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4 --local-dir dory-2.0-4b-spheremap-v4-lut4`) in its usage/reproduction section.
   - Add a crisp, Raz-voice download snippet showing `hf download ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4 --local-dir dory-2.0-4b-spheremap-v4-lut4` (zero em dashes, zero internal IDs, zero `/home/` paths!).
   - Verify `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v4-lut4/README.md --dupes --strict` passes `0/0`!
2. **Resync `SHA256SUMS` (SOP-13):**
   - Update the `README.md` SHA-256 entry in `[REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v4-lut4/SHA256SUMS` (and update any receipt file inside that references `README.md`'s hash if applicable — check first!) and verify `(cd [REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v4-lut4 && sha256sum -c SHA256SUMS)` = 100% OK!
3. **Dry-Run & Live Publish via `publish_hf_artifact.sh`:**
   - Run `publish_hf_artifact.sh --dry-run` (using the exact invocation in `aletheia-hf-publish/SKILL.md`) -> confirm ALL gates PASS!
   - Then run the LIVE publish command via `publish_hf_artifact.sh` (or `hf` CLI per `aletheia-hf-publish/SKILL.md`) to upload PUBLIC repo `ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4`!
4. **Post-Upload Verification:**
   - Verify remote file list & sizes on `https://huggingface.co/ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4` match 100% of `SHA256SUMS`.
   - Download/read back the live `README.md` from Hugging Face and verify `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` passes `0/0`!
   - Confirm ZERO weights were written into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`.
5. **Receipt:**
   - Overwrite `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike4_dory2_4b_spheremap_v4/NANO_HF_PUBLISH_DORY2_4B_V4_RECEIPT.md` with live HF URL, commit SHA, file count & total bytes uploaded, `SHA256SUMS` OK, live `README.md` `apros 0/0` check, and `Status: PUBLISHED_VERIFIED`.
