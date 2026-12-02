Work strictly as ONE single agent; never spawn subagents or workflow tools.

Your task is to independently verify and publish 2 clean Apache-2.0 CPU micro-model repositories to public Hugging Face under namespace `ahrazzle/...`:
1. `ahrazzle/aletheia-operator-fingerprint` (staging dir: `$HOME/hf-releases/hf-publish/aletheia-operator-fingerprint`)
2. `ahrazzle/aletheia-steelman-lens` (staging dir: `$HOME/hf-releases/hf-publish/aletheia-steelman-lens`)

Execute the following 4 steps in order, failing closed on any verification error:

1. **Offline Integrity Check:**
   Inside each of the 2 staging directories under `$HOME/hf-releases/hf-publish/<name>`, run:
   ```bash
   (cd "$HOME/hf-releases/hf-publish/aletheia-operator-fingerprint" && sha256sum -c SHA256SUMS)
   (cd "$HOME/hf-releases/hf-publish/aletheia-steelman-lens" && sha256sum -c SHA256SUMS)
   ```
   Confirm every file reports `OK` and zero `__pycache__` or `.pyc` files exist.

2. **Pre-Upload Content Audit:**
   Read `README.md` and `config.json` in both staging directories and confirm:
   - `license` is `apache-2.0` (in YAML frontmatter and `config.json`)
   - Root `config.json` declares non-empty `model_type` and `architectures`
   - Zero internal tracking identifiers, zero `/home/` or `/Users/` local paths, and zero secrets appear in any file.

3. **Live Public Hugging Face Upload:**
   Run the publisher script for each repository (unset `HF_HUB_OFFLINE` if set):
   ```bash
   env -u HF_HUB_OFFLINE bash "$HOME/.gemini/config/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh" \
     --type model \
     --repo ahrazzle/aletheia-operator-fingerprint \
     --dir "$HOME/hf-releases/hf-publish/aletheia-operator-fingerprint" \
     --message "Initial Apache-2.0 release of aletheia-operator-fingerprint"

   env -u HF_HUB_OFFLINE bash "$HOME/.gemini/config/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh" \
     --type model \
     --repo ahrazzle/aletheia-steelman-lens \
     --dir "$HOME/hf-releases/hf-publish/aletheia-steelman-lens" \
     --message "Initial Apache-2.0 release of aletheia-steelman-lens"
   ```
   Both invocations must exit 0 and print `PUBLISH_HF_ARTIFACT_COMPLETE=PASS`.

4. **Live Hub Verification & Receipt:**
   Verify both live repositories using `"$HOME/.venvs/aletheia-gpu/bin/python3" -I -B` with `huggingface_hub.HfApi().repo_info("ahrazzle/<name>", repo_type="model")`, confirming:
   - `private is False`
   - non-empty commit `sha`
   - complete `siblings` file list matching `SHA256SUMS` + `SHA256SUMS` itself
   - `config.json` present in `siblings`

   Write a concise verification receipt to `$HOME/Projects/expedition/scratch/HF_UPLOAD_RECEIPT_2.md` containing, for each of the 2 repositories: live URL, `private` flag, commit SHA, sibling file list, and PASS/FAIL status. Keep your final stdout summary under 12 lines.
