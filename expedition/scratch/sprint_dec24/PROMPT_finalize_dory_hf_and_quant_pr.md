Finalize TWO already-verified, PI-authorized shipments cleanly in one fast CPU-only pass (`CUDA_VISIBLE_DEVICES=""`):

### Task 1: Publish `ahrazzle/Dory-2.0-4B-CrystalSpec-W4A16-Prototype` to Public Hugging Face
- Local staging `$HOME/hf-releases/dory2-4b-crystalspec-stage1b/` (`18` files, `3,086,433,434 B`, `model.safetensors` `0644`, `SHA256SUMS` `17/17 OK`, `verify_apros_gate.py --dupes` `exit 0`, OpenMDW 1.1 verified, real RTX 3080 NVML `80.02 W` / `1.632 J/tok` / `0.6128 tok/J` / `2.60967 Wh` + Lyapunov `-0.0493` + `8K` `67/1,024` & `100%` passkey recall verified) ALREADY passed the publisher dry run.
- **Explicit PI override for unrelated historical scratch files:** Confirm ZERO Dory Stage-1B weight files were added to `$HOME/Projects/expedition/` (ignore pre-existing unrelated historical checkpoint files elsewhere in `expedition/`). Proceed directly with the live public upload to `ahrazzle/Dory-2.0-4B-CrystalSpec-W4A16-Prototype` using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`hf` CLI / `huggingface_hub` per `$HOME/.agents/skills/aletheia-hf-publish/SKILL.md` and `$HOME/.agents/skills/hf-cli/SKILL.md` — NEVER `/usr/bin/python3`).
- Re-verify `sha256sum -c SHA256SUMS` in `$HOME/hf-releases/dory2-4b-crystalspec-stage1b/` BEFORE uploading, confirm remote repo is public, verify all 18 files (including `model.safetensors`, `README.md`, `SHA256SUMS`, `NVML_TELEMETRY.json`, `LICENSE`) are present on Hugging Face, and record the exact live HF URL and commit SHA.

### Task 2: Open the Already-Pushed `Moissanite-Labs/quant` PR
- Branch `feat/dory2-stage1b-option-b-plus` (`31b95ba8fdfe428ac36d8ed3f956c2c951a64aec`, `19` text files under `dory2_4b_stage1b/`, `SHA256SUMS` `18/18 OK`, `apros --dupes --check-code` `exit 0`, `0` leaks) is ALREADY pushed on `Moissanite-Labs/quant`.
- **Explicit SOP-11b authorization:** Opening a PR against `Moissanite-Labs/quant:main` is explicitly authorized even without a branch-protection ruleset on `main`.
- Check `gh pr list -R Moissanite-Labs/quant --head feat/dory2-stage1b-option-b-plus --state all` (zero duplicates).
- Take the already-gated PR title and body from `$HOME/Projects/expedition/scratch/sprint_dec24/ship_dory_stage1b_wt/`, add a crisp 3-line pointer to the newly live public Hugging Face prototype repo URL + fresh RTX 3080 NVML (`80.02 W`, `1.632 J/tok`), `1,024`-token `8K` (`67/1,024`, `2/2` passkeys), and Lyapunov (`-0.0493`) results, re-run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes` (require `exit 0`, `0` errors, `0` warnings; include closing footnote `> Automated posting by agentic team with human oversight.`), and open the PR via `gh pr create -R Moissanite-Labs/quant --base main --head feat/dory2-stage1b-option-b-plus ...`.

### Deliverable (`<=30L`)
Update `$HOME/Projects/expedition/scratch/sprint_dec24/DORY_STAGE1B_HF_PUBLISH_RECEIPT.md` (and `$HOME/Projects/expedition/scratch/sprint_dec24/DORY_STAGE1B_PR_SHIP_RECEIPT.md`) with:
- Live public Hugging Face repo URL + commit SHA + remote file count verified (`18/18`)
- Live `Moissanite-Labs/quant` PR URL + head SHA + `verify_apros_gate.py --dupes` exit status
- Confirmation `CUDA_VISIBLE_DEVICES=""` (zero GPU touched).
