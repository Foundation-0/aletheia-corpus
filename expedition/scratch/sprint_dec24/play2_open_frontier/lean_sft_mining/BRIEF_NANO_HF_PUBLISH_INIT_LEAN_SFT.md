# Publish Verified Dataset `ahrazzle/init-lean-437-sft-v1` to Hugging Face Hub (`SOP-13`)

IMPORTANT VIBE EXECUTION RULE: NEVER call `self.wait`. Run synchronous bash commands only.

## Mandatory Pre-Read Skills (READ ALL THREE BEFORE RUNNING ANY HF COMMAND!)
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md`
2. `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md`
3. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Source & Rules
- Staged dataset directory: `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v1/`
- Blinded audit (`PASS_WITH_CAVEATS`, all 7 gates PASS, `2,721/2,721` byte-exact reconstruction):
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/lean_sft_mining/BLINDED_AUDIT_INIT_LEAN_SFT.md`
- Exact `apros` gate script: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py`.
- Python venv for `huggingface_hub` / `datasets` / `pyarrow` / `hf` CLI checks: `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` (NEVER `/usr/bin/python3` for HF Python libs!).
- Standing PI approval for public Hugging Face releases under `ahrazzle/...` is active (`SOP-13`).

## Steps (fail closed on any gate violation!)
1. **Read the 3 `SKILL.md` files listed above** and follow every `SOP-13` / `aletheia-hf-publish` checklist step (check whether `publish_hf_artifact.sh` or `hf` CLI is preferred for datasets and check auth via `hf auth whoami`).

2. **Address Blinded-Audit Caveat 1 (Exact Public Git Provenance for `Eim1Cert`):**
   - Inspect `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v1/README.md` and any manifest/metadata JSON referencing `Eim1Cert`.
   - `Eim1Cert` is now publicly live at:
     - PR: `https://github.com/Foundation-0/math0/pull/442`
     - Commit: `81d87427ad5e90657ff5e62c84e867b4bb136433` (branch `feat/eim1-exact-lean-certificates`, path `studies/eim1-exact-certificates/`)
   - `LubellRigidity` is publicly live at:
     - PR: `https://github.com/Foundation-0/math0/pull/439`
     - Commit: `f8dc5e401f850b96ea20ad095d327e1253dafb0a` (branch `study/lubell-forbidden-triple-rigidity`, path `studies/lubell-forbidden-triple-rigidity/`)
   - Update `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v1/README.md` cleanly to cite BOTH public revisions (`Foundation-0/math0#439` commit `f8dc5e401f850b96ea20ad095d327e1253dafb0a` and `Foundation-0/math0#442` commit `81d87427ad5e90657ff5e62c84e867b4bb136433`, retaining the sealed snapshot SHA-256 digest note as well!).
   - Keep YAML frontmatter 100% valid (verify via Python `yaml.safe_load` in `aletheia-gpu` venv!).
   - Recompute `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v1/SHA256SUMS` cleanly (`LC_ALL=C` sorted, self excluded) and verify `sha256sum -c SHA256SUMS` 100% OK!

3. **Pre-Upload `SOP-13` & `apros` Gates (ALL MUST PASS 0/0):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict [REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v1/README.md` -> MUST be `0` failures, `0` warnings!
   - Scan `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v1/` for ZERO `/home/`, ZERO `shahid`, ZERO secrets (`hf_`, `ghp_`, `sk-`, `AIza`), ZERO internal IDs (`Track S`, `EXP-Q`, `KG-`, `SOP-`, `CS-`, `AUDIT-`, `LPI-`, `#45`, `PLAY1`, `PLAY2`, `PLAY3`, `OPUS`, `ASTRA`, `CLAUDE`, `CODEX`), ZERO `.lake/`, ZERO `__pycache__/`.
   - Re-verify offline Parquet/JSONL loading via `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` (`1,307 / 597 / 817 = 2,721` rows).

4. **Publish Public HF Dataset `ahrazzle/init-lean-437-sft-v1`:**
   - Follow `aletheia-hf-publish/SKILL.md` (`publish_hf_artifact.sh` if it supports `--repo-type dataset`, otherwise `hf repo create ahrazzle/init-lean-437-sft-v1 --repo-type dataset --exist-ok` + `hf upload ahrazzle/init-lean-437-sft-v1 [REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v1 . --repo-type dataset --commit-message "Publish Init-only Lean 4.37.1 proof exercises dataset (v1)"`).
   - Verify the repo is **PUBLIC** (`private: false`) and capture the exact HF commit revision SHA!
   - Verify live uploaded `README.md` and `SHA256SUMS` via HF Hub API (`aletheia-gpu` venv `HfApi().list_repo_files("ahrazzle/init-lean-437-sft-v1", repo_type="dataset")`), check file count matches local staged count (`60` files including `SHA256SUMS`), download back live `README.md` to a scratch file and verify `verify_apros_gate.py --dupes --strict` `0/0` (delete scratch file after!).

5. **Write Compact Receipt (`<= 35` lines):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/lean_sft_mining/NANO_HF_PUBLISH_INIT_LEAN_SFT_RECEIPT.md` with:
     - Live HF Dataset URL (`https://huggingface.co/datasets/ahrazzle/init-lean-437-sft-v1`)
     - Exact HF revision SHA & visibility (`public`)
     - File count uploaded vs local `SHA256SUMS` count
     - Split row counts (`1,307 / 597 / 817 = 2,721`)
     - `apros` gate result (staged & live read-back) & YAML frontmatter validation
     - Provenance confirmation (`math0#439 @ f8dc5e40` + `math0#442 @ 81d87427`).
