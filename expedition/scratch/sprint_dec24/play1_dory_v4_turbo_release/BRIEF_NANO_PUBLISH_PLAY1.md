# Brief: NANO_PUBLISH_PLAY1 (Live HF Publish + Ready `Moissanite-Labs/kernels` PR #44)

**CRITICAL VIBE TOOL RULE:** NEVER call `self.wait`; run synchronous bash commands only.

The independent 8-gate blinded audit returned **VERDICT: PASS (R1=0, R2=0)**. The PI explicitly cleared public Hugging Face publishing under `ahrazzle/...` and our public org repo `Moissanite-Labs/kernels`.

Execute BOTH releases cleanly and verify every live post-publish check!

## Part 1: Live Hugging Face Publish (`ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4`)
1. Confirm live parent commit SHA matches expected before uploading:
   ```bash
   set -euo pipefail
   repo="ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4"
   parent_sha=$(hf models info "$repo" --format json | python3 -I -B -c 'import json,sys;print(json.load(sys.stdin)["sha"])')
   echo "parent_sha=$parent_sha"
   test "$parent_sha" = "926e5ce65608d505e322b2ad966ad6e0c1857f0d"
   ```
2. Run the official publisher live:
   ```bash
   "$HOME/.agents/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh" \
     --type model --repo ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4 \
     --dir "$HOME/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4" \
     --message "Add v4-Turbo CUDA graphs and verified suffix prompt lookup" \
     --sha256 58042494b1ed744d2aa2bf0e50cb095127e6d30e18afe3cb06068e13ecdfccee \
     --collection ahrazzle/best-in-class-custom-stack-6b09fd348ec8b911eb469008 \
     --note "Dory 2.0 4B SphereMap v4-Turbo. Greedy CUDA decode with optional zero-weight prompt lookup."
   ```
3. Verify BOTH collections contain `ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4`:
   - `ahrazzle/best-in-class-custom-stack-6b09fd348ec8b911eb469008`
   - `ahrazzle/siliquant-stratified-lattice-quantized-llms-6b060e6988afd65942cd7768` (if not already present, add it cleanly using `hf collections add-item` or `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` with `huggingface_hub.HfApi().add_collection_item(...)`).
4. Verify live HF post-publish metadata (and record in receipt):
   - New live commit `sha` (must differ from `926e5ce65608d505e322b2ad966ad6e0c1857f0d`)
   - `private == False`
   - `config.json`, `README.md`, `SHA256SUMS`, `generate_v4_turbo.py`, `verification_receipt.json` present in live `siblings`
   - Check download tracking (`https://huggingface.co/api/models/ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4` -> `config` / `trackDownloads` if exposed, plus `config.json` valid `model_type` & `architectures`).

## Part 2: Open Dedicated Ready PR in `Moissanite-Labs/kernels` (`cuda/dory_v4_turbo`)
Keep Draft PR #76 untouched! Open a clean, dedicated **Ready-for-Review** PR on branch `feat/dory-v4-turbo-runtime`:
1. Run pre-flight checks:
   ```bash
   set -euo pipefail
   R="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play1_dory_v4_turbo_release"
   bash "$R/gate.sh"
   bash "$R/cpu.sh"
   ```
2. Clone fresh `Moissanite-Labs/kernels` (`--depth 1 --branch main`) into a temp dir, create branch `feat/dory-v4-turbo-runtime`, configure git author strictly:
   - `git config user.name "shahid arifuddin"`
   - `git config user.email "shahid@askaconsult.com"`
   - ZERO `Co-Authored-By` trailers!
3. Copy `$R/github_engine_pkg` to `cuda/dory_v4_turbo`, verify `cmp SHA256SUMS "$R/evidence/github.SHA256SUMS"` and `sha256sum -c SHA256SUMS`, verify `0` weight files and `0` `__pycache__`/`.pyc`, stage `cuda/dory_v4_turbo` (`19` files total), verify `git diff --cached --check`, commit (`"Add Dory SphereMap v4-Turbo CUDA decode and suffix verification"`), push `-u origin feat/dory-v4-turbo-runtime`.
4. Open READY PR (NOT draft):
   ```bash
   gh pr create -R Moissanite-Labs/kernels --base main --head feat/dory-v4-turbo-runtime \
     --title "Add Dory SphereMap v4-Turbo CUDA runtime and suffix verification" \
     --body-file "$R/PR_BODY.md"
   ```
5. Verify live PR body with `verify_apros_gate.py --dupes --strict` (`0` errors, `0` warnings).
6. Monitor ALL CI + CodeQL checks on the new PR until every check settles (`gh pr checks <PR_NUM> -R Moissanite-Labs/kernels --watch` or polling cleanly via bash sleep loop up to 8 min) and confirm 100% PASS! (If any check fails, report exact failure immediately without blind force-pushing.)
7. Clean up the temporary clone directory (`rm -rf "$work"`).

## Deliverable
Write a crisp, verifiable receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play1_dory_v4_turbo_release/NANO_PUBLISH_PLAY1_RECEIPT.md` containing:
- Live HF URL (`https://huggingface.co/ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4`), old -> new commit SHA, `private`, live `siblings` count, collection membership checks for both collections, `config.json` / download-tracking status.
- Live GitHub PR URL, branch, commit SHA, author/committer check, live `apros` gate score (`0/0`), and full CI + CodeQL check summary.
