You are fixing `Moissanite-Labs/glimmer#1` (`feat/dyadic-pcwsc-schur-cathedral`) to resolve all 6 `CHANGES_REQUESTED` items raised by `orda-aska` on 2026-12-20T19:25Z.

Read the verbatim review dossier first:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/pr_reviews/glimmer_1.md`

### Workspace & Git Rules
- Clone `Moissanite-Labs/glimmer` into `[REDACTED_SECRET:unix_home_path]/Projects/glimmer-pr1-fix` (or reuse if clean) and checkout `feat/dyadic-pcwsc-schur-cathedral` (head `7322bfae0b3b424f838141df3a7f6314f766ddd7`).
- Set git author/committer on all commits:
  `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`
- Do NOT submit any paid cloud / H200 jobs and do NOT commit model weights (`WEIGHTS=0`).
- Use CPU-only Python (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`, using `$HOME/.venvs/aletheia-gpu/bin/python3` if torch/numpy are needed, else system python3).

### Address ALL 6 `orda-aska` Requested Changes Completely
1. **Unconfound the control ablation (`scripts/cathedral.py`, `scripts/stage_cathedral.py`):**
   - Ensure controls (`pc`, `sq`, `sq_search`) receive matched search/refinement OR add explicit matched control arms (`pc_refined`, `sq_refined`) and make `stage_cathedral.py` compare matched arms honestly and narrow any dyadic-gauge attribution claims accordingly. Add unit tests verifying matched control parity and no confounded gate assertions.
2. **Fix the JSON key-type round-trip bug (`scripts/stage_cathedral.py`):**
   - Canonicalize `counts` keys cleanly when loading JSON receipts (int vs str keys) so loading `receipts/h200-run4-cathedral-7d1bfe96fc/receipt.json` with `json.load()` and calling `stage_cathedral.gates()` passes without `ValueError: round trip` while keeping aggregates identical!
   - Add an explicit serialized-receipt round-trip test against the shipped `receipts/h200-run4-cathedral-7d1bfe96fc/receipt.json`!
3. **Fix 3080 8 GiB / Linux compatibility & honest hardware scoping (`scripts/dflash_sweep.py`, `scripts/run_baseline.sh`, `scripts/evaluate_cathedral.py`):**
   - Fix `scripts/run_baseline.sh` so Linux hosts do NOT abort under `set -e` on macOS-only `sysctl` and `vm_stat` (add clean `uname -s` platform branching for Linux vs macOS telemetry).
   - Add explicit GPU-layer offload (`--n-gpu-layers` / `--memory-budget-gib`) controls where appropriate AND explicitly label H200-only and macOS-only paths (honestly noting the 19.2 GB GGUF / 80.4 GB H200 peak does NOT fit in an 8 GiB RTX 3080 GPU).
4. **Separate from the frozen repository preregistration (`prereg_muse_glimmer_15_m1max.json`):**
   - Do NOT alter the frozen `prereg_muse_glimmer_15_m1max.json` (6.51 bpw, `local_only: true`, KL <= 0.0055, G0-G6).
   - Explicitly label this PR's 4.4926768 bpw / KL 0.0537677 H200 cathedral run as a **separate archived experimental research track** with its own distinct experimental spec/preregistration file (e.g. `prereg_dyadic_cathedral_h200_experimental.json` or clearly scoped README/docs), explicitly stating it does NOT satisfy the frozen M1 Max G0-G6 preregistration!
   - Also check non-blocking suggestions if quick and clean: document group-major vs row-major packed layouts and add golden wire-byte tests.
5. **Repair the evidence package (`receipts/h200-run4-cathedral-7d1bfe96fc/`, `reference/PINNED_SOURCES.json`, `HANDOFF_MANIFEST.json`, `REDACTIONS.md`):**
   - Add an explicit omitted-shards manifest (explaining the 34 external Hub shard files archived on Hugging Face, not stored in git) AND a present-file verifier (plus update/split `SHA256SUMS` or add `SHA256SUMS.repo` + verifier so local verification passes cleanly with 0 missing-file errors while preserving the full 36-entry Hub hash inventory!).
   - Record SHA-256 hashes of the gate-deciding scripts (`evaluate_cathedral.py`, `stage_cathedral.py`, `vision_smoke.py`, `hub_check.py`) in the receipt/manifest metadata.
   - Label historical plain-vision / 64-token receipts clearly so there is no mixed-version ambiguity.
   - Synchronize `HANDOFF_MANIFEST.json` byte sizes/SHA-256 hashes and `REDACTIONS.md` inventory with the current `reference/PINNED_SOURCES.json` and repo files.
6. **Synchronize PR title, PR body, and `--dry-run` behavior/docs (`scripts/h200.sh`):**
   - Report the exact `16,722,095,104`-byte raw payload at `4.4926768 bpw` (not `4.477 bpw`), the exact updated test count, and the included H200 Run 4 archived experimental receipt.
   - Clarify `--dry-run` honestly as a network preflight (or support an `--offline` flag alongside `--dry-run`).

### Verification & Hygiene (MANDATORY)
- Run ALL CPU tests in all 3 R4 parity modes:
  1. `python3 -I -B ...`
  2. `python3 -I -O -B ...`
  3. `python3 -I -B -W error ...`
  (0 bare `assert`s in production/verification code!)
- Verify zero secrets, zero `/home/` paths, zero internal IDs (`Track S*`, `LPI-*`, `SOP-*`, `EXP-*`, `KG-*`), and `WEIGHTS=0`.
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md`. Verify the updated PR title, PR body, and review reply with `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes <file>` (`rc=0`, ZERO em dashes!).
- Push the fixed commits to `feat/dyadic-pcwsc-schur-cathedral`, update the PR title & body via `gh pr edit 1 --repo Moissanite-Labs/glimmer`, and post a concise point-by-point response to `orda-aska` on `Moissanite-Labs/glimmer#1`.

### Output Report
Write a concise report (`<= 60` lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_GLIMMER_PR1_FIX.md`
containing: old/new head SHA, summary of each of the 6 fixes, 3x R4 test counts/exit codes, manifest/hash verification results, `verify_apros_gate.py` result, and posted PR comment URL.
