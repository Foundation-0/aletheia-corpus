# Ship Public PR to `Foundation-0/physics0`: Polarizable Vacuum & 6D Kaluza-Klein de Sitter Exact Audit

## Authoritative Inputs (Read First!)
1. Source bundle directory (9 files, already cross-family audited and spot-checked):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/polarizable_vacuum_kk_de_sitter_exact_audit/`
   Read its `README.md` (first 80 lines) and `BUNDLE_RECEIPT.json` to get the exact theorem/result summary, exact counts, and exact SHA-256.
2. Fix receipt (for verified facts ONLY — NEVER copy internal IDs, vendor/model names, or local paths into the PR!):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/FIX_PV_KK_DESITTER_R1_RECEIPT.md`
3. Mandatory external writing skill (`apros` — READ BEFORE drafting the PR title or body!):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
   Gate: `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <file>`

## Exact Shipping Procedure
1. **Pre-flight verify source bundle** (read-only on source, NEVER pollute source with `__pycache__`!):
   - Confirm exact file count = `9` and `PYCACHE=0`.
   - Confirm `sha256sum -c SHA256SUMS.txt` passes `8/8 OK` inside the source dir.
   - Confirm `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` reports `0 failures, 0 warnings`.
   - Confirm ZERO `/home/` paths, ZERO internal IDs (`ASTRA-`, `SOL-`, `OPUS`, `QWEN`, `LPI-`, `SOP-`, `EXP-`, `AUDIT-`, `VIBE-`), ZERO model/vendor names (`claude`, `codex`, `gpt-`, `qwen`, `mistral`, `gemini`, `openai`, `anthropic`) in all 9 files.
   - Verify expected live `--check` stdout SHA-256 prefix is `d4936c5a9f43` (from `FIX_PV_KK_DESITTER_R1_RECEIPT.md` / quick `--check` on the `/dev/shm` staged copy).
2. **Isolated `/dev/shm` shallow clone of `Foundation-0/physics0`:**
   - `CLONE=/dev/shm/ship_physics0_50_$$`
   - `rm -rf "$CLONE"` then `gh repo clone Foundation-0/physics0 "$CLONE" -- --depth 1`
   - Check existing open PRs (`gh pr list -R Foundation-0/physics0 --state open --limit 20`) to verify no duplicate branch/folder already exists.
   - Create branch `feat/polarizable-vacuum-kk-de-sitter-exact-audit` from `main`.
   - Copy ONLY the exact 9 files from source into `$CLONE/studies/polarizable_vacuum_kk_de_sitter_exact_audit/` (strip any `__pycache__` if any).
   - Inside `$CLONE/studies/polarizable_vacuum_kk_de_sitter_exact_audit/`, run:
     - `sha256sum -c SHA256SUMS.txt` (`8/8 OK`)
     - `TMPDIR=/dev/shm PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --root . --check` -> confirm exit 0, `0 B` stderr, stdout SHA-256 matches `d4936c5a9f439e97736a27ee8fe84baa6ef3cb34a5a19db8851d4d265b58b5b6`, and `PYCACHE=0`.
3. **Commit, push, and open PR:**
   - `git add studies/polarizable_vacuum_kk_de_sitter_exact_audit`
   - Confirm `git status --short` shows EXACTLY 9 added files under `studies/polarizable_vacuum_kk_de_sitter_exact_audit/`.
   - Commit with a clean, concise public commit message (British/neutral technical prose, zero internal IDs, zero model/vendor names).
   - Push branch: `git push -u origin feat/polarizable-vacuum-kk-de-sitter-exact-audit`
   - Draft the PR body to `/dev/shm/pr_body_physics0_50_$$.md` following `apros` (`SKILL.md` — concise Raz voice, zero em/en dashes, zero hype, zero internal IDs, zero host paths, zero model/vendor names, exact verified equations/counts/SHA-256).
   - Gate staged PR body: `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict /dev/shm/pr_body_physics0_50_$$.md` -> MUST pass `0 failures, 0 warnings`!
   - Open PR via `gh pr create -R Foundation-0/physics0 --base main --head feat/polarizable-vacuum-kk-de-sitter-exact-audit --title "..." --body-file /dev/shm/pr_body_physics0_50_$$.md`
   - Fetch the LIVE PR body back via `gh pr view <NUM> -R Foundation-0/physics0 --json body --jq .body > /dev/shm/pr_body_live_physics0_50_$$.md` and run `verify_apros_gate.py --dupes --strict` on the live body -> MUST pass `0 failures, 0 warnings`! If any issue, edit via `gh pr edit` and re-verify.
4. **Cleanup & Receipt:**
   - Delete `/dev/shm/ship_physics0_50_$$`, `/dev/shm/pr_body_physics0_50_$$.md`, and `/dev/shm/pr_body_live_physics0_50_$$.md`.
   - Write a concise <=20-line receipt at:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_PHYSICS0_50_PR_RECEIPT.md`
     containing PR URL & number, branch, commit SHA, file count (`9`), `8/8` SHA check, `PYCACHE=0`, leak scan `0`, staged+live `apros 0/0`, live stdout SHA-256, and confirmation that `/dev/shm` scratch files were deleted.
