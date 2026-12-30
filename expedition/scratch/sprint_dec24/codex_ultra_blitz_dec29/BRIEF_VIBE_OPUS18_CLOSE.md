# VIBE-OPUS18-CLOSE: Fast No-Redo Finish for `Foundation-0/math0` PR (`studies/shtuka_jugendtraum_bedrock/`)

Work in **<= 10 turns** by chaining commands with `&&`.

## Already Completed (DO NOT RE-RUN `lake build` OR `3x R4`!)
In `$HOME/.cache/pr_stage/opus18_math0/` on branch `feat/shtuka-jugendtraum-bedrock-comparison`, `studies/shtuka_jugendtraum_bedrock/` ALREADY has:
- `ShtukaJugendtraumBedrock.lean`, `Audit.lean`, `lakefile.toml`, `lean-toolchain`
- `lean_receipt.txt` (freshly verified at 00:47 UTC-6)
- `verify_shtuka_bedrock.py`, `verify_stdout.txt`, `R4.txt` (3/3 byte-identical `87c519f0...`, `156/156` checks)
- `README.md`

## Steps (Fast Close)
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first.
1. Inspect `$HOME/.cache/pr_stage/opus18_math0/studies/shtuka_jugendtraum_bedrock/`:
   - Remove any `.lake/` or `__pycache__/` inside the study dir, and add `.gitignore` excluding `.lake/`, `__pycache__/`, `*.pyc`.
   - Confirm zero `/home/<user>` paths, zero secrets, zero internal IDs (`OPUS-18`, `SOP-`, `LPI-`, `Door 5`) across all committed files (`README.md`, `lean_receipt.txt`, `R4.txt`, `verify_stdout.txt`, `*.lean`, `*.py`). Scrub any `/home/<user>` string in receipts if present.
   - Run `$HOME/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md` and polish `README.md` until strict **`0/0`** (zero failures, zero warnings)!
   - Generate `SHA256SUMS` covering all committed files in `studies/shtuka_jugendtraum_bedrock/` (excluding `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS`.
2. Commit cleanly on `feat/shtuka-jugendtraum-bedrock-comparison` (verify `git status` shows ZERO `.lake/` files), push to `origin`, stage PR body (`verify_apros_gate.py --dupes --strict` **`0/0`**, ending with `Posted via an automated research workflow on behalf of ahrazzle.`), open PR via `gh pr create -R Foundation-0/math0`, re-fetch LIVE PR body via `gh pr view` and confirm **`0/0`**.
3. Fresh-clone verify in `$HOME/.cache/pr_stage/opus18_math0_fresh/` (`sha256sum -c SHA256SUMS`, zero `.lake/` / zero `/home/` paths), then delete BOTH `$HOME/.cache/pr_stage/opus18_math0/` and `$HOME/.cache/pr_stage/opus18_math0_fresh/`.
4. Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/shtuka_jugendtraum_bedrock/OPUS18_MATH0_SHIP_RECEIPT.md` (`<= 30` lines) recording:
   - Live `Foundation-0/math0` PR URL + branch + commit SHA + file count
   - `3x R4` SHA-256 (`87c519f0...`, `156/156` checks) + `lean_receipt.txt` summary (34 theorems, `lake build` + `leanchecker --fresh` `rc=0`)
   - `apros 0/0` on `README.md`, staged PR body, and live PR body
   - Confirmation both stage dirs were removed cleanly.
