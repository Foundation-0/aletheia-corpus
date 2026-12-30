# VIBE-OPUS08-MATH0-SHIP: Polish `physics0#37` PR Body to `apros 0/0` + Ship Staged `OPUS-8` (`CssCerts.lean`) to `Foundation-0/math0`

Work efficiently in **<= 15 turns** by chaining commands cleanly with `&&`.
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first (mandatory external writing gate).

## Task 1: Clear 1 `apros` Warning on `Foundation-0/physics0#37` Live PR Body (2 turns)
1. Fetch the live PR body of `https://github.com/Foundation-0/physics0/pull/37` via `gh pr view 37 -R Foundation-0/physics0 --json body --jq .body > /tmp/pr37_body.md` (or inside `$HOME/.cache/pr_stage/pr37_polish/body.md`, NEVER leave junk in `/tmp` — use `$HOME/.cache/pr_stage/pr37_polish/`!).
2. Run `$HOME/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` to see the exact 1 warning, edit the body minimally to fix it while keeping all exact numbers, HF link, and ending `Posted via an automated research workflow on behalf of ahrazzle.`, confirm **`0/0`**, update live PR via `gh pr edit 37 -R Foundation-0/physics0 --body-file ...`, re-fetch live PR body and confirm **`0/0`**, then remove `$HOME/.cache/pr_stage/pr37_polish/`.

## Task 2: Ship Staged `studies/nonabelian-2bga-css-192-12-14/` (`CssCerts.lean`) to `Foundation-0/math0`
This study is ALREADY staged in `$HOME/.cache/pr_stage/opus08_dedup_ship/math0` on branch `feat/nonabelian-2bga-css-192-12-14` (companion to live `Foundation-0/quotient-lp-bounds#50`).
1. Inspect `$HOME/.cache/pr_stage/opus08_dedup_ship/math0/studies/nonabelian-2bga-css-192-12-14/` (files, `README.md`, `CssCerts.lean`, `lakefile.toml`, `lean-toolchain`, Python verifiers, `SHA256SUMS`, `.gitignore`).
2. Rebase/update onto latest `origin/main` cleanly (`git fetch origin && git rebase origin/main` if needed; zero unrelated changes).
3. Verify inside `studies/nonabelian-2bga-css-192-12-14/`:
   - Serialized Lean 4.37.1 verification under `flock "$HOME/.cache/aletheia-pools/lean.lock" systemd-run --user --scope -p MemoryMax=8G bash -c 'lake build && "$HOME/.local/bin/leanchecker" --fresh CssCerts'` (check exact module name in `lakefile.toml` / `.lean` files; NEVER run `leanchecker --help` or `--version`!). Save scrubbed output (zero `/home/<user>` paths) if no receipt exists or refresh receipt.
   - Run any bundled Python verifier in `3x R4` (`-I -B`, `-I -O -B`, `-I -B -W error`, 0 stderr bytes, byte-identical SHA-256).
   - Confirm zero `.lake/`, zero `__pycache__/`, zero `/home/<user>` paths, zero secrets, zero internal IDs.
   - Run `$HOME/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md` (fix any warnings/failures to strict **`0/0`**!).
   - Refresh `SHA256SUMS` (if any file updated) and confirm `sha256sum -c SHA256SUMS`.
4. Commit, push `feat/nonabelian-2bga-css-192-12-14`, stage PR body (`verify_apros_gate.py --dupes --strict` **`0/0`**, ending with `Posted via an automated research workflow on behalf of ahrazzle.`), open PR via `gh pr create -R Foundation-0/math0`, re-fetch LIVE PR body via `gh pr view` and confirm **`0/0`**.
5. Fresh-clone verify in `$HOME/.cache/pr_stage/opus08_math0_fresh/` (`sha256sum -c SHA256SUMS`, zero `.lake/` / `/home/` paths), then delete BOTH `$HOME/.cache/pr_stage/opus08_dedup_ship/` and `$HOME/.cache/pr_stage/opus08_math0_fresh/`.

## Receipt
Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/OPUS08_MATH0_AND_PR37_RECEIPT.md` (`<= 30` lines) recording:
- `physics0#37` live PR body `apros 0/0` confirmation
- Live `Foundation-0/math0` PR URL + branch + commit SHA + Lean `lake build` & `leanchecker --fresh` `rc=0` + `apros 0/0` on `README.md`, staged PR body, and live PR body
- Confirmation that `$HOME/.cache/pr_stage/opus08_dedup_ship/` and fresh-clone dir were removed cleanly.
