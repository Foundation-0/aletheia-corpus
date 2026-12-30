# Surgical Finish & Fresh-Clone Verify for Laver A_3 Tensor Rank PR (`1e4ba5cf`)

## Current State
The previous worker already committed and pushed branch `feat/laver-a3-tensor-rank-bounds` (`1e4ba5cf`) to `Foundation-0/math0`, and staged `$HOME/.cache/pr_stage/pr_title.txt` + `$HOME/.cache/pr_stage/pr_body.md`, before hitting its deadline right at PR creation / receipt writing.

## Exact Steps
1. Check if an open PR already exists for head `feat/laver-a3-tensor-rank-bounds` on `Foundation-0/math0`:
   `gh pr list -R Foundation-0/math0 --head feat/laver-a3-tensor-rank-bounds --json number,url,title,headRefOid`
2. Fresh-clone verify commit `1e4ba5cf` into `$HOME/.cache/pr_stage/math0_opus_s02_verify`:
   - `git clone --depth 1 --branch feat/laver-a3-tensor-rank-bounds https://github.com/Foundation-0/math0.git "$HOME/.cache/pr_stage/math0_opus_s02_verify"` (or use `gh repo clone` / SSH if HTTPS prompts).
   - Locate the new study directory (`git show --stat 1e4ba5cf` in the clone).
   - Run `sha256sum -c SHA256SUMS` (must be RC=0).
   - Run 3x R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on the Python verifier inside the study dir and confirm identical output/md5 & RC=0.
   - Check `$HOME/.cache/aletheia-pools/heavy_model_loader.lock` is idle, then acquire `flock -w 1800 "$HOME/.cache/aletheia-pools/lean.lock"` and run:
     - `lake build` (RC=0)
     - `$HOME/.local/bin/leanchecker --fresh <RootModule>` (RC=0)
     - Verify zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`partial` and only standard axioms via `#print axioms`.
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict` on the study `README.md` (must be `0/0`).
   - If ANY check fails, fix it on `feat/laver-a3-tensor-rank-bounds`, re-verify in fresh clone, and push.
3. PR Creation & Live Body Audit:
   - Check `$HOME/.cache/pr_stage/pr_body.md` with `verify_apros_gate.py --dupes --strict` (`0/0`, zero em dashes, zero `@`-mentions, zero internal IDs, zero `/home/<user>` paths, zero model/vendor/CLI names, ends with `Posted via an automated research workflow on behalf of ahrazzle.`). Edit if needed!
   - If no PR exists yet, open it with `gh pr create -R Foundation-0/math0 --head feat/laver-a3-tensor-rank-bounds --base main --title "$(cat ...)" --body-file ...`.
   - Fetch live PR body via `gh pr view <NUM> -R Foundation-0/math0 --json body --jq .body` and run `verify_apros_gate.py --dupes --strict` on the live body (`0/0`).
4. Cleanup:
   - Remove `$HOME/.cache/pr_stage/math0_opus_s02`, `$HOME/.cache/pr_stage/math0_opus_s02_verify`, `$HOME/.cache/pr_stage/pr_body.md`, and `$HOME/.cache/pr_stage/pr_title.txt`.
5. Receipt:
   - Write a crisp receipt (<= 60 lines) to:
     `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus_strike02_shtuka_laver_tensor/MATH0_OPUS_S02_PR_RECEIPT.md`
     including live PR URL, commit SHA, study path, Lean theorem count, `leanchecker --fresh` RC, 3x R4 md5, `SHA256SUMS`, and `apros` PASS status.
