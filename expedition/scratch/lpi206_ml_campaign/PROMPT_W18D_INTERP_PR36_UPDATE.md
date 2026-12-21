# W18-D — Fold Verified W18-A (E1 5-Point Value-27 Interval Bullseye) + W17-B (ChainSearch Exact Multiset Verification) into Moissanite-Labs/transverse-interp#36

## Objective
Update our existing open Draft PR **`Moissanite-Labs/transverse-interp#36`** by pushing ONE clean, additive commit (NO force-push!) onto its existing PR branch containing:
1. **`W18-A` (`E1` 5-Point `Value 27` Affine-Segment Interval Verification):**
   - Source files under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/` (locate `w18a*`, `probe_w18a*`, `RECEIPT_W18A_*`, `SOP27_WHY_PEEL_W18A_*` — `3× R4` SHA-256 `e8cb67bd5b19…`, Base `63→53→46→38→30` (`30/30` shared, `0` interior-only), Instruct `75→70→67→58→48` (`48/48` shared, index `55` confirmed interior-only winner inside the predicted 10-index candidate set, `0/0` violations outside!).
2. **`W17-B` (`arXiv:2610.25464v2` ChainSearch Exact-Integer Multiset Verification & Bridge to `E1`/`E3`):**
   - Source files under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/` (`w17b_arxiv_2610_25464/check_exact.py`, `REPORT_W17B_ARXIV_2610_25464.md`, `SOP27_WHY_PEEL_W17B_ARXIV_2610_25464.md`, `RECEIPT_W17B_ARXIV_2610_25464.md` — `3× R4` SHA-256 `b08ae425d85c6c316fdfc81665627012c1fd51f229b77cb9b369f45fda0548b6`, `2,459` states, `425` unreachable from `[3,10,10,50,81]`, `[3,6,10,75,500]` reaches `425`, $6! C_5 4^5 = 30{,}965{,}760$).

## Steps & Strict Hygiene Gates
1. Query PR `#36` via `gh pr view 36 --repo Moissanite-Labs/transverse-interp --json headRefName,baseRefName,state,mergeable,title,url` to confirm the exact branch name.
2. Locate the local checkout of `Moissanite-Labs/transverse-interp` (or clone into `$HOME/Projects/expedition/scratch/pr_stage_w18d_interp` — **NEVER `/tmp`**), fetch `origin`, and check out the exact PR `#36` branch cleanly.
3. Inspect PR `#36`'s current folder layout and `README.md` so the new `W18-A` (`E1`) and `W17-B` (`ChainSearch`) files fit seamlessly into the existing structure and `README.md` index.
4. Scrub any `/home/<user>` absolute paths in copied scripts/reports (replace with clean repo-relative or env-var defaults), confirm `0` bare `assert`s (AST check), `0` secrets, `WEIGHTS=0`, `py_compile` PASS, `git diff --check` PASS.
5. Re-run the packaged `W17-B` `check_exact.py` in `3× R4` (`-I -B`, `-I -O -B`, `-I -B -W error`) to confirm it reproduces the exact verified SHA-256 (`b08ae425…`) cleanly from inside the repo! Verify `W18-A`'s stored JSON hash matches `e8cb67bd5b19…` (do NOT run heavy PyTorch model inference inside this PR packaging worker — disclose model-run reproduction cleanly in README just like PR `#36` already does!).
6. Commit with exact author/committer:
   - `GIT_AUTHOR_NAME="Ahraz Arifuddin"`
   - `GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com"`
   - `GIT_COMMITTER_NAME="Ahraz Arifuddin"`
   - `GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`
7. Push cleanly (`git push origin HEAD` — **NO `--force`**) and update PR `#36`'s description (`gh pr edit 36 --repo Moissanite-Labs/transverse-interp --body-file ...`) to include the new verified `E1` interval-theorem confirmation and `ChainSearch` exact-integer bridge.
8. Write a compact **`<= 18 lines`** receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18D_INTERP_PR36_UPDATE.md` with PR URL, branch, new commit SHA, file count, fresh `W17-B` `3× R4` SHA, `W18-A` verified SHA, and audit checks (`asserts=0`, `host_paths=0`, `secrets=0`, `WEIGHTS=0`).
