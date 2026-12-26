# Finalize OptiFab-D4-Wave PR on `aska-physical/optifab`

Context:
- Worktree: `$HOME/Projects/expedition/scratch/sprint_dec24/ship_opus15_wt`
- Remote: `origin` = `https://github.com/aska-physical/optifab.git`
- Current branch & pushed commit: `add-d4-wave` at `81900ca` (`Add OptiFab-D4-Wave study`), already pushed to `origin/add-d4-wave`.
- Prior run completed all 3x `-I` checks (`58` checks each), `25/25` `SHA256SUMS`, and README writing gate before timing out right at PR creation/receipt writing.

Instructions (CPU-only, `CUDA_VISIBLE_DEVICES=""`, ZERO GPU, ZERO Lean):
1. Verify git status is clean in `$HOME/Projects/expedition/scratch/sprint_dec24/ship_opus15_wt` and `HEAD == origin/add-d4-wave` (`81900ca`). Do NOT modify code unless a real gate fails.
2. Re-verify `sha256sum -c SHA256SUMS` inside the shipped subdirectory and re-verify `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes <README>` exits `0` (`0` err, `0` warn).
3. Check `gh pr list --repo aska-physical/optifab --state all --head add-d4-wave --json number,url,state,headRefOid`.
   - If no PR exists yet, draft a concise `apros`-compliant PR title and body grounded strictly in verified files/JSON results inside the commit (NO em dashes, NO internal IDs like `Track S*`/`EXP-*`/`SOP-*`/`Opus`/`Codex`, NO `/home/<user>` paths, clear synthetic/research prototype scope, exact numbers, ending with `> Automated posting by agentic team with human oversight.`).
   - Validate PR body with `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes <pr_body_file>` (must exit `0`, `0` err/`0` warn).
   - Open the PR targeting `main` via `gh pr create --repo aska-physical/optifab --base main --head add-d4-wave --title ... --body-file ...`.
4. Read back the live PR body (`gh pr view`) and run `verify_apros_gate.py --dupes` on the readback (`exit 0`), and check `gh pr checks` (wait up to 120s if checks are pending).
5. Write a concise receipt (<=30 lines) to `$HOME/Projects/expedition/scratch/sprint_dec24/OPUS15_OPTIFAB_D4_WAVE_RECEIPT.md` containing:
   - Exact PR URL, repo, target path, head SHA, CI check status
   - `sha256sum -c` count, `verify_apros_gate.py --dupes` result (pre & post readback), `3x -I` check count
   - Key measured benchmark highlights verbatim from the shipped JSON results (wave stability / deleted-drift blowup / D4 vs standard stencils / photonics benchmark).
