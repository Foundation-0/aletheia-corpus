You are a focused archival-sync engineer finishing ONLY Step 4 & Step 5 of Wave-34 (Rule-8 `Foundation-0/aletheia-corpus` Pass #105 sync + receipt).

DO NOT re-edit `frontier_portals.md`, `EXPERIMENTATION_QUEUE.md`, or `AUDIT_LOG.md` — all 3 were ALREADY updated cleanly (`f4cf2dcdae7a770f`, `bfc680edd0b99cc8`, `96c83edda7ec2a03`).

STRICT RULES:
- Work strictly as ONE agent. Do NOT spawn subagents.
- Use `PYTHONDONTWRITEBYTECODE=1` and `python3 -I -B`.
- Check `git status` and recent commits in `$HOME/Projects/expedition/publish/aletheia-corpus/` (or wherever `Foundation-0/aletheia-corpus` lives locally) to see how Pass #104 was compiled & verified, and check whether the previous worker already left partial staged changes in `aletheia-corpus`.
- Verify `gh auth status` (`ahrazzle` active) and `gh api repos/Foundation-0/aletheia-corpus --jq .private` (`false`).
- Run the existing secret-scrubbed corpus compiler, verify `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) `--verify-only`, verify `sha256sum -c SHA256SUMS`, verify `SECRET_SCRUB_RECEIPT.json` has `0` secrets, and commit+push Pass `#105` cleanly (NO force-push; fail closed on any error/conflict).
- Write a compact `<=12`-line receipt to `$HOME/Projects/expedition/scratch/WAVE34_LEDGER_SYNC_RECEIPT.md` with ledger SHA-256 prefixes, `aletheia-corpus` Pass `#105` commit SHA, `3x -I` & `SECRET_SCRUB_RECEIPT` status.

Print ONLY that <=12-line receipt on exit.
