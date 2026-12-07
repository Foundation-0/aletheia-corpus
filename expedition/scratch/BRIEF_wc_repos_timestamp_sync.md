# Brief: `wc-repos-timestamp-sync` — Timestamp-Push Verified White Circle Competition Repos (`$0`, Zero Working-Tree Interference)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` AND load **`apros`** (`$HOME/.agents/skills/apros/SKILL.md`) if drafting any external prose/PR notes. Keep context `<350K`, `<=120L` slices, `PYTHONDONTWRITEBYTECODE=1`, ZERO local weights/GPU!

## Authorization & Strict Guardrails
- PI explicitly requested: *"lets update the white circle competition repos with our work so nobody can plagarise then lets put all our new models on huggingface!"*
- **CONCURRENT LIVE RUN GUARD:** `run-halo-eval-and-c2` (`#6726`) is actively running Modal jobs from `$HOME/Projects/wc-opti` (`14df69e7`) right now!
  - **DO NOT run `git checkout`, `git reset`, `git pull`, or modify files in `$HOME/Projects/wc-opti` while `run-halo-eval-and-c2` is running!**
  - Pushing ALREADY-COMMITTED HEAD (`git -C $HOME/Projects/wc-opti push ...`) is 100% read-only to the working tree and completely safe!
- **STANDING GUARDRAIL:** **NEVER merge, close, or force-push `wc-showcase#1` (`c027fc8a`)!** Inspect it read-only only and report its exact state & whether a clean non-destructive update/branch is appropriate AFTER `run-halo-eval-and-c2` lands held-out Base-vs-LoRA numbers.
- **ZERO Leaks:** Confirm `0` secrets/`chabi/*`, `0` `halo-private` proprietary files in git, `WEIGHTS=0`, `ELF=0`, `PYCACHE=0`. If any repo is `isPrivate: false` (public), verify `0` internal IDs (`Track *`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#6xxx`, `[REDACTED_SECRET:unix_home_path]`) across all unpushed commits BEFORE pushing (`SOP-14` / `SOP-11b`)!

## Objectives (`$0`)
1. **Inventory All White Circle Competition Repos (`wc-opti`, `wc-spec`, `wc-showcase`, plus check if any other `wc-*`/`halo-*` repo exists under `$HOME/Projects/`):**
   - Check `gh repo view <owner>/<repo> --json nameWithOwner,isPrivate,defaultBranchRef,url` and `git status --short` + `git log --oneline @{u}..HEAD` (unpushed commits) + open PRs (`gh pr list`) for each repo.
   - Check competition rules/README in `wc-opti`/`wc-spec`/`wc-showcase` regarding:
     (a) public vs private GitHub repo visibility (timestamp provenance vs anti-plagiarism!),
     (b) publishing trained LoRA adapters (`Gemma-4-31B-it` Flagship #1 `checkpoint-256` & Co-Entry #2 `Muse-Glimmer-30B`) on public vs private Hugging Face before the `2026-12-13` deadline!
2. **Hygiene Check & Timestamp Push (`wc-opti` & `wc-spec`):**
   - For **`wc-opti`** (`@ 14df69e7`, R10 `CLEAR_FOR_LIVE_SPEND`): verify `0` `halo-private` files in git, `0` secrets, `0` host paths (and `0` internal IDs if `isPrivate==false`), then push current branch cleanly via standalone `git -C $HOME/Projects/wc-opti push origin HEAD`!
   - For **`wc-spec`** (`@ 7eb8eabf`, R8 audited): verify `0` `halo-private` files, `0` secrets, `0` host paths (and `0` internal IDs if `isPrivate==false`), then push current branch cleanly via standalone `git -C $HOME/Projects/wc-spec push origin HEAD`!
   - If any repo is currently `isPrivate: true` and has NO leaks and is meant to be public (or already public), report its exact `isPrivate` state & whether pushing establishes remote cryptographic timestamp immediately (DO NOT flip `isPrivate` on any `wc-*` repo without checking leaks + competition visibility rules first — report exact recommendation cleanly!).
3. **Receipt & Final Turn (`SOP-17`):**
   - Write `$HOME/Projects/expedition/scratch/WC_REPOS_TIMESTAMP_SYNC_RECEIPT.md` listing every `wc-*` repo URL, `isPrivate` flag, local HEAD == remote HEAD SHAs, `wc-showcase#1` state (untouched!), competition rule check on public HF LoRA uploads, and clean next-step plan for adding Flagship #1 + Co-Entry #2 held-out Base-vs-LoRA results once `run-halo-eval-and-c2` finishes!
   - Run `audit-check` on the receipt.
   - Post `<=8L / <=1,500 B` `[done]` message to `@coordinator` + `swarm_wait`.
