# Worker Brief: Phase-2 Project Repo Consolidation (`C2-7`, Zero-Open-PR Safe Wave + Provenance Preservation)

## Mission & Ironclad Provenance / Anti-Orphan Invariants
With all `257/257` `*-certs` repositories consolidated with `0` provenance drift (`Foundation-0: 134`, `Moissanite-Labs: 82`, `aska-physical: 41`), execute the **safe, zero-open-PR wave of `C2-7`** across `Foundation-0/f0#79`, `Moissanite-Labs/silistack#10`, and `aska-physical/dock#11`:
1. **ZERO ORPHANED OPEN PRs:** NEVER archive ANY repository that currently has `>= 1` open PR (`gh pr list --state open`)! Migrate & archive ONLY `C2-7` target repositories whose open PR count is strictly `0` (and whose unmerged non-default branches, if any, have been inspected so zero work is lost!). Record all `C2-7` target repos that STILL have open PRs in a clean PR-drain queue in the receipt!
2. **100% PROVENANCE PRESERVATION:** NEVER squash, rebase, or rewrite commit dates! Use unsquashed `git merge -s ours --no-commit --allow-unrelated-histories <sha>` + `git read-tree --prefix=<dest_subdir>/ -u <sha>` + `git commit`, push immutable `preserve/projects/<repo>` tags (AND `preserve/ground0/<repo>-<shortsha>` tags for every `ground0`-pinned SHA!), put the bold **Standard Merge Commit (Do Not Squash)** banner on every PR, and verify byte-for-byte `<SHA>|<AuthorDate>|<CommitDate>` + file `SHA-256` BEFORE archiving (`gh repo archive`, NEVER delete!).
3. **RESPECT `<= 10` NEW REPOS / UTC-DAY GUARD:** Check `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/repo_rate_limit_guard.py` before any repo creation (ideally create **`0` new repos** — consolidate strictly into existing canonical homes specified in `f0#79`, `silistack#10`, `dock#11`!).
4. **PROTECT SEPARATE / PRIVATE / ACTIVE REPOS:** Keep `project-asma`, `asma-data`, private repos (`[REDACTED_SECRET:private_org_ref]`, `pc-wsc`, `wc-*`), and any flagship active repo NOT listed for consolidation in `f0#79`/`silistack#10`/`dock#11` 100% untouched!

## Exact Procedure
1. **Read `Foundation-0/f0#79`, `Moissanite-Labs/silistack#10`, and `aska-physical/dock#11` (all comments)** to extract the exact `C2-7` target repo -> canonical destination mapping across all 3 orgs.
2. **Pre-Flight Audit Every `C2-7` Candidate:**
   - Check `isArchived`, `isPrivate`, open PR count (`gh pr list --state open`), non-default branches ahead of default branch, and `ground0` pinned SHAs.
   - Partition cleanly into:
     - **`READY_ZERO_PR`:** `0` open PRs, `0` unmerged non-default commits ahead of default branch -> **EXECUTE unsquashed provenance-preserving consolidation + tag + archive NOW!**
     - **`HELD_OPEN_PRS` / `HELD_UNMERGED_BRANCHES`:** `>= 1` open PR or unmerged branch -> **DO NOT ARCHIVE!** List exact repo, open PR count, and canonical destination in the receipt so open PRs can be merged/closed cleanly first!
3. **Execute `READY_ZERO_PR` Migrations:**
   - For each `READY_ZERO_PR` repo:
     - Record HEAD SHA, earliest commit SHA, `AuthorDate`, `CommitDate`, `ground0` pinned SHAs (if any), and file SHA-256 manifest in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PROVENANCE_LEDGER_C2_7_WAVE1_DEC12.json`.
     - Import UNSQUASHED into its canonical destination repo/folder (batch cleanly per destination repo, `allow_merge_commit: true`, bold Standard-Merge-Commit banner).
     - Push `preserve/projects/<repo>` (and `preserve/ground0/*` if pinned) tags to `origin`.
     - Run automated Python verification (`-I -B`, zero bare `assert`s) proving exact commit reachability, `0` SHA/`AuthorDate`/`CommitDate` drift, `100%` file SHA-256 match, and remote tag resolution BEFORE archiving source repo (`gh repo archive <org>/<r> --yes`, update description `ARCHIVED — Consolidated with full commit provenance into ...`, add `moved` topic).
     - If ANY migrated repo had a `ground0` pin, open a clean companion PR on `Foundation-0/ground0` adding `current_home` (preserving original pinned SHA/URL intact!).
4. **Update Issues (`apros`) & Clean Up:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before posting ANY PR or issue comment (0 internal IDs, 0 host paths, 0 secrets, 0 private repo names!).
   - Post crisp `apros` progress comments on `Foundation-0/f0#79`, `Moissanite-Labs/silistack#10`, and `aska-physical/dock#11` summarizing the `257/257` `*-certs` completion + `C2-7` Wave-1 completions + exact `HELD_OPEN_PRS` queue (keep all 3 issues OPEN!).
   - Remove all temporary clones under `/tmp`.
   - Write receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_PROJECT_CONSOLIDATE_P2_DEC12.md` (`<= 60` lines), post compact `[done]` (`<= 8L`, `<= 1,500 B`), and call `swarm_wait` in the same turn.
