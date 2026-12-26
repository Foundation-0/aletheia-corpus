# Worker Brief: `Foundation-0` `*-certs` Provenance-Preserving Consolidation (`C2-6` Part A)

## Mission & Ironclad Provenance Invariant
The PI approved `C2-6` (consolidating `Foundation-0`'s `134` `*-certs` repositories into their canonical destination repository/repositories and archiving the migrated sources) under an **ABSOLUTE PROVENANCE INVARIANT**:
- **NEVER squash, rebase, or rewrite commit dates (`AuthorDate` / `CommitDate`)!** Every single original commit SHA and exact original timestamp MUST be preserved verbatim in the destination repo's git object graph so discovery priority is cryptographically provable forever.
- **ARCHIVE (`gh repo archive`), NEVER DELETE** any `*-certs` repository! Archiving keeps every original GitHub repo creation timestamp and commit URL permanently readable in read-only mode.
- **Respect the `<= 10` new repos / UTC-day cap:** Check `Foundation-0/f0#79` FIRST to see the exact canonical destination repository (e.g., whether `f0#79` specifies an existing repo or at most 1 consolidated cert archive repo — do NOT create >1 repo!).

## Exact Procedure
1. **Read `Foundation-0/f0#79` (all comments) & inventory all unarchived `*-certs` repos in `Foundation-0`:**
   - Run `gh issue view 79 --repo Foundation-0/f0 --comments` to confirm the exact canonical destination repo(s) and directory layout requested in `f0#79` (e.g., per-subject parent repo vs a single `Foundation-0` certs archive repo; follow `f0#79`'s exact layout!).
   - Enumerate all unarchived `*-certs` repos in `Foundation-0` (`gh repo list Foundation-0 --limit 300 --json name,isArchived,isPrivate,defaultBranchRef,pushedAt`).
   - Verify for EACH candidate `*-certs` repo BEFORE touching it:
     - `0` open PRs (`gh pr list --repo Foundation-0/<r> --state open`),
     - `0` `ground0` pins (already verified `0/134`, re-check if any new ones exist),
     - Record its exact default-branch HEAD SHA, `AuthorDate`, `CommitDate`, and file SHA-256 manifest in a local JSON ledger under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PROVENANCE_LEDGER_F0_CERTS_DEC12.json`!
2. **Unsquashed Provenance-Preserving Import (ZERO `--squash`, ZERO Date Rewriting!):**
   - For each `*-certs` repo `<r>` into its canonical destination repo `<dest>` under `<subdir>/<r>/`:
     - `git fetch <src_url> <default_branch>` -> captures exact `<src_sha>` (plus all ancestor commits verbatim!).
     - Perform an **UNSQUASHED subtree merge**:
       `git merge -s ours --no-commit --allow-unrelated-histories <src_sha>`
       `git read-tree --prefix=<subdir>/<r>/ -u <src_sha>`
       `git commit -m "Import <r> preserving full commit provenance (<src_sha>)"`
     - Create an immutable preservation tag: `git tag -f preserve/certs/<r> <src_sha>`!
   - **Batch cleanly** (e.g., 1 PR per destination repo, or batches of ~30–40 repos per PR if going into one repo so git push & GitHub UI stay fast and clean!).
   - **Check destination repo merge settings:** Ensure `allow_merge_commit` is enabled (`gh api repos/Foundation-0/<dest> --jq .allow_merge_commit`); if squash-only, note clearly in the PR body & receipt!
   - Put a bold banner at the top of every PR body:
     `**PROVENANCE NOTICE: Merge with a standard Merge Commit (DO NOT Squash-Merge) so all original commit SHAs, AuthorDates, and CommitDates remain in main's history. All original tips are also anchored permanently via preserve/certs/* tags.**`
3. **Byte-for-Byte Provenance Verification BEFORE Archiving ANY Source Repo:**
   - For EVERY imported `<r>`, run an automated Python verification check (`-I -B`, zero bare `assert`s) proving:
     1. `<src_sha>` exists in the destination repo AND is reachable from the PR branch HEAD (`git merge-base --is-ancestor <src_sha> HEAD`),
     2. `git log -1 --format="%H|%aI|%cI" <src_sha>` in destination matches the source repo's `<src_sha>|<AuthorDate>|<CommitDate>` **EXACTLY** (and check earliest commit date in `<r>` matches identically too!),
     3. Every file in `<src_sha>` exists byte-for-byte identical under `<subdir>/<r>/` in destination (`SHA-256` match = `100%`),
     4. Tag `preserve/certs/<r>` is pushed to `origin` on GitHub and resolves to `<src_sha>`!
   - Only AFTER all 4 checks PASS and the PR + `preserve/certs/*` tags are pushed to GitHub:
     - Update source repo description: `gh repo edit Foundation-0/<r> --description "ARCHIVED — Consolidated with full commit provenance into Foundation-0/<dest>/<subdir>/<r>"`
     - Archive source repo: `gh repo archive Foundation-0/<r> --yes` (NEVER delete!).
   - If ANY repo has an open PR, unexpected branch, or fails ANY provenance check, **SKIP archiving that repo** and list it explicitly in the receipt!
4. **Hygiene, Cleanup & Receipt:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` for all PR descriptions/comments (0 internal IDs, 0 host paths, 0 secrets, 0 private repo details).
   - Remove all temporary local git clones under `/tmp` before exiting so disk stays clean.
   - Write receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_CERTS_CONSOLIDATE_F0_DEC12.md` (`<= 60` lines: exact counts imported/verified/archived/skipped, provenance ledger path & SHA-256, PR URLs, zero date/SHA drift confirmation), post compact `[done]` (`<= 8L`, `<= 1,500 B`), and call `swarm_wait` in the same turn.
