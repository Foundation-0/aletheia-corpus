# Worker Brief: `Moissanite-Labs` (`82`) & `aska-physical` (`41`) `*-certs` Provenance-Preserving Consolidation (`C2-6` Part B)

## Mission & Ironclad Provenance Invariant
The PI approved `C2-6` (consolidating `Moissanite-Labs`'s `82` `*-certs` repos and `aska-physical`'s `41` `*-certs` repos into their canonical destination repositories and archiving migrated sources) under an **ABSOLUTE PROVENANCE INVARIANT**:
- **NEVER squash, rebase, or rewrite commit dates (`AuthorDate` / `CommitDate`)!** Every single original commit SHA and exact original timestamp MUST be preserved verbatim in the destination repo's git object graph so discovery priority is cryptographically provable forever.
- **ARCHIVE (`gh repo archive`), NEVER DELETE** any `*-certs` repository! Archiving keeps every original GitHub repo creation timestamp and commit URL permanently readable in read-only mode.
- **Respect the `<= 10` new repos / UTC-day cap:** Check `Moissanite-Labs/silistack#10` and `aska-physical/dock#11` FIRST for the exact canonical destinations (e.g., creating `aska-physical/works` ONLY if `dock#11` D1 specifies it — check `repo_rate_limit_guard` / UTC-day count first and create at most 1–2 canonical archive repos total across both orgs!).

## Exact Procedure
1. **Read `Moissanite-Labs/silistack#10` & `aska-physical/dock#11` (all comments) FIRST:**
   - Run `gh issue view 10 --repo Moissanite-Labs/silistack --comments` and `gh issue view 11 --repo aska-physical/dock --comments` to follow the exact canonical destination repo(s), folder layouts, and any tracker issue transfer rules (e.g., `40` `aska-physical` tracker issues if specified in `dock#11`)!
   - Enumerate all unarchived `*-certs` repos in `Moissanite-Labs` and `aska-physical`.
   - Record every candidate repo's default-branch HEAD SHA, earliest commit SHA, `AuthorDate`, `CommitDate`, and file SHA-256 manifest in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PROVENANCE_LEDGER_ML_AP_CERTS_DEC12.json`!
   - Check each candidate has `0` open PRs and `0` `ground0` pins before importing.
2. **Unsquashed Provenance-Preserving Import (ZERO `--squash`, ZERO Date Rewriting!):**
   - For each `*-certs` repo `<r>` into its canonical destination repo `<dest>` under `<subdir>/<r>/`:
     - `git fetch <src_url> <default_branch>` -> captures exact `<src_sha>` and entire commit ancestry verbatim!
     - Perform an **UNSQUASHED subtree merge**:
       `git merge -s ours --no-commit --allow-unrelated-histories <src_sha>`
       `git read-tree --prefix=<subdir>/<r>/ -u <src_sha>`
       `git commit -m "Import <r> preserving full commit provenance (<src_sha>)"`
     - Create an immutable preservation tag: `git tag -f preserve/certs/<r> <src_sha>`!
   - Put a bold banner at the top of every PR body:
     `**PROVENANCE NOTICE: Merge with a standard Merge Commit (DO NOT Squash-Merge) so all original commit SHAs, AuthorDates, and CommitDates remain in main's history. All original tips are also anchored permanently via preserve/certs/* tags.**`
3. **Byte-for-Byte Provenance Verification BEFORE Archiving ANY Source Repo:**
   - For EVERY imported `<r>`, run an automated Python verification check (`-I -B`, zero bare `assert`s) proving:
     1. `<src_sha>` exists in the destination repo AND is reachable from the PR branch HEAD (`git merge-base --is-ancestor <src_sha> HEAD`),
     2. `git log -1 --format="%H|%aI|%cI" <src_sha>` (and earliest commit) matches source **EXACTLY** (zero date/SHA drift!),
     3. Every file in `<src_sha>` exists byte-for-byte identical under `<subdir>/<r>/` (`SHA-256` match = `100%`),
     4. Tag `preserve/certs/<r>` is pushed to `origin` on GitHub and resolves to `<src_sha>`!
   - If `dock#11` asks to preserve/transfer open tracker issues from `aska-physical/*-certs` repos, transfer them cleanly via `gh issue transfer` (preserving original issue creation dates!) BEFORE archiving each source repo!
   - Only AFTER all checks PASS and PRs + `preserve/certs/*` tags are pushed to GitHub:
     - Update source repo description: `gh repo edit <org>/<r> --description "ARCHIVED — Consolidated with full commit provenance into <org>/<dest>/<subdir>/<r>"`
     - Archive source repo: `gh repo archive <org>/<r> --yes` (NEVER delete!).
   - If ANY repo has open PRs, unmerged branches, or fails any check, **SKIP archiving** and list it explicitly in the receipt.
4. **Hygiene, Cleanup & Receipt:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` for all PR descriptions/comments (0 internal IDs, 0 host paths, 0 secrets, 0 private repo names!).
   - Remove all temporary local clones under `/tmp` before exiting so disk stays clean.
   - Write receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_CERTS_CONSOLIDATE_ML_AP_DEC12.md` (`<= 60` lines: exact counts imported/verified/archived/skipped for both `Moissanite-Labs` and `aska-physical`, provenance ledger path & SHA-256, PR URLs, zero date/SHA drift confirmation), post compact `[done]` (`<= 8L`, `<= 1,500 B`), and call `swarm_wait` in the same turn.
