Run a fast, bounded GitHub status pulse across our active collaborator PRs and open Foundation-0 / aska-physical org PRs.
Read-only checks ONLY (NEVER push, NEVER comment, NEVER modify any repo).
Use `gh` CLI (if `gh` returns 401 in sandbox, use public GitHub REST API `https://api.github.com/repos/...` via `urllib` or `curl -s`).

Check and report exact `state`, `mergedAt` (if merged), `reviewDecision`, `statusCheckRollup` pass/fail counts, and latest comment count/author for:
1. `1337isnot1337/alpoge-lean-deobfuscated` PR `#549` (and check if any new commits landed on `main` since `84faea3b`).
2. `mgpai22/math` PR `#2` (and check latest `main` SHA vs `40c37a76`).
3. `1337isnot1337/solved-conjectures` latest `main` SHA vs `dadaaae8` (check if new solves landed!).
4. Open org PRs:
   - `Foundation-0/math0` PRs `#128`, `#129`
   - `Foundation-0/incentre-lattices` PRs `#127`, `#128`, `#129`, `#130`
   - `Foundation-0/continuum` PR `#81`
   - `Foundation-0/ground0` PR `#55`
   - `Foundation-0/aletheia` PR `#162`
   - `aska-physical/optifab` PR `#42`
   - `Foundation-0/point-charges` PR `#45`
   - `Moissanite-Labs/siliquant` PR `#192`
5. Also check `dcherrera/Foundry`, `dcherrera/tensorswarm`, `dcherrera/Pantheon` latest `main` SHAs & open issue/PR counts (just `gh api` 1-liner).

Write a crisp, clean receipt (`<= 25` lines, ZERO host paths) to BOTH `./collab_pulse6_receipt.txt` AND `$HOME/Projects/expedition/scratch/collab_pulse6_receipt.txt` with one compact line per item plus `NEW_MERGES=...`, `NEW_SOLVES=...`, `CI_FAILS=...`, and `VERDICT=PASS`. Clean hidden dotfiles from CWD before exiting.
