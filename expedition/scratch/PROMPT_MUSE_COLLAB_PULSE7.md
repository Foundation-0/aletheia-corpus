You are running Pulse 7 (read-only GitHub REST API status & repo-layout check; NO git commits, NO PR writes, NO code changes).
Because `gh` auth may be unavailable in this sandbox, use public GitHub REST API (`urllib.request` in Python with `User-Agent: aletheia-pulse7`) — all target repos are PUBLIC.

Check and summarize cleanly in `./collab_pulse7_receipt.txt` (<= 30 lines, exact key=value + 1-line summaries):
1. **Upstream Collaborator PRs (state, merged, review comments/status):**
   - `dcherrera/tensorswarm` PR #28
   - `dcherrera/Foundry` PR #81
   - `dcherrera/Pantheon` PR #1
   - `1337isnot1337/alpoge-lean-deobfuscated` PRs #549 and #574 (also check `main` HEAD SHA and open PRs by `ahrazzle`)
   - `mgpai22/math` PR #2 (and `main` HEAD SHA)
   - `1337isnot1337/solved-conjectures` `main` HEAD SHA & latest commit message/date
   - `lflowers01/oeis-a278847` & `lflowers01/oeis-a355350` `main` HEAD SHAs
2. **Our Open Org Pure-`Init` Lean PRs (state, merged, check-runs pass/fail summary):**
   - `Foundation-0/math0` PRs #128, #129, #130
   - `Foundation-0/aletheia` PRs #162, #163
   - `Foundation-0/incentre-lattices` PRs #127, #128, #129, #130
   - `Foundation-0/ground0` PR #55
   - `Foundation-0/continuum` PR #81
   - `Moissanite-Labs/optifab` PR #42
   - `Foundation-0/point-charges` PR #45
   - `Moissanite-Labs/siliquant` PR #192
3. **Target Org Repo Layouts for 55th/56th Pure-`Init` Lean PRs (top-level files, `studies/` dirs, `lean-toolchain` if any, `.github/workflows/`):**
   - `Foundation-0/gfq-codes` (`main` tree)
   - `Foundation-0/bi0` (`main` tree)

Write ONLY `./collab_pulse7_receipt.txt` in CWD (clean up any temp python files after running). Keep all output concise, factual, zero speculation, and zero host paths.
