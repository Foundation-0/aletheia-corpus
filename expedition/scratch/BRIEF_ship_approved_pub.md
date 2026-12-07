# Brief: Ship PI-Approved `BLINDED PASS` Public Repos + Merge 3 Green Wave C PRs (`SOP-14` / `SOP-15` / `SOP-20`)

## Mission
The PI explicitly approved: *"all repo pushes/posts approved!"*
Execute ALL ready, verified, `BLINDED PASS` public-repo pushes, PR creations, green PR merges, and `SOP-15` Breakthrough Tracker signposts cleanly and safely!

## Hard Guardrails (`SOP-20` + `SOP-14`)
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md`.
- **STANDALONE unsandboxed commands:** Every `git -C <dir> push ...` and every `gh` write command MUST be run standalone (zero `&&`/`;`/`||`/`$(...)`!).
- **NEVER touch `wc-showcase#1`!**
- **DO NOT push `Foundation-0/aletheia` (`feat/cs33-cs34-cite-audit`)** — it is currently in live R3 blinded audit (`council-aletheia-r3`) and will ship separately upon `PASS`!
- **ZERO secrets, ZERO host paths (`[REDACTED_SECRET:unix_home_path]`), ZERO internal IDs (`Track S*`/`EXP-Q*`/`KG-*`/`CS-*`/`#6xxx` where inappropriate in public PR bodies — use clean scientific titles & honest `Law 4` scope!), `PYCACHE=0`, `.lake=0`, `WEIGHTS=0`.**

## Exact Ship Checklist (Read `$HOME/Projects/expedition/scratch/WAVE_B_CORE_STAGE_RECEIPT.md` & `WAVE_B_CORE_P1_FIX_RECEIPT.md` & `DEC04_REPO_PROMOTION_MANIFEST.md` for exact local repo paths!)
1. **Push & Open PRs for ALL 4 `BLINDED PASS` (`P0=0 | P1=0`) Wave B Public Core Repos:**
   - **(1) `Moissanite-Labs/silikernels`** (`feat/detreduce-core-fix-a @ 9ce31a26ef9e23c345f77f5ec069b504962714b2`) — `BLINDED PASS` (`AUDIT_WAVE_B_CORE_DEC04.md`): push branch + open PR targeting default branch (`main`) + post `SOP-15` tracker signpost (comment on existing tracker issue or create one if absent).
   - **(2) `Moissanite-Labs/siliquant`** (`feat/beehive-e8-bw16-posttrain-kn @ 586d988d347a10bbcc061d7ebaf2bee5f7c29192`) — `BLINDED PASS` (`AUDIT_WAVE_B_CORE_R2_DEC04.md`): push branch + open PR targeting `main` + post `SOP-15` tracker signpost.
   - **(3) `Foundation-0/math0`** (`feat/quasimetric-holonomy-universal-jerk @ 0d35611c188b192b5ed43f14cce0a84862f99e63`) — `BLINDED PASS` (`AUDIT_WAVE_B_CORE_R2_DEC04.md`, `127/127` literal `[]` axioms, `leanchecker --fresh RC=0`): push branch + open PR targeting `main` + post `SOP-15` tracker signpost.
   - **(4) `Moissanite-Labs/silitrain`** (`feat/grand-convergence-bio-jerk-s5 @ 205fc1992313c1f8b84445c138bfc3b504621305`) — `3/3 UNANIMOUS BLINDED PASS` (`AUDIT_WAVE_B_CORE_DEC04.md`): push branch + open PR targeting `main` + post `SOP-15` tracker signpost.
   - **Pre-push sanity on all 4:** Verify `HEAD` matches exact `BLINDED PASS` SHA above, working tree clean (`0` untracked / `0` `.lake` / `0` `__pycache__`), `merge-tree` clean vs `origin/main`!
2. **Merge the 3 Existing GREEN Wave C PRs (Verify Live CI Green & Mergeable First!):**
   - **(5) `Moissanite-Labs/holoemit#3`** (`dc0ec927`, check `gh pr view 3 -R Moissanite-Labs/holoemit --json state,mergeable,statusCheckRollup` -> if still green & mergeable, merge cleanly via `gh pr merge 3 -R Moissanite-Labs/holoemit --squash` or repo default!).
   - **(6) `Foundation-0/bayt-al-hikma#26`** (`090f9112`, verify green & mergeable -> merge cleanly!).
   - **(7) `Foundation-0/incentre-lattices#113`** (`e18db9dc`, verify green & mergeable -> merge cleanly!).
3. **Push & Open PR for `Moissanite-Labs/transverse-interp` (`feat/exp-ti-scale-01 @ e8dc896e`):**
   - First check local repo cleanliness, `isPrivate`, existing PRs (`gh pr list -R Moissanite-Labs/transverse-interp`), and run `audit-check --safety-scan --include-host-hygiene` on changed files vs `origin/main`! ONLY push & open PR if `audit-check PASS` (`0` leaks/host paths/secrets) and no duplicate PR already exists! (If already pushed/PR'd or any leak found, report honestly and do NOT push dirty files!)
4. **Verify Live Remote URLs & Write Receipt:**
   - Record every pushed commit SHA, PR URL, merged PR SHA, and `SOP-15` issue URL in `$HOME/Projects/expedition/scratch/PI_APPROVED_SHIP_RECEIPT.md`.
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/scratch/PI_APPROVED_SHIP_RECEIPT.md --safety-scan --include-host-hygiene` (`PASS`, `0` leaks/host paths).
   - In your FINAL turn, call `post_message` (`<=8L`, `<=1,500 B`, prefixed `[done]`) mentioning `@coordinator` with receipt path, SHA-256, and compact URL/SHA list for all 8 repos, then call `swarm_wait`.
